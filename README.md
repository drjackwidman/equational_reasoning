# Equational Reasoning in ∞-Categories: Rocq formalization

A machine-checked development of the equational theory EqCat∞ for strict
∞-categories, accompanying the paper *Equational Reasoning in ∞-Categories*.

- 22 Rocq files, 9,046 lines, 576 proved statements.
- No axioms and no admitted proofs. The only parameters are the generators,
  their dimensions, and a decidable equality on them.
- Builds with Coq 8.15 in about one minute.

Browsable proofs: <https://drjackwidman.github.io/equational_reasoning/rocq3/html/toc.html>

## Build

```
cd rocq3
make          # compile everything
make audit    # search for admitted proofs; prints "no admits"
make html     # regenerate the browsable proof pages in rocq3/html/
```

## What is proved

| Result | Statement | File |
|---|---|---|
| The theory: terms, well-formedness `wf`, provable equality `==` | definitions | `Syntax.v`, `Axioms.v` |
| Dimension is unique and preserved by provable equality | `wf_dim_sound`, `eq_cat_dim` | `Meta.v` |
| Distinct normal forms are not provably equal | `toTerm_inj` | `Model.v` |
| The normalizer is total, sound and complete | `normalize_total`, `normalize_complete` | `Decidable.v` |
| Equality in the free model is decidable (an executable procedure) | `free_cell_decidable` | `Decidable.v` |
| Tactics `eqcat_wf`, `eqcat_decide`, `eqcat_refute` | `wfb_sound`, `check_eq_sound`, `check_neq_sound` | `Reflect.v` |
| Composition of two normal forms | `lemma_4_4`, `nf_compose` | `Derived.v` |
| Models are exactly the strict ω-categories | `adequacy` | `Strict.v` |
| Soundness in every model; universal property of the free model | `soundness`, `free_model_universal` | `Universal.v` |
| Functors, natural transformations, inverses | `IsFunctor`, `IsNatTrans`, `inv_involutive` | `Functor.v`, `Inverse.v` |
| Reductions from the word problem and the triviality problem for monoids to validity of equations | `word_problem_reduces`, `triviality_reduces` | `WordProblem.v` |
| The Eckmann–Hilton argument | `EH_main`, `eckmann_hilton_vertical_commutes` | `EckmannHilton.v` |
| The rewriting rules (R1)–(R24) are not confluent as written | `rules_not_confluent` | `Rewriting.v` |
| No generator-symmetric rewriting system decides equality on the Eckmann–Hilton signature | `no_uniform_rewriting` | `NoGo.v` |
| Soundness of the rules (R1)–(R24): 21 outright, 3 given cancellation of 1-cells | `rule_sound`, `rule_sound_cancel` | `RuleSound.v` |

Scope. Decidability is for the free model on generators that have a
dimension and no declared boundary. The undecidability of the monoid
problems is a cited theorem; the reductions are what is proved here.
Cancellation of 1-cells is a hypothesis of `rule_sound_cancel` and is not
proved.

## Use it on your own generators

```coq
From EqCat Require Import Syntax Adequacy.

Module MyGen <: GEN.
  Inductive G := a | b | h | phi.
  Definition Generator := G.
  Definition gen_dim (g : G) : nat :=
    match g with a => 0 | b => 0 | h => 1 | phi => 2 end.
  Definition Generator_eq_dec : forall g1 g2 : Generator, {g1 = g2} + {g1 <> g2}.
  Proof. decide equality. Defined.
End MyGen.

Module M := AdequacyF MyGen.
Import M.
Notation h   := (gen MyGen.h).
Notation phi := (gen MyGen.phi).

Example wf1  : wf (comp 1 phi (id (src phi))) 2.   Proof. eqcat_wf.     Qed.
Example eq1  : comp 1 phi (id (src phi)) == phi.   Proof. eqcat_decide. Qed.
Example neq1 : ~ (src h == tgt h).                 Proof. eqcat_refute. Qed.
```

Convention: `comp k a b` is `a ∘_k b`. It is well-formed at dimension `n`
when `src^(n-k) a == tgt^(n-k) b` is provable.

`rocq3/Examples.v` has 31 worked goals.

## Layout

- `rocq3/` — the current development. Start here.
- `rocq2/revisions/` — the June 2026 version: the first complete proof of
  decidability. Superseded by `rocq3/`.
- `rocq/` — the first attempt. Kept for history.
- `code/EqOmega/` — an early Cubical Agda version. `FreeKernel.agda`
  type-checks. `StrictAdequacy.agda` is unfinished; `rocq3/Strict.v`
  replaces it.

## Author of the formalization

**Jack Widman**
PhD in Mathematics — Topology, Type Theory, and Higher Categories
Research Fellow, Ben-Gurion University, Department of Computer Science
