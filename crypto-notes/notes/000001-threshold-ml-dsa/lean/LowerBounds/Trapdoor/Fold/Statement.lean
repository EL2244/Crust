import LowerBounds.Trapdoor.Statement
/-! # Folding a first phase into the set-up

`LowerBounds.Trapdoor.Merge` has one inner prover, which calls no oracle. Take an honest run that begins with a first phase,
which anyone can run from the set-up's output and the public keys, and whose result the provers read. This file moves
such a phase into the set-up. An extractor for the scheme gives one for the folded scheme, which answers the phase's
calls before it hands out its set-up, and an attacker on the folded scheme gives one on the scheme, which runs the phase
first. Both games keep their values, so extraction carries over (`TransferClaim`). Completeness is asked of the run
that begins with the phase, and the class of efficient programs for the folded scheme is asked afresh.

What is left out: no merge with many provers is defined here. That its honest run has this form is shown in the proof of Theorem 1 of `proofs/lower-bounds/merge-trees.md`: the other
signers' keys count as part of the set-up's output, and inner provers read oracle answers that were asked ahead, which
changes nothing for a random or a fixed oracle. Hiding is a new premise on the view with the phase's result, and one
oracle call can break it. The cost of the phase is not bounded. -/
noncomputable section
namespace LowerBounds.Trapdoor
open Classical Function Common
variable {Γ : Scheme} {u : ℕ}

/-- A first phase over the games of `S` (its plan, oracle, set-up and verifier), and provers that read its result. -/
structure Phase (S : Merge Γ u) where
  /-- The phase's result, and the program that makes it. -/
  T : Type
  run : S.PP → (Fin u → Γ.PK) → Prog S.X S.A T
  /-- The inner proof and the two provers. They take the place of those of the games' merge, which are not used. -/
  Y : Type
  inner : S.PP × T → (Fin u → Γ.PK) → (Fin u → Γ.Sig) → PMF Y
  outer : S.PP × T → (Fin u → Γ.PK) → Y → Prog S.X S.A S.Out

namespace Phase
variable {S : Merge Γ u} (F : Phase S)
/-- The folded scheme: the set-up also runs the phase. -/
abbrev fold : Merge Γ u :=
  { S with
    PP := S.PP × F.T
    setup := fun pks => do let pp ← S.setup pks; pure (pp, ← F.run pp pks)
    Y := F.Y
    inner := F.inner
    outer := F.outer
    verify := fun pp => S.verify pp.1 }
/-- The attacker that runs the phase first. -/
def lift (B : F.fold.Attacker) : S.Attacker := fun w => do B (w.1, w.2, ← F.run w.2 (pub w.1))
/-- The extractor that answers the phase's calls before it hands out its set-up. -/
def extractor {j : Fin u} (E : Extractor S j) : Extractor F.fold j where
  St := E.St
  start pks sks := do
    let (pp, st) ← E.start pks sks
    let (t, st) ← (F.run pp pks).serve E.answer st
    pure ((pp, t), st)
  answer := E.answer
  finish := E.finish
end Phase

/-- **Folding.** The real game and the extraction game have the same value before and after. -/
def FoldClaim : Prop := ∀ (S : Merge Γ u) (F : Phase S) (B : F.fold.Attacker),
  F.fold.accept B = S.accept (F.lift B) ∧ ∀ j (E : Extractor S j), (F.extractor E).extract B = E.extract (F.lift B)
/-- **Transfer.** If the efficient programs of the folded scheme lift to efficient ones, the premises hold for it. -/
def TransferClaim : Prop :=
  ∀ (S : Merge Γ u) (F : Phase S) (C : Efficient S) (C' : Efficient F.fold) (E : (j : Fin u) → Extractor S j) (δ δ' φ : ℝ),
    C'.Closed → (∀ j, C'.extractor (F.extractor (E j))) → (∀ B, C'.attacker B → C.attacker (F.lift B)) →
    (∀ B, C'.forger B → C.forger B) → 1 - δ ≤ S.accept (F.lift F.fold.honest) →
    (∀ j B, C.attacker B → S.accept B - δ' ≤ (E j).extract B) → (∀ B, C.forger B → Γ.suf Env.closed B ≤ φ) →
    Premises C' (fun j => F.extractor (E j)) δ δ' φ

end LowerBounds.Trapdoor
