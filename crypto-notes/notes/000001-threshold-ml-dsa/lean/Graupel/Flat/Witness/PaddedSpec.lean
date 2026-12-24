import Graupel.Flat.Witness.RunSpec
/-! # Flat Graupel: the game with uniform pads on one masked value -/
noncomputable section
namespace Graupel.Flat.Witness
open Classical Finset Function Common Common.Threshold
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) {α : Type} (m : Masked)

/-- One pad for each pair of parties, view, attempt and hash of ciphertexts. -/
abbrev PadTable := (Party × Party) × Digest × Attempt × Digest → m.Pad
instance : Fintype (PadTable m) := inferInstance
/-- Answers the calls for pads on m from the table u, and passes all other calls on. -/
def padding (u : PadTable m) : (y : Call E) → Code E y.Ans
  | .prf j (.pad i k m' c) =>
      if h : m = m' then pure (h ▸ u ((i, k), c.view, c.attempt, c.ciphertexts)) else call (Call.prf j (.pad i k m' c))
  | y => call y
/-- F, with the table u in place of the PRF's pads on m. The new PRF ignores its key on these pads, so it is not secure. -/
def withPads (u : PadTable m) : Primitives E := ⟨F.hash, fun key x => match x with
  | .pad i k m' c => if h : m = m' then h ▸ u ((i, k), c.view, c.attempt, c.ciphertexts) else F.prf key (.pad i k m' c)
  | x => F.prf key x⟩
/-- The real step, with these pads. -/
def paddedStep (u : PadTable m) (s : State E) (r : ℕ) (x : Input) : Code E (Output × State E) :=
  (step (.own s.secrets) s r x).via (padding m u)
/-- The chance that A reaches a goal when the pads on m come from a uniform table, as they do for an ideal PRF if all
signers are honest. The table is drawn at the start, and A does not see it. -/
def chancePadded (win : Goal (scheme F T N) α) (C : Finset Party) (A : Threshold.Adversary (scheme F T N) α) : ℝ :=
  (Env.random Oracle.dist).Pr do
    let u ← sample (unif (PadTable m))
    let d ← (scheme F T N).setup
    let r ← (A (d.1, fun i => if i ∈ C then some (d.2.1 i) else none)).serve (answerWith F T N (paddedStep m u))
      ⟨⟨d.1, C.toList.map .corrupt⟩, d.2.1, d.2.2⟩
    win r.1 r.2
end Graupel.Flat.Witness
