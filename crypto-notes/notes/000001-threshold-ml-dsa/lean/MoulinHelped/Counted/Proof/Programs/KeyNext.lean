import MoulinHelped.Counted.Proof.Programs.KeyUse
open Common Moulin.Proof.Box Moulin.Proof.Chain MoulinMajority.Reduction
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option exponentiation.threshold 1200
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8000
namespace MoulinHelped.Counted.Programs.Key
open Classical Finset Shared.Games Moulin.Proof Moulin.Proof.Chain Cost.Val Common MoulinHelped.Counted.Programs.Box
open Cost.Data (code)
open Moulin.Proof.Box (Stage Caps)
open Shared.Gauss.Numbers (gaussAt)
variable {a b j m m' n : ℕ}

abbrev Drawn := Bytes × (Fin 16 → Out) × (Fin 16 → Shared.Gauss.Chal) × Pair × Vec 6 Fq
def opened (A : Mat) (t : Attempts) (set : Cover) (no : ℕ) (i : Fin 4) (τ : Attempt) (d : Drawn) (wt : Digits) (k : Fin 16 → Fin 8192) :
    Option (Vec 6 Fq × Attempts × Cover) :=
  some (fitted d.2.2.2.2, ⟨(t.put no i ⟨τ.x, τ.gn, τ.gr, τ.a, τ.e, d.2.2.2.1, .opened d.1 d.2.2.2.2
    ((first d.2.2.1).map fun j => ⟨k j, take 48 (d.2.1 j), d.2.2.1 j⟩)⟩).blocks, d.1 :: t.mus⟩, set.put (pointsAt A d.1 wt k) d.2.1)
abbrev Parts := (Mat × Attempts × Cover) × (ℕ × Fin 4 × Attempt) × Drawn
def closing (r : Row) (W : Vec 6 Fq) (x : Parts) : Option (Vec 6 Fq × Attempts × Cover) :=
  opened x.1.1 x.1.2.1 x.1.2.2 x.2.1.1 x.2.1.2.1 x.2.1.2.2 x.2.2 (enc' 14 (x.2.2.2.2.2.2 + W)) (least r x.1.1 (enc' 14 (x.2.2.2.2.2.2 + W)))
variable (C : Caps)
theorem next1_eq (r pk T no i y W t set) : MoulinMajority.Reduction.simulate C r pk T (.commit no i y W) (t, set) = (t.get no i).elim (pure none) fun τ =>
    if isMade τ.stage ∧ t.mus.length < cap C.opens then do
      let mu ← digest (Chain.read set) pk y; let o ← sample (unif (Fin 16 → Out))
      let k ← each 16 fun j => sampleInBall <$> Chain.read set (take 48 (o j))
      let Z ← sample (Shared.Gauss.Numbers.gaussAt (Chain.width r.d1) (Chain.width r.d2) (centre r τ))
      let w ← (first k).elim (sample (unif _)) fun j => pure (Common.image pk.A Z - scale (k j) T)
      pure (closing r W ((pk.A, t, set), (no, i, τ), mu, o, k, Z, w))
    else pure none := by
  simp only [MoulinMajority.Reduction.simulate]
  rcases t.get no i with _ | ⟨_, _, _, _, _, _, _ | _ | _ | _⟩
  · rfl
  · simp only [Option.elim, isMade, true_and]; rfl
  all_goals simp only [Option.elim, isMade, Bool.false_eq_true, false_and, if_false]
end MoulinHelped.Counted.Programs.Key
