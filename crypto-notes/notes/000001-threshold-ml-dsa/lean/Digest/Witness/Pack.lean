import Digest.Proof.Pack
import Fips204.Proof.RoundTrip

/-!
# Witnesses and controls for packing

Under constant hashes the verifier accepts every short response with a light hint, so the premise of
the claim on packing can be met with any such values.
-/

namespace Digest.Witness

open Fips204

/-- Hashes that return zeros, and bounds that they meet. -/
def zeros : Xof := ⟨fun _ _ => 0, fun _ _ => 0⟩
def room : Bound := ⟨256, 128, 256, 1000⟩

theorem matrix_zeros (rho : Bytes) : ∃ A, expandA ml65 zeros room rho = some A := by
  have one (r : Bytes) : rejNTTPoly zeros room r = some (.replicate 256 0) := by
    have e : (List.range room.ntt).filterMap (fun t => coeffFromThreeBytes (zeros.G r (3 * t))
        (zeros.G r (3 * t + 1)) (zeros.G r (3 * t + 2))) = List.replicate 256 0 := by
      have : coeffFromThreeBytes 0 0 0 = some 0 := by simp [coeffFromThreeBytes]
      simp only [zeros, this]
      exact (List.filterMap_eq_map' (f := fun _ => (0 : Fq)) ▸ List.map_const').trans
        (by rw [List.length_range]; rfl)
    rw [rejNTTPoly, e]
    exact (first256_eq_some _ _).2 ⟨by rw [List.length_replicate], fun j => by
      rw [List.getD_eq_getElem _ _ (by rw [List.length_replicate]; exact j.isLt), List.getElem_replicate,
        Fin.getElem_fin, Vector.getElem_replicate]⟩
  exact ⟨.replicate _ (.replicate _ (.replicate 256 0)), (every_eq_some _ _).2 fun r =>
    (every_eq_some _ _).2 fun s => by rw [one]; simp only [Fin.getElem_fin, Vector.getElem_replicate]⟩

theorem ball_zeros (ct : Bytes) : ∃ a, sampleInBall ml65 zeros room ct = some a := by
  have e : (ballAfter 49 (fun _ => 0) 256).2 = 256 := by decide +kernel
  exact ⟨Vector.ofFn fun k => (ballAfter 49 (fun _ => 0) 256).1 k, (sampleInBall_eq_some (by decide) _ _).2
    ⟨e, fun k => by
      rw [Fin.getElem_fin, Vector.getElem_ofFn, show room.ball = 256 from rfl,
        show zeros.H ct = fun _ => 0 from rfl]⟩⟩

/-- The verifier accepts any short z and any hint of at most 55 ones. -/
theorem accepted (pk M' : Bytes) (hp : pk.length = ml65.pkLen) (z : Vector R 5) (h : Vector R2 6)
    (hz : norm z < ml65.gamma1 - ml65.beta) (hw : (h.toList.map (·.count true)).sum ≤ 55) :
    verifyInternal ml65 zeros room pk M' (sigEncode ml65 (zeros.h [] 48) z h) = some true := by
  obtain ⟨A, hA⟩ := matrix_zeros (pkDecode ml65 pk).1
  obtain ⟨a, ha⟩ := ball_zeros (zeros.h [] 48)
  obtain ⟨hl, hd⟩ := sig_trip (p := ml65) (.inr (.inl rfl)) (zeros.h [] 48) z h (h_length _ _)
    (hz.trans_le (Nat.sub_le _ _)) hw
  simp only [verifyInternal, verifyMu, bind, pure, hd, hl, hp, hA, ha, Option.bind_some, ne_eq,
    not_true_eq_false, or_self, if_false, Option.some.injEq, decide_eq_true_eq]
  exact ⟨hz, rfl⟩

/-- Both ends of the range of z are reached: the digits are all zero at one end, and at their
bounds at the other. -/
theorem ends : ∀ h a u, digit (digitsOf (.replicate 5 (.replicate 256 (-524091))) h a) 0 u = 0 ∧
    digit (digitsOf (.replicate 5 (.replicate 256 524091)) h a) 0 u = 1654 ∧
    digit (digitsOf (.replicate 5 (.replicate 256 524091)) h a) 5 u = 1022 := by
  intro h a u
  refine ⟨(digit_low _ h a 0 u).trans ?_, (digit_low _ h a 0 u).trans ?_, (digit_high _ h a 0 u).trans ?_⟩ <;>
    simp only [shifted, Fin.getElem_fin, Vector.getElem_replicate] <;> decide

/-- Control: a value one past the range of z is not read back from digits in range. -/
theorem past_the_end (X : Digits) (hX : InRange X) (u : Fin 256) :
    digit X 0 u + 1024 * digit X 5 u - 524091 ≠ 524092 := by
  have h0 : digit X 0 u ≤ 1654 := (hX 0 0 u).2
  have h5 : digit X 5 u ≤ 1022 := (hX 0 5 u).2
  omega

/-- Control: a signature of another length does not pack. -/
theorem short_fails (H : Xof) (b : Bound) : pack H b [] = none := by
  simp only [pack, bind]
  rw [if_pos (.inl (by decide))]
  rfl

end Digest.Witness
