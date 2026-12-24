import OnProgram.Tests
import OnProgram.VerifyMath
/-! HintBitUnpack and UseHint. -/
namespace MlDsa.PCode
open MlDsa.Lang MlDsa.Pf MlDsa.Code MlDsa.PPf
open MlDsa.Signer.Spec (Short Pass pattern secret packed unpacked rows flat cent high failZ failR hint hintOk)
open Problems (Mat tab polysQ)
open Sig.Polys (Rq coef toq ofInts matVec)
open Sig.Encode (byte unpackRows sigEncode weight hintBitPack hintBitUnpack)
open Rounding (power2Round highBits lowBits useHint)
open Classical
variable (O : Oracle)

theorem unhint.spec (h y : Vec) (hh : h.size = 1536) (hy : y.size = 61) (hb : Bnd y 256) :
    unhint.Does O [] [h, y] fun r out => r = (hintBitUnpack y.toList).isSome.toNat ∧
      ∀ H, hintBitUnpack y.toList = some H → Is (out 0) 1536 fun n => (H (n / 256) (n % 256)).toNat := by
  have B : ∀ p, byte y.toList p = rd y p := fun _ => getD_toList
  vc_start
  vc
  vc_for a ≤ 55 ∧ ((ok = 0 ∧ unpackRows y.toList i = none) ∨ (ok = 1 ∧ ∃ H, unpackRows y.toList i = some (H, a) ∧
    ∀ n, n < 1536 → rd h n = (H (n / 256) (n % 256)).toNat))
  · exact ⟨by omega, .inr ⟨by omega, fun _ _ => false, rfl, fun n _ => rd_zeros⟩⟩
  · vc_step 1
    vc_cut ok ≤ 1 ∧ (ok = 1 ↔ ok₀ = 1 ∧ a ≤ e ∧ e ≤ 55)
    · vc <;> omega
    vc_split
    · obtain ⟨k1, k2, k3⟩ := hcut.2.1 hc
      obtain ⟨a55, ⟨z, _⟩ | ⟨_, H, r, hH⟩⟩ := inv
      · omega
      vc_for ok ≤ 1 ∧ (ok = 1 ↔ ∀ p, a < p → p < j → rd y (p - 1) < rd y p) ∧ ∀ n, n < 1536 → rd h n =
        if n / 256 = i ∧ ∃ p, a ≤ p ∧ p < j ∧ rd y p = n % 256 then 1 else rd h₀ n
      · exact ⟨by omega, ⟨fun _ p _ _ => by omega, fun _ => hc⟩, fun n _ => (if_neg fun ⟨_, p, _, _, _⟩ => by omega).symm⟩
      · have bj := hb j
        vc_cut ok ≤ 1 ∧ (ok = 1 ↔ ok₀ = 1 ∧ (a < j → rd y (j - 1) < rd y j))
        · have := inv.1
          vc <;> (try vc) <;> omega
        vc
        refine ⟨hcut.1, ?_, fun n hn => ?_⟩
        · rw [hcut.2, inv.2.1]
          exact ⟨fun x p p1 p2 => if c : p = j then c ▸ x.2 (c ▸ p1) else x.1 p p1 (by omega),
            fun x => ⟨fun p p1 p2 => x p p1 (by omega), fun p1 => x j p1 (by omega)⟩⟩
        · rw [rd_wr]
          split
          · next c => exact (if_pos ⟨by omega, j, lo_j, by omega, by omega⟩).symm
          · next c =>
            rw [inv.2.2 n hn]
            refine ite_iff ⟨fun ⟨x, p, p1, p2, p3⟩ => ⟨x, p, p1, by omega, p3⟩, fun ⟨x, p, p1, p2, p3⟩ => ⟨x, p, p1, ?_, p3⟩⟩
            refine Classical.byContradiction fun d => c ⟨?_, by omega⟩
            rw [show j = p by omega]; omega
      · vc
        refine ⟨k3, ?_⟩
        have eb : byte y.toList (55 + i) = e := by rw [B, he]
        by_cases c : ok = 1
        · obtain ⟨H', r', s⟩ := rows_ok r (by omega) (by omega) (by simp only [B, ← he]; exact inv.2.1.1 c)
          refine .inr ⟨c, H', eb ▸ r', fun n hn => ?_⟩
          rw [inv.2.2 n hn, s, hH n hn]
          simp only [B, ← he]
        · exact .inl ⟨by omega, rows_fall r (by omega) (by simp only [B, ← he]; exact fun x => c (inv.2.1.2 x))⟩
    · vc
      refine ⟨inv.1, .inl ⟨by omega, ?_⟩⟩
      obtain ⟨_, ⟨_, r⟩ | ⟨z, H, r, _⟩⟩ := inv
      · exact rows_none r
      · refine rows_bad r ?_
        rw [B, ← he]
        exact Classical.byContradiction fun c => hc (hcut.2.2 ⟨z, by omega, by omega⟩)
  · vc_for ok ≤ 1 ∧ (ok = 1 ↔ ok₀ = 1 ∧ ∀ p, a ≤ p → p < j → rd y p = 0)
    · exact ⟨by omega, fun x => ⟨x, fun _ _ _ => by omega⟩, fun x => x.1⟩
    · vc
      · exact ⟨by omega, fun x => by omega, fun x => absurd (x.2 j lo_j (by omega)) hc⟩
      · refine ⟨inv.1, inv.2.trans (and_congr_right fun _ => ⟨fun x p p1 p2 => ?_, fun x p p1 p2 => x p p1 (by omega)⟩)⟩
        exact if c : p = j then by rw [c]; omega else x p p1 (by omega)
    · vc
      obtain ⟨_, ⟨z, r⟩ | ⟨z, H, r, hH⟩⟩ := inv_0
      · have e : hintBitUnpack y.toList = none := by rw [hintBitUnpack, r]
        rw [e]
        exact ⟨by have := mt inv.2.1 (by omega); show ok = 0; omega, fun _ x => nomatch x⟩
      · rw [unpack_end r]
        simp only [B]
        split
        · next c => exact ⟨inv.2.2 ⟨z, c⟩, fun _ x => by cases x; exact ⟨sz_h.trans hh, hH⟩⟩
        · next c => exact ⟨by have := mt inv.2.1 fun x => c x.2; show ok = 0; omega, fun _ x => nomatch x⟩
theorem use_hint.spec (h r : Nat) (hh : h ≤ 1) (hr : r < 8380417) :
    use_hint.Does O [h, r] [] fun x _ => x < 16 ∧ x = (useHint 261888 (h == 1) r).toNat := by
  obtain ⟨a, b⟩ := high_low r hr
  have u := Rounding.useHint_cases Sig.Polys.valid (h == 1) r
  simp only [beq_eq_false_iff_ne, beq_iff_eq, Int.reduceSub, Int.reduceMul, Int.reduceDiv] at u
  generalize useHint 261888 (h == 1) r = v at *
  generalize highBits 261888 r = r1 at *
  generalize lowBits 261888 r = r0 at *
  vc_start
  vc
  vc_split
  all_goals try vc
  all_goals omega
end MlDsa.PCode
