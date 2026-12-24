import OnProgram.FastArith
import Routines.Proof.Sample
/-! Reads and writes at secret places. -/
namespace MlDsa.PCode
open MlDsa.Lang MlDsa.Pf MlDsa.Code MlDsa.PPf
open MlDsa.Signer.Spec (Short Pass pattern secret packed unpacked rows flat cent high failZ failR hint hintOk)
open Problems (Mat tab polysQ)
open Sig.Polys (Rq coef toq ofInts matVec)
open Sig.Encode (sigEncode weight hintBitPack hintBitUnpack)
open Rounding (power2Round highBits lowBits useHint)
open Classical
variable (O : Oracle)

theorem ones_val (s a b x : Nat) (hs : s = 7 ∨ s = 9) (ha : a < 2 ^ s) (hb : b < 2 ^ s) (hx : x < 2 ^ (16 - s)) :
    x &&& ((a ^^^ b) + 2 ^ 16 - 1) % 2 ^ 16 / 2 ^ s = if a = b then x else 0 := by
  have l : a ^^^ b < 2 ^ s := xor_lt rfl ha hb
  have z := xor_eq_zero (a := a) (b := b)
  split
  · next c => rw [z.2 c]; exact and_ones (k := 16 - s) (by rcases hs with rfl | rfl <;> decide) hx
  · next c =>
    have := mt z.1 c
    rw [show ((a ^^^ b) + 2 ^ 16 - 1) % 2 ^ 16 / 2 ^ s = 0 by rcases hs with rfl | rfl <;> omega, Nat.and_zero]
theorem pick16.spec (d r : Vec) (j : Nat) (sd : d.size = 256) (hr : Is r 256 fun k => k) (bd : Bnd d 3) (hj : j ≤ 256) :
    pick16.Does O [j] [d, r] fun x _ => (x = if j < 256 then rd d j else 0) ∧ x ≤ 2 := by
  have sr := hr.1
  vc_start
  vc
  vc_for old ≤ 2 ∧ old = if j < k then rd d j else 0
  · exact ⟨by omega, by rw [if_neg (by omega)]⟩
  · have e : rd r k = k := hr.2 k hi_k
    have := bd k
    have := bd j
    have m := ones_val 9 k j (rd d k) (.inr rfl) (by omega) (by omega) (by omega)
    vc
    rw [hold, m, inv.2]
    by_cases c : k = j
    · subst c; rw [if_neg (by omega), if_pos rfl, if_pos (by omega)]; omega
    · rw [if_neg c]
      split
      · rw [if_pos (by omega)]; omega
      · rw [if_neg (by omega)]; omega
  · vc
    exact ⟨inv.2, inv.1⟩
theorem put16.spec (d r : Vec) (j v : Nat) (sd : d.size = 256) (hr : Is r 256 fun k => k) (bd : Bnd d 3) (hj : j ≤ 256) (hv : v ≤ 2) :
    put16.Does O [j, v] [d, r] fun _ out => Is (out 0) 256 fun m => if m = j then v else rd d m := by
  have sr := hr.1
  vc_start
  vc_for Fill d d₀ (fun m => if m = j then v else rd d₀ m) k
  · exact Fill.start
  · have e : rd r k = k := hr.2 k hi_k
    have h := inv.here
    have b := bd k
    rw [← h] at b
    have m := ones_val 9 k j (rd d k ^^^ v) (.inr rfl) (by omega) (by omega)
      (Nat.lt_of_lt_of_le (xor_lt (k := 2) rfl (by omega) (by omega)) (by decide))
    vc
    rw [m]
    refine inv.wr (by omega) ?_
    show _ = if k = j then v else _
    rw [← h]
    split
    · rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
    · rw [Nat.xor_zero]
  · vc
    exact inv.is (by omega)
theorem take16.spec (p r : Vec) (j d : Nat) (sp : p.size = 64) (hr : Is r 64 fun k => k) (hj : j < 128) (hd : d < 512)
    (h : j < 64 → d ≤ rd p j) : take16.Does O [j, d] [p, r] fun _ out => Is (out 0) 64 fun k => if k = j then rd p k - d else rd p k := by
  have sr := hr.1
  vc_start
  vc_for Fill p p₀ (fun k => if k = j then rd p₀ k - d else rd p₀ k) k
  · exact Fill.start
  · have e : rd r k = k := hr.2 k hi_k
    have x := inv.here
    have m := ones_val 7 k j d (.inl rfl) (by omega) (by omega) (by omega)
    have le : d &&& ((k ^^^ j) + 2 ^ 16 - 1) % 2 ^ 16 / 2 ^ 7 ≤ rd p k := by
      rw [m, x]; split
      · next c => subst c; exact h hi_k
      · omega
    vc
    rw [m]
    refine inv.wr (by omega) ?_
    show _ = if k = j then _ else _
    rw [← x]
    split <;> rfl
  · vc
    exact inv.is (by omega)
theorem fplaces.spec (pos s r : Vec) (hp : pos.size = 64) (hs : s.size = 256) (hb : Bnd s 256) (hr : Is r 256 fun k => k) :
    fplaces.Does O [] [pos, s, r] fun _ out => Is (out 0) 64 (posOf (taken s 248)) := by
  have sr := hr.1
  have r64 : Is (slice r 0 64) 64 fun k => k := (hr.slice (o := 0) (m := 64) (by omega)).congr fun k _ => Nat.zero_add k
  vc_start
  vc_for ∀ j, j < k → rd pos j = 256
  · intro j hj; omega
  · vc
    intro j hj; rw [rd_wr]; split
    · rfl
    · apply inv; omega
  vc
  vc_for n = (taken s (t - 8)).length ∧ n ≤ 39 ∧ ∀ j, j < 64 → rd pos j = posOf (taken s (t - 8)) j
  · exact ⟨rfl, by omega, fun j hj => inv j hj⟩
  · obtain ⟨i1, i2, i3⟩ := inv
    have := hb t
    vc_step 2
    obtain ⟨take, htake⟩ : ∃ x, x = bit (n < 39 ∧ j ≤ n + 217) := ⟨_, rfl⟩
    rw [← htake]
    have key : (take = 1 ∧ n < 39 ∧ j ≤ n + 217) ∨ (take = 0 ∧ ¬(n < 39 ∧ j ≤ n + 217)) := by
      rw [htake, bit_def]; split <;> omega
    have h256 : rd pos n = 256 := by rw [i3 n (by omega), posOf, if_neg (by omega)]
    vc_call take16.spec O _ _ (n + 64 * (1 - take)) (256 - j) (by omega) r64 (by omega) (by omega)
      (fun h => by rw [show n + 64 * (1 - take) = n by omega, h256]; omega)
    have fin : n + take = (taken s (t + 1 - 8)).length ∧ n + take ≤ 39 ∧ ∀ i, i < 64 → rd pos i = posOf (taken s (t + 1 - 8)) i := by
      rw [taken_succ s lo_t, ← hj, take1]
      rcases key with k | k
      · rw [if_pos (by omega)]
        refine ⟨by simp; omega, by omega, fun i hi => ?_⟩
        rw [h_take16.2 i hi, posOf_append, ← i1, ← i3 i hi]
        by_cases c : i = n
        · subst c; rw [if_pos rfl]; show (if _ then _ else _) = _; rw [if_pos (by omega), h256]; omega
        · rw [if_neg c]; show (if _ then _ else _) = _; rw [if_neg (by omega)]
      · rw [if_neg (by omega)]
        refine ⟨by omega, by omega, fun i hi => ?_⟩
        rw [h_take16.2 i hi, ← i3 i hi]
        show (if _ then _ else _) = _
        rw [if_neg (by omega)]
    vc
    first | (rw [hn]; exact fin) | exact fin
  · vc
    exact ⟨by omega, inv.2.2⟩
end MlDsa.PCode
