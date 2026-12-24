import OnProgram.FastArith
import OnProgram.Bits
/-! The tests as sums in lanes. -/
namespace MlDsa.PCode
open MlDsa.Lang MlDsa.Pf MlDsa.Code MlDsa.PPf
open MlDsa.Signer.Spec (Short Pass pattern secret packed unpacked rows flat cent high failZ failR hint hintOk)
open Problems (Mat tab polysQ)
open Sig.Polys (Rq coef toq ofInts matVec)
open Sig.Encode (sigEncode weight hintBitPack hintBitUnpack)
open Rounding (power2Round highBits lowBits useHint)
open Classical
variable (O : Oracle)

theorem or_term {x y : Nat} (hx : x < 4294967296) (hy : y < 4294967296) :
    (x ||| y) / 2 ^ 30 ≤ 3 ∧ ((x ||| y) / 2 ^ 30 = 0 ↔ x < 2 ^ 30 ∧ y < 2 ^ 30) := by
  have a : x ||| y < 4294967296 := or_lt (k := 32) rfl hx hy
  have b : x ≤ x ||| y := Nat.left_le_or
  have c : y ≤ x ||| y := Nat.right_le_or
  exact ⟨by omega, fun h => by omega, fun h => by have := Nat.or_lt_two_pow h.1 h.2; omega⟩
theorem far_term (v : Nat) (h : v < 8380417) (t : Nat)
    (ht : t = ((95231 + 2 ^ 32 - v) % 2 ^ 32 &&& (v + 2 ^ 32 - 8285186) % 2 ^ 32) / 2 ^ 30) :
    t ≤ 3 ∧ (t = 0 ↔ v ≤ 95231 ∨ 8285186 ≤ v) := by
  rw [Nat.and_div_two_pow] at ht
  by_cases a : v ≤ 95231
  · rw [show (95231 + 2 ^ 32 - v) % 2 ^ 32 / 2 ^ 30 = 0 by omega, Nat.zero_and] at ht; omega
  · by_cases b : 8285186 ≤ v
    · rw [show (v + 2 ^ 32 - 8285186) % 2 ^ 32 / 2 ^ 30 = 0 by omega, Nat.and_zero] at ht; omega
    · rw [show (95231 + 2 ^ 32 - v) % 2 ^ 32 / 2 ^ 30 = 3 by omega,
        show (v + 2 ^ 32 - 8285186) % 2 ^ 32 / 2 ^ 30 = 3 by omega, Nat.and_self] at ht; omega
theorem low_term (x u t : Nat) (hx : x < 8380417) (hu : u = (x + 95231) / 190464)
    (ht : t = (x + 95153 + 4294967296 - (u * 190464 + u / 44)) % 4294967296) :
    (t < 2 ^ 30 ∧ (190306 + 2 ^ 32 - t) % 2 ^ 32 < 2 ^ 30) ↔ ¬ 95154 ≤ (lowBits 95232 x).natAbs := by
  rw [← low_test x u t hx hu ht]
  have b : u * 190464 ≤ x + 95231 ∧ x + 95231 < u * 190464 + 190464 ∧ u / 44 ≤ 1 := by omega
  clear hu
  omega
theorem neg_top {f : Nat} {b : Bool} (hf : f ≤ 3072) (h : f = 0 ↔ ¬ b = true) : (0 + 4294967296 - f) % 4294967296 / 2 ^ 31 = b.toNat := by
  cases b
  · have := h.2 (by decide)
    show _ = 0; omega
  · have : f ≠ 0 := fun c => h.1 c rfl
    show _ = 1; omega
theorem out5.spec (z : Vec) (lo hi : Nat) (sz : z.size = 1024) (bz : Bnd z 8380417) (hl : lo < 8380417) (hh : hi < 8380417) :
    out5.Does O [lo, hi] [z] fun r _ => r ≤ 3072 ∧ (r = 0 ↔ ∀ n, n < 1024 → lo ≤ rd z n ∧ rd z n ≤ hi) := by
  vc_start; vc
  vc_for f ≤ 3 * n ∧ (f = 0 ↔ ∀ i, i < n → lo ≤ rd z i ∧ rd z i ≤ hi)
  · exact ⟨by omega, fun _ i h => by omega, fun _ => by omega⟩
  · have := bz n
    have k := or_term (x := (rd z n + 2 ^ 32 - lo) % 2 ^ 32) (y := (hi + 2 ^ 32 - rd z n) % 2 ^ 32) (by omega) (by omega)
    have i1 := inv.1
    vc
    rw [forall_lt_succ', ← inv.2]
    omega
  · vc; exact inv
theorem ftop.spec (a : Nat) (h : a < 8380417) : ftop.Does O [a] [] fun r _ => r = (a + 95231) / 190464 := by
  vc_start
  vc_step 1
  have k := top_44 a x h (by omega)
  have l : x ≤ 65473 := by omega
  generalize (a + 95231) / 190464 = y at k ⊢
  clear hx
  vc
  rw [← k]
  clear k
  refine congrArg (· / 16777216) ?_
  omega
theorem lowfails.spec (w : Vec) (sw : w.size = 1024) (bw : Bnd w 8380417) : lowfails.Does O [] [w] fun r _ =>
    r ≤ 3072 ∧ (r = 0 ↔ ∀ n, n < 1024 → ¬ 95154 ≤ (lowBits 95232 (rd w n)).natAbs) := by
  vc_start; vc
  vc_for f ≤ 3 * n ∧ (f = 0 ↔ ∀ i, i < n → ¬ 95154 ≤ (lowBits 95232 (rd w i)).natAbs)
  · exact ⟨by omega, fun _ i h => by omega, fun _ => by omega⟩
  · have := bw n
    have i1 := inv.1
    vc_step 1
    have q1 : u ≤ 44 := by omega
    have q2 : (u + 20) / 64 = u / 44 ∧ u / 44 ≤ 1 := by omega
    vc_step 1
    have q3 : x = (rd w n + 95153 + 4294967296 - (u * 190464 + u / 44)) % 4294967296 := by
      clear h_ftop; rw [hx]; congr 1; omega
    clear hx
    have k := or_term (x := x) (y := (190306 + 2 ^ 32 - x) % 2 ^ 32) (by omega) (by omega)
    have t := low_term (rd w n) u x this h_ftop q3
    vc
    rw [forall_lt_succ', ← inv.2, ← t, ← k.2]
    omega
  · vc; exact inv
theorem far.spec (v : Vec) (sv : v.size = 1024) (bv : Bnd v 8380417) : far.Does O [] [v] fun r _ =>
    r ≤ 3072 ∧ (r = 0 ↔ ∀ n, n < 1024 → rd v n ≤ 95231 ∨ 8285186 ≤ rd v n) := by
  vc_start; vc
  vc_for f ≤ 3 * n ∧ (f = 0 ↔ ∀ i, i < n → rd v i ≤ 95231 ∨ 8285186 ≤ rd v i)
  · exact ⟨by omega, fun _ i h => by omega, fun _ => by omega⟩
  · have k := far_term (rd v n) (bv n) _ rfl
    have i1 := inv.1
    vc
    rw [forall_lt_succ', ← inv.2, ← k.2]
    omega
  · vc; exact inv
theorem tops.spec (a b : Vec) (sa : a.size = 1024) (sb : b.size = 1024) (bb : Bnd b 8380417) :
    tops.Does O [] [a, b] fun _ out => Is (out 0) 1024 fun n => (rd b n + 95231) / 190464 := by
  vc_start
  vc_for Fill a a₀ (fun n => (rd b n + 95231) / 190464) n
  · exact Fill.start
  · have := bb n
    vc
    exact inv.wr (by omega) (by show _ = _ / _; omega)
  · vc; exact inv.is (by omega)
theorem wrap_val : ∀ x, x < 45 → x &&& (x + 2 ^ 32 - 44) % 2 ^ 32 / 2 ^ 26 = x % 44 := by decide +kernel
theorem wrap44.spec (a : Vec) (sa : a.size = 1024) (ba : Bnd a 45) :
    wrap44.Does O [] [a] fun _ out => Is (out 0) 1024 fun n => rd a n % 44 := by
  vc_start
  vc_for Fill a a₀ (fun n => rd a₀ n % 44) n
  · exact Fill.start
  · have e := inv.here
    have k := wrap_val _ (ba n)
    have := ba n
    vc
    exact inv.wr (by omega) (by rw [e]; exact k)
  · vc; exact inv.is (by omega)
theorem differ.spec (a b : Vec) (sa : a.size = 1024) (sb : b.size = 1024) :
    differ.Does O [] [a, b] fun _ out => Is (out 0) 1024 fun n => ((rd a n ^^^ rd b n) % 64 + 63) / 64 := by
  vc_start
  vc_for Fill a a₀ (fun n => ((rd a₀ n ^^^ rd b n) % 64 + 63) / 64) n
  · exact Fill.start
  · have e := inv.here
    vc
    exact inv.wr (by omega) (by rw [e])
  · vc; exact inv.is (by omega)
theorem total.spec (a : Vec) (sa : a.size = 1024) (ba : Bnd a 2) :
    total.Does O [] [a] fun r _ => r ≤ 1024 ∧ r = Num.sumN 1024 (rd a) := by
  vc_start; vc
  vc_for f ≤ n ∧ f = Num.sumN n (rd a)
  · exact ⟨by omega, rfl⟩
  · have := ba n
    have i1 := inv.1
    vc
    exact ⟨by omega, by rw [sumN_succ, ← inv.2]; omega⟩
  · vc; exact inv
end MlDsa.PCode
