import Prog.Proof.Rep
import Prog.Code.Arith
import Calls.Range
/-! Contracts of the arithmetic and of the helpers on arrays. -/
namespace Threshold.Code
open Threshold.Lang Threshold.Pf Threshold.Spec
open E2E (Y bytesOf Rho Mat Wv ofFin tab rhoBytes polysQ polyQ wOfA upd)
open Vecs (T48 cut48)
open Sig.Assemble (Rq coef toq ofInts matVec)
variable (O : Oracle)

theorem csub.spec (x : Nat) (h : x < 16760834) : csub.Does O [x] [] fun r _ => r = x % 8380417 := by
  vc_start; vc
  by_cases c : x < 8380417
  · have : t = x + 4286586879 := by omega
    rw [show t / 2 ^ 23 = 511 by omega]; omega
  · have : t = x - 8380417 := by omega
    rw [show t / 2 ^ 23 = 0 by omega]; omega
theorem redq.spec (p : Nat) (h : p < 2 ^ 49) : redq.Does O [p] [] fun r _ => r = p % 8380417 := by
  vc_start; vc
  all_goals omega
theorem addq.spec (a b : Nat) (ha : a < 8380417) (hb : b < 8380417) :
    addq.Does O [a, b] [] fun r _ => r = (a + b) % 8380417 := by
  vc_start; vc
  all_goals omega
theorem subq.spec (a b : Nat) (ha : a < 8380417) (hb : b < 8380417) :
    subq.Does O [a, b] [] fun r _ => r = (a + 8380417 - b) % 8380417 := by
  vc_start; vc
  all_goals omega
theorem mulq.spec (a b : Nat) (ha : a < 8380417) (hb : b < 8380417) :
    mulq.Does O [a, b] [] fun r _ => r = a * b % 8380417 := by
  have : a * b ≤ 8380416 * 8380416 := Nat.mul_le_mul (by omega) (by omega)
  vc_start; vc
  all_goals omega
theorem rd14.spec (w : Nat) (h : w < 8380417) : rd14.Does O [w] [] fun r _ => r = (Sig.Pack.rd w).toNat ∧ r < 16384 := by
  have := Num.rdMul14_eq w h
  unfold Num.rdMul14 at this
  have e : (Sig.Pack.rd w).toNat = (2 ^ 15 * w + 8380417) / (2 * 8380417) % 16384 := by
    have c : Sig.Pack.rd w = ((2 ^ 15 * w + 8380417) / (2 * 8380417) % 16384 : Nat) := by
      unfold Sig.Pack.rd Sig.Pack.rd'
      rw [Int.natCast_emod, Int.natCast_ediv]; rfl
    rw [c, Int.toNat_natCast]
  vc_start; vc
  have e' : (w * 550293143936 + 140737488355328) / 2 ^ 48 = (w * 275146571968 + 2 ^ 46) / 2 ^ 47 := by omega
  rw [e', e, ← this]; exact ⟨rfl, Nat.mod_lt _ (by decide)⟩
theorem ones.spec (a b s : Nat) (hs : s ≤ 15) (ha : a < 2 ^ s) (hb : b < 2 ^ s) :
    ones.Does O [a, b, s] [] fun r _ => r < 65536 ∧ ∀ x, x < 2 ^ (16 - s) → x &&& r = if a = b then x else 0 := by
  have l : a ^^^ b < 2 ^ s := xor_lt rfl ha hb
  have z := xor_eq_zero (a := a) (b := b)
  have p : 2 ^ s ≤ 2 ^ 15 := Nat.pow_le_pow_right (by decide) hs
  have e : ∀ s, s ≤ 15 → 65535 / 2 ^ s = 2 ^ (16 - s) - 1 := by decide
  vc_start; vc
  refine ⟨Nat.lt_of_le_of_lt (Nat.div_le_self ..) (by omega), fun x hx => ?_⟩
  split
  · next h => rw [z.2 h, show (0 + 2 ^ 16 - 1) % 2 ^ 16 = 65535 by decide, e s hs, and_ones rfl hx]
  · next h =>
    have := mt z.1 h
    rw [show ((a ^^^ b) + 2 ^ 16 - 1) % 2 ^ 16 = (a ^^^ b) - 1 by omega, Nat.div_eq_of_lt (by omega), Nat.and_zero]
theorem load32.spec (s : Vec) (hs : s.size = 4) (hb : Bnd s 256) :
    load32.Does O [] [s] fun r _ => r = Num.le s.toList 0 4 ∧ r < 2 ^ 32 := by
  vc_start; vc
  have := hb 0; have := hb 1; have := hb 2; have := hb 3
  rw [le_four]; simp only [Nat.zero_add, true_and]; omega
theorem load64.spec (s : Vec) (hs : s.size = 8) (hb : Bnd s 256) :
    load64.Does O [] [s] fun r _ => r = Num.le s.toList 0 8 ∧ r < 2 ^ 64 := by
  vc_start; vc_step; vc_step; vc
  rw [le_slice_zero (Nat.le_refl _)] at h_load32 h_load32_0
  rw [le_eight]; simp only [Nat.zero_add]; omega
theorem store32.spec (s : Vec) (x : Nat) (hs : s.size = 4) :
    store32.Does O [x] [s] fun _ out => (out 0).toList = tab 4 fun i => x / 256 ^ i % 256 := by
  vc_start
  vc_for Fill s s₀ (fun i => x / 256 ^ i % 256) i
  · exact Fill.start
  · vc
    exact inv.wr (by omega) (by rw [Nat.pow_mul])
  · vc
    exact (inv.is sz_s).toList

theorem vzero.spec (a : Vec) : vzero.Does O [] [a] fun _ out => out 0 = Lang.zeros a.size := by
  vc_start
  vc_for Fill a a₀ (fun _ => 0) i
  · exact Fill.start
  · vc; exact inv.wr (by omega) rfl
  · vc; exact (inv.is sz_a).eq Is.zeros
theorem vcopy.spec (a b : Vec) (h : a.size = b.size) : vcopy.Does O [] [a, b] fun _ out => out 0 = b := by
  vc_start
  vc_for Fill a a₀ (rd b) i
  · exact Fill.start
  · vc; exact inv.wr (by omega) rfl
  · vc; exact (inv.is sz_a).eq (Is.self rfl)
theorem vadd.spec (a b : Vec) (h : a.size = b.size) (ha : Bnd a 8380417) (hb : Bnd b 8380417) :
    vadd.Does O [] [a, b] fun _ out => Is (out 0) a.size fun i => (rd a i + rd b i) % 8380417 := by
  vc_start
  vc_for Fill a a₀ (fun i => (rd a₀ i + rd b i) % 8380417) i
  · exact Fill.start
  · have := inv.bnd ha fun _ _ => Nat.mod_lt _ (by decide)
    vc; exact inv.wr (by omega) (by rw [← inv.here]; first | assumption | exact And.left ‹_›)
  · vc; rw [h]; exact inv.is sz_a
theorem vsub.spec (a b : Vec) (h : a.size = b.size) (ha : Bnd a 8380417) (hb : Bnd b 8380417) :
    vsub.Does O [] [a, b] fun _ out => Is (out 0) a.size fun i => (rd a i + 8380417 - rd b i) % 8380417 := by
  vc_start
  vc_for Fill a a₀ (fun i => (rd a₀ i + 8380417 - rd b i) % 8380417) i
  · exact Fill.start
  · have := inv.bnd ha fun _ _ => Nat.mod_lt _ (by decide)
    vc; exact inv.wr (by omega) (by rw [← inv.here]; first | assumption | exact And.left ‹_›)
  · vc; rw [h]; exact inv.is sz_a
theorem vfrom.spec (a : Vec) (x : Nat) (ha : Bnd a 8380417) (hx : x < 8380417) :
    vfrom.Does O [x] [a] fun _ out => Is (out 0) a.size fun i => (x + 8380417 - rd a i) % 8380417 := by
  vc_start
  vc_for Fill a a₀ (fun i => (x + 8380417 - rd a₀ i) % 8380417) i
  · exact Fill.start
  · have := inv.bnd ha fun _ _ => Nat.mod_lt _ (by decide)
    vc; exact inv.wr (by omega) (by rw [← inv.here]; first | assumption | exact And.left ‹_›)
  · vc; exact inv.is sz_a
theorem vin.spec (a : Vec) (lo hi : Nat) :
    vin.Does O [lo, hi] [a] fun r _ => r = bit (∀ i, i < a.size → lo ≤ rd a i ∧ rd a i < hi) := by
  vc_start; vc
  vc_for ok = bit (∀ j, j < i → lo ≤ rd a j ∧ rd a j < hi)
  · exact (bit_pos fun j hj => absurd hj (Nat.not_lt_zero _)).symm
  · vc
    · exact (bit_neg fun h => by have := h i (by omega); omega).symm
    · rw [inv]; exact bit_congr ⟨fun h => forall_lt_succ'.2 ⟨h, by omega⟩, fun h => (forall_lt_succ'.1 h).1⟩
  · vc; exact inv
theorem bzero.spec (a : Vec) : bzero.Does O [] [a] fun _ out => out 0 = Lang.zeros a.size := by
  vc_start
  vc_for Fill a a₀ (fun _ => 0) i
  · exact Fill.start
  · vc; exact inv.wr (by omega) rfl
  · vc; exact (inv.is sz_a).eq Is.zeros
theorem bcopy.spec (a b : Vec) (h : a.size = b.size) : bcopy.Does O [] [a, b] fun _ out => out 0 = b := by
  vc_start
  vc_for Fill a a₀ (rd b) i
  · exact Fill.start
  · vc; exact inv.wr (by omega) rfl
  · vc; exact (inv.is sz_a).eq (Is.self rfl)
theorem same.spec (a b : Vec) (h : a.size = b.size) (ha : Bnd a 256) (hb : Bnd b 256) :
    same.Does O [] [a, b] fun r _ => r = bit (a = b) := by
  vc_start; vc
  vc_for d < 256 ∧ (d = 0 ↔ ∀ j, j < i → rd a j = rd b j)
  · exact ⟨by decide, fun _ j hj => absurd hj (Nat.not_lt_zero _), fun _ => rfl⟩
  · vc
    exact ⟨by omega, by rw [hd, or_eq_zero, xor_eq_zero, forall_lt_succ', inv.2]⟩
  · vc
    exact bit_congr (inv.2.trans ⟨fun e => vec_ext h fun j hj => e j (h ▸ hj), fun e _ _ => e ▸ rfl⟩)

/-! The same on represented values. -/
section
variable {a b c : Vec} {n k m : Nat} {p p' : Nat → Rq}
theorem coefs_add (ha : Coefs a k p) (hb : Coefs b k p') (h : Is c m fun i => (rd a i + rd b i) % 8380417) (hm : m = 256 * k) :
    Coefs c k fun i => p i + p' i := by
  subst hm
  refine Is.congr h fun i hi => ?_
  show (rd a i + rd b i) % 8380417 = (coef (p (i / 256) + p' (i / 256)) (i % 256)).toNat
  rw [ha.2 i hi, hb.2 i hi, Sig.Assemble.coef_add]
  have := Sig.Assemble.coef_range (p (i / 256)) (i % 256)
  have := Sig.Assemble.coef_range (p' (i / 256)) (i % 256)
  show ((coef (p (i / 256)) (i % 256)).toNat + (coef (p' (i / 256)) (i % 256)).toNat) % 8380417 = _
  omega
theorem coefs_sub (ha : Coefs a k p) (hb : Coefs b k p') (h : Is c m fun i => (rd a i + 8380417 - rd b i) % 8380417)
    (hm : m = 256 * k) : Coefs c k fun i => p i - p' i := by
  subst hm
  refine Is.congr h fun i hi => ?_
  show (rd a i + 8380417 - rd b i) % 8380417 = (coef (p (i / 256) - p' (i / 256)) (i % 256)).toNat
  rw [ha.2 i hi, hb.2 i hi, Sig.Assemble.coef_sub]
  have := Sig.Assemble.coef_range (p (i / 256)) (i % 256)
  have := Sig.Assemble.coef_range (p' (i / 256)) (i % 256)
  show ((coef (p (i / 256)) (i % 256)).toNat + 8380417 - (coef (p' (i / 256)) (i % 256)).toNat) % 8380417 = _
  omega
end
end Threshold.Code
