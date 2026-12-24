import MoulinProg.LFacts
import MoulinProg.LFieldCode
/-! Contracts of the scalar arithmetic modulo p. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.JCode Lean.Grind Classical
variable (O : Oracle) {p : Nat} [FermatPrime p]
attribute [local instance] Semiring.natCast Ring.intCast

theorem Md.lt (hp : Md p) : 8380417 ≤ p ∧ p ≤ 16291530649 := by rcases hp with h | h <;> omega
theorem nat_one : (nat 1 : Zp p) = 1 := by rw [nat_cast]; exact Semiring.natCast_one
theorem nat_self : (nat p : Zp p) = 0 := (nat_mod (b := 0) (by simp)).trans rfl
theorem nat_of_mod (a : Nat) : (nat (a % p) : Zp p) = nat a := nat_mod (Nat.mod_mod _ _)
theorem eq_val {r : Nat} {v : Zp p} (h : r < p) (e : nat r = v) : r = v.val := by rw [← e, val_nat h]
theorem sc_of_ne (h : p ≠ 8380417) : sc p = nat (2 ^ 44) := by
  rw [sc, if_neg h, nat_cast, Semiring.natCast_pow]; congr 1
theorem sc_of_eq (h : p = 8380417) : sc p = 1 := by rw [sc, if_pos h]
theorem zmul_one (x : Zp p) : x * 1 = x := by grind
theorem zone_mul (x : Zp p) : 1 * x = x := by grind
theorem limbs (x w : Nat) : x % 2 ^ 22 * (w % 2 ^ 22) + (x % 2 ^ 22 * (w / 2 ^ 22) + x / 2 ^ 22 * (w % 2 ^ 22)) * 2 ^ 22 +
    x / 2 ^ 22 * (w / 2 ^ 22) * 2 ^ 44 = x * w := by
  have a := Nat.div_add_mod x (2 ^ 22); have b := Nat.div_add_mod w (2 ^ 22)
  generalize x % 2 ^ 22 = x0 at *; generalize x / 2 ^ 22 = x1 at *; generalize w % 2 ^ 22 = w0 at *; generalize w / 2 ^ 22 = w1 at *
  subst a b; grind
theorem cancel_sc (hp : Md p) {a b : Zp p} (h : a * sc p = b * sc p) : a = b := by
  have := sc_ne hp; grind

theorem step_div (t : Nat) : (t + t % 2 ^ 22 * 1876823 % 2 ^ 22 * 16291530649) % 2 ^ 22 = 0 := by
  have a := Nat.div_add_mod t (2 ^ 22); have b := Nat.div_add_mod (t % 2 ^ 22 * 1876823) (2 ^ 22)
  generalize t % 2 ^ 22 * 1876823 / 2 ^ 22 = k at b; generalize t % 2 ^ 22 * 1876823 % 2 ^ 22 = m at b
  generalize t / 2 ^ 22 = j at a; generalize t % 2 ^ 22 = u at a b
  have : t + m * 16291530649 + 2 ^ 22 * (k * 16291530649) = 2 ^ 22 * (j + u * 7289962632) := by omega
  rw [← Nat.add_mul_mod_self_left _ (2 ^ 22) (k * 16291530649), this, Nat.mul_mod_right]
theorem _root_.Threshold.JCode.j_step.spec (t : Nat) (h : t < 2 ^ 63) : j_step.Does O [t] [] fun r _ =>
    r ≤ t / 2 ^ 22 + 16291530649 - 3000 ∧ ∃ m, r * 2 ^ 22 = t + m * 16291530649 := by
  have d := step_div t
  vc_start; vc
  · have bm : m < 2 ^ 22 := by omega
    rw [← hu, ← hv, ← hm] at d; clear hm hv hu
    exact ⟨by omega, m, by omega⟩
  all_goals omega
theorem _root_.Threshold.JCode.j_csub.spec (x m : Nat) (hm : m < 2 ^ 62) (h : x < 2 * m) : j_csub.Does O [x, m] [] fun r _ => r = x % m ∧ r < m := by
  vc_start; vc
  by_cases k : x < m
  · have v : c / 2 ^ 63 = 1 := by omega
    rw [v, show (0 + 2 ^ 64 - 1 : Nat) % 2 ^ 64 = 2 ^ 64 - 1 by decide, and_ones (k := 64) rfl (by omega), Nat.mod_eq_of_lt k]; omega
  · have v : c / 2 ^ 63 = 0 := by omega
    rw [v, show (0 + 2 ^ 64 - 0 : Nat) % 2 ^ 64 = 0 by decide, Nat.and_zero, Nat.mod_eq_sub_mod (Nat.le_of_not_lt k), Nat.mod_eq_of_lt (a := x - m) (by omega)]
    omega
theorem two_steps {t0 t1 r1 r2 m1 m3 p : Nat} (t2 : Nat) (a : r1 * 2 ^ 22 = t0 + m1 * p) (c : r2 * 2 ^ 22 = r1 + t1 + m3 * p) :
    (r2 + t2) * 2 ^ 44 = t0 + t1 * 2 ^ 22 + t2 * 2 ^ 44 + (m1 + m3 * 2 ^ 22) * p := by grind
theorem redp_num {x x1 x2 r m : Nat} (h : x < 2 ^ 64) (e1 : x1 = x / 2 ^ 32 % 2 ^ 16) (e2 : x2 = x / 2 ^ 48)
    (c : r * 2 ^ 22 = x % 2 ^ 32 * 2 ^ 22 + x1 * 5911288936 + x2 * 5924407125 + m * 16291530649) :
    x * 2 ^ 22 + m * 16291530649 = r * 2 ^ 22 + (x1 * 1105752 + x2 * 72466586851) * 16291530649 := by
  have u : x = x % 2 ^ 32 + x1 * 2 ^ 32 + x2 * 2 ^ 48 := by omega
  generalize x % 2 ^ 32 = x0 at u c
  clear h e1 e2; subst u; rw [c]; grind
theorem redc_nat (t0 t1 t2 : Nat) (h0 : t0 < 2 ^ 60) (h1 : t1 < 2 ^ 54) (h2 : t2 ≤ 11 * 10 ^ 9) :
    j_redc.Does O [t0, t1, t2] [] fun r _ => r < 16291530649 ∧ r * 2 ^ 44 % 16291530649 = (t0 + t1 * 2 ^ 22 + t2 * 2 ^ 44) % 16291530649 := by
  vc_start; vc
  · obtain ⟨a1, m1, a2⟩ := h_j_step_0
    obtain ⟨c1, m3, c2⟩ := h_j_step
    subst ha
    have k1 := two_steps t2 a2 c2
    refine ⟨h_j_csub.2, ?_⟩
    rw [h_j_csub.1, Nat.mod_mul_mod, k1, Nat.add_mul_mod_self_right]
  all_goals (have := h_j_step.1; omega)
theorem _root_.Threshold.JCode.j_redc.spec (t0 t1 t2 : Nat) (h0 : t0 < 2 ^ 60) (h1 : t1 < 2 ^ 54) (h2 : t2 ≤ 11 * 10 ^ 9) :
    j_redc.Does O [t0, t1, t2] [] fun r _ => r < 16291530649 ∧ (nat r : FP) * sc Fields.P = nat (t0 + t1 * 2 ^ 22 + t2 * 2 ^ 44) :=
  (redc_nat O t0 t1 t2 h0 h1 h2).mono fun r _ h => ⟨h.1, by rw [sc_of_ne (by decide), ← nat_mul]; exact nat_mod h.2⟩
theorem _root_.Threshold.JCode.j_redq.spec (x : Nat) (h : x < 2 ^ 64) : j_redq.Does O [x] [] fun r _ => r = x % 8380417 ∧ r < 8380417 := by
  vc_start; vc
  all_goals omega
theorem _root_.Threshold.JCode.j_redp.spec (x : Nat) (h : x < 2 ^ 64) : j_redp.Does O [x] [] fun r _ => r = x % 16291530649 ∧ r < 16291530649 := by
  vc_start; vc
  · obtain ⟨c1, m, c2⟩ := h_j_step
    refine ⟨?_, h_j_csub.2⟩
    have e : (nat j_step_r : FP) * nat (2 ^ 22) = nat x * nat (2 ^ 22) := by
      rw [← nat_mul, ← nat_mul]
      refine nat_mod ?_
      have := redp_num h hx1 hx2 c2
      show _ % 16291530649 = _ % 16291530649
      rw [← Nat.add_mul_mod_self_right (x * 2 ^ 22) m, this, Nat.add_mul_mod_self_right]
    have z : (nat (2 ^ 22) : FP) ≠ 0 := by decide +kernel
    have k : (nat j_step_r : FP) = nat x := by generalize (nat (2 ^ 22) : FP) = T at *; grind
    rw [h_j_csub.1]; exact congrArg Zp.val k
  all_goals first | omega | (have := h_j_step.1; omega)
theorem _root_.Threshold.JCode.j_montp.spec (a b : Nat) (ha : a < 2 ^ 42) (hb : b < 16291530649) :
    j_montp.Does O [a, b] [] fun r _ => r < 16291530649 ∧ (nat r : FP) * sc Fields.P = nat a * nat b := by
  have l := limbs a b
  have p0 : a % 2 ^ 22 * (b % 2 ^ 22) ≤ 2 ^ 22 * 2 ^ 22 := Nat.mul_le_mul (by omega) (by omega)
  have p1 : a % 2 ^ 22 * (b / 2 ^ 22) ≤ 2 ^ 22 * 2 ^ 22 := Nat.mul_le_mul (by omega) (by omega)
  have p2 : a / 2 ^ 22 * (b % 2 ^ 22) ≤ 2 ^ 20 * 2 ^ 22 := Nat.mul_le_mul (by omega) (by omega)
  have p3 : a / 2 ^ 22 * (b / 2 ^ 22) ≤ 2 ^ 20 * 3884 := Nat.mul_le_mul (by omega) (by omega)
  vc_start; vc!
  · rw [l, nat_mul] at h_j_redc; exact h_j_redc
  all_goals omega
theorem _root_.Threshold.JCode.j_montw.spec (a b : Nat) (ha : a < 2 ^ 42) (hb : b < 16291530649) :
    j_montw.Does O [a, b] [] fun r _ => r < 16291530649 ∧ (nat r : FP) * sc Fields.P = nat a * nat b := by
  have p0 : a % 2 ^ 22 * b ≤ 4194303 * 16291530649 := Nat.mul_le_mul (by omega) (by omega)
  have p1 : a / 2 ^ 22 * b ≤ 1048575 * 16291530649 := Nat.mul_le_mul (by omega) (by omega)
  have l : a % 2 ^ 22 * b + a / 2 ^ 22 * b * 2 ^ 22 = a * b := by
    have := Nat.div_add_mod a (2 ^ 22)
    generalize a % 2 ^ 22 = x at *; generalize a / 2 ^ 22 = y at *; subst this; grind
  vc_start; vc!
  · obtain ⟨a1, m1, a2⟩ := h_j_step_0
    obtain ⟨c1, m3, c2⟩ := h_j_step
    refine ⟨h_j_csub.2, ?_⟩
    rw [sc_of_ne (by decide), ← nat_mul, ← nat_mul]
    refine nat_mod ?_
    try subst hc
    have k1 := two_steps 0 a2 c2
    rw [Nat.add_zero, Nat.zero_mul, Nat.add_zero, l] at k1
    show _ % 16291530649 = _ % 16291530649
    rw [h_j_csub.1, Nat.mod_mul_mod, k1, Nat.add_mul_mod_self_right]
  all_goals first | omega | (have := h_j_step.1; omega)
theorem red_spec (hp : Md p) (t0 t1 t2 : Nat) (h0 : t0 < 2 ^ 60) (h1 : t1 < 2 ^ 54) (h2 : t2 ≤ 11 * 10 ^ 9)
    (hq : p = 8380417 → t0 + t1 * 2 ^ 22 + t2 * 2 ^ 44 < 2 ^ 63) :
    j_red.Does O [t0, t1, t2, p] [] fun r _ => r < p ∧ (nat r : Zp p) * sc p = nat (t0 + t1 * 2 ^ 22 + t2 * 2 ^ 44) := by
  have := hp.lt
  vc_start; vc
  · have e : p = 8380417 := hc
    refine ⟨by omega, ?_⟩
    rw [sc_of_eq e, zmul_one, h_j_redq.1, ← e, nat_of_mod]
  · obtain rfl : p = 16291530649 := hp.resolve_right hc
    exact h_j_redc
  all_goals omega
theorem _root_.Threshold.JCode.j_mont.spec (a b : Nat) (hp : Md p) (ha : a < p) (hb : b < p) :
    j_mont.Does O [a, b, p] [] fun r _ => r < p ∧ (nat r : Zp p) * sc p = nat a * nat b := by
  have := hp.lt
  vc_start; vc
  · have e : p = 8380417 := hc
    refine ⟨by omega, ?_⟩
    rw [sc_of_eq e, zmul_one, h_mulq, ← e, nat_of_mod, nat_mul]
  · obtain rfl : p = 16291530649 := hp.resolve_right hc
    exact h_j_montp
  all_goals omega
theorem _root_.Threshold.JCode.j_add.spec (a b : Nat) (hp : Md p) (ha : a < p) (hb : b < p) :
    j_add.Does O [a, b, p] [] fun r _ => r < p ∧ (nat r : Zp p) = nat a + nat b := by
  have := hp.lt
  vc_start; vc
  · exact ⟨h_j_csub.2, by rw [h_j_csub.1, nat_of_mod, nat_add]⟩
  all_goals omega
theorem _root_.Threshold.JCode.j_sub.spec (a b : Nat) (hp : Md p) (ha : a < p) (hb : b < p) :
    j_sub.Does O [a, b, p] [] fun r _ => r < p ∧ (nat r : Zp p) = nat a - nat b := by
  have := hp.lt
  have e : (nat (a + p - b) : Zp p) + nat b = nat a + nat p := by rw [← nat_add, ← nat_add]; congr 1; omega
  rw [nat_self] at e
  vc_start; vc
  · exact ⟨h_j_csub.2, by rw [h_j_csub.1, nat_of_mod]; grind⟩
  all_goals omega
theorem _root_.Threshold.JCode.j_neg.spec (a : Nat) (hp : Md p) (ha : a < p) :
    j_neg.Does O [a, p] [] fun r _ => r < p ∧ (nat r : Zp p) = nat 0 - nat a := by
  have := hp.lt
  have e : (nat (p - a) : Zp p) + nat a = nat p := by rw [← nat_add]; congr 1; omega
  rw [nat_self] at e
  have z : (nat 0 : Zp p) = 0 := rfl
  vc_start; vc
  · split
    · next c => rw [show a = 0 by simpa using c]; exact ⟨by omega, by rw [z]; grind⟩
    · next c => exact ⟨by omega, by rw [z]; grind⟩
  all_goals omega
theorem _root_.Threshold.JCode.j_up.spec (a : Nat) (hp : Md p) (ha : a < p) : j_up.Does O [a, p] [] fun r _ => r < p ∧ (nat r : Zp p) = sc p * nat a := by
  have := hp.lt
  vc_start; vc
  · obtain rfl : p = 16291530649 := hp.resolve_right hc
    refine ⟨h_j_montp.1, cancel_sc hp (h_j_montp.2.trans ?_)⟩
    have : (nat 8747668128 : FP) = sc Fields.P * sc Fields.P := by
      rw [sc_of_ne (by decide), ← nat_mul]; exact nat_mod (by decide +kernel)
    show (nat a : FP) * nat 8747668128 = sc Fields.P * nat a * sc Fields.P
    grind
  · have e : p = 8380417 := by omega
    exact ⟨ha, by rw [sc_of_eq e, zone_mul]⟩
  all_goals omega
theorem _root_.Threshold.JCode.j_mul.spec (a b : Nat) (hp : Md p) (ha : a < p) (hb : b < p) :
    j_mul.Does O [a, b, p] [] fun r _ => r < p ∧ (nat r : Zp p) = nat a * nat b := by
  vc_start; vc
  have := h_j_mont.2; have := h_j_up.2
  exact ⟨h_j_up.1, by grind⟩
theorem _root_.Threshold.JCode.j_pow.spec (a e : Nat) (hp : Md p) (ha : a < p) (he : e < 2 ^ 64) :
    j_pow.Does O [a, e, p] [] fun r _ => r < p ∧ (nat r : Zp p) = (nat a : Zp p) ^ e := by
  have := hp.lt
  have z := sc_ne hp
  vc_start; vc
  have hb := h_j_up_0
  vc_for r < p ∧ (nat r : Zp p) = sc p * (nat a : Zp p) ^ (e / 2 ^ (64 - i))
  · refine ⟨h_j_up.1, ?_⟩
    rw [h_j_up.2, nat_one, Nat.div_eq_of_lt he, Semiring.pow_zero]
  · obtain ⟨i1, i2⟩ := inv
    have d : e / 2 ^ (64 - i) = e / 2 ^ (63 - i) / 2 := by
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]; congr 2; omega
    have d' : 64 - (i + 1) = 63 - i := by omega
    vc_step 1
    obtain ⟨j1, j2⟩ := h_j_mont
    vc_split
    · vc
      obtain ⟨k1, k2⟩ := h_j_mont
      refine ⟨k1, ?_⟩
      have u : e / 2 ^ (63 - i) = e / 2 ^ (64 - i) + e / 2 ^ (64 - i) + 1 := by omega
      rw [d', u, Semiring.pow_succ, Semiring.pow_add]
      have := hb.2
      generalize (nat a : Zp p) ^ (e / 2 ^ (64 - i)) = y at *
      grind
    · vc
      refine ⟨j1, ?_⟩
      have u : e / 2 ^ (63 - i) = e / 2 ^ (64 - i) + e / 2 ^ (64 - i) := by omega
      rw [d', u, Semiring.pow_add]
      generalize (nat a : Zp p) ^ (e / 2 ^ (64 - i)) = y at *
      grind
  · obtain ⟨i1, i2⟩ := inv
    vc
    obtain ⟨k1, k2⟩ := h_j_mont
    refine ⟨k1, ?_⟩
    rw [nat_one] at k2
    rw [show e / 2 ^ (64 - 64) = e by simp] at i2
    generalize (nat a : Zp p) ^ e = y at *
    grind
theorem _root_.Threshold.JCode.j_inv.spec (a : Nat) (hp : Md p) (ha : a < p) : j_inv.Does O [a, p] [] fun r _ => r < p ∧ (nat r : Zp p) = (nat a)⁻¹ := by
  have := hp.lt
  vc_start; vc
  exact ⟨h_j_pow.1, by rw [h_j_pow.2, Sig.ZP.pow_eq_powMod]; rfl⟩
theorem _root_.Threshold.JCode.j_cen.spec (x : Nat) (h : x < 16291530649) :
    j_cen.Does O [x] [] fun r _ => r < 8380417 ∧ (nat r : Fq) = ((Sig.cmod x 16291530649 : Int) : Fq) := by
  have hq : Md 8380417 := Md.q
  have iq : FermatPrime 8380417 := inferInstanceAs (FermatPrime Fields.q)
  vc_start; vc
  · obtain ⟨k1, k2⟩ := h_j_sub
    refine ⟨k1, val_inj ?_⟩
    have e : (nat j_sub_r : Zp 8380417) + nat ((8145765324 + 2 ^ 64 - x) % 2 ^ 64 / 2 ^ 63) = nat j_redq_r := by rw [k2]; grind
    rw [← nat_add, ← nat_of_mod] at e
    have e' := congrArg Zp.val e
    rw [val_nat (Nat.mod_lt _ (by decide)), val_nat h_j_redq.2] at e'
    rw [val_nat k1, val_int]
    have := h_j_redq.1
    unfold Sig.cmod
    rw [Int.emod_eq_of_lt (a := x) (by omega) (by omega)]
    show _ = ((if _ then _ else _) % ((8380417 : Nat) : Int)).toNat
    split
    · rw [show (8145765324 + 2 ^ 64 - x) % 2 ^ 64 / 2 ^ 63 = 0 by omega] at e'; omega
    · rw [show (8145765324 + 2 ^ 64 - x) % 2 ^ 64 / 2 ^ 63 = 1 by omega] at e'
      rw [show ((x : Int) - 16291530649) % ((8380417 : Nat) : Int) = ((x : Int) % 8380417 + 8380416) % 8380417 by omega]; omega
  all_goals omega
end Threshold.JPf
