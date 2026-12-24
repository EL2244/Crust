import LedgerRules.SigBytesVerifier
import LedgerRules.LimbHomomorphism
/-! The digit sum: six folds give the number of ones. -/
set_option linter.unusedSimpArgs false
namespace ChainSigSet
open TowerField RowChecker Leaf CompiledCircuits
theorem xor_low (w f : Nat) : f ^^^ f % 2 ^ w = 2 ^ w * (f / 2 ^ w) := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_two_pow_mul, Nat.testBit_div_two_pow]
  by_cases h : i < w
  · simp [h]
  · simp [h, Nat.le_of_not_lt h]
theorem fold_nat (w : Nat) (hw : 0 < w) : ∀ n x, x < 2 ^ (2 * w * n) → ∃ h, x ^^^ (x &&& mask w n) = 2 ^ w * h ∧
    (x &&& mask w n) + h < 2 ^ (2 * w * n) ∧ fsum (2 * w) n ((x &&& mask w n) + h) = fsum w (2 * n) x := by
  intro n; induction n with
  | zero => intro x h; obtain rfl : x = 0 := by simpa using h
            exact ⟨0, by simp, by simp, rfl⟩
  | succ n ih =>
    intro x hx
    have Q : 2 ^ (2 * w) = 2 ^ w * 2 ^ w := by rw [← Nat.pow_add]; congr 1; omega
    have p2 : 2 ≤ 2 ^ w := Nat.le_trans (by decide) (Nat.pow_le_pow_right (by decide : 0 < 2) hw)
    have lt : 2 ^ w - 1 < 2 ^ (2 * w) := by rw [Q]; have := Nat.le_mul_self (2 ^ w); omega
    have R : 2 ^ (2 * w * (n + 1)) = 2 ^ (2 * w) * 2 ^ (2 * w * n) := by rw [← Nat.pow_add]; congr 1; rw [Nat.mul_succ]; omega
    obtain ⟨h, e1, e2, e3⟩ := ih (x / 2 ^ (2 * w)) (Nat.div_lt_of_lt_mul (R ▸ hx))
    have m1 : mask w (n + 1) % 2 ^ (2 * w) = 2 ^ w - 1 := by rw [mask, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lt]
    have m2 : mask w (n + 1) / 2 ^ (2 * w) = mask w n := by rw [mask, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt lt, Nat.zero_add]
    have a1 : (x &&& mask w (n + 1)) % 2 ^ (2 * w) = x % 2 ^ (2 * w) % 2 ^ w := by rw [Nat.and_mod_two_pow, m1, Nat.and_two_pow_sub_one_eq_mod]
    have a2 : (x &&& mask w (n + 1)) / 2 ^ (2 * w) = x / 2 ^ (2 * w) &&& mask w n := by rw [Nat.and_div_two_pow, m2]
    have a := Nat.mod_add_div (x &&& mask w (n + 1)) (2 ^ (2 * w))
    have b := Nat.mod_add_div (x ^^^ (x &&& mask w (n + 1))) (2 ^ (2 * w))
    rw [Nat.xor_mod_two_pow, Nat.xor_div_two_pow, a1, a2, xor_low, e1] at b
    rw [a1, a2] at a
    have f0 : x % 2 ^ (2 * w) % 2 ^ w = x % 2 ^ w := by rw [Q, Nat.mod_mul_right_mod]
    have f1 : x % 2 ^ (2 * w) / 2 ^ w = x / 2 ^ w % 2 ^ w := by rw [Q, Nat.mod_mul_right_div_self]
    have l0 := Nat.mod_lt x (Nat.two_pow_pos w); have l1 := Nat.mod_lt (x / 2 ^ w) (Nat.two_pow_pos w)
    have s : x % 2 ^ w + x / 2 ^ w % 2 ^ w < 2 ^ (2 * w) := by rw [Q]; have := Nat.mul_le_mul_right (2 ^ w) p2; omega
    rw [f0] at a; rw [f1] at b
    have t : (x &&& mask w (n + 1)) + (x / 2 ^ w % 2 ^ w + 2 ^ (2 * w) * h) = (x % 2 ^ w + x / 2 ^ w % 2 ^ w) + 2 ^ (2 * w) * ((x / 2 ^ (2 * w) &&& mask w n) + h) := by
      rw [← a, Nat.mul_add]; omega
    refine ⟨x / 2 ^ w % 2 ^ w + 2 ^ (2 * w) * h, by rw [← b, Nat.mul_add, Nat.mul_left_comm], ?_, ?_⟩
    · rw [t, R]; have := Nat.mul_le_mul_left (2 ^ (2 * w)) (Nat.succ_le_of_lt e2); rw [Nat.mul_succ] at this; omega
    · rw [t, fsum, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.mod_eq_of_lt s, Nat.div_eq_of_lt s, Nat.zero_add, e3]
      show _ = fsum w (2 * n + 1 + 1) x
      rw [fsum, fsum, Nat.div_div_eq_div_mul, ← Q, Nat.add_assoc]
theorem kmul_two (a : K) (h : a.toNat < 2 ^ 63) : kmul a 2#64 = n64 (2 * a.toNat) := by
  have : kmul a 2#64 = xt a := iK_inj (by rw [iK_mul, mul_comm]; unfold iK; rw [io_two, io_xt _ k2 (root_adj fK dvd_rfl)])
  have b : a.getLsbD 63 = false := Nat.testBit_lt_two_pow h
  rw [this, xt, b]; apply BitVec.eq_of_toNat_eq; simp [Nat.shiftLeft_eq, Nat.mul_comm]
theorem kmul_pow (w h : Nat) (b : 2 ^ w * h < 2 ^ 64) (c : w < 64) : kmul (n64 h) (n64 (2 ^ w)) = n64 (2 ^ w * h) := by
  induction w with
  | zero => simp
  | succ w ih =>
    have p : 2 ^ w < 2 ^ 63 := Nat.pow_lt_pow_right (by decide) (by omega)
    have e : 2 ^ (w + 1) * h = 2 * (2 ^ w * h) := by rw [Nat.pow_succ, Nat.mul_right_comm, Nat.mul_comm]
    have n : ∀ z, z < 2 ^ 63 → kmul (n64 z) 2#64 = n64 (2 * z) := fun z q => by
      have : (n64 z).toNat = z := by simp [n64]; omega
      rw [kmul_two _ (by omega), this]
    rw [e, Nat.pow_succ, Nat.mul_comm _ 2, ← n _ p, ← kmul_assoc, ih (by omega) (by omega), n _ (by omega)]
variable {ρ : Env}
@[simp] theorem v_band (x y) : (band x y).v ρ = x.v ρ &&& y.v ρ := by simp [band, alu, v_out, sem]
theorem v_add (x y) : (Tm.out 0 (alu x y (cs 0))).v ρ = x.v ρ + y.v ρ := by simp [alu, v_out, sem, bitK]
theorem v_sc (c x) : (ap (.sc c) [x]).v ρ = kmul (x.v ρ) c := by simp [v_ap, sem]
theorem v_fold (x : Tm) (i w n : Nat) (hw : w = 2 ^ i) (hn : n = 32 / w) (e : 2 * w * n = 64) (m : mask w n < 2 ^ 64) (k : kmul (n64 (2 ^ w)) (ksq i 0x800000000000000d) = 1#64) :
    fsum (2 * w) n ((fold x i).v ρ).toNat = fsum w (2 * n) (x.v ρ).toNat := by
  have w0 : 0 < w := hw ▸ Nat.two_pow_pos _
  have n0 : n ≠ 0 := fun z => by simp [z] at e
  have w1 : w < 64 := by have := Nat.mul_le_mul_left (2 * w) (Nat.pos_of_ne_zero n0); omega
  obtain ⟨h, e1, e2, e3⟩ := fold_nat w w0 n (x.v ρ).toNat (by rw [e]; exact (x.v ρ).isLt)
  have a : (x.v ρ &&& n64 (mask w n)).toNat = (x.v ρ).toNat &&& mask w n := by rw [BitVec.toNat_and, n64, BitVec.toNat_ofNat, Nat.mod_eq_of_lt m]
  have z : (x.v ρ ^^^ (x.v ρ &&& n64 (mask w n))).toNat = 2 ^ w * h := by rw [BitVec.toNat_xor, a, e1]
  have zl := (x.v ρ ^^^ (x.v ρ &&& n64 (mask w n))).isLt
  have z' : x.v ρ ^^^ (x.v ρ &&& n64 (mask w n)) = n64 (2 ^ w * h) := by rw [← z]; exact ((BitVec.ofNat_toNat ..).trans (BitVec.setWidth_eq _)).symm
  rw [e] at e2
  rw [fold, ← hw, ← hn, v_add, v_sc, v_x2, v_band, v_cs, z', ← kmul_pow _ _ (z ▸ zl) w1, kmul_assoc, k, kmul_one, BitVec.toNat_add, a, n64, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (a := h) (by omega), Nat.mod_eq_of_lt e2, e3]
theorem v_pop (x : Tm) : ((popT x).v ρ).toNat = pop (x.v ρ) := by
  have f := fun y i w n a b c d e => v_fold (ρ := ρ) y i w n a b c d e
  have := (f _ 5 32 1 rfl rfl rfl (by decide) (by decide +kernel)).trans <| (f _ 4 16 2 rfl rfl rfl (by decide) (by decide +kernel)).trans <|
    (f _ 3 8 4 rfl rfl rfl (by decide) (by decide +kernel)).trans <| (f _ 2 4 8 rfl rfl rfl (by decide) (by decide +kernel)).trans <|
    (f _ 1 2 16 rfl rfl rfl (by decide) (by decide +kernel)).trans (f x 0 1 32 rfl rfl rfl (by decide) (by decide +kernel))
  rw [pop, ← this]; exact (Nat.mod_eq_of_lt (BitVec.isLt _)).symm
theorem fsum_le (n) : ∀ x, fsum 1 n x ≤ n := by
  induction n with
  | zero => intro; exact Nat.le_refl _
  | succ n ih => intro x; have := ih (x / 2 ^ 1); rw [fsum]; omega
theorem v_sum (a b : Tm) (d) (hd : d < 2 ^ 64) (h : (x2 (.out 0 (alu (popT a) (ap (.sc 2) [popT b]) (cs 0))) (cs (n64 d))).v ρ = 0) : pop (a.v ρ) + 2 * pop (b.v ρ) = d := by
  have p : pop (a.v ρ) ≤ 64 := fsum_le ..
  have q : pop (b.v ρ) ≤ 64 := fsum_le ..
  rw [v_x2, v_add, v_sc, v_cs, show (2 : K) = 2#64 from rfl, kmul_two _ (by rw [v_pop]; omega), v_pop] at h
  have := congrArg BitVec.toNat (BitVec.xor_eq_zero_iff.1 h)
  simp only [BitVec.toNat_add, v_pop, n64, BitVec.toNat_ofNat] at this; omega
end ChainSigSet
