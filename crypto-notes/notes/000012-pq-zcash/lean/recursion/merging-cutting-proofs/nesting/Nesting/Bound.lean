import Nesting.Instance
import MainLines.Statements
/-! Setting 1 of Section 6: the numbers, and the bound of Theorem 1 at 2^116.2 work. -/
open Finset Classical Module
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 600
namespace TapeTheorems.Nesting.Tow
open NodeRounds CompiledLine CompiledLine.MainStatementsModel
variable {B K' K : Type} [Field B] [Field K'] [Field K] [Algebra F2 B] [Algebra F2 K] [Algebra B K] [Algebra B K'] [Algebra K' K]
  [IsScalarTower B K' K] [IsScalarTower F2 B K] [Fintype B] [Fintype K'] [Fintype K] (T : Tow B K' K)
/-- Lines 8, 4 and 2 times k_j; α_0 = 1/720, δ = 1/128; caps 8,190 and 64; e = 67; grinding 10, 18, 10, 10, 10, 15. -/
noncomputable def num (W W' : ℝ) : Num K where
  l1 := 512
  l2 := 1248
  l3 := 39936
  z1 := T.pts _
  z2 := T.pts _
  z3 := T.pts _
  ν1 a := ⌈8 / a⌉₊ + 3
  ν2 a := ⌈7 / a⌉₊ + 3
  ν3 a := ⌈7 / 3 / a⌉₊ + 3
  α0 := 1 / 720
  δ := 1 / 128
  wb := 31
  W := W
  W' := W'
  Nb := 8190
  hb := 64
  e := 67
  b | 1 => 18 | 5 => 15 | _ => 10
theorem share {Ψ : ℝ} (h : 0 ≤ Ψ) : 0 < (1 / 720 + 1 / 128 * Ψ) / (1 + Ψ) ∧ (1 / 720 + 1 / 128 * Ψ) / (1 + Ψ) ≤ 1 / 128 :=
  ⟨by positivity, by rw [div_le_iff₀ (by positivity)]; linarith⟩
theorem ceil {a c : ℝ} (a0 : 0 < a) (a1 : a ≤ 1 / 128) (c1 : 1 ≤ c) :
    6 ≤ ⌈c / a⌉₊ + 3 ∧ c / a ≤ ((⌈c / a⌉₊ + 3 : ℕ) : ℝ) - 3 ∧ ((⌈c / a⌉₊ + 3 : ℕ) : ℝ) ≤ (c + 1 / 32) / a := by
  have l := Nat.le_ceil (c / a)
  have u := Nat.ceil_lt_add_one (show 0 ≤ c / a by positivity)
  have x : 4 ≤ 1 / 32 / a := by rw [le_div_iff₀ a0]; linarith
  have y : 3 ≤ c / a := by rw [le_div_iff₀ a0]; linarith
  refine ⟨by have : (3 : ℝ) ≤ ⌈c / a⌉₊ := y.trans l
             have : 3 ≤ ⌈c / a⌉₊ := by exact_mod_cast this
             omega, by push_cast; linarith, by push_cast; rw [add_div]; linarith⟩
theorem β0 (l k : ℕ) : 0 ≤ RP.β l k := by unfold RP.β; positivity
variable {W W' : ℝ}
theorem num_ok (hW : 0 < W) (hW' : 0 < W') : (T.num W W').OK 63 311 1621 135 2025 where
  i1 := (T.pts _).injective
  i2 := (T.pts _).injective
  i3 := (T.pts _).injective
  n1 := by norm_num [num]
  n2 := by norm_num [num]
  n3 := by norm_num [num]
  α0 := by norm_num [num]
  δ0 := by norm_num [num]
  read Ψ h := by
    obtain ⟨a0, a1⟩ := share h
    intro a
    obtain ⟨p1, q1, -⟩ := ceil a0 a1 (c := 8) (by norm_num)
    obtain ⟨p2, q2, -⟩ := ceil a0 a1 (c := 7) (by norm_num)
    obtain ⟨p3, q3, -⟩ := ceil a0 a1 (c := 7 / 3) (by norm_num)
    refine ⟨p1, p2, p3, ?_⟩
    have k : ∀ {c d ν : ℝ}, 0 < c → 0 ≤ d → c / a ≤ ν → d / ν ≤ d / c * a := fun c0 d0 e =>
      (div_le_div_of_nonneg_left d0 (div_pos c0 a0) e).trans_eq ((div_div_eq_mul_div _ _ a).trans (div_mul_eq_mul_div _ _ a).symm)
    refine (add_le_add (add_le_add (k (by norm_num) (mul_nonneg (by norm_num) (β0 _ _)) q1) (k (by norm_num) (mul_nonneg (by norm_num) (β0 _ _)) q2))
      (k (by norm_num) (mul_nonneg (by norm_num) (β0 _ _)) q3)).trans ?_
    have : 0 < a := a0
    norm_num [RP.β, num]; linarith
  e := by norm_num [num]
  wL := by norm_num [num]
  wN := by norm_num [num]
  W0 := hW
  W0' := hW'
/-- The round errors: 166, 126, 119, 119 and 116 bits, and (2025/20480)^32. -/
theorem errors : let ε := Kit.ε (K' := K') (S := T.S T.lo)
    ε 0 ≤ 1 / 2 ^ 166 ∧ ε 1 = 3 / 2 ^ 128 ∧ ε 2 = 315 / 2 ^ 128 ∧ ε 3 = 505 / 2 ^ 128 ∧ ε 4 = 3781 / (2 ^ 128 - 2 ^ 64) ∧
      ε 5 = (2025 / 20480) ^ 32 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have c : (20480).choose 1892 * 2 ^ 166 ≤ (1890).choose 1756 * (2 ^ 63) ^ 136 := by
      simp only [Nat.choose_eq_descFactorial_div_factorial]; decide +kernel
    have p : (0 : ℝ) < (1890).choose 1756 := by exact_mod_cast Nat.choose_pos (by norm_num)
    simp only [Kit.ε, T.cK', card_map, card_univ, Fintype.card_prod, Fintype.card_fin, Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub]
    rw [show (2 / (2 ^ 64 : ℕ) : ℝ) = 1 / 2 ^ 63 by norm_num, one_div_pow, one_div_mul_eq_div, div_div,
      div_le_div_iff₀ (mul_pos (by positivity) p) (by positivity), one_mul, mul_comm (_ ^ 136 : ℝ)]
    generalize (20480).choose 1892 = u, (1890).choose 1756 = v at c
    exact_mod_cast c
  · simp only [Kit.ε, T.cK]; norm_num
  · simp only [Kit.ε, Sys.e3, T.cK]; norm_num
  · simp only [Kit.ε, Sys.e4, T.cK]; norm_num
  · rw [Kit.ε, Sys.e5, T.th_card]; norm_num
  · simp only [Kit.ε, Sys.e6, card_map, card_univ, Fintype.card_fin, prod_const]; norm_num
variable {Lk : Type} [Fintype Lk] [Nonempty Lk]
/-- The system: the small leaf and the type "two nodes". -/
noncomputable abbrev sys (Lk : Type) [Fintype Lk] [Nonempty Lk] (W W' : ℝ) := T.kit.sys Lk (T.num W W')
theorem types_meet (hW : 0 < W) (hW' : 0 < W') :
    (T.sys Lk W W').OK ∧ (T.sys Lk W W').Weights fun _ => Kit.Ψ (T.num W W') :=
  ⟨T.kit.sys_ok (T.num_ok hW hW'), T.kit.weights (T.num_ok hW hW')⟩
theorem slot {Ψ x z n G t : ℝ} (h : 0 ≤ Ψ) (h' : Ψ ≤ 18.72) (hx : x = (1 + Ψ) / (1 / 720 + 1 / 128 * Ψ)) (hz : z ≤ 75.4 * x ^ 2 / 2 ^ 128)
    (n0 : 0 ≤ n) (hn : n ≤ 107320 * x) (G0 : 0 ≤ G) (hG : G ≤ (181.04 + 1301.3 * (2 + Ψ)) / 2 ^ 255) (t0 : 0 ≤ t) (ht : t ≤ 1.15 * 2 ^ 116) :
    (1 + Ψ) * z + n * t * G ≤ (0.172 + 0.00487 * Ψ) / (1.15 * 2 ^ 98) := by
  have p := mul_nonneg h (sub_nonneg.mpr h')
  have a : (1 + Ψ) * x ^ 2 ≤ 518400 - 8890 * Ψ := by
    rw [hx, div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith [mul_nonneg p h]
  have b : x * (181.04 + 1301.3 * (2 + Ψ)) ≤ 2004300 + 86630 * Ψ := by
    rw [hx, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  have x0 : 0 ≤ x := by rw [hx]; positivity
  have c : n * t * G ≤ 107320 * x * (1.15 * 2 ^ 116) * ((181.04 + 1301.3 * (2 + Ψ)) / 2 ^ 255) := by gcongr
  have d : (1 + Ψ) * z ≤ (1 + Ψ) * (75.4 * x ^ 2 / 2 ^ 128) := by gcongr
  rw [le_div_iff₀ (by positivity)]
  nlinarith
theorem max_le (hW : 2 ^ 255 ≤ W) (hW' : 181 * 2 ^ 240 ≤ W') {t : ℝ} (t0 : 0 ≤ t) (ht : t ≤ 1.15 * 2 ^ 116) :
    (T.sys Lk W W').Max ((T.sys Lk W W').Λ t (1 + fun _ => Kit.Ψ (T.num W W')) ((T.sys Lk W W').F + fun _ => Kit.Ψ (T.num W W')))
      (0.436 / (1.15 * 2 ^ 116)) := by
  have W0 : 0 < W := lt_of_lt_of_le (by positivity) hW
  have W1 : 0 < W' := lt_of_lt_of_le (by positivity) hW'
  have i0 : W⁻¹ ≤ 1 / 2 ^ 255 := by rw [← one_div]; gcongr
  have i1 : W'⁻¹ ≤ 181.04 / 2 ^ 255 := by
    rw [← one_div]; exact (one_div_le_one_div_of_le (by positivity) hW').trans (by norm_num)
  have j0 := inv_pos.mpr W0
  have j1 := inv_pos.mpr W1
  have s0 : t / W ≤ 1.15 / 2 ^ 139 := by
    rw [div_eq_mul_inv]; exact (mul_le_mul ht i0 j0.le (by positivity)).trans (by norm_num)
  have s1 : t / W' ≤ 209 / 2 ^ 139 := by
    rw [div_eq_mul_inv]; exact (mul_le_mul ht i1 j1.le (by positivity)).trans (by norm_num)
  have u0 := div_nonneg t0 W0.le
  have u1 := div_nonneg t0 W1.le
  obtain ⟨e0, e1, e2, e3, e4, e5⟩ := T.errors
  have e0' := (T.kit.six_ok (Lk := Lk) (T.num W W') true).ε0 0
  refine ⟨by positivity, fun id hd al i hi => ?_⟩
  cases id
  · obtain ⟨a, b, k⟩ := al rfl
    have o := T.num_ok W0 W1
    have P0 := fun c => Kit.Ψ0 o hd c
    have P : Kit.Ψ (T.num W W') hd (0 : Fin 2) + Kit.Ψ (T.num W W') hd (1 : Fin 2) ≤ 18.72 := by
      have b : (hd.sz (0 : Fin 2) : ℝ) + hd.sz (1 : Fin 2) ≤ 8188 := by
        have : 2 + (hd.sz (0 : Fin 2) + hd.sz (1 : Fin 2)) ≤ 8190 := (Fin.sum_univ_two hd.sz) ▸ b
        exact_mod_cast (by omega : hd.sz (0 : Fin 2) + hd.sz (1 : Fin 2) ≤ 8188)
      have a : (1 + 1 / 128 : ℝ) ^ hd.ht ≤ 1.646 := (pow_le_pow_right₀ (by norm_num) a).trans (by norm_num [num])
      simp only [Kit.Ψ, num]
      rw [← add_mul, ← mul_add]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left b (by norm_num)) a (by positivity) (by norm_num)).trans (by norm_num)
    have R : ∀ c : Fin 2, (1 + Kit.Ψ (T.num W W') hd c) * ((T.sys Lk W W').rp false hd c).ζ + ((T.sys Lk W W').rp false hd c).n * t *
        (1 / W' + ((T.sys Lk W W').F false hd c + Kit.Ψ (T.num W W') hd c) * (T.sys Lk W W').Ξ false hd c) ≤
        (0.172 + 0.00487 * Kit.Ψ (T.num W W') hd c) / (1.15 * 2 ^ 98) := fun c => by
      have p := P0 c
      have p' : Kit.Ψ (T.num W W') hd c ≤ 18.72 := by have := P0 0; have := P0 1; fin_cases c <;> simp <;> linarith
      obtain ⟨a0, a1⟩ := share p
      obtain ⟨-, -, q1⟩ := ceil a0 a1 (c := 8) (by norm_num)
      obtain ⟨-, -, q2⟩ := ceil a0 a1 (c := 7) (by norm_num)
      obtain ⟨-, -, q3⟩ := ceil a0 a1 (c := 7 / 3) (by norm_num)
      set x := (1 + Kit.Ψ (T.num W W') hd c) / (1 / 720 + 1 / 128 * Kit.Ψ (T.num W W') hd c)
      have x0 : 0 ≤ x := by positivity
      have cv : ∀ y : ℝ, y / ((1 / 720 + 1 / 128 * Kit.Ψ (T.num W W') hd c) / (1 + Kit.Ψ (T.num W W') hd c)) = y * x := fun y => by
        rw [div_eq_mul_inv y, inv_div]
      replace q1 := q1.trans_eq (cv _)
      replace q2 := q2.trans_eq (cv _)
      replace q3 := q3.trans_eq (cv _)
      have X0 : 0 ≤ (T.sys Lk W W').Ξ false hd c := le_max_right _ _
      have F0 : 0 ≤ (T.sys Lk W W').F false hd c := List.sum_nonneg (by simp)
      refine slot (x := x) p p' rfl ?_ (RP.n0 _) ?_ (by positivity) ?_ t0 ht
      · have r1 := pow_le_pow_left₀ (Nat.cast_nonneg _) q1 2
        have r2 := pow_le_pow_left₀ (Nat.cast_nonneg _) q2 2
        have r3 := pow_le_pow_left₀ (Nat.cast_nonneg _) q3 2
        have c2 : (Fintype.card K : ℝ) = 2 ^ 128 := by rw [T.cK]; norm_num
        refine div_le_div₀ (by positivity) ?_ (by positivity) c2.ge
        refine (div_le_div_of_nonneg_right (add_le_add (add_le_add (mul_le_mul_of_nonneg_left r1 (β0 _ _))
          (mul_le_mul_of_nonneg_left r2 (β0 _ _))) (mul_le_mul_of_nonneg_left r3 (β0 _ _)))
          zero_le_two).trans ?_
        have := sq_nonneg x
        clear_value x
        norm_num [RP.β, num, mul_pow]; linarith
      · refine (add_le_add (add_le_add (mul_le_mul_of_nonneg_left q1 (Nat.cast_nonneg _)) (mul_le_mul_of_nonneg_left q2
          (Nat.cast_nonneg _))) (mul_le_mul_of_nonneg_left q3 (Nat.cast_nonneg _))).trans ?_
        clear_value x
        norm_num [num]; linarith
      · have m : ∀ y : ℝ, 0 ≤ y → max y 0 = y := fun _ => max_eq_left
        cases e : hd.kind c
        · have a : (T.sys Lk W W').F false hd c = 2 := by simp [Sys.F, e]
          have b : (T.sys Lk W W').Ξ false hd c = 7 * W'⁻¹ + 34 * W⁻¹ := by
            simp only [Sys.Ξ, e, cond_false, List.map, List.foldr]; rw [m _ (by positivity)]; norm_num [num, div_eq_mul_inv]
          rw [a, b, one_div]
          have : (2 + Kit.Ψ (T.num W W') hd c) * (7 * W'⁻¹ + 34 * W⁻¹) ≤ (2 + Kit.Ψ (T.num W W') hd c) * (1301.3 / 2 ^ 255) :=
            mul_le_mul_of_nonneg_left (by linarith) (by linarith)
          linarith
        · have z : Kit.Ψ (T.num W W') hd c = 0 := by simp [Kit.Ψ, k c e]
          have a : (T.sys Lk W W').F false hd c = 1 := by simp [Sys.F, e]
          have b : (T.sys Lk W W').Ξ false hd c = 7 * W'⁻¹ + 1047 * W⁻¹ := by
            simp only [Sys.Ξ, e, cond_false, List.map, List.foldr]; rw [m _ (by positivity)]; norm_num [num, div_eq_mul_inv]
          rw [a, b, z, one_div]; linarith
    have R0 := R 0
    have R1 := R 1
    have A := P0 0
    have A' := P0 1
    have key : ∀ {x y : ℝ}, 0 ≤ x → x ≤ y → (1 + 1 / 720 + (1 + 1 / 128) * Kit.Ψ (T.num W W') hd (0 : Fin 2)) * x +
        (1 + 1 / 720 + (1 + 1 / 128) * Kit.Ψ (T.num W W') hd (1 : Fin 2)) * x ≤ 20.87 * y := fun x0 h => by
      rw [← add_mul]; exact mul_le_mul (by linarith) h x0 (by norm_num)
    show _ * ∑ c : Fin 2, _ ≤ _
    rw [Fin.sum_univ_two]
    simp only [Sys.Λ, Sys.wh, CompiledLine.Sys.w, Bool.false_eq_true, if_false, not_false_eq_true, true_and, Pi.add_apply, Pi.one_apply]
    interval_cases i
    · have a := key (add_nonneg e0' u1) (add_le_add e0 s1)
      have b := key u0 s0
      simp only [ind, num, mul_div_assoc] at *; norm_num at *; linarith
    · have a := key (add_nonneg (e1.ge.trans' (by positivity)) u1) (add_le_add e1.le s1)
      simp only [ind, num] at *; norm_num at *; linarith
    · have a := key (add_nonneg (e2.ge.trans' (by positivity)) u1) (add_le_add e2.le s1)
      simp only [ind, num] at *; norm_num at *; linarith
    · have a := key (add_nonneg (e3.ge.trans' (by positivity)) u1) (add_le_add e3.le s1)
      simp only [ind, num] at *; norm_num at *; linarith
    · have a := key (add_nonneg (e4.ge.trans' (by norm_num)) u1) (add_le_add e4.le s1)
      simp only [ind, num] at *; norm_num at *; linarith
    · have a := key (add_nonneg (e5.ge.trans' (by positivity)) u1) (add_le_add e5.le s1)
      simp only [ind, num] at *; norm_num at *; linarith
  · show _ * ∑ c ∈ {(0 : Fin 2)}, _ ≤ _
    rw [sum_singleton]
    simp only [Sys.Λ, Sys.wh, CompiledLine.Sys.w, if_true, not_true, false_and]
    interval_cases i <;> (simp only [ind, num, mul_div_assoc] at *; norm_num at *; linarith)
/-- Setting 1: against any experiment of at most 1.15 · 2^116 > 2^116.2 steps, with links of 256 bits and the work factors
2^255 and 2^247.5, extraction fails with probability at most κ + 0.44. -/
theorem setting_one (hL : Fintype.card Lk = 2 ^ 256) (hW : 2 ^ 255 ≤ W) (hW' : 2 ^ 248 / √2 ≤ W') (M : Main (T.sys Lk W W'))
    {Q t : ℕ} {κ N : ℝ} (h : Hyp M Q t κ N) (hN : N ≤ t) (ht : (t : ℝ) ≤ 1.15 * 2 ^ 116) : M.fail ≤ κ + 0.44 := by
  have hW' : 181 * 2 ^ 240 ≤ W' := le_trans (by
    rw [le_div_iff₀ (by positivity)]
    have : √2 ≤ 256 / 181 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    linarith) hW'
  have o := T.num_ok (lt_of_lt_of_le (by positivity) hW) (lt_of_lt_of_le (by positivity) hW')
  have a := (main_theorem_form M (T.kit.sys_ok o) (T.kit.weights o) h).1 _ (T.max_le hW hW' t.cast_nonneg ht)
  have q : (Q : ℝ) ≤ 1.15 * 2 ^ 116 := (Nat.cast_le.mpr h.QT).trans ht
  have b1 : 1.5 * (Q : ℝ) * t / Fintype.card Lk ≤ 1.5 * (1.15 * 2 ^ 116) * (1.15 * 2 ^ 116) / 2 ^ 256 := by
    rw [hL, Nat.cast_pow, Nat.cast_ofNat]; gcongr
  have b2 : (t : ℝ) / W' ≤ 1.15 * 2 ^ 116 / (181 * 2 ^ 240) := by gcongr
  have b3 : N * 31 * t * (1 / W' + 1 / W) ≤ 1.15 * 2 ^ 116 * 31 * (1.15 * 2 ^ 116) * (1 / (181 * 2 ^ 240) + 1 / 2 ^ 255) := by
    have := o.W0; have := o.W0'; have := hN.trans ht
    have : 0 < N := pos_of_mul_pos_left h.Z0 (by norm_num [num])
    gcongr
  have b4 : (Q : ℝ) * (0.436 / (1.15 * 2 ^ 116)) ≤ 0.436 := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; linarith
  refine a.trans (le_trans (add_le_add (add_le_add (add_le_add (add_le_add le_rfl b1) b2) b3) b4) ?_)
  norm_num; linarith
/-- The numbers of the system, as V sees them: caps, grinding, columns, rows, words, the leaf's decoder, hash values and digests. -/
theorem numbers : let S := T.sys Lk W W'
    (∀ hd, S.allowed false hd ↔ hd.ht ≤ 64 ∧ 2 + ∑ c, hd.sz c ≤ 8190 ∧ ∀ c, hd.kind c = true → hd.sz c = 0) ∧
    (∀ id, (List.range 6).map (S.b id) = [10, 18, 10, 10, 10, 15] ∧ S.last id + 1 = 6 ∧ S.ℓ id = 20480 ∧ S.t id = 32) ∧
    #(S.slots false) = 2 ∧ S.v true = 2026 ∧ S.e true = 67 ∧ Nat.card S.Word = (2 ^ 128) ^ (64 * 312) ∧
    Nat.card S.Hash = 256 ^ 64 ∧ Nat.card S.Dig = 256 ^ 62 := by
  have b : Nat.card B = 2 ^ 16 := Nat.card_eq_fintype_card.trans T.cB
  have k : Nat.card K = 2 ^ 128 := Nat.card_eq_fintype_card.trans T.cK
  refine ⟨fun _ => ⟨fun h => h rfl, fun h _ => h⟩, fun _ => ⟨rfl, rfl, show (39 + 1) * 2 ^ 9 = 20480 by norm_num, by simp⟩, by simp, rfl, rfl, ?_, ?_, ?_⟩
  · exact Nat.card_fun.trans (congrArg₂ _ k (by simp))
  · exact Nat.card_fun.trans ((congrArg₂ _ b (show _ = 32 by simp)).trans (by norm_num))
  · exact Nat.card_fun.trans ((congrArg₂ _ b (show _ = 31 by simp)).trans (by norm_num))
/-- A chain of d merges, each with a leaf, and the full tree over 2^d leaves. -/
def chain : ℕ → Plan 2
  | 0 => .leaf
  | d + 1 => .node ![chain d, .leaf]
def full : ℕ → Plan 2
  | 0 => .leaf
  | d + 1 => .node fun _ => full d
/-- Within the caps: 64 levels, and 4,096 leaves. -/
theorem shapes {A} (pa : Kit.Passes A) : (∃ r b, T.kit.Built (T.num W W') A (chain 64) r ∧ (T.sys Lk W W').Check r b) ∧
    ∃ r b, T.kit.Built (T.num W W') A (full 12) r ∧ (T.sys Lk W W').Check r b := by
  have c : ∀ d, (chain d).ht = d ∧ (chain d).sz = 2 * d := fun d => by
    induction d with
    | zero => exact ⟨rfl, rfl⟩
    | succ d ih => simp [chain, Plan.ht, Plan.sz, univ_fin2, ih]; omega
  have f : ∀ d, (full d).ht = d ∧ (full d).sz + 2 = 2 ^ (d + 1) := fun d => by
    induction d with
    | zero => exact ⟨rfl, rfl⟩
    | succ d ih => simp [full, Plan.ht, Plan.sz, ih.1, pow_succ 2 (d + 1), sup_const univ_nonempty]; omega
  exact ⟨T.kit.tower _ pa _ (c 64).1.le ((c 64).2.trans_le (by norm_num [num])),
    T.kit.tower _ pa _ ((f 12).1.trans_le (by norm_num [num])) (by have := (f 12).2; show _ ≤ 8190; omega)⟩
end TapeTheorems.Nesting.Tow
