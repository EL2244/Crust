import Block.Signer.Witness.PointsStatement
import Block.Signer.Proof.Numbers.Points
import Moulin.Proof.Acceptance
/-! # Proofs of the controls on points and on the rate -/
noncomputable section
namespace BlockSigner.Witness
open Common Moulin Classical Finset Function
open Moulin.Proof.Lines.Chain.Cell (chance_share)
open MoulinTracked.Rejection (source18)
open scoped ENNReal
attribute [local irreducible] ranked

/-! ## Rounding -/
theorem near (X : ℕ) (h : X < 16384) : ∃ t < 8380417, (32768 * t + 8380417) / 16760834 = X ∧
    (32768 * (16 * t % 8380417) + 8380417) / 16760834 = 16 * (X % 1024) := by
  obtain ⟨c, l, hl, rfl⟩ : ∃ c l, l < 1024 ∧ X = 1024 * c + l := ⟨X / 1024, X % 1024, by omega, by omega⟩
  obtain ⟨t, t1, t2⟩ : ∃ t, (1024 * c + l) * 8380417 < 16384 * t ∧ 16384 * t ≤ (1024 * c + l) * 8380417 + 16384 :=
    ⟨(1024 * c + l) * 8380417 / 16384 + 1, by omega, by omega⟩
  obtain ⟨m, hm⟩ : ∃ m, 16 * t = c * 8380417 + m := ⟨16 * t - c * 8380417, by omega⟩
  have m1 : l * 8380417 < 1024 * m ∧ 1024 * m ≤ l * 8380417 + 16384 := by omega
  have e : 16 * t % 8380417 = m := by rw [hm, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  refine ⟨t, by omega, by omega, ?_⟩
  rw [e, show (1024 * c + l) % 1024 = l by omega]
  omega
/-- The value `t` moves the digit `a` into the bucket 0. -/
def Lands (a t : ℕ) : Prop := (a + (32768 * t + 8380417) / 16760834 + 512) % 16384 < 1024
theorem two_rows (a b : ZMod (2 ^ 14)) : ∃ t < 8380417, Lands a.val t ∧ Lands b.val (16 * t % 8380417) := by
  have ha : a.val < 16384 := ZMod.val_lt a
  have hb : b.val < 16384 := ZMod.val_lt b
  generalize a.val = a at *; generalize b.val = b at *
  obtain ⟨X, h, x, y⟩ : ∃ X < 16384, (a + X + 500) % 16384 ≤ 1000 ∧ (b + 16 * (X % 1024) + 300) % 16384 ≤ 600 := by
    obtain ⟨r, hr⟩ : ∃ r, r = (a + (16384 - b) / 16) % 1024 := ⟨_, rfl⟩
    by_cases c1 : r ≤ 500
    · exact ⟨(16384 - a + r) % 16384, by omega, by omega, by omega⟩
    by_cases c2 : r ≤ 512
    · exact ⟨(16384 - a + 500) % 16384, by omega, by omega, by omega⟩
    by_cases c3 : r < 524
    · exact ⟨(32768 - a - 500) % 16384, by omega, by omega, by omega⟩
    · exact ⟨(32768 - a + r - 1024) % 16384, by omega, by omega, by omega⟩
  obtain ⟨t, ht, u, v⟩ := near X h
  exact ⟨t, ht, by rw [Lands, u]; clear u v; omega, by rw [Lands, v]; clear u v; omega⟩
def mover (a b : ZMod (2 ^ 14)) : ℕ := (two_rows a b).choose
theorem mover_spec (a b) : mover a b < 8380417 ∧ Lands a.val (mover a b) ∧ Lands b.val (16 * mover a b % 8380417) := (two_rows a b).choose_spec
theorem lands {w : Digits} {x : Vec 6 Fq} {i} (h : Lands (w i).val (x i).val) : bucket (w + phase x) i = 0 := by
  have e : (w i + phase x i + 512 : ZMod (2 ^ 14)) = (((w i).val + (32768 * (x i).val + 8380417) / 16760834 + 512 : ℕ) : ZMod (2 ^ 14)) := by
    rw [Nat.cast_add, Nat.cast_add, ZMod.natCast_zmod_val]; rfl
  rw [bucket, Pi.add_apply, e, ZMod.val_natCast, Nat.div_eq_of_lt (show _ % 2 ^ 14 < 1024 from h)]; rfl
def small : Finset Fq := (range 522000).image fun n : ℕ => (n : Fq) - 261000
theorem card_small : #small = 522000 := by
  rw [small, card_image_of_injOn, card_range]
  intro a ha b hb e
  have := congrArg ZMod.val (sub_left_injective e)
  rwa [ZMod.val_natCast_of_lt ((mem_range.1 ha).trans (by decide)), ZMod.val_natCast_of_lt ((mem_range.1 hb).trans (by decide))] at this
theorem small_lands {w : Vec 6 Fq} {i} (h : w i ∈ small) : Lands (phase w i).val 0 := by
  obtain ⟨n, hn, e⟩ := mem_image.1 h
  have hn := mem_range.1 hn
  have : (n : Fq) - 261000 = (n + 8119417 : ℕ) := by
    rw [Nat.cast_add, sub_eq_add_neg]; exact congrArg _ (by decide +kernel)
  have v : (w i).val = (n + 8119417) % 8380417 := by rw [← e, this, ZMod.val_natCast]
  have p : (phase w i).val = (32768 * (w i).val + 8380417) / 16760834 % 16384 := ZMod.val_natCast ..
  rw [Lands, p, v]
  by_cases c : n < 261000
  · rw [Nat.mod_eq_of_lt (show n + 8119417 < 8380417 by omega)]
    obtain ⟨d, hd, l, u⟩ : ∃ d, (32768 * (n + 8119417) + 8380417) / 16760834 = d ∧ 15872 ≤ d ∧ d ≤ 16384 := ⟨_, rfl, by omega, by omega⟩
    rw [hd]; clear hd; omega
  · rw [show (n + 8119417) % 8380417 = n - 261000 by omega]
    obtain ⟨d, hd, u⟩ : ∃ d, (32768 * (n - 261000) + 8380417) / 16760834 = d ∧ d ≤ 511 := ⟨_, rfl, by omega⟩
    rw [hd]; clear hd; omega
attribute [local irreducible] small
theorem rounded_zero (w : Vec 6 Fq) : rounded w 0 0 = phase w := by
  rw [rounded, add_zero, add_zero]
  generalize phase w = v
  funext k
  have l := k.2
  have val (i : Fin 768) : (pack v i).val = (v ⟨2 * i, by omega⟩).val + 2 ^ 21 * (v ⟨2 * i + 1, by omega⟩).val := by
    have a : (v ⟨2 * i, by omega⟩).val < 2 ^ 14 := ZMod.val_lt _
    have b : (v ⟨2 * i + 1, by omega⟩).val < 2 ^ 14 := ZMod.val_lt _
    rw [← ZMod.val_natCast_of_lt (n := Moulin.P) (a := _ + _) (by unfold Moulin.P; omega), pack]; push_cast; rfl
  simp only [unpack, val]
  split_ifs with h
  · rw [show (⟨2 * (k.val / 2), by omega⟩ : Fin (6 * 256)) = k from Fin.ext (by dsimp only; omega), Nat.cast_add, Nat.cast_mul,
      show ((2 ^ 21 : ℕ) : ZMod (2 ^ 14)) = 0 by decide +kernel, zero_mul, add_zero, ZMod.natCast_zmod_val]
  · have a : (v ⟨2 * (k.val / 2), by omega⟩).val < 2 ^ 14 := ZMod.val_lt _
    rw [show (⟨2 * (k.val / 2) + 1, by omega⟩ : Fin (6 * 256)) = k from Fin.ext (by dsimp only; omega),
      Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt (by omega), zero_add, ZMod.natCast_zmod_val]

/-! ## A matrix with constants in its first column -/
def matrix (g : Fin 6 → Fq) : Mat := fun r j k => if j = 0 ∧ k = 0 then g r else 0
theorem scale_matrix (g) (u : Poly) (i) : scale u (column (matrix g) 0) i = u i.modNat * g i.divNat := by
  simp only [scale, ringMul, column, matrix, Negacyclic.divNat_pair, Negacyclic.modNat_pair, true_and, mul_ite, mul_zero]
  simp
theorem moved_matrix (g) (c) (f w k) : moved .four ⟨c, fun _ => 0, fun _ => 0⟩ f (matrix g) w k =
    w + phase (scale (c f (matrix g) (rowZero w)) (column (matrix g) 0)) := by
  have z : scale (0 : Poly) (column (matrix g) 0) = 0 := zero_scale _
  have o : column (matrix g) 1 = 0 := funext fun _ => by simp [column, matrix]
  simp only [moved, if_true, Rule.moved, z, o, add_zero, rot, scale_zero, phase_zero]
theorem above {Ω : Type} [Fintype Ω] [Nonempty Ω] (T : Finset Ω) (E : Ω → Prop) (h : ∀ w ∈ T, E w) (N : ℕ)
    (num : Fintype.card Ω < #T * 2 ^ N) : 1 / 2 ^ N < (unif Ω).toOuterMeasure {w | E w} := by
  have := noRule .four
  have sub : #T ≤ #{w | E w} := card_le_card fun w hw => mem_filter.2 ⟨mem_univ _, h w hw⟩
  refine lt_of_lt_of_eq ?_ (chance_share E).symm
  have y0 : (Fintype.card Ω : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [ENNReal.lt_div_iff_mul_lt (.inl y0) (.inl (ENNReal.natCast_ne_top _)), one_div, mul_comm, ← div_eq_mul_inv,
    ENNReal.div_lt_iff (.inl (pow_ne_zero _ two_ne_zero)) (.inl (ENNReal.pow_ne_top ENNReal.ofNat_ne_top))]
  exact_mod_cast num.trans_le (Nat.mul_le_mul_right _ sub)
theorem above_boxes {n : ℕ} (T : Fin n → Finset Fq) (E : (Fin n → Fq) → Prop) (h : ∀ w, (∀ i, w i ∈ T i) → E w) (N : ℕ)
    (num : Fintype.card (Fin n → Fq) < (∏ i, #(T i)) * 2 ^ N) : 1 / 2 ^ N < (unif (Fin n → Fq)).toOuterMeasure {w | E w} :=
  above (Fintype.piFinset T) E (fun w hw => h w (Fintype.mem_piFinset.1 hw)) N (by rwa [Fintype.card_piFinset])
theorem hits_ge (r N : ℕ) (g c) (file : Vec 6 Fq → Bytes) (count : #{i : Fin (6 * 256) | i.val < 256 * r} = 256 * r ∧
      #{i : Fin (6 * 256) | ¬ i.val < 256 * r} = 256 * (6 - r))
    (num : 8380417 ^ (6 * 256) < 8380417 ^ (256 * r) * 522000 ^ (256 * (6 - r)) * 2 ^ N)
    (off : ∀ i : Fin (6 * 256), ¬ i.val < 256 * r → g i.divNat = 0)
    (fix : ∀ w, ∀ i : Fin (6 * 256), i.val < 256 * r →
      Lands (phase w i).val ((c (file w) (matrix g) (rowZero (phase w)) i.modNat : ℤ) * g i.divNat : Fq).val) :
    1 / 2 ^ N < hits ⟨c, fun _ => 0, fun _ => 0⟩ file (matrix g) [] (w1Encode 0) := by
  let T (i : Fin (6 * 256)) : Finset Fq := if i.val < 256 * r then univ else small
  have card : ∏ i, #(T i) = 8380417 ^ (256 * r) * 522000 ^ (256 * (6 - r)) := by
    simp only [T, apply_ite Finset.card, card_small, card_univ, ZMod.card]
    rw [prod_ite, prod_const, prod_const, count.1, count.2]
  have hit (w : Vec 6 Fq) (hw : ∀ i, w i ∈ T i) :
      ∃ j, point (moved .four ⟨c, fun _ => 0, fun _ => 0⟩ (file w) (matrix g) (rounded w 0 0)) [] j = w1Encode 0 := ⟨0, by
    rw [point, moved_matrix, rounded_zero, List.nil_append]
    refine congrArg _ (funext fun i => lands ?_)
    rw [scale_matrix]
    by_cases h : i.val < 256 * r
    · exact fix w i h
    · rw [off i h, mul_zero, ZMod.val_zero]
      have m := hw i
      rw [show T i = small from if_neg h] at m
      exact small_lands m⟩
  exact above_boxes T _ hit N (by rw [card, card_vec]; exact num)
theorem cast_val {t : ℕ} (h : t < 8380417) : (((t : ℤ) : Fq) * 1).val = t := by
  rw [mul_one, Int.cast_natCast, ZMod.val_natCast_of_lt h]
theorem lost : Lost := by
  refine ⟨_, [], _, _, _, hits_ge 1 5360 (Pi.single 0 1) (fun _ _ z k => mover (z k) 0) _ (by decide +kernel) (by decide +kernel)
    (fun i h => Pi.single_eq_of_ne (fun e => h ?_) _) fun w i h => ?_⟩
  · have := congrArg Fin.val e; simp only [Fin.coe_divNat, Fin.val_zero] at this; omega
  · have a : i.divNat = 0 := Fin.ext (by simp only [Fin.coe_divNat, Fin.val_zero]; omega)
    have b : rowZero (phase w) i.modNat = phase w i := congrArg (phase w) (Fin.ext (Nat.mod_eq_of_lt (by omega)))
    rw [a, Pi.single_eq_same, b, cast_val (mover_spec _ _).1]
    exact (mover_spec _ _).2.1
/-- Three bytes for each coefficient, and zeros after them. -/
def fileFor (u : Fin 256 → ℕ) : Bytes := List.ofFn fun i : Fin 619840 =>
  .ofNat 256 ((if h : i.val / 3 < 256 then u ⟨_, h⟩ else 0) / 256 ^ (i.val % 3))
def decodeRow (f : Bytes) (k : Fin 256) : ℤ :=
  ((f.getD (3 * k) 0).val + 256 * (f.getD (3 * k + 1) 0).val + 65536 * (f.getD (3 * k + 2) 0).val : ℕ)
theorem read_fileFor (u : Fin 256 → ℕ) (k) (h : u k < 8380417) : decodeRow (fileFor u) k = u k := by
  have l := k.2
  have one (e : ℕ) (he : e < 3) : ((fileFor u).getD (3 * k + e) 0).val = u k / 256 ^ e % 256 := by
    rw [fileFor, List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; omega), List.getElem_ofFn]
    have a : (3 * k.val + e) / 3 = k := by omega
    have b : (3 * k.val + e) % 3 = e := by omega
    simp only [Fin.val_ofNat, a, b, dif_pos l]
  have a := one 0 (by omega); have b := one 1 (by omega); have c := one 2 (by omega)
  rw [add_zero] at a
  rw [decodeRow, a, b, c]
  generalize u k = t at h
  exact congrArg Nat.cast (by omega)
theorem lateFile : LateFile := by
  let u (w : Vec 6 Fq) (k : Fin 256) := mover (phase w (finProdFinEquiv (0, k))) (phase w (finProdFinEquiv (1, k)))
  refine ⟨_, fun w => fileFor (u w), _, _, _, fun _ => List.length_ofFn, hits_ge 2 4465 ![1, 16, 0, 0, 0, 0] (fun f _ _ => decodeRow f) _
    (by decide +kernel) (by decide +kernel) (fun i h => ?_) fun w i h => ?_⟩
  · have : 2 ≤ i.divNat.val := by simp only [Fin.coe_divNat]; omega
    generalize i.divNat = d at this
    fin_cases d <;> first | rfl | simp at this
  · obtain ⟨⟨d, k⟩, rfl⟩ := finProdFinEquiv.surjective i
    rw [Negacyclic.divNat_pair, Negacyclic.modNat_pair, read_fileFor _ _ (mover_spec _ _).1]
    have : d.val < 2 := by simp only [finProdFinEquiv_apply_val] at h; omega
    fin_cases d <;> try simp at this
    · exact (cast_val (mover_spec _ _).1).symm ▸ (mover_spec _ _).2.1
    · have e : (((u w k : ℤ) : Fq) * 16).val = 16 * u w k % 8380417 := by
        rw [← ZMod.val_natCast]; push_cast; rw [mul_comm]
      exact e.symm ▸ (mover_spec _ _).2.2

/-! ## The rate at the first set -/
theorem geometric {N : ℝ} (s : 0 < N) (a b : ℕ) (h : a ≤ b) :
    N * (Real.exp (-(a : ℝ) / N) - Real.exp (-(b : ℝ) / N)) ≤ ∑ n ∈ Ico a b, Real.exp (-(n : ℝ) / N) := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ b h ih =>
    rw [sum_Ico_succ_top h]
    have e : Real.exp (-((b + 1 : ℕ) : ℝ) / N) = Real.exp (-(b : ℝ) / N) * Real.exp (-(1 / N)) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    have l : 1 - 1 / N ≤ Real.exp (-(1 / N)) := by linarith [Real.add_one_le_exp (-(1 / N))]
    have p := Real.exp_pos (-(b : ℝ) / N)
    have : N * (Real.exp (-(b : ℝ) / N) * (1 - Real.exp (-(1 / N)))) ≤ N * (Real.exp (-(b : ℝ) / N) * (1 / N)) := by
      gcongr; linarith
    rw [e]
    have c : N * (Real.exp (-(b : ℝ) / N) * (1 / N)) = Real.exp (-(b : ℝ) / N) := by field_simp
    nlinarith
theorem density_ge (N : ℝ) (hN : N = 6 * source18.variance) : 0.999 ≤ N * @MoulinTracked.Signer.density MoulinTracked.Signer.lines18 := by
  have eN : N = 2863850251200 := by rw [hN]; norm_num [source18]
  have N0 : 0 < N := by rw [eN]; norm_num
  set a : ℝ := 1 / N * 2 ^ 31 with ha
  set x := Real.exp (-a) with hx
  have a0 : 0 < a := by positivity
  have a1 : a ≤ 0.00076 := by rw [ha, eN]; norm_num
  have x0 : 0 < x := Real.exp_pos _
  have x1 : x < 1 := _root_.Real.exp_lt_one_iff.2 (by linarith)
  have pw (i : ℕ) : x ^ 2 ^ i = Real.exp (-(1 / N * 2 ^ (31 + i))) := by
    rw [hx, ← Real.exp_nat_mul, ha]; congr 1; push_cast; ring
  have fac (i : ℕ) : 1 - 1 / (1 + Real.exp (1 / N * 2 ^ (31 + i))) = (1 + x ^ 2 ^ i)⁻¹ := by
    rw [pw, Real.exp_neg]; have := Real.exp_pos (1 / N * 2 ^ (31 + i)); field_simp; ring
  set top := x ^ 2 ^ 11 with ht
  have t0 : 0 < top := pow_pos x0 _
  have t1 : top < 1 := pow_lt_one₀ x0.le x1 (by norm_num)
  have prod : ∏ i : Fin 11, (1 - 1 / (1 + Real.exp (1 / N * 2 ^ (31 + i.val)))) = (1 - x) / (1 - top) := by
    rw [Fin.prod_univ_eq_prod_range (fun i => 1 - 1 / (1 + Real.exp (1 / N * 2 ^ (31 + i)))) 11, prod_congr rfl fun i _ => fac i,
      prod_inv_distrib, ht, ← Acceptance.digits x 11]
    have : ∏ i ∈ range 11, (1 + x ^ 2 ^ i) ≠ 0 := (prod_pos fun i _ => by positivity).ne'
    have : 1 - x ≠ 0 := by linarith
    field_simp
  have smooth : 1 ≤ (∑ n : Fin (2 ^ 31), Real.exp (1 / N * n.val)) / 2 ^ 31 := by
    rw [le_div_iff₀ (by positivity), one_mul]
    have := card_nsmul_le_sum univ (fun n : Fin (2 ^ 31) => Real.exp (1 / N * n.val)) 1 fun n _ => Real.one_le_exp (by positivity)
    rw [card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at this
    exact_mod_cast this
  have low : a * (1 - a) ≤ 1 - x := by
    have : x * (1 + a) ≤ 1 := by
      rw [hx, Real.exp_neg]
      exact (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp a]) (inv_nonneg.2 (Real.exp_pos _).le)).trans_eq
        (inv_mul_cancel₀ (Real.exp_pos _).ne')
    nlinarith [mul_pos a0 (mul_pos a0 a0)]
  have e : N * @MoulinTracked.Signer.density MoulinTracked.Signer.lines18 =
      (1 - x) / a / (1 - top ^ 3) * ((∑ n : Fin (2 ^ 31), Real.exp (1 / N * n.val)) / 2 ^ 31) ^ 4 := by
    have : @MoulinTracked.Signer.density MoulinTracked.Signer.lines18 = (1 - x) / (1 - top) * (1 / (1 + top + top ^ 2)) *
        ((∑ n : Fin (2 ^ 31), Real.exp (1 / N * n.val)) / 2 ^ 31) ^ 4 / 2 ^ 31 := by
      rw [← prod, ht, pw, hN]; rfl
    rw [this, show 1 - top ^ 3 = (1 - top) * (1 + top + top ^ 2) by ring, ha]
    generalize ((∑ n : Fin (2 ^ 31), Real.exp (1 / N * n.val)) / 2 ^ 31) ^ 4 = S
    have := N0.ne'; have : 1 - top ≠ 0 := by linarith
    field_simp
  rw [e]
  have t3 : top ^ 3 < 1 := pow_lt_one₀ t0.le t1 (by norm_num)
  refine le_trans ?_ (le_mul_of_one_le_right (by apply div_nonneg (div_nonneg _ a0.le) <;> linarith) (one_le_pow₀ smooth))
  rw [le_div_iff₀ (by linarith), le_div_iff₀ a0]
  nlinarith [mul_pos a0 (pow_pos t0 3)]
theorem admits_at {n : ℕ} (h1 : 1080660820728 ≤ n) (h2 : n < 11113704424184) :
    Accepts Params.first.row ((11113704424183 : ℕ) : Fp) (((11113704424183 : ℕ) : Fp) - (n : Fp)) := by
  have c (a b : ℕ) (h : b ≤ a) (h' : a < 16476570255361) : ((a : Fp) - (b : Fp)).val = a - b := by
    rw [← Nat.cast_sub h, ZMod.val_natCast_of_lt (by unfold Moulin.P; omega)]
  unfold Accepts Admitted
  dsimp only
  rw [c _ n (by omega) (by omega)]
  have m : min (2 ^ 37 * ((11113704424183 - n) / 2 ^ 37) + 2 ^ 37) Moulin.P = 2 ^ 37 * ((11113704424183 - n) / 2 ^ 37) + 2 ^ 37 :=
    min_eq_left (by unfold Moulin.P; omega)
  rw [m, c _ _ (by omega) (by omega), c _ _ (by omega) (by omega)]
  simp only [Params.row]
  omega
theorem tight : Tight := by
  refine ⟨((11113704424183 : ℕ) : Fp), ?_⟩
  have d := density_ge _ rfl
  rw [publicChance]
  have eN : 6 * source18.variance = 2863850251200 := by norm_num [source18]
  rw [eN] at d ⊢
  have s := (geometric (N := 2863850251200) (by norm_num) 1080660820728 11113704424184 (by norm_num)).trans
    (Acceptance.sum_cast_le (Ico 1080660820728 11113704424184)
    (univ.filter fun y : Fp => Accepts Params.first.row ((11113704424183 : ℕ) : Fp) (((11113704424183 : ℕ) : Fp) - y))
    (fun n => Real.exp (-(n : ℝ) / 2863850251200)) (fun _ => (Real.exp_pos _).le)
    (fun n hn => (mem_Ico.1 hn).2.trans (by unfold Moulin.P; norm_num))
    fun n hn => mem_filter.2 ⟨mem_univ _, admits_at (mem_Ico.1 hn).1 (mem_Ico.1 hn).2⟩)
  have l : 0.685 ≤ Real.exp (-((1080660820728 : ℕ) : ℝ) / 2863850251200) := by
    refine (Acceptance.exp_neg_ge (y := 0.3774) (by norm_num) (by norm_num) 1 (by norm_num) (by norm_num)).trans (Real.exp_le_exp.2 ?_)
    norm_num
  have u : Real.exp (-((11113704424184 : ℕ) : ℝ) / 2863850251200) ≤ 0.021 := by
    rw [neg_div]
    refine Acceptance.exp_neg_le (y := 3.88) (by norm_num) ?_ (by simp only [sum_range_succ, Nat.factorial]; norm_num) (by norm_num)
    norm_num
  generalize @MoulinTracked.Signer.density MoulinTracked.Signer.lines18 = δ at *
  have d0 : 0 ≤ δ := by linarith
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (sub_le_sub l u) (by norm_num)).trans s) d0)
  linarith
end BlockSigner.Witness
