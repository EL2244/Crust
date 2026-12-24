import Moulin.Proof.Engine.FactsStrand
noncomputable section
namespace Moulin.Engine
open Classical Finset
variable {ι : Type} {N M : ℕ} {x y z : O}

theorem co_onCo_of_zero {f : ℤ → ℤ} (hf : f 0 = 0) (x : O) (i : ℕ) : co (onCo f x) i = f (co x i) := by
  rw [co_onCo]
  split_ifs with h
  · rfl
  · rw [co_eq_zero x (not_lt.1 h), hf]
theorem cong_iff_smul (N : ℕ) (x y : O) : Cong N x y ↔ ∃ z : O, x - y = (N : ℤ) • z :=
  exists_congr fun z => by rw [zsmul_eq_mul, Int.cast_natCast]
theorem cong_iff (N : ℕ) (x y : O) : Cong N x y ↔ ∀ i, co x i ≡ co y i [ZMOD N] := by
  rw [cong_iff_smul]
  constructor
  · rintro ⟨z, h⟩ i
    exact (Int.modEq_iff_dvd.2 ⟨co z i, by rw [← co_sub, h, co_smul]⟩).symm
  · refine fun h => ⟨onCo (· / N) (x - y), ext_co fun i _ => ?_⟩
    rw [co_smul, co_onCo_of_zero (f := (· / (N : ℤ))) (Int.zero_ediv _), co_sub, Int.mul_ediv_cancel' (h i).symm.dvd]
theorem Cong.refl (N : ℕ) (x : O) : Cong N x x := ⟨0, by rw [sub_self, mul_zero]⟩
theorem Cong.symm (h : Cong N x y) : Cong N y x := dvd_sub_comm.1 h
theorem Cong.trans (h : Cong N x y) (h' : Cong N y z) : Cong N x z := by
  have := dvd_add h h'
  rwa [sub_add_sub_cancel] at this
theorem Cong.add {x' y' : O} (h : Cong N x y) (h' : Cong N x' y') : Cong N (x + x') (y + y') := by
  have := dvd_add h h'
  rwa [← add_sub_add_comm] at this
theorem Cong.neg (h : Cong N x y) : Cong N (-x) (-y) := by
  rw [Cong, neg_sub_neg]
  exact h.symm
theorem Cong.sub {x' y' : O} (h : Cong N x y) (h' : Cong N x' y') : Cong N (x - x') (y - y') := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact h.add h'.neg
theorem Cong.mul {x' y' : O} (h : Cong N x y) (h' : Cong N x' y') : Cong N (x * x') (y * y') := by
  rw [Cong, show x * x' - y * y' = (x - y) * x' + y * (x' - y') by ring]
  exact dvd_add (Dvd.dvd.mul_right h _) (Dvd.dvd.mul_left h' _)
theorem Cong.smul (a : ℤ) (h : Cong N x y) : Cong N (a • x) (a • y) := by
  rw [zsmul_eq_mul, zsmul_eq_mul]
  exact (Cong.refl N _).mul h
theorem cong_smul_of_modEq {a b : ℤ} (h : a ≡ b [ZMOD N]) (x : O) : Cong N (a • x) (b • x) :=
  (cong_iff _ _ _).2 fun i => by rw [co_smul, co_smul]; exact h.mul_right _
theorem Cong.sum (s : Finset ι) {f g : ι → O} (h : ∀ i ∈ s, Cong N (f i) (g i)) :
    Cong N (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  rw [Cong, ← sum_sub_distrib]
  exact dvd_sum h
theorem Cong.map (f : O → O) (hf : ∀ x y, f (x + y) = f x + f y) (h : Cong N x y) : Cong N (f x) (f y) := by
  obtain ⟨z, hz⟩ := (cong_iff_smul _ _ _).1 h
  refine (cong_iff_smul _ _ _).2 ⟨f z, ?_⟩
  have := congrArg (AddMonoidHom.mk' f hf) hz
  rwa [map_sub, map_zsmul] at this
theorem Cong.dot {x' y' : O} (h : Cong N x y) (h' : Cong N x' y') : Cong N (Engine.dot x x') (Engine.dot y y') :=
  (h.map (Engine.dot · x') fun _ _ => add_dot _ _ _).trans (h'.map (Engine.dot y) fun _ _ => dot_add _ _ _)
theorem Cong.of_dvd (hMN : M ∣ N) (h : Cong N x y) : Cong M x y := (Nat.cast_dvd_cast hMN).trans h
theorem Cong.cancel {a u : O} (hu : Cong N (a * u) 1) (h : Cong N (a * x) (a * y)) : Cong N x y := by
  rw [Cong, show x - y = (a * x - a * y) * u - (a * u - 1) * (x - y) by ring]
  exact dvd_sub (Dvd.dvd.mul_right h _) (Dvd.dvd.mul_right hu _)

theorem co_cen (N : ℕ) (x : O) (i : ℕ) : co (cen N x) i = (co x i : ZMod N).valMinAbs :=
  co_onCo_of_zero (f := fun c => (c : ZMod N).valMinAbs) (by rw [Int.cast_zero, ZMod.valMinAbs_zero]) x i
theorem co_pos_eq (N : ℕ) (x : O) (i : ℕ) : co (pos N x) i = co x i % N :=
  co_onCo_of_zero (f := (· % N)) (Int.zero_emod _) x i
theorem cong_cen (N : ℕ) (x : O) : Cong N (cen N x) x := (cong_iff _ _ _).2 fun i => by
  rw [← ZMod.intCast_eq_intCast_iff, co_cen, ZMod.coe_valMinAbs]
theorem cong_pos (N : ℕ) (x : O) : Cong N (pos N x) x := (cong_iff _ _ _).2 fun i => by
  rw [co_pos_eq]; exact Int.mod_modEq _ _
theorem cen_congr (h : Cong N x y) : cen N x = cen N y := ext_co fun i _ => by
  rw [co_cen, co_cen, (ZMod.intCast_eq_intCast_iff _ _ _).2 ((cong_iff _ _ _).1 h i)]
theorem pos_congr (h : Cong N x y) : pos N x = pos N y := ext_co fun i _ => by
  rw [co_pos_eq, co_pos_eq]; exact (cong_iff _ _ _).1 h i
theorem cen_eq_zero_iff : cen N x = 0 ↔ Cong N x 0 := by
  refine ⟨fun h => h ▸ (cong_cen N x).symm, fun h => (cen_congr h).trans (ext_co fun i _ => ?_)⟩
  rw [co_cen, co_zero, Int.cast_zero, ZMod.valMinAbs_zero]
theorem cen_self (h : 2 * size x < N) : cen N x = x := ext_co fun i _ => by
  have : NeZero N := ⟨by omega⟩
  have := natAbs_le_size x i
  rw [co_cen, ZMod.valMinAbs_spec, Set.mem_Ioc]
  exact ⟨rfl, by omega, by omega⟩
theorem size_cen (hN : 0 < N) (x : O) : 2 * size (cen N x) ≤ N := by
  have : NeZero N := ⟨hN.ne'⟩
  have : size (cen N x) ≤ N / 2 := size_le_iff.2 fun i => by rw [co_cen]; exact ZMod.natAbs_valMinAbs_le _
  omega
theorem natAbs_cen_le (h : Cong N x y) (i : ℕ) : (co (cen N x) i).natAbs ≤ (co y i).natAbs := by
  have hc := (cong_iff _ _ _).1 ((cong_cen N x).trans h) i
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [Nat.cast_zero, Int.ModEq, Int.emod_zero, Int.emod_zero] at hc
    rw [hc]
  · refine ZMod.natAbs_min_of_le_div_two N _ _ ((ZMod.intCast_eq_intCast_iff _ _ _).2 hc) ?_
    have := natAbs_le_size (cen N x) i
    have := size_cen hN x
    omega
theorem size_cen_le (h : Cong N x y) : size (cen N x) ≤ size y :=
  size_le_iff.2 fun i => (natAbs_cen_le h i).trans (natAbs_le_size y i)
theorem co_pos (hN : 0 < N) (x : O) {i : ℕ} (hi : i < 16384) : 0 ≤ co (pos N x) i ∧ co (pos N x) i < N := by
  have hN' : (0 : ℤ) < N := by exact_mod_cast hN
  rw [pos, co_onCo, if_pos hi]
  exact ⟨Int.emod_nonneg _ hN'.ne', Int.emod_lt_of_pos _ hN'⟩
theorem near_add (g y i : O) : near (g + i) (y + i) = near g y + i := by
  rw [near, near, add_sub_add_right_eq_sub, add_right_comm]
theorem near_congr (g : O) (h : Cong q x y) : near g x = near g y := by
  rw [near, near, cen_congr (h.sub (Cong.refl q g))]
theorem cong_near (g y : O) : Cong q (near g y) y := by
  have := (Cong.refl q g).add (cong_cen q (y - g))
  rwa [add_sub_cancel] at this
theorem size_near (g y : O) : 2 * size (near g y - g) ≤ q := by
  rw [near, add_sub_cancel_left]
  exact size_cen (by norm_num) _

theorem rnd_spec (a : ℤ) {b : ℤ} (hb : 0 < b) : -b ≤ 2 * (a - b * rnd a b) ∧ 2 * (a - b * rnd a b) < b := by
  have h2 : (0 : ℤ) < 2 * b := by omega
  have h := Int.mul_ediv_add_emod (2 * a + b) (2 * b)
  have h0 := Int.emod_nonneg (2 * a + b) h2.ne'
  have h1 := Int.emod_lt_of_pos (2 * a + b) h2
  rw [rnd]
  constructor <;> linarith
theorem rnd_add {b e : ℤ} (k : ℤ) (he : 2 * |e| < b) : rnd (b * k + e) b = k := by
  have h1 := le_abs_self e
  have h2 := neg_abs_le e
  have hb : 0 < b := by omega
  rw [rnd, show 2 * (b * k + e) + b = (2 * e + b) + k * (2 * b) by ring, Int.add_mul_ediv_right _ _ (by omega),
    Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]
theorem two_mul_size_le {b : ℤ} (h : ∀ i < 16384, -b ≤ 2 * co y i ∧ 2 * co y i ≤ b) : 2 * (size y : ℤ) ≤ b := by
  obtain ⟨i, hi, e⟩ := exists_size y
  have := h i hi
  omega
theorem rounded_add {b : ℤ} (k e : O) (he : 2 * (size e : ℤ) < b) : rounded b (b • k + e) = k := ext_co fun i hi => by
  have := natAbs_le_size e i
  rw [rounded, co_onCo, if_pos hi, co_add, co_smul]
  exact rnd_add _ (by rw [Int.abs_eq_natAbs]; omega)
theorem size_cut (k : ℕ) (x : O) : 2 * size (cut k x - pos QK x) ≤ 2 ^ k := by
  have h : 2 * (size (cut k x - pos QK x) : ℤ) ≤ 2 ^ k := two_mul_size_le fun i hi => by
    rw [co_sub, co_pos_eq, cut, co_onCo, if_pos hi]
    have := rnd_spec (co x i % QK) (pow_pos (two_pos : (0 : ℤ) < 2) k)
    constructor <;> linarith [this.1, this.2]
  exact_mod_cast h
theorem cut_congr (k : ℕ) (h : Cong QK x y) : cut k x = cut k y := ext_co fun i hi => by
  rw [cut, co_onCo, co_onCo, if_pos hi, if_pos hi, show co x i % QK = co y i % QK from (cong_iff _ _ _).1 h i]
theorem invQ_mul {a : ℤ} (h : IsCoprime a Q) : invQ a * a ≡ 1 [ZMOD Q] := by
  have : NeZero Q := ⟨by norm_num⟩
  rw [← ZMod.intCast_eq_intCast_iff, invQ, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_one]
  exact ZMod.coe_int_inv_mul_eq_one h
end Moulin.Engine
