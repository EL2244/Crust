import QuantumEngine.PermutationFirstBound
/-! The bound on the collapsing gap, Theorem M(b). -/
open scoped InnerProductSpace
open LinearMap hiding range mem_range
open Finset hiding dens
open QuantumRewinding
noncomputable section
namespace QueryEngine.IdealPermModel

open Classical Matrix
attribute [local irreducible] del nu V prob Run.mat
variable {W X : Type} [Fintype W] [Fintype X] [DecidableEq X]
/-- Take the state f σ, measure sel σ, run 𝒯: the chance of acc. -/
def after (f : Equiv.Perm X → W → ℂ) (𝒯 : Run W X) (acc : W → Prop) {ι : Type} [Fintype ι] (sel : Equiv.Perm X → W → ι) : ℝ :=
  ∑ j, prob (fun σ => 𝒯.mat σ 𝒯.q *ᵥ fun w => if sel σ w = j then f σ w else 0) acc
theorem Th_parts {ι : Type} [Fintype ι] (sel : W → ι) (Ψ : Reg W (H X)) : ∑ j, ‖Eng.Th (sel · = j) Ψ‖ ^ 2 = ‖Ψ‖ ^ 2 := by
  simp only [reg_norm (ι := W), Eng.Th, blk_ap, amp_ap]
  rw [sum_comm]
  exact sum_congr rfl fun w _ => by rw [sum_eq_single (sel w) (fun j _ n => by simp [n.symm]) (by simp)]; simp
theorem Th_amp (K : H X →ₗ[ℂ] H X) (p : W → Prop) : Commute (amp K) (Eng.Th p) := by
  ext1 Ψ; ext1 w; by_cases c : p w <;> simp [Eng.Th, c]
theorem amp_proj {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {I : E →ₗ[ℂ] E} (p : Proj I) : Proj (amp I : Reg W E →ₗ[ℂ] _) := blk_proj (X := fun _ => I) fun _ => p
theorem step_blk {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    {I : E →ₗ[ℂ] E} {A A0 : W → E →ₗ[ℂ] E} {r : ℝ} (r0 : 0 ≤ r) (h : ∀ w, Step I (A w) (A0 w) r) :
    Step (amp I) (blk A) (blk A0) r :=
  ⟨r0, blk_bd one_pos.le fun w => (h w).a, blk_bd one_pos.le fun w => (h w).a0, by
    ext1 Ψ; ext1 w; exact LinearMap.congr_fun (h w).c.eq _, by rw [amp_not]; exact blk_bd_form r0 fun w => (h w).out,
    by rw [amp_not]; exact blk_bd_form r0 fun w => (h w).back, by
      rw [show blk A - blk A0 = blk fun w => A w - A0 w by ext1 v; ext1 w; simp]; exact blk_bd_form (by positivity) fun w => (h w).stay⟩
theorem Val.after {j t : ℕ} {Φ : Reg W (H X)} {f : Equiv.Perm X → W → ℂ} (h : 2 * t + 1 < Fintype.card X) (a : Val j Φ f)
    (n : ‖amp (V univ univ) Φ‖ ≤ 1) (𝒯 : Run W X) (l : j + 𝒯.q ≤ t) (acc : W → Prop) {ι : Type} [Fintype ι] (sel : W → ι) :
    (0 ≤ after f 𝒯 acc (fun _ => sel) ∧ after f 𝒯 acc (fun _ => sel) ≤ 1) ∧
    ∑ i, ‖Eng.Th acc (prd (fun i => IdealPermModel.mx (𝒯.v i)) (𝒯.C j t) 𝒯.q (Eng.Th (sel · = i) Φ))‖ ^ 2
      ≤ after f 𝒯 acc (fun _ => sel) + 2 * (𝒯.q * (2 * del (Fintype.card X) t)) ∧
    after f 𝒯 acc (fun _ => sel) ≤ ∑ i, ‖Eng.Th acc (prd (fun i => IdealPermModel.mx (𝒯.v i)) (𝒯.C j t) 𝒯.q (Eng.Th (sel · = i) Φ))‖ ^ 2
      + (2 * (𝒯.q * (2 * del (Fintype.card X) t)) + t / (Fintype.card X - 2 * t)) := by
  choose Ψ b c d using fun i => (a.cut (sel · = i)).run h 𝒯 𝒯.q l
  have v : ∑ i, ‖amp (V univ univ) (Eng.Th (sel · = i) Φ)‖ ^ 2 ≤ 1 := by
    simp only [fun i => show amp (V univ univ) (Eng.Th (sel · = i) Φ) = _ from LinearMap.congr_fun (Th_amp _ _).eq Φ,
      Module.End.mul_apply, Th_parts]
    exact pow_le_one₀ (norm_nonneg _) n
  have e : IdealPermModel.after f 𝒯 acc (fun _ => sel) = ∑ i, ‖amp (V univ univ) (Eng.Th acc (Ψ i))‖ ^ 2 := sum_congr rfl fun i _ => (b i).prob acc
  have η0 : 0 ≤ 𝒯.q * (2 * del (Fintype.card X) t) := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg two_pos.le (del0 _ _))
  have ε0 : (0 : ℝ) ≤ t / (Fintype.card X - 2 * t) :=
    div_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 (by exact_mod_cast (by omega : 2 * t ≤ Fintype.card X)))
  have pq := Eng.Th_proj (E := H X) acc
  have k := fun i => ((b i).cut acc).iso h l
  have s : ∀ {x y : ℝ}, 0 ≤ y → x ^ 2 ≤ y ^ 2 → x ≤ y := fun y0 k => (abs_le_of_sq_le_sq' k y0).2
  have k1 := fun i => (pq.le' _).trans ((s (norm_nonneg _) ((b i).iso h l).1).trans (c i))
  have k2 := fun i => (pq.le' _).trans ((prd_bd (fun i => mx_bd (𝒯.uv i)) (𝒯.C_bd j t) 𝒯.q _).trans ((one_mul _).trans_le
    (s (norm_nonneg _) ((a.cut (sel · = i)).iso h (by omega)).1)))
  have k3 := fun i => abs_le.1 (((congrArg _ (sq_sub_sq _ _)).trans (abs_mul _ _)).trans_le (mul_le_mul
    ((abs_of_nonneg (by positivity)).trans_le (add_le_add (k1 i) (k2 i))) ((abs_norm_sub_norm_le _ _).trans
      ((congrArg _ (map_sub _ _ _)).ge.trans ((pq.le' _).trans (d i)))) (abs_nonneg _) (by positivity)))
  rw [e]
  generalize 𝒯.q * (2 * del (Fintype.card X) t) = η at *
  refine ⟨⟨by positivity, le_trans (sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (le_trans ?_ (c i)) 2) v⟩,
    le_trans ?_ (add_le_add le_rfl (mul_le_of_le_one_right (by positivity) v)),
    le_trans ?_ (add_le_add le_rfl (mul_le_of_le_one_right (by positivity) v))⟩
  · rw [← Module.End.mul_apply, (Th_amp _ _).eq]; exact pq.le' _
  all_goals
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    linarith [(k i).1, (k i).2, (k3 i).1, (k3 i).2, mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (k1 i) 2) ε0]
theorem lab_parts {τ : Type} [Fintype τ] (L : Rc X → τ) (v : ℕ → Matrix W W ℂ) (A : ℕ → W → H X →ₗ[ℂ] H X)
    (c : ∀ x j w, Commute (pj fun D => L D = x) (A j w)) (acc : W → Prop) (n : ℕ) (y : Reg W (H X)) :
    ‖Eng.Th acc (prd (fun i => mx (v i)) (fun j => blk (A j)) n y)‖ ^ 2
      = ∑ x, ‖Eng.Th acc (prd (fun i => mx (v i)) (fun j => blk (A j)) n (amp (pj fun D => L D = x) y))‖ ^ 2 := by
  rw [reg_norm, sum_congr rfl fun w _ => (pj_parts L _).symm, sum_comm]
  refine sum_congr rfl fun x _ => ?_
  have k : Commute (amp (pj fun D => L D = x)) (prd (fun i => mx (v i)) (fun j => blk (A j)) n) :=
    prd_comm (fun i => mx_comm _ _) (fun j => by ext1 Ψ; ext1 w; exact LinearMap.congr_fun (c x j w).eq _) n
  rw [← Module.End.mul_apply _ (amp _), ← k.eq, Module.End.mul_apply, ← Module.End.mul_apply _ (amp _), ← (Th_amp _ acc).eq,
    Module.End.mul_apply, reg_norm (amp _ _)]
  simp only [amp_ap]
theorem arithB {a u ν η1 η2 γ ε x x' y y' z : ℝ} (a0 : 0 ≤ a) (u0 : 0 ≤ u) (ν0 : 0 ≤ ν) (y1 : 0 ≤ η1) (y2 : 0 ≤ η2) (y3 : 0 ≤ γ)
    (e1 : η1 + η2 + γ ≤ 0.8 * ν) (e2 : ε ≤ ν ^ 2 / 48) (sm : a ^ 2 + 6 * a * u + 3 * u ^ 2 + 7 * ν ≤ 1)
    (x1 : y ≤ x + 2 * η2 ∧ x ≤ y + (2 * η2 + ε)) (x2 : y' ≤ x' + 2 * η2 ∧ x' ≤ y' + (2 * η2 + ε))
    (g2 : -(2 * (u ^ 2 / 2 + γ + u * (a + (η1 + γ)))) ≤ y - z ∧
      y - z ≤ 2 * (u ^ 2 / 2 + γ + u * (a + (η1 + γ))) + (u + (a + (η1 + γ))) ^ 2)
    (g1 : -(2 * (u ^ 2 / 2 + γ + u * (a + (η1 + γ)))) ≤ y' - z ∧
      y' - z ≤ 2 * (u ^ 2 / 2 + γ + u * (a + (η1 + γ))) + (u + (a + (η1 + γ))) ^ 2) :
    |x - x'| ≤ a ^ 2 + 6 * a * u + 3 * u ^ 2 + 7 * ν := by
  have au := mul_nonneg a0 u0
  have z1 : 6 * u + 2 * a ≤ 3.5 := (abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg a]) (by norm_num)).2
  have z2 : ν ≤ 1 / 7 := by linarith [sq_nonneg a, sq_nonneg u]
  have z3 := mul_le_mul_of_nonneg_right z1 (add_nonneg y1 y3)
  have z4 := mul_le_mul_of_nonneg_right (show η1 + γ ≤ 1 / 7 by linarith) (add_nonneg y1 y3)
  have z5 := mul_le_mul_of_nonneg_right z2 ν0
  rw [abs_le]
  constructor <;> linarith [g1.1, g1.2, g2.1, g2.2, x1.1, x1.2, x2.1, x2.2]
set_option maxHeartbeats 800000 in
/-- The bound on the collapsing gap, with p_c or with 0.  After the first stage the registers hold true pairs Λ, among them a path for each digest; the tuple of inputs is a function sp of the paths. -/
theorem perm_second_bound {I Dg Tup : Type} [Fintype Dg] [Fintype Tup] {S : Spg X I Dg} {p pc pc' : ℝ} (fl : S.Flat p pc)
    (c : pc' = pc ∨ pc' = 0 ∧ S.ℓ ≤ 1 ∧ pc ≤ p) (𝒮 𝒯 : Run W X) {t k : ℕ} (e : t = 𝒮.q + 𝒯.q) (t1 : 1 ≤ t) (k1 : 1 ≤ k)
    (ht : 4096 * t ≤ Fintype.card X) {i : W → ℂ} (hi : ∑ w, ‖i w‖ ^ 2 = 1) {Λ : W → Rc X} (hΛ : ∀ w, (Λ w).card ≤ t)
    (dg : W → Fin k → Dg) (pth : W → Fin k → List (X × X)) (sp : (Fin k → List (X × X)) → Tup)
    (hold : ∀ σ w, (𝒮.mat σ 𝒮.q *ᵥ i) w ≠ 0 →
      (∀ e ∈ Λ w, σ e.1 = e.2) ∧ ∀ l, S.Path (Λ w) (pth w l) ∧ S.cut (S.en (pth w l)) = dg w l)
    (acc : W → Prop) {a u : ℝ} (ha : a = √(1.34 * (𝒮.q + 1) ^ 3 * (p + pc')))
    (hu : u = 1.733 * ∑ j ∈ range (𝒯.q + 1), √(k * p + (𝒮.q + j + 1 : ℕ) * pc')) :
    |after (fun σ => 𝒮.mat σ 𝒮.q *ᵥ i) 𝒯 acc (fun _ => dg) - after (fun σ => 𝒮.mat σ 𝒮.q *ᵥ i) 𝒯 acc fun _ w => (dg w, sp (pth w))|
      ≤ a ^ 2 + 6 * a * u + 3 * u ^ 2 + 7 * nu (Fintype.card X) t := by
  have h : 2 * t + 1 < Fintype.card X := by omega
  obtain ⟨Φ, v, n, b, d⟩ := stage1 fl c t1 ht 𝒮 (by omega) hi hΛ fun σ w z => (hold σ w z).1
  obtain ⟨e1, -, e3⟩ := err_le t1 ht
  have x1 := v.after h n 𝒯 e.ge acc dg
  have x2 := v.after h n 𝒯 e.ge acc fun w => (dg w, sp (pth w))
  have d0 := del0 (Fintype.card X) t
  have p0 := fl.p0
  have c0 : 0 ≤ pc' := by have := fl.c0; rcases c with rfl | ⟨rfl, -⟩ <;> positivity
  have a0 : 0 ≤ a := ha ▸ Real.sqrt_nonneg _
  have u0 : 0 ≤ u := by rw [hu]; positivity
  have ν0 : 0 ≤ nu (Fintype.card X) t := by unfold nu; positivity
  refine (le_total 1 _).elim (le_trans (abs_le.2 ⟨by linarith only [x1.1.1, x2.1.2], by linarith only [x1.1.2, x2.1.1]⟩)) fun sm => ?_
  have u1 : u ≤ 1 := (abs_le_of_sq_le_sq' (by linarith only [sm, sq_nonneg a, sq_nonneg u, mul_nonneg a0 u0, ν0]) one_pos.le).2
  have y1 : 0 ≤ 𝒮.q * (2 * del (Fintype.card X) t) := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg two_pos.le d0)
  have y3 := mul_nonneg (Real.sqrt_nonneg t) (add_nonneg d0 (Real.sqrt_nonneg (2 / (Fintype.card X - t))))
  have pa : ∀ w D, Φ w D ≠ 0 → ∀ l, S.Path (Λ w) (pth w l) ∧ S.cut (S.en (pth w l)) = dg w l := fun w D z => by
    have := (iso (t := t) rfl (by rw [card_univ]; omega) _ (by omega) _ (v.on w) (v.nul w)).1
    rw [V_norm] at this
    obtain ⟨σ, -, y⟩ := exists_ne_zero_of_sum_ne_zero (this.trans_lt' (pow_pos (norm_pos_iff.2 fun k => z (by rw [k]; rfl)) 2)).ne'
    exact (hold σ w fun k => y (by rw [v.rep, k]; simp)).2
  choose A0 s1 s2 using fun (d : Fin k → Dg) j w => show ∃ A0, (∀ G : _ → Prop, Commute (pj fun D => G (S.Ty d D)) A0) ∧
      Step (pj fun D => S.Uq d (S.Ty d D)) (if ∀ y, 𝒯.ph j w y = 1 then 1 else Ob (𝒯.inv j w) (𝒯.ad j w) (𝒯.ph j w)
        (min (𝒮.q + j + 1) t)) A0 √(3.003 * (k * p + (min (𝒮.q + j + 1) t : ℕ) * pc')) by
    split_ifs with z
    · refine ⟨1, fun _ => Commute.one_right _, Real.sqrt_nonneg _, proj_bd Proj.one, proj_bd Proj.one, Commute.one_right _,
        fun x => ?_, fun x => ?_, fun x => ?_⟩ <;> simp [(pj_proj _).ap] <;> positivity
    · exact ty_call _ (fun y => (𝒯.sg j w y).le) ((𝒯.bal j w).resolve_left z) (by omega) fl c (by omega) k1 d _
  have rl : ∀ j m : ℕ, j ≤ m → √(3.003 * (k * p + j * pc')) ≤ 1.733 * √(k * p + m * pc') := fun j m l =>
    Real.sqrt_le_iff.2 ⟨by positivity, by rw [mul_pow, Real.sq_sqrt (by positivity)]; gcongr; norm_num⟩
  have ver := fun d => @verdict' _ _ _ _ _ (𝒯.C 𝒮.q t) _ _ _ _ (fun i => mx_bd (𝒯.uv i))
    (amp_proj (pj_proj fun D => S.Uq d (S.Ty d D))) (fun i => mx_comm _ _)
    (fun j => step_blk (Real.sqrt_nonneg _) (s2 d j)) (Eng.Th_proj acc) (Th_amp _ _) 𝒯.q _ u (by positivity)
    (fun j _ => rl _ (𝒮.q + 𝒯.q + 1) (by omega)) (by
      rw [hu, sum_range_succ, mul_add, mul_sum]
      exact add_le_add (sum_le_sum fun j _ => rl _ _ (by omega)) le_rfl) u1
  obtain ⟨G, hG⟩ : ∃ G : W → Rc X → Prop, ∀ w D, G w D ↔ Λ w ⊆ D ∧ S.Uq (dg w) (S.Ty (dg w) D) := ⟨_, fun _ _ => Iff.rfl⟩
  have mem : ∀ w D, Φ w D ≠ 0 → Λ w ⊆ D → ∀ l, pth w l ∈ S.Ty (dg w) D := fun w D z s l =>
    ⟨⟨(pa w D z l).1.1.mono s, (pa w D z l).1.2⟩, l, (pa w D z l).2⟩
  have b1 : ‖blk (fun w => pj fun D => ¬ G w D) Φ‖ ^ 2 ≤ (a + (𝒮.q * (2 * del (Fintype.card X) t)
      + √t * (del (Fintype.card X) t + √(2 / (Fintype.card X - t))))) ^ 2 := by
    refine le_trans ?_ ((pow_add_pow_le (norm_nonneg _) (norm_nonneg _) two_ne_zero).trans (pow_le_pow_left₀ (by positivity)
      ((add_le_add b d).trans (by rw [← ha]; linarith only [a0])) 2))
    simp only [reg_norm (ι := W), ← sum_add_distrib, blk_ap, amp_ap]
    refine sum_le_sum fun w _ => ?_
    rw [pj_supp (q := fun D => ¬ G w D ∧ Φ w D ≠ 0) fun D z => (and_iff_left z).symm]
    refine pj_le_or (fun D z => (Classical.em _).imp_left fun s => by_contra fun nb => z.1 ((hG w D).2 ⟨s, fun l =>
      ⟨pth w l, fun l' => ⟨fun y => by_contra fun ne => nb ⟨_, _, ne, Or.inl ⟨y.1.1, (mem w D z.2 s l).1,
        y.2.trans (pa w D z.2 l).2.symm⟩⟩, fun y => y ▸ ⟨mem w D z.2 s l, (pa w D z.2 l).2⟩⟩⟩⟩)) _
  have run := fun (ι : Type) [Fintype ι] (sel : W → ι) (dd : ι → Fin k → Dg) (hd : ∀ w, dd (sel w) = dg w) =>
    fam (c := u ^ 2 / 2) _ _ _ _ (div_nonneg (sq_nonneg u) two_pos.le) u0 (add_nonneg a0 (add_nonneg y1 y3)) y3
      ((Th_parts sel _).trans_le (((blk_proj fun w => pj_proj (G w)).le Φ).trans ((v.iso h (by omega)).1.trans
        (pow_le_one₀ (norm_nonneg _) n)))) ((Th_parts sel _).trans_le b1)
      (le_trans (sum_le_sum fun j _ => by
        simp only [reg_norm (ι := W), Eng.Th, blk_ap, amp_ap]
        refine sum_le_sum fun w _ => ?_
        split_ifs with z
        · rw [Module.End.one_apply, ← Module.End.mul_apply, pj_mul]
          exact (pj_proj _).le_of (pj_proj _) (pj_mul_of' fun D y s => y.2 ((hG w D).2 ⟨s, by rw [← hd, z]; exact y.1⟩)) _
        · simp) ((Th_parts sel _).trans_le (pow_le_pow_left₀ (norm_nonneg _) d 2)))
      fun j => ver (dd j) (g := Eng.Th (sel · = j) (blk (fun w => pj (G w)) Φ)) (by
        ext1 w; simp only [Eng.Th, blk_ap, amp_ap]; split_ifs with z
        · exact pj_fix_iff.2 fun D y => by rw [← z, hd]; exact ((hG w D).1 (pj_nz y).1).2
        · simp) (Eng.Th (sel · = j) (blk (fun w => pj fun D => ¬ G w D) Φ))
  have sp' : blk (fun w => pj (G w)) Φ + blk (fun w => pj fun D => ¬ G w D) Φ = Φ := by ext1 w; simp [pj_not]
  have g2 := run _ dg (fun d => d) fun _ => rfl
  have g1 := run _ (fun w => (dg w, sp (pth w))) Prod.fst fun _ => rfl
  clear run ver
  simp only [← map_add, sp', sum_sub_distrib] at g1 g2
  have q : ∑ d, ‖Eng.Th acc (prd (fun i => mx (𝒯.v i)) (fun j => blk (A0 d j)) 𝒯.q (Eng.Th (dg · = d) (blk (fun w => pj (G w)) Φ)))‖ ^ 2
      = ∑ j : (Fin k → Dg) × Tup, ‖Eng.Th acc (prd (fun i => mx (𝒯.v i)) (fun l => blk (A0 j.1 l)) 𝒯.q
        (Eng.Th (fun w => (dg w, sp (pth w)) = j) (blk (fun w => pj (G w)) Φ)))‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun d _ => ?_
    obtain ⟨L, hL⟩ : ∃ L : Set (List (X × X)) → Tup, ∀ T (z : Fin k → List (X × X)), S.Uq d T →
        (∀ l, z l ∈ T ∧ S.cut (S.en (z l)) = d l) → L T = sp z :=
      ⟨fun T => sp fun l => epsilon fun y => y ∈ T ∧ S.cut (S.en y) = d l, fun T z y m => congrArg sp (funext fun l =>
        (((y l).choose_spec _).1 (epsilon_spec (p := fun y => y ∈ T ∧ S.cut (S.en y) = d l) ⟨_, m l⟩)).trans
          (((y l).choose_spec _).1 (m l)).symm)⟩
    refine (lab_parts (fun D => L (S.Ty d D)) _ _ (fun x j w => s1 d j w (L · = x)) _ _ _).trans (sum_congr rfl fun x _ => ?_)
    rw [show amp (pj fun D => L (S.Ty d D) = x) (Eng.Th (dg · = d) (blk (fun w => pj (G w)) Φ))
      = Eng.Th (fun w => (dg w, sp (pth w)) = (d, x)) (blk (fun w => pj (G w)) Φ) from ?_]
    ext w D
    by_cases z : dg w = d ∧ G w D ∧ Φ w D ≠ 0
    · obtain ⟨rfl, z1, z2⟩ := z
      have := hL _ _ ((hG w D).1 z1).2 fun l => ⟨mem w D z2 ((hG w D).1 z1).1 l, (pa w D z2 l).2⟩
      by_cases y : sp (pth w) = x <;> simp [Eng.Th, pj_ap, this, y]
    · by_cases z1 : dg w = d <;> by_cases z2 : G w D <;> by_cases y : sp (pth w) = x <;> simp [Eng.Th, pj_ap, z1, z2, y] at z ⊢ <;> simp [z]
  rw [q] at g2
  rw [show (t : ℝ) * (2 * del (Fintype.card X) t) = 𝒮.q * (2 * del (Fintype.card X) t) + 𝒯.q * (2 * del (Fintype.card X) t) by
    rw [← add_mul, ← Nat.cast_add, ← e]] at e1
  exact arithB a0 u0 ν0 y1 (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg two_pos.le d0)) y3 e1 e3 sm x1.2 x2.2 g2 g1

end QueryEngine.IdealPermModel
