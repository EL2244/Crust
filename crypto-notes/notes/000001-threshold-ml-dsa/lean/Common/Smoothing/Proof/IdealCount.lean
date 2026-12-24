import Common.Smoothing.Proof.Lift
import Common.Smoothing.Proof.Subspace
import Common.Smoothing.Proof.Slots
/-! # Gaussian sums over ideals: counting bounds -/
namespace Common.Smoothing
open Real Finset Matrix

theorem mem_flt {α : Type*} [Fintype α] {p : α → Prop} {inst : DecidablePred p} {x : α} :
    x ∈ @Finset.filter α p inst univ ↔ p x := by simp

theorem single_le_flt {α : Type*} [Fintype α] (p : α → Prop) {inst : DecidablePred p} (f : α → ℝ)
    (hf : ∀ x, 0 ≤ f x) (a : α) (ha : p a) : f a ≤ ∑ x ∈ @Finset.filter α p inst univ, f x :=
  Finset.single_le_sum (fun x _ => hf x) (mem_flt.2 ha)

theorem sum_flt_le {α β : Type*} [Fintype α] [Fintype β] (P : α → Prop) {i1 : DecidablePred P}
    (P' : β → Prop) {i2 : DecidablePred P'} (m : α → β) (f : α → ℝ) (g : β → ℝ)
    (hinj : ∀ x y, P x → P y → m x = m y → x = y) (hP : ∀ x, P x → P' (m x))
    (hg : ∀ y, 0 ≤ g y) (hf : ∀ x, P x → f x ≤ g (m x)) :
    ∑ x ∈ @Finset.filter α P i1 univ, f x ≤ ∑ y ∈ @Finset.filter β P' i2 univ, g y := by
  classical
  have hi : Set.InjOn m (@Finset.filter α P i1 univ : Finset α) := fun x hx y hy h =>
    hinj x y (mem_flt.1 (Finset.mem_coe.1 hx)) (mem_flt.1 (Finset.mem_coe.1 hy)) h
  refine (Finset.sum_le_sum fun x hx => hf x (mem_flt.1 hx)).trans ?_
  rw [← Finset.sum_image (f := g) hi]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun y _ _ => hg y
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
  exact mem_flt.2 (hP x (mem_flt.1 hx))

theorem sum_flt_le_univ {α β : Type*} [Fintype α] [Fintype β] (P : α → Prop)
    {i1 : DecidablePred P} (m : α → β) (f : α → ℝ) (g : β → ℝ)
    (hinj : ∀ x y, P x → P y → m x = m y → x = y)
    (hg : ∀ y, 0 ≤ g y) (hf : ∀ x, P x → f x ≤ g (m x)) :
    ∑ x ∈ @Finset.filter α P i1 univ, f x ≤ ∑ y, g y := by
  have := sum_flt_le P (i1 := i1) (fun _ : β => True) (i2 := fun _ => inferInstance) m f g hinj
    (fun _ _ => trivial) hg hf
  simpa using this

open Classical in
theorem sum_flt_fibers {α γ : Type*} [Fintype α] [Fintype γ] (P : α → Prop) {i1 : DecidablePred P}
    (h : α → γ) (f : α → ℝ) (B : ℝ)
    (hB : ∀ t, ∑ x ∈ univ.filter (fun x => P x ∧ h x = t), f x ≤ B) :
    ∑ x ∈ @Finset.filter α P i1 univ, f x ≤ Fintype.card γ * B := by
  rw [← Finset.sum_fiberwise _ h]
  refine le_trans (Finset.sum_le_sum fun t _ => ?_ : _ ≤ ∑ _t : γ, B) ?_
  · rw [Finset.filter_filter]; convert hB t
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem sum_pi_prod {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β] (f : β → ℝ) :
    ∑ y : ι → β, ∏ i, f (y i) = (∑ t, f t) ^ Fintype.card ι := by
  have := Finset.prod_univ_sum (fun _ : ι => (univ : Finset β)) (fun _ t => f t)
  rw [Fintype.piFinset_univ] at this
  rw [← this, Finset.prod_const, Finset.card_univ]

open Classical in
theorem SJ_eq (f : Fq → ℝ) (J : Finset (Fin 256)) :
    SJ f J = ∑ x ∈ univ.filter (fun x : Rq => x ∈ IJ J), ∏ i, f (x i) := by
  unfold SJ subSum
  simp only [Pi.zero_apply, add_zero]

theorem one_le_SJ' {u : ℝ} (hu : 0 < u) (J : Finset (Fin 256)) : 1 ≤ SJ (th u) J := by
  rw [SJ_eq]
  refine le_trans ?_ (single_le_flt (fun x : Rq => x ∈ IJ J) (fun x : Rq => ∏ i, th u (x i))
    (fun x => Finset.prod_nonneg fun i _ => th_nonneg u (x i)) 0 (IJ J).zero_mem)
  simp only [Pi.zero_apply, Finset.prod_const]
  exact one_le_pow₀ (one_le_th_zero hu)

theorem SJ_mono' {u u' : ℝ} (hu : 0 < u) (h : u ≤ u') (J : Finset (Fin 256)) :
    SJ (th u) J ≤ SJ (th u') J := by
  rw [SJ_eq, SJ_eq]
  exact Finset.sum_le_sum fun x _ =>
    Finset.prod_le_prod₀ (fun i _ => th_nonneg u (x i)) fun i _ => th_mono hu h (x i)

/-- The top-coefficient argument: an element of I_J is fixed by its coefficients at positions ≥ #J. -/
theorem eq_zero_of_top (J : Finset (Fin 256)) (d : Rq) (hd : d ∈ IJ J)
    (h0 : ∀ i : Fin 256, #J ≤ (i : ℕ) → d i = 0) : d = 0 := by
  classical
  have hp : toPoly d = 0 := by
    apply Polynomial.eq_zero_of_degree_lt_of_eval_finset_eq_zero (J.image root)
    · rw [Finset.card_image_of_injective _ root_injective, Polynomial.degree_lt_iff_coeff_zero]
      intro m hm
      by_cases hlt : m < 256
      · have := coeff_toPoly d ⟨m, hlt⟩
        rw [this]; exact h0 ⟨m, hlt⟩ hm
      · simp only [toPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow]
        refine Finset.sum_eq_zero fun i _ => ?_
        have := i.2
        rw [if_neg (by omega), mul_zero]
    · intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
      have := hd j hj
      simpa [toPoly, Polynomial.eval_finsetSum] using this
  funext i
  rw [← coeff_toPoly d i, hp]; simp

theorem card_low (j : ℕ) (hj : j ≤ 256) :
    #(univ.filter (fun i : Fin 256 => ¬ j ≤ (i : ℕ))) = j := by
  have : univ.filter (fun i : Fin 256 => ¬ j ≤ (i : ℕ)) =
      univ.filter (fun i : Fin 256 => (i : ℕ) < j) := by
    ext i; simp
  rw [this, Fin.card_filter_val_lt]
  omega

theorem card_high (j : ℕ) (hj : j ≤ 256) :
    Fintype.card {i : Fin 256 // j ≤ (i : ℕ)} = 256 - j := by
  rw [Fintype.card_subtype]
  have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin 256)))
    (fun i : Fin 256 => j ≤ (i : ℕ))
  rw [card_low j hj, Finset.card_univ, Fintype.card_fin] at h
  omega

/-- The bound by counting free coefficients. -/
theorem SJ_le_i' {u : ℝ} (hu : 0 < u) (J : Finset (Fin 256)) :
    SJ (th u) J ≤ theta u 0 ^ (256 - #J) * th u 0 ^ #J := by
  classical
  have hJ : #J ≤ 256 := by simpa using Finset.card_le_univ J
  rw [SJ_eq]
  let p : Rq → ({i : Fin 256 // #J ≤ (i : ℕ)} → Fq) := fun x i => x i.1
  let g : ({i : Fin 256 // #J ≤ (i : ℕ)} → Fq) → ℝ := fun y => ∏ i, th u (y i)
  have hg : ∀ y, 0 ≤ g y := fun y => Finset.prod_nonneg fun i _ => th_nonneg u _
  have hinj : ∀ x y : Rq, x ∈ IJ J → y ∈ IJ J → p x = p y → x = y := by
    intro x y hx' hy' hxy
    have := eq_zero_of_top J (x - y) ((IJ J).sub_mem hx' hy') fun i hi => by
      have h3 : x i = y i := congrFun hxy ⟨i, hi⟩
      rw [Pi.sub_apply, h3, sub_self]
    exact sub_eq_zero.1 this
  have hterm : ∀ x : Rq, ∏ i, th u (x i) ≤ g (p x) * th u 0 ^ #J := by
    intro x
    rw [← Finset.prod_filter_mul_prod_filter_not univ (fun i : Fin 256 => #J ≤ (i : ℕ))]
    have e1 : ∏ i ∈ univ.filter (fun i : Fin 256 => #J ≤ (i : ℕ)), th u (x i) = g (p x) :=
      Finset.prod_subtype (p := fun i : Fin 256 => #J ≤ (i : ℕ)) _ (by simp) (fun i => th u (x i))
    rw [e1]
    refine mul_le_mul_of_nonneg_left ?_ (hg _)
    calc ∏ i ∈ univ.filter (fun i : Fin 256 => ¬ #J ≤ (i : ℕ)), th u (x i)
        ≤ ∏ _i ∈ univ.filter (fun i : Fin 256 => ¬ #J ≤ (i : ℕ)), th u 0 :=
          Finset.prod_le_prod₀ (fun i _ => th_nonneg u _) fun i _ => th_le_th_zero hu _
      _ = th u 0 ^ #J := by rw [Finset.prod_const, card_low _ hJ]
  refine (sum_flt_le_univ (fun x : Rq => x ∈ IJ J) p _ (fun y => g y * th u 0 ^ #J) hinj
    (fun y => mul_nonneg (hg y) (pow_nonneg (th_nonneg u 0) _)) (fun x _ => hterm x)).trans ?_
  rw [← Finset.sum_mul]
  have h4 := sum_pi_prod (ι := {i : Fin 256 // #J ≤ (i : ℕ)}) (th u)
  rw [sum_th hu, card_high _ hJ] at h4
  exact le_of_eq (congrArg (· * th u 0 ^ #J) h4)

theorem slots_sub_smul (x e : Rq) (t : Fq) (j : Fin 256) :
    slots (x - t • e) j = slots x j - t * slots e j := by
  simp only [slots, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib,
    Finset.mul_sum, mul_assoc]

/-- One slot fewer costs at most the factor `q`. -/
theorem SJ_le_iii' {u : ℝ} (hu : 0 < u) (J : Finset (Fin 256)) (a : Fin 256) :
    SJ (th u) J ≤ q * SJ (th u) (insert a J) := by
  classical
  by_cases ha : a ∈ J
  · rw [Finset.insert_eq_of_mem ha]
    have h1 := one_le_SJ' hu J
    have hq : (1 : ℝ) ≤ q := by norm_num [q]
    nlinarith
  obtain ⟨e, he⟩ := slots_bijective.2 (Pi.single a 1)
  rw [SJ_eq]
  have hc : (Fintype.card Fq : ℝ) = q := by rw [ZMod.card]
  rw [← hc]
  refine sum_flt_fibers (fun x : Rq => x ∈ IJ J) (fun x : Rq => slots x a) _ _ fun t => ?_
  refine le_trans ?_ (subSum_shift_le hu (IJ (insert a J)) (t • e))
  unfold subSum
  refine sum_flt_le (fun x : Rq => x ∈ IJ J ∧ slots x a = t) (fun x : Rq => x ∈ IJ (insert a J))
    (fun x : Rq => x - t • e) _ _ (fun x y _ _ h => sub_left_injective h) ?_
    (fun y => Finset.prod_nonneg fun i _ => th_nonneg u _) ?_
  · rintro x ⟨hx1, hx2⟩
    refine mem_IJ.2 fun j hj => ?_
    rw [slots_sub_smul, he]
    rcases Finset.mem_insert.1 hj with rfl | hj
    · rw [hx2, Pi.single_eq_same, mul_one, sub_self]
    · have hne : j ≠ a := fun h => ha (h ▸ hj)
      rw [mem_IJ.1 hx1 j hj, Pi.single_eq_of_ne hne, mul_zero, sub_zero]
  · intro x _
    refine le_of_eq (Finset.prod_congr rfl fun i _ => ?_)
    rw [Pi.sub_apply, sub_add_cancel]

end Common.Smoothing
