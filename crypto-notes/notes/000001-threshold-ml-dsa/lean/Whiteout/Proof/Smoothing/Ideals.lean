import Whiteout.Proof.Smoothing.Lift
import Whiteout.Proof.Smoothing.Slots
import Whiteout.Proof.Smoothing.Subspaces
/-! # Gaussian sums over ideals -/

namespace Whiteout.Smoothing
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
theorem SJ_eq (f : Base.Negacyclic.Fq → ℝ) (J : Finset (Fin 256)) :
    SJ f J = ∑ x ∈ univ.filter (fun x : Base.Negacyclic.Rq => x ∈ IJ J), ∏ i, f (x i) := by
  unfold SJ subSum
  simp only [Pi.zero_apply, add_zero]

theorem one_le_SJ' {u : ℝ} (hu : 0 < u) (J : Finset (Fin 256)) : 1 ≤ SJ (th u) J := by
  rw [SJ_eq]
  refine le_trans ?_ (single_le_flt (fun x : Base.Negacyclic.Rq => x ∈ IJ J) (fun x : Base.Negacyclic.Rq => ∏ i, th u (x i))
    (fun x => Finset.prod_nonneg fun i _ => th_nonneg u (x i)) 0 (IJ J).zero_mem)
  simp only [Pi.zero_apply, Finset.prod_const]
  exact one_le_pow₀ (one_le_th_zero hu)

theorem SJ_mono' {u u' : ℝ} (hu : 0 < u) (h : u ≤ u') (J : Finset (Fin 256)) :
    SJ (th u) J ≤ SJ (th u') J := by
  rw [SJ_eq, SJ_eq]
  exact Finset.sum_le_sum fun x _ =>
    Finset.prod_le_prod₀ (fun i _ => th_nonneg u (x i)) fun i _ => th_mono hu h (x i)

theorem eq_zero_of_top (J : Finset (Fin 256)) (d : Base.Negacyclic.Rq) (hd : d ∈ IJ J)
    (h0 : ∀ i : Fin 256, #J ≤ (i : ℕ) → d i = 0) : d = 0 := by
  classical
  have hp : Base.Negacyclic.toPoly d = 0 := by
    apply Polynomial.eq_zero_of_degree_lt_of_eval_finset_eq_zero (J.image root)
    · rw [Finset.card_image_of_injective _ root_injective, Polynomial.degree_lt_iff_coeff_zero]
      intro m hm
      by_cases hlt : m < 256
      · have := Base.Negacyclic.coeff_toPoly d ⟨m, hlt⟩
        rw [this]; exact h0 ⟨m, hlt⟩ hm
      · simp only [Base.Negacyclic.toPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow]
        refine Finset.sum_eq_zero fun i _ => ?_
        have := i.2
        rw [if_neg (by omega), mul_zero]
    · intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
      have := hd j hj
      simpa [Base.Negacyclic.toPoly, Polynomial.eval_finsetSum] using this
  funext i
  rw [← Base.Negacyclic.coeff_toPoly d i, hp]; simp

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

theorem SJ_le_count' {u : ℝ} (hu : 0 < u) (J : Finset (Fin 256)) :
    SJ (th u) J ≤ Integers.theta u 0 ^ (256 - #J) * th u 0 ^ #J := by
  classical
  have hJ : #J ≤ 256 := by simpa using Finset.card_le_univ J
  rw [SJ_eq]
  let p : Base.Negacyclic.Rq → ({i : Fin 256 // #J ≤ (i : ℕ)} → Base.Negacyclic.Fq) := fun x i => x i.1
  let g : ({i : Fin 256 // #J ≤ (i : ℕ)} → Base.Negacyclic.Fq) → ℝ := fun y => ∏ i, th u (y i)
  have hg : ∀ y, 0 ≤ g y := fun y => Finset.prod_nonneg fun i _ => th_nonneg u _
  have hinj : ∀ x y : Base.Negacyclic.Rq, x ∈ IJ J → y ∈ IJ J → p x = p y → x = y := by
    intro x y hx' hy' hxy
    have := eq_zero_of_top J (x - y) ((IJ J).sub_mem hx' hy') fun i hi => by
      have h3 : x i = y i := congrFun hxy ⟨i, hi⟩
      rw [Pi.sub_apply, h3, sub_self]
    exact sub_eq_zero.1 this
  have hterm : ∀ x : Base.Negacyclic.Rq, ∏ i, th u (x i) ≤ g (p x) * th u 0 ^ #J := by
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
  refine (sum_flt_le_univ (fun x : Base.Negacyclic.Rq => x ∈ IJ J) p _ (fun y => g y * th u 0 ^ #J) hinj
    (fun y => mul_nonneg (hg y) (pow_nonneg (th_nonneg u 0) _)) (fun x _ => hterm x)).trans ?_
  rw [← Finset.sum_mul]
  have h4 := sum_pi_prod (ι := {i : Fin 256 // #J ≤ (i : ℕ)}) (th u)
  rw [sum_th hu, card_high _ hJ] at h4
  exact le_of_eq (congrArg (· * th u 0 ^ #J) h4)

theorem slots_sub_smul (x e : Base.Negacyclic.Rq) (t : Base.Negacyclic.Fq) (j : Fin 256) :
    slots (x - t • e) j = slots x j - t * slots e j := by
  simp only [slots, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul, Finset.sum_sub_distrib,
    Finset.mul_sum, mul_assoc]

theorem SJ_le_slots' {u : ℝ} (hu : 0 < u) (J : Finset (Fin 256)) (a : Fin 256) :
    SJ (th u) J ≤ Base.Negacyclic.Q * SJ (th u) (insert a J) := by
  classical
  by_cases ha : a ∈ J
  · rw [Finset.insert_eq_of_mem ha]
    have h1 := one_le_SJ' hu J
    have hq : (1 : ℝ) ≤ Base.Negacyclic.Q := by norm_num [Base.Negacyclic.Q]
    nlinarith
  obtain ⟨e, he⟩ := slots_bijective.2 (Pi.single a 1)
  rw [SJ_eq]
  have hc : (Fintype.card Base.Negacyclic.Fq : ℝ) = Base.Negacyclic.Q := by rw [ZMod.card]
  rw [← hc]
  refine sum_flt_fibers (fun x : Base.Negacyclic.Rq => x ∈ IJ J) (fun x : Base.Negacyclic.Rq => slots x a) _ _ fun t => ?_
  refine le_trans ?_ (subSum_shift_le hu (IJ (insert a J)) (t • e))
  unfold subSum
  refine sum_flt_le (fun x : Base.Negacyclic.Rq => x ∈ IJ J ∧ slots x a = t) (fun x : Base.Negacyclic.Rq => x ∈ IJ (insert a J))
    (fun x : Base.Negacyclic.Rq => x - t • e) _ _ (fun x y _ _ h => sub_left_injective h) ?_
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

theorem lambda1' (J : Finset (Fin 256)) (x : Fin 256 → ℤ) (hx : x ≠ 0) (hJ : red x ∈ IJ J) :
    (Base.Negacyclic.Q : ℤ) ^ (2 * #J) ≤ (∑ i, x i ^ 2) ^ 256 := by
  have hs0 : 0 ≤ ∑ i, x i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hJle : #J ≤ 256 := by simpa using Finset.card_le_univ J
  rcases Nat.eq_zero_or_pos #J with h0 | hpos
  · rw [h0, mul_zero, pow_zero]
    apply one_le_pow₀
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    have hi' : x i ≠ 0 := hi
    have h1 : 0 < x i ^ 2 := by positivity
    have h2 : x i ^ 2 ≤ ∑ i, x i ^ 2 :=
      Finset.single_le_sum (f := fun i => x i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    omega
  · by_contra hlt
    obtain ⟨s, hs⟩ := Int.eq_ofNat_of_zero_le hs0
    rw [hs] at hlt
    have hlt' : s ^ 256 < Base.Negacyclic.Q ^ (2 * ((#J - 1) + 1)) := by
      rw [Nat.sub_add_cancel hpos]
      have := not_le.1 hlt
      exact_mod_cast this
    have h2 := Base.Negacyclic.rank_nega_ge x hx s (#J - 1) hs.le hlt'
    let e := J.equivFin.symm
    have h1 := Base.Negacyclic.slots_add_rank_le (j := #J) hJle (fun i => (x i : Base.Negacyclic.Fq))
      (fun i => root (e i)) (root_injective.comp (Subtype.val_injective.comp e.injective))
      (fun i => root_pow _) (fun i => hJ _ (e i).2)
    omega

theorem summable_gauss {u : ℝ} (hu : 0 < u) :
    Summable fun n : ℤ => exp (-(n : ℝ) ^ 2 / (2 * u)) := by
  simpa using Integers.summable_theta hu 0

open Classical in
theorem SJ_eq_tsum {u : ℝ} (hu : 0 < u) (J : Finset (Fin 256)) :
    SJ (th u) J = ∑' x : Fin 256 → ℤ,
      if red x ∈ IJ J then ∏ i, exp (-((x i : ℤ) : ℝ) ^ 2 / (2 * u)) else 0 := by
  have h := tsum_lift (ι := Fin 256) (g := fun _ n => exp (-(n : ℝ) ^ 2 / (2 * u)))
    (fun _ _ => (exp_pos _).le) (fun _ => summable_gauss hu) (fun y => y ∈ IJ J)
  rw [h]
  unfold SJ subSum
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : y ∈ IJ J
  · rw [if_pos hy, if_pos hy]
    refine Finset.prod_congr rfl fun i _ => ?_
    unfold th
    refine tsum_congr fun k => ?_
    simp
  · rw [if_neg hy, if_neg hy]

open Classical in
theorem summable_lift {u : ℝ} (hu : 0 < u) (J : Finset (Fin 256)) :
    Summable fun x : Fin 256 → ℤ =>
      if red x ∈ IJ J then ∏ i, exp (-((x i : ℤ) : ℝ) ^ 2 / (2 * u)) else 0 := by
  have hs := summable_pi_prod (ι := Fin 256) (g := fun _ n => exp (-(n : ℝ) ^ 2 / (2 * u)))
    (fun _ _ => (exp_pos _).le) (fun _ => summable_gauss hu)
  refine Summable.of_nonneg_of_le (fun x => ?_) (fun x => ?_) hs
  · split_ifs
    · exact Finset.prod_nonneg fun _ _ => (exp_pos _).le
    · exact le_rfl
  · split_ifs
    · exact le_rfl
    · exact Finset.prod_nonneg fun _ _ => (exp_pos _).le

theorem prod_gauss (u : ℝ) (x : Fin 256 → ℤ) :
    ∏ i, exp (-((x i : ℤ) : ℝ) ^ 2 / (2 * u)) = exp (-(∑ i, ((x i : ℤ) : ℝ) ^ 2) / (2 * u)) := by
  rw [← Real.exp_sum, ← Finset.sum_div, Finset.sum_neg_distrib]

theorem SJ_le_short' {u T r2 : ℝ} (hu : 0 < u) (hT : 1 ≤ T) (hr : 0 ≤ r2) (J : Finset (Fin 256))
    (hJ : r2 ^ 256 ≤ (Base.Negacyclic.Q : ℝ) ^ (2 * #J)) :
    SJ (th u) J - 1 ≤ T ^ 128 * exp (-(r2 * (1 - 1 / T) / (2 * u))) * SJ (th u) J := by
  classical
  have hT0 : 0 < T := by linarith
  have hTu : 0 < T * u := by positivity
  set K0 := exp (-(r2 * (1 - 1 / T) / (2 * u))) with hK0
  have hK0pos : 0 < K0 := exp_pos _
  have hone : Summable fun x : Fin 256 → ℤ => if x = 0 then (1 : ℝ) else 0 :=
    (hasSum_ite_eq (0 : Fin 256 → ℤ) (1 : ℝ)).summable
  have hterm : ∀ x : Fin 256 → ℤ,
      (if red x ∈ IJ J then ∏ i, exp (-((x i : ℤ) : ℝ) ^ 2 / (2 * u)) else 0) ≤
        (if x = 0 then (1 : ℝ) else 0) +
          K0 * (if red x ∈ IJ J then ∏ i, exp (-((x i : ℤ) : ℝ) ^ 2 / (2 * (T * u))) else 0) := by
    intro x
    by_cases hx : red x ∈ IJ J
    · rw [if_pos hx, if_pos hx, prod_gauss, prod_gauss]
      by_cases h0 : x = 0
      · subst h0
        simp only [Pi.zero_apply, Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, Finset.sum_const_zero, neg_zero, zero_div, exp_zero, if_true, mul_one]
        linarith
      · rw [if_neg h0, zero_add, hK0, ← exp_add]
        apply exp_le_exp.2
        set s : ℝ := ∑ i, ((x i : ℤ) : ℝ) ^ 2 with hs
        have hs0 : 0 ≤ s := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hl : (Base.Negacyclic.Q : ℝ) ^ (2 * #J) ≤ s ^ 256 := by
          have := lambda1' J x h0 hx
          rw [hs]
          exact_mod_cast this
        have hrs : r2 ≤ s := by
          by_contra hlt
          have := pow_lt_pow_left₀ (not_le.1 hlt) hs0 (n := 256) (by norm_num)
          linarith
        have hT1 : 0 ≤ 1 - 1 / T := by
          rw [sub_nonneg, div_le_one hT0]; exact hT
        have e1 : -(r2 * (1 - 1 / T) / (2 * u)) + -s / (2 * (T * u)) - -s / (2 * u)
            = (s - r2) * (1 - 1 / T) / (2 * u) := by
          field_simp
          ring
        have e2 : 0 ≤ (s - r2) * (1 - 1 / T) / (2 * u) :=
          div_nonneg (mul_nonneg (sub_nonneg.2 hrs) hT1) (by positivity)
        linarith
    · rw [if_neg hx, if_neg hx, mul_zero, add_zero]
      split_ifs <;> norm_num
  have h1 : SJ (th u) J ≤ 1 + K0 * SJ (th (T * u)) J := by
    rw [SJ_eq_tsum hu, SJ_eq_tsum hTu]
    have hsum := (summable_lift hu J).tsum_le_tsum hterm
      (hone.add ((summable_lift hTu J).mul_left K0))
    rw [hone.tsum_add ((summable_lift hTu J).mul_left K0), tsum_mul_left, tsum_ite_eq] at hsum
    convert hsum using 2
  have h2 : SJ (th (T * u)) J ≤ T ^ 128 * SJ (th u) J := by
    have := subSum_scale (ι := Fin 256) hu hT (IJ J)
    have e : √T ^ 256 = T ^ 128 := by
      rw [show √T ^ 256 = (√T ^ 2) ^ 128 by ring, Real.sq_sqrt hT0.le]
    rw [Fintype.card_fin, e] at this
    exact this
  have h3 := mul_le_mul_of_nonneg_left h2 hK0pos.le
  nlinarith [h3]
theorem one_le_SJ {u : ℝ} (hu : 0 < u) (J : Finset (Fin 256)) : 1 ≤ SJ (th u) J := one_le_SJ' hu J

theorem SJ_mono {u u' : ℝ} (hu : 0 < u) (h : u ≤ u') (J : Finset (Fin 256)) :
    SJ (th u) J ≤ SJ (th u') J := SJ_mono' hu h J

theorem SJ_le_count {u : ℝ} (hu : 0 < u) (J : Finset (Fin 256)) :
    SJ (th u) J ≤ Integers.theta u 0 ^ (256 - #J) * th u 0 ^ #J := SJ_le_count' hu J

theorem SJ_le_short {u T r2 : ℝ} (hu : 0 < u) (hT : 1 ≤ T) (hr : 0 ≤ r2) (J : Finset (Fin 256))
    (hJ : r2 ^ 256 ≤ (Base.Negacyclic.Q : ℝ) ^ (2 * #J)) :
    SJ (th u) J - 1 ≤ T ^ 128 * exp (-(r2 * (1 - 1 / T) / (2 * u))) * SJ (th u) J :=
  SJ_le_short' hu hT hr J hJ

theorem SJ_le_slots {u : ℝ} (hu : 0 < u) (J : Finset (Fin 256)) (a : Fin 256) :
    SJ (th u) J ≤ Base.Negacyclic.Q * SJ (th u) (insert a J) := SJ_le_slots' hu J a

end Whiteout.Smoothing
