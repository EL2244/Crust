import LowerBounds.Joint.Statement.Votes

/-! # Shamir shares, masks and blame -/

open Finset Matrix

set_option linter.unusedSectionVars false

namespace LowerBounds.Joint

variable {F M : Type*} [Field F] [AddCommGroup M] [Module F M]

theorem claimOpenCommitment : ClaimOpenCommitment := by
  intro R V W _ _ _ _ _ A L hL u y s
  rw [hL, add_sub_cancel_left, inv_smul_smul]

/-- The part of the shares above the constant, as an additive map of the coefficients. -/
def upper {ι : Type*} (d : ℕ) (x : ι → F) : (Fin d → M) →+ (ι → M) where
  toFun b i := ∑ k : Fin d, x i ^ (k.1 + 1) • b k
  map_zero' := by ext; simp
  map_add' b b' := by ext i; simp [smul_add, sum_add_distrib]

theorem upper_surj_fin {m d : ℕ} (hm : m ≤ d) (x : Fin m → F) (hx : Function.Injective x) (h0 : ∀ i, x i ≠ 0) :
    Function.Surjective (upper (M := M) d x) := by
  intro v
  set W : Matrix (Fin m) (Fin m) F := diagonal x * vandermonde x with hW
  have eW : ∀ i k, W i k = x i ^ (k.1 + 1) := fun i k => by simp [hW, vandermonde, pow_succ, mul_comm]
  have hu : IsUnit W.det := isUnit_iff_ne_zero.2 (by
    rw [hW, det_mul, det_diagonal]
    exact mul_ne_zero (prod_ne_zero_iff.2 fun i _ => h0 i) (det_vandermonde_ne_zero_iff.2 hx))
  let b' : Fin m → M := fun k => ∑ j, W⁻¹ k j • v j
  refine ⟨fun k => if hk : k.1 < m then b' ⟨k.1, hk⟩ else 0, ?_⟩
  ext i
  simp only [upper, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  set G : ℕ → M := fun n => x i ^ (n + 1) • (if hn : n < m then b' ⟨n, hn⟩ else 0)
  have e1 : ∑ k : Fin d, x i ^ (k.1 + 1) • (if hk : k.1 < m then b' ⟨k.1, hk⟩ else 0) =
      ∑ n ∈ range d, G n := Fin.sum_univ_eq_sum_range G _
  have e2 : ∑ n ∈ range d, G n = ∑ n ∈ range m, G n :=
    (sum_subset (range_subset_range.2 hm) fun n _ hn => by
      simp only [mem_range, not_lt] at hn; simp only [G]; rw [dif_neg (by omega), smul_zero]).symm
  have e3 : ∑ n ∈ range m, G n = ∑ k : Fin m, W i k • b' k := by
    rw [← Fin.sum_univ_eq_sum_range G]; refine sum_congr rfl fun k _ => ?_; simp only [G, dif_pos k.2, eW]
  rw [e1, e2, e3]
  simp only [b', smul_sum, smul_smul]
  rw [sum_comm]
  simp only [← sum_smul, ← Matrix.mul_apply, Matrix.mul_nonsing_inv W hu, one_apply, ite_smul, one_smul,
    zero_smul, sum_ite_eq, mem_univ, if_true]

theorem upper_surj {ι : Type*} [Fintype ι] {d : ℕ} (hd : Fintype.card ι ≤ d) (x : ι → F) (hx : Function.Injective x)
    (h0 : ∀ i, x i ≠ 0) : Function.Surjective (upper (M := M) d x) := by
  intro v
  let e := Fintype.equivFin ι
  obtain ⟨b, hb⟩ := upper_surj_fin (M := M) hd (x ∘ e.symm) (hx.comp e.symm.injective) (fun _ => h0 _) (v ∘ e.symm)
  exact ⟨b, funext fun i => by simpa [upper] using congrFun hb (e i)⟩

theorem claimShamirBlind : ClaimShamirBlind := by
  intro F M ι _ _ _ _ _ _ _ d x hx h0 hd a a'
  have uni : ∀ (a a' : M) (v v' : ι → M), #{b : Fin d → M | (fun i => share a b (x i)) = v} =
      #{b : Fin d → M | (fun i => share a' b (x i)) = v'} := fun a a' v v' => by
    have e : ∀ (a : M) (v : ι → M), #{b : Fin d → M | (fun i => share a b (x i)) = v} =
        #{b | upper d x b = v - fun _ => a} := fun a v => by
      congr 1; ext b; simp only [mem_filter, mem_univ, true_and]
      constructor
      · intro hb; rw [← hb]; ext i; simp [share, upper]
      · intro hb; ext i; have := congr_fun hb i; simp [upper] at this; simp [share, this]
    rw [e, e]
    exact AddMonoidHom.card_fiber_eq_of_mem_range (upper (M := M) d x) (upper_surj hd x hx h0 _)
      (upper_surj hd x hx h0 _)
  refine ⟨uni a a', fun R _ => ?_⟩
  have c : ∀ a : M, #{b : Fin d → M | R fun i => share a b (x i)} =
      ∑ v ∈ univ.filter R, #{b : Fin d → M | (fun i => share a b (x i)) = v} := fun a => by
    rw [card_eq_sum_card_fiberwise (f := fun b i => share a b (x i)) (t := univ.filter R)
      (fun b hb => by simpa using hb)]
    refine sum_congr rfl fun v hv => ?_
    congr 1; ext b
    simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp] at hv ⊢
    intro e; rw [e]; exact hv
  rw [c, c]
  exact sum_congr rfl fun v _ => uni a a' v v

theorem interpolate {d : ℕ} (x : Fin (d + 1) → F) (hx : Function.Injective x) :
    ∃ wt : Fin (d + 1) → F, ∀ (a : M) (b : Fin d → M), ∑ i, wt i • share a b (x i) = a := by
  set V := vandermonde x
  have hu : IsUnit V.det := isUnit_iff_ne_zero.2 (det_vandermonde_ne_zero_iff.2 hx)
  refine ⟨fun i => V⁻¹ 0 i, fun a b => ?_⟩
  have hv : ∀ i, share a b (x i) = ∑ k, V i k • (Fin.cons a b : Fin (d + 1) → M) k := fun i => by
    rw [Fin.sum_univ_succ]; simp [share, V, vandermonde_apply]
  simp only [hv, smul_sum, smul_smul]
  rw [sum_comm]
  simp only [← sum_smul, ← Matrix.mul_apply, Matrix.nonsing_inv_mul V hu, one_apply, ite_smul, one_smul,
    zero_smul, sum_ite_eq, mem_univ, if_true]
  rfl

theorem claimInsider : ClaimInsider := by
  intro F M _ _ _ d x hx
  obtain ⟨lam, hl⟩ := interpolate (M := M) x hx
  refine ⟨lam, fun s b => ⟨hl s b, fun h c y μ => ?_⟩⟩
  have := congrArg c (hl s b)
  rw [map_sum, ← add_sum_erase _ _ (mem_univ h)] at this
  intro z
  rw [show z - ∑ j, (μ j h - μ h j) = y + c (lam h • share s b (x h)) from add_sub_cancel_right _ _, add_assoc, this]

theorem claimMasks : ClaimMasks := by
  intro G ι _ _ _ _ _ v v'
  refine ⟨fun m hm => by simp [sum_add_distrib, hm], fun e u => ?_⟩
  refine card_bij' (fun m _ => m + (v - v')) (fun m _ => m - (v - v')) ?_ ?_ (by simp) (by simp)
  · intro m hm
    simp only [mem_filter, mem_univ, true_and] at hm ⊢
    exact ⟨by simp [sum_add_distrib, hm.1, e], by rw [← hm.2]; abel⟩
  · intro m hm
    simp only [mem_filter, mem_univ, true_and] at hm ⊢
    exact ⟨by simp [hm.1, e], by rw [← hm.2]; abel⟩

open Polynomial in
theorem claimNoBlame : ClaimNoBlame := by
  intro F M ι _ _ _ _ _ _ _ d x Y Y' hx h0 hYY hd
  obtain ⟨e, he⟩ := exists_ne (0 : M)
  set p : F[X] := ∏ o ∈ (Y ∪ Y')ᶜ, (X - C (x o)) with hp
  have deg : p.natDegree < d := by
    rw [hp, natDegree_prod_of_monic _ _ fun o _ => monic_X_sub_C _]; simp [← hd]
  have ev : ∀ t, p.eval t = ∏ o ∈ (Y ∪ Y')ᶜ, (t - x o) := fun t => by simp [hp, eval_prod]
  have sh : ∀ (ys : M × M) (b : Fin d → M × M) (t : F),
      share ys (b + fun k : Fin d => p.coeff k • ((e, 0) : M × M)) t = share ys b t + ((t * p.eval t) • e, 0) := fun ys b t => by
    rw [eval_eq_sum_range' deg, ← Fin.sum_univ_eq_sum_range (fun k => p.coeff k * t ^ k), mul_sum]
    simp only [share, Pi.add_apply, smul_add, sum_add_distrib, add_assoc, smul_smul, ← sum_smul]
    congr 2
    rw [Prod.smul_mk, smul_zero]
    congr 2
    exact sum_congr rfl fun k _ => by ring
  refine ⟨fun i => (x i * p.eval (x i)) • e, fun i hi => smul_ne_zero (mul_ne_zero (h0 i) ?_) he,
    fun ys c R judge => ?_⟩
  · rw [ev]; exact prod_ne_zero_iff.2 fun o ho => sub_ne_zero.2 fun c => (mem_compl.1 ho) (hx c ▸ hi)
  rw [← Equiv.sum_comp (Equiv.addRight fun k : Fin d => p.coeff k • ((e, 0) : M × M))
    fun b => judge (votes c R fun i => share ys b (x i) - if i ∈ Y' then ((x i * p.eval (x i)) • e, 0) else 0)]
  refine sum_congr rfl fun b _ => ?_
  congr 2; funext i
  rw [Equiv.coe_addRight, sh]
  by_cases h1 : i ∈ Y
  · simp [h1, Finset.disjoint_left.1 hYY h1]
  · by_cases h2 : i ∈ Y'
    · simp [h1, h2]
    · have : p.eval (x i) = 0 := by rw [ev]; exact prod_eq_zero (i := i) (by simp [h1, h2]) (sub_self _)
      simp [h1, h2, this]

theorem claimBlame : ClaimBlame := by
  intro F M ι _ _ _ _ _ _ d f x hx h0 hN z b b' v C C' hC hC' h h'
  obtain ⟨S, hS, cS⟩ := exists_subset_card_eq (s := (C ∪ C')ᶜ) (n := d) (by
    have := card_union_le C C'; rw [card_compl]; omega)
  have sur := upper_surj (M := M) (ι := S) (d := d) (by simp [cS]) (fun i => x i) (hx.comp Subtype.val_injective)
    fun i => h0 i
  have inj := ((Fintype.bijective_iff_surjective_and_card _).2 ⟨sur, by simp [cS]⟩).1
  refine inj (funext fun i => ?_)
  have m := mem_compl.1 (hS i.2)
  rw [mem_union, not_or] at m
  exact add_left_cancel ((h i m.1).symm.trans (h' i m.2))

theorem slots_iff (N T g K : ℕ) (hg : g < T) (hT : T ≤ N) (hK : 0 < K) :
    (N - g) / (T - g) ≤ K ↔ (g : ℝ) < T - (N - T) / K := by
  obtain ⟨f, rfl⟩ := Nat.exists_eq_add_of_le hT
  have hd : 0 < T - g := by omega
  have h1 : (T + f - g) / (T - g) ≤ K ↔ f < K * (T - g) := by
    rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hd, show T + f - g = (T - g) + f by omega, Nat.succ_mul]
    generalize K * (T - g) = P
    omega
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  rw [h1, Nat.cast_add, add_sub_cancel_left, lt_sub_iff_add_lt, ← lt_sub_iff_add_lt', div_lt_iff₀ hK',
    ← Nat.cast_sub hg.le, mul_comm]
  exact_mod_cast Iff.rfl

theorem exists_groups {ι : Type} [DecidableEq ι] (k : ℕ) : ∀ (r : ℕ) (s : Finset ι), r * k ≤ #s →
    ∃ g : Fin r → Finset ι, (∀ i, g i ⊆ s ∧ #(g i) = k) ∧ ∀ i j, i ≠ j → Disjoint (g i) (g j)
  | 0, _, _ => ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | r + 1, s, h => by
    obtain ⟨t, ht, ct⟩ := exists_subset_card_eq (s := s) (n := k) (by nlinarith)
    obtain ⟨g, h1, h2⟩ := exists_groups k r (s \ t) (by rw [card_sdiff_of_subset ht, ct]; rw [add_mul] at h; omega)
    have d : ∀ i, Disjoint t (g i) := fun i => disjoint_sdiff.mono_right (h1 i).1
    refine ⟨Fin.cons t g, Fin.cases ⟨ht, ct⟩ fun i => ⟨(h1 i).1.trans sdiff_subset, (h1 i).2⟩, fun i j => ?_⟩
    refine Fin.cases (Fin.cases (fun c => absurd rfl c) (fun j _ => d j) j)
      (fun i => Fin.cases (fun _ => (d i).symm) (fun j c => h2 i j fun e => c (congrArg _ e)) j) i

theorem claimSlots : ClaimSlots := by
  intro ι _ _ C T K hg hT hK
  refine ⟨?_, slots_iff _ _ _ _ hg hT hK⟩
  obtain ⟨g, h1, h2⟩ := exists_groups (T - #C) _ Cᶜ (by rw [card_compl]; exact Nat.div_mul_le_self _ _)
  refine ⟨g, fun i => ?_, h2⟩
  have d : Disjoint C (g i) := disjoint_compl_right.mono_right (h1 i).1
  exact ⟨d, by rw [card_union_of_disjoint d, (h1 i).2]; omega⟩

end LowerBounds.Joint
