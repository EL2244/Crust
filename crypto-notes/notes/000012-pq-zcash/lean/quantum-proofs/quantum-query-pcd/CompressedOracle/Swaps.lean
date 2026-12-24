import CompressedOracle.Norms
/-! Swaps on many cells, and what they change. -/
open Finset Classical Matrix LowDegreeOracle
set_option linter.unusedSectionVars false
noncomputable section
namespace QueryPcd
section cell
variable {V T : Type} [Fintype V] [Nonempty V] [Fintype T]
lemma chi_sq : (Fintype.card V : ℂ) * ((√(Fintype.card V) : ℂ)⁻¹ * (√(Fintype.card V) : ℂ)⁻¹) = 1 := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  exact mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)
lemma sw_sw : sw V * sw V = 1 := by
  ext a b
  have : ∑ o, chi0 V o * chi0 V o = 2 := by
    simp only [Fintype.sum_option, chi0, Option.elim, sum_const, card_univ, nsmul_eq_mul, Complex.ofReal_inv, chi_sq]; norm_num
  simp only [mul_apply, sw, sub_mul, mul_sub, sum_sub_distrib, ite_mul, mul_ite, one_mul, zero_mul, mul_one, mul_zero, sum_ite_eq,
    sum_ite_eq', mem_univ, if_true, one_apply]
  have e : ∑ o, chi0 V a * chi0 V o * (chi0 V o * chi0 V b) = chi0 V a * chi0 V b * 2 := by
    rw [← this, mul_sum]; exact sum_congr rfl fun _ _ => by ring
  rw [e]; split_ifs <;> ring
lemma chi_star (o) : star (chi0 V o) = chi0 V o := by cases o <;> simp [chi0]
lemma sw_star (a b) : star (sw V a b) = sw V b a := by
  simp only [sw, star_sub, star_mul', chi_star, eq_comm (a := a), mul_comm]; split_ifs <;> simp
lemma sw_sig (u : Option V → ℂ) : sw V *ᵥ u = CellCommutator.sig (chi0 V) u := by
  funext a
  simp only [mulVec, dotProduct, sw, sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, if_true,
    CellCommutator.sig, CellCommutator.ip, mul_sum, ← Complex.star_def, chi_star, mul_assoc]
lemma chi_some (S : Finset V) : CellCommutator.nn (chi0 V) (S.map .some) = #S / Fintype.card V := by
  simp [CellCommutator.nn, chi0, div_eq_mul_inv]
lemma chi_all : CellCommutator.nn (chi0 V) univ ≤ 2 := by
  simp [CellCommutator.nn, Fintype.sum_option, chi0]; norm_num
/-- the swap commutes with the family of events P up to a -/
def One (P : T → Option V → Prop) (a : ℝ) : Prop :=
  ∀ u, ∑ t, nn (cut (P t) (sw V *ᵥ u) - sw V *ᵥ cut (P t) u) ≤ a ^ 2 * nn u
lemma cut_prj (E : Option V → Prop) (u) : cut E u = CellCommutator.prj (univ.filter E) u := by
  funext o; simp [cut, CellCommutator.prj]
lemma one_fib {g : Option V → T} {η : ℝ} (h : Thin g η) (s : η ≤ 1 / 1000) : One (fun t o => g o = t) (2.1 * √η) := fun u => by
  obtain ⟨Υ, d, c⟩ := h
  have η0 : 0 ≤ η := le_trans (by positivity) d
  have := (CellCommutator.cell_commutator_fibres (chi0 V) u g (g none) (L := Υ.map .some) (fun o ho => by
    cases o with
    | none => rfl
    | some v => exact c v (by simpa using ho)) chi_all ((chi_some Υ).trans_le d)).trans
    (mul_le_mul_of_nonneg_right (CellCommutator.fibres_const η η0 s) (Real.sqrt_nonneg _))
  have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) this 2
  rw [Real.sq_sqrt (sum_nonneg fun _ _ => CellCommutator.nn0 _ _), mul_pow, Real.sq_sqrt (CellCommutator.nn0 _ _)] at h2
  refine le_trans (le_of_eq (sum_congr rfl fun t _ => ?_)) h2
  rw [nn_sub_comm, cut_prj, cut_prj, sw_sig, sw_sig]; rfl
lemma one_prop {E : Option V → Prop} {η : ℝ} (h : Thin E η) : One (fun _ : Unit => E) √(2 * η) := fun u => by
  obtain ⟨Υ, d, c⟩ := h
  have η0 : 0 ≤ η := le_trans (by positivity) d
  have k : ∀ E : Option V → Prop, (∀ o, E o → o ∈ Υ.map .some) →
      nn (cut E (sw V *ᵥ u) - sw V *ᵥ cut E u) ≤ 2 * η * nn u := fun E h => by
    rw [nn_sub_comm, cut_prj, cut_prj, sw_sig, sw_sig]
    exact CellCommutator.cell_commutator (chi0 V) u chi_all
      ((CellCommutator.nn_mono _ fun o ho => h o (mem_filter.1 ho).2).trans ((chi_some Υ).trans_le d))
  rw [Real.sq_sqrt (by positivity), Fintype.sum_unique]
  have m : ∀ o, ¬ (E o ↔ E none) → o ∈ Υ.map .some := fun o n => by
    cases o with
    | none => exact absurd Iff.rfl n
    | some v => by_contra x; exact n (by rw [c v (by simpa using x)])
  by_cases z : E none
  · refine le_trans (le_of_eq ?_) (k (fun o => ¬ E o) fun o n => m o (by simp [z, n]))
    rw [← nn_neg]; congr 1
    rw [eq_sub_of_add_eq' (cut_add_not E u), eq_sub_of_add_eq' (cut_add_not E (sw V *ᵥ u)), mulVec_sub]; abel
  · exact k E fun o n => m o (by simp [z, n])
end cell

variable {Cu Y C ι T M : Type} [AddCommGroup Y] [Fintype Y] [Fintype C] [Fintype Cu] [Fintype ι] [Fintype T] [Fintype M] {cl : Cu → ι}
lemma swS_mul (S S' : Finset ι) : (swS S * swS S' : Matrix (DB cl Y) _ ℂ) = swS (symmDiff S S') := by
  ext D D'
  simp only [mul_apply, swS, ← prod_mul_distrib]
  rw [← Fintype.piFinset_univ, ← prod_univ_sum (fun _ => univ) fun i o => (if i ∈ S then sw _ (D i) o else if D i = o then 1 else 0) *
    if i ∈ S' then sw _ o (D' i) else if o = D' i then 1 else 0]
  refine prod_congr rfl fun i _ => ?_
  by_cases a : i ∈ S <;> by_cases b : i ∈ S' <;> simp [mem_symmDiff, a, b]
  have := congrFun (congrFun (sw_sw (V := Val cl Y i)) (D i)) (D' i)
  rw [mul_apply, Fintype.sum_option] at this; rw [this]; simp [one_apply]
lemma swS_empty : (swS ∅ : Matrix (DB cl Y) _ ℂ) = 1 := by
  ext D D'; simp [swS, one_apply, prod_ite_zero, funext_iff]
lemma swS_star (S : Finset ι) : (swS S : Matrix (DB cl Y) _ ℂ)ᴴ = swS S := by
  ext D D'
  simp only [conjTranspose_apply, swS, star_prod]
  refine prod_congr rfl fun i _ => ?_
  split_ifs with a b c c <;> simp_all [sw_star]
lemma swS_ne {S : Finset ι} {D D' : DB cl Y} (h : swS (cl := cl) (Y := Y) S D D' ≠ 0) : ∀ i ∉ S, D i = D' i := fun i n => by
  unfold swS at h
  have := prod_ne_zero_iff.1 h i (mem_univ i)
  rw [if_neg n] at this; by_contra c; simp [c] at this
lemma nn_swS (S : Finset ι) (v : DB cl Y → ℂ) : nn (swS S *ᵥ v) = nn v :=
  nn_iso (A := swS (cl := cl) (Y := Y) S) (by rw [swS_star, swS_mul, symmDiff_self, bot_eq_empty, swS_empty]) v
lemma sum_fibre {α : Type} [AddCommMonoid α] (i : ι) (g : DB cl Y → α) :
    ∑ D, g D = ∑ D ∈ univ.filter (fun D : DB cl Y => D i = none), ∑ o, g (Function.update D i o) := by
  rw [← sum_product']
  refine sum_nbij' (fun D => (Function.update D i none, D i)) (fun x => Function.update x.1 i x.2) (by simp) (by simp) (by simp) ?_ (by simp)
  rintro ⟨D, o⟩ h
  have : D i = none := by simpa using h
  simp [← this]
lemma swS_one (i : ι) (v : DB cl Y → ℂ) (D : DB cl Y) (o) :
    (swS {i} *ᵥ v) (Function.update D i o) = (sw _ *ᵥ fun o => v (Function.update D i o)) o := by
  simp only [mulVec, dotProduct]
  rw [sum_fibre i, sum_eq_single (Function.update D i none)]
  · refine sum_congr rfl fun o' _ => ?_
    rw [Function.update_idem, swS, prod_eq_single i (fun j _ n => by simp [n]) (by simp)]; simp
  · intro D' h n
    refine sum_eq_zero fun o' _ => mul_eq_zero_of_left (by_contra fun x => n (funext fun j => ?_)) _
    by_cases e : j = i
    · subst e; simpa using h
    · simpa [e] using (swS_ne x j (by simpa using e)).symm
  · simp
lemma comm_one (i : ι) (P : T → DB cl Y → Prop) {a : ℝ} (v : DB cl Y → ℂ)
    (h : ∀ D o, v (Function.update D i o) ≠ 0 → One (fun t o => P t (Function.update D i o)) a) :
    ∑ t, nn (cut (P t) (swS {i} *ᵥ v) - swS {i} *ᵥ cut (P t) v) ≤ a ^ 2 * nn v := by
  simp only [nn]
  simp only [sum_fibre (cl := cl) (Y := Y) i]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun D _ => ?_
  simp only [Pi.sub_apply, cut, swS_one]
  by_cases z : ∀ o, v (Function.update D i o) = 0
  · simp [z, mulVec, dotProduct]
  · push Not at z; obtain ⟨o, z⟩ := z
    exact h D o z fun o => v (Function.update D i o)
lemma comm_S (S : Finset ι) (P : T → DB cl Y → Prop) {a : ℝ} (a0 : 0 ≤ a) (G : DB cl Y → Prop)
    (h : ∀ D, G D → ∀ i ∈ S, (∀ o, G (Function.update D i o)) ∧ One (fun t o => P t (Function.update D i o)) a)
    (v : DB cl Y → ℂ) (hv : ∀ D, v D ≠ 0 → G D) :
    nf (fun t => cut (P t) (swS S *ᵥ v) - swS S *ᵥ cut (P t) v) ≤ #S * a * nr v := by
  induction S using Finset.induction_on generalizing v with
  | empty => simp [swS_empty, nf, nn]
  | insert i S hi ih =>
    have e : (swS (insert i S) : Matrix (DB cl Y) _ ℂ) = swS S * swS {i} := by
      rw [swS_mul]; congr 1; ext j; simp only [mem_insert, mem_symmDiff, mem_singleton]; by_cases j = i <;> simp [*]
    have g1 : ∀ D, (swS {i} *ᵥ v) D ≠ 0 → G D := fun D n => by
      obtain ⟨D', a, b⟩ := mulVec_ne n
      have : D = Function.update D' i (D i) := funext fun j => by
        by_cases e : j = i
        · subst e; simp
        · simpa [e] using swS_ne a j (by simpa using e)
      rw [this]; exact (h D' (hv D' b) i (mem_insert_self _ _)).1 _
    have b1 := ih (fun D g j hj => h D g j (mem_insert_of_mem hj)) _ g1
    have b2 : nf (fun t => swS S *ᵥ (cut (P t) (swS {i} *ᵥ v) - swS {i} *ᵥ cut (P t) v)) ≤ a * nr v :=
      nf_le_of_sq (mul_nonneg a0 (nr0 v)) (by
        simp only [nn_swS]; rw [mul_pow, nr_sq]
        exact comm_one i P v fun D o n => by simpa using (h _ (hv _ n) i (mem_insert_self _ _)).2)
    rw [nr, nn_swS] at b1
    refine le_trans (le_of_eq ?_) ((nf_add _ _).trans ((add_le_add b1 b2).trans (le_of_eq ?_)))
    · congr 1; funext t; rw [e, ← mulVec_mulVec, ← mulVec_mulVec, mulVec_sub]; abel
    · rw [card_insert_of_notMem hi, nr]; push_cast; ring

lemma ctl_apply (S : C → M → Finset ι) (v : Ix C cl Y M → ℂ) (c D m) :
    (ctl S *ᵥ v) (c, D, m) = (swS (S c m) *ᵥ fun D => v (c, D, m)) D := by
  simp only [mulVec, dotProduct, ctl, Fintype.sum_prod_type, ite_mul, zero_mul, ite_and]
  simp [sum_ite_eq]
lemma nn_split (v : Ix C cl Y M → ℂ) : nn v = ∑ c, ∑ m, nn fun D => v (c, D, m) := by
  simp only [nn, Fintype.sum_prod_type]; exact sum_congr rfl fun _ _ => sum_comm
lemma ctl_ctl (S S' : C → M → Finset ι) (v : Ix C cl Y M → ℂ) :
    ctl S *ᵥ (ctl S' *ᵥ v) = ctl (fun c m => symmDiff (S c m) (S' c m)) *ᵥ v := by
  funext ⟨c, D, m⟩
  rw [ctl_apply, ctl_apply, ← swS_mul, ← mulVec_mulVec]; congr 1; funext D; exact ctl_apply ..
lemma ctl_self (S : C → M → Finset ι) (v : Ix C cl Y M → ℂ) : ctl S *ᵥ (ctl S *ᵥ v) = v := by
  funext ⟨c, D, m⟩
  rw [ctl_ctl, ctl_apply, symmDiff_self, bot_eq_empty, swS_empty, one_mulVec]
lemma nn_ctl (S : C → M → Finset ι) (v : Ix C cl Y M → ℂ) : nn (ctl S *ᵥ v) = nn v := by
  simp only [nn_split, ctl_apply, nn_swS]
lemma ctl_ne {S : C → M → Finset ι} {x y : Ix C cl Y M} (h : ctl (cl := cl) (Y := Y) S x y ≠ 0) :
    x.1 = y.1 ∧ x.2.2 = y.2.2 ∧ ∀ i ∉ S x.1 x.2.2, x.2.1 i = y.2.1 i := by
  unfold ctl at h; split_ifs at h with a
  exacts [⟨a.1, a.2, swS_ne h⟩, absurd rfl h]
/-- the basis state x with the contents o in cell i -/
def upd (x : Ix C cl Y M) (i : ι) (o : Option (Val cl Y i)) : Ix C cl Y M := (x.1, Function.update x.2.1 i o, x.2.2)
lemma comm_ctl (S : C → M → Finset ι) (P : T → Ix C cl Y M → Prop) {a : ℝ} (a0 : 0 ≤ a) {k : ℕ} (G : Ix C cl Y M → Prop)
    (h : ∀ x, G x → #(S x.1 x.2.2) ≤ k ∧ ∀ i ∈ S x.1 x.2.2, (∀ o, G (upd x i o)) ∧ One (fun t o => P t (upd x i o)) a)
    (v : Ix C cl Y M → ℂ) (hv : ∀ x, v x ≠ 0 → G x) :
    ∑ t, nn (cut (P t) (ctl S *ᵥ v) - ctl S *ᵥ cut (P t) v) ≤ (k * a) ^ 2 * nn v := by
  simp only [nn_split (C := C)]
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun c _ => ?_
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun m _ => ?_
  by_cases z : ∀ D, v (c, D, m) = 0
  · simp only [Pi.sub_apply, cut, ctl_apply]
    simp [z, nn, mulVec, dotProduct]
  push Not at z; obtain ⟨D0, z⟩ := z
  have := sq_le_of_nf (comm_S (S c m) (fun t D => P t (c, D, m)) a0 (fun D => G (c, D, m)) (fun D g => (h _ g).2)
    (fun D => v (c, D, m)) fun D => hv _)
  simp only [Pi.sub_apply, cut, ctl_apply]
  refine this.trans ?_
  rw [mul_pow, nr_sq]
  have : (#(S c m) : ℝ) ≤ k := by exact_mod_cast (h _ (hv _ z)).1
  have := nn0 fun D => v (c, D, m)
  gcongr
end QueryPcd
