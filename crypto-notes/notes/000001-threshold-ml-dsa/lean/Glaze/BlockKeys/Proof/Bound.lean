import Glaze.BlockKeys.Proof.Forms
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
/-! # The bound, by the mean over renamings, and the least value -/
noncomputable section
namespace Glaze.BlockKeys.Proof
open Finset Matrix LowerBounds.FewVectors Classical
open scoped InnerProductSpace
variable {N T k : ℕ} {cut : Fin N → Fin 2} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable (cut) in
/-- The renamings inside the blocks. -/
def renamings : Finset (Equiv.Perm (Fin N)) := {σ | ∀ i, cut (σ i) = cut i}
theorem mem_renamings {σ} : σ ∈ renamings cut ↔ ∀ i, cut (σ i) = cut i := mem_filter_univ _
theorem moved_mul (σ τ : Equiv.Perm (Fin N)) (J : Sets N k) : moved σ (moved τ J) = moved (σ * τ) J := Subtype.ext (map_map ..)
theorem sum_shift {τ} (h : τ ∈ renamings cut) (f : Equiv.Perm (Fin N) → ℝ) : ∑ σ ∈ renamings cut, f (σ * τ) = ∑ σ ∈ renamings cut, f σ :=
  sum_equiv (Equiv.mulRight τ) (fun σ => by
    simp only [mem_renamings] at h ⊢
    exact ⟨fun a i => (a _).trans (h i), fun a i => by have := a (τ.symm i); rw [← h (τ.symm i)] at this; simpa using this⟩) fun _ _ => rfl
theorem side_map {σ} (h : σ ∈ renamings cut) (S : Finset (Fin N)) (b) : side cut (S.map σ.toEmbedding) b = (side cut S b).map σ.toEmbedding := ext fun i => by
  obtain ⟨j, rfl⟩ := σ.surjective i
  simp [side, mem_renamings.1 h j]
theorem values_nonneg (h₁ : 1 ≤ T) (h₂ : T ≤ N) : ∀ F ∈ values T cut, 0 ≤ F := by
  rintro F ⟨Γ, ⟨hp, -, -⟩, h⟩
  obtain ⟨S⟩ := sets_nonempty h₂
  obtain ⟨i, hi⟩ : S.1.Nonempty := by rw [← card_pos, S.2]; omega
  obtain ⟨x, hx, hF⟩ := h S i hi
  exact le_trans (by simpa [hx] using hp.dotProduct_mulVec_nonneg x) hF
/-- The products of the parts of one block with a vector that `J` does not see. -/
theorem block_sum (h₁ : 1 ≤ T) {s : Sharing ℝ E N T} (two : TwoBlock cut s) (J : Sets N (T - 1)) {φ : E} (blind : ∀ j ∈ J.1, ∀ v ∈ s.held j, ⟪v, φ⟫_ℝ = 0) (S : Sets N T) (b) :
    ∑ i ∈ side cut S.1 b, ⟪s.part S i, φ⟫_ℝ = if #(side cut J.1 b) < #(side cut S.1 b) then ⟪s.key, φ⟫_ℝ else 0 := by
  have all (S : Sets N T) : ∑ i ∈ side cut S.1 0, ⟪s.part S i, φ⟫_ℝ + ∑ i ∈ side cut S.1 1, ⟪s.part S i, φ⟫_ℝ = ⟪s.key, φ⟫_ℝ := by rw [← sum_sides, ← sum_inner, s.sum_part]
  have none (b b' : Fin 2) (ne : b' ≠ b) (both : ∀ S : Sets N T, ∑ i ∈ side cut S.1 b, ⟪s.part S i, φ⟫_ℝ + ∑ i ∈ side cut S.1 b', ⟪s.part S i, φ⟫_ℝ = ⟪s.key, φ⟫_ℝ)
      (n : #(side cut S.1 b) + #(side cut S.1 b') = T) (le : #(side cut S.1 b) ≤ #(side cut J.1 b)) : ∑ i ∈ side cut S.1 b, ⟪s.part S i, φ⟫_ℝ = 0 := by
    obtain ⟨A, hA, cA⟩ := exists_subset_card_eq le
    have inA {i} (h : i ∈ A) : i ∈ J.1 ∧ cut i = b := mem_filter.1 (hA h)
    let S' : Sets N T := ⟨A ∪ side cut S.1 b', by
      rw [card_union_of_disjoint (disjoint_left.2 fun i a a' => ne ((mem_filter.1 a').2.symm.trans (inA a).2)), cA, n]⟩
    have e : side cut S'.1 b' = side cut S.1 b' := ext fun i => by
      simp only [S', side, mem_filter, mem_union]
      exact ⟨fun a => a.1.elim (fun x => (ne (a.2.symm.trans (inA x).2)).elim) id, fun a => ⟨.inr a, a.2⟩⟩
    have z : ∑ i ∈ side cut S'.1 b, ⟪s.part S' i, φ⟫_ℝ = 0 := sum_eq_zero fun i hi => by
      obtain ⟨a, c⟩ := mem_filter.1 hi
      exact blind i ((mem_union.1 a).elim (fun x => (inA x).1) fun x => (ne ((mem_filter.1 x).2.symm.trans c)).elim) _ (s.part_held S' i a)
    have a := both S; have a' := both S'
    rw [z, e, sum_congr rfl fun i hi => by rw [← two S S' i (mem_filter.1 hi).1 (by rw [(mem_filter.1 hi).2, e])]] at a'
    linarith
  have a := sides_add (cut := cut) S.1; have c := sides_add (cut := cut) J.1
  rw [S.2] at a; rw [J.2] at c
  have z₀ := none 0 1 (by decide) all a; have z₁ := none 1 0 (by decide) (fun S => (add_comm ..).trans (all S)) (by omega)
  have := all S
  obtain rfl | rfl : b = 0 ∨ b = 1 := by omega
  all_goals split_ifs with lt
  exacts [by linarith [z₁ (by omega)], z₀ (by omega), by linarith [z₀ (by omega)], z₁ (by omega)]
theorem one_blind [FiniteDimensional ℝ E] (K : Submodule ℝ E) (a : E) {r : ℝ} (r0 : 0 < r) (far : ∀ u ∈ K, r ≤ ‖a - u‖) :
    ∃ φ : E, ⟪φ, φ⟫_ℝ ≤ 1 ∧ ⟪a, φ⟫_ℝ = r ∧ ∀ v ∈ K, ⟪v, φ⟫_ℝ = 0 := by
  obtain ⟨u, hu, w, hw, rfl⟩ := K.exists_add_mem_mem_orthogonal a
  have le := far u hu
  rw [add_sub_cancel_left] at le
  have p := r0.trans_le le
  refine ⟨(r / ‖w‖ ^ 2) • w, ?_, ?_, fun v hv => by rw [inner_smul_right, hw v hv, mul_zero]⟩
  · rw [real_inner_self_eq_norm_sq, norm_smul, Real.norm_of_nonneg (by positivity), sq_le_one_iff₀ (by positivity), div_mul_eq_mul_div, div_le_one (by positivity), sq]
    exact mul_le_mul_of_nonneg_right le p.le
  · rw [inner_smul_right, inner_add_left, hw u hu, zero_add, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ (by positivity)]
theorem blinds [FiniteDimensional ℝ E] (s : Sharing ℝ E N T) (r0 : 0 < s.hidden) :
    ∃ φ : Sets N (T - 1) → E, (∀ J, ⟪φ J, φ J⟫_ℝ ≤ 1) ∧ (∀ J, ⟪s.key, φ J⟫_ℝ = s.hidden) ∧ ∀ J, ∀ j ∈ J.1, ∀ v ∈ s.held j, ⟪v, φ J⟫_ℝ = 0 := by
  choose φ a b c using fun J : Sets N (T - 1) => one_blind (⨆ j ∈ J.1, s.held j) s.key r0 fun u hu => s.hidden_le J.2 hu
  exact ⟨φ, a, b, fun J j hj v hv => c J v (le_iSup₂_of_le (f := fun j (_ : j ∈ J.1) => s.held j) j hj le_rfl hv)⟩
theorem mean_target (h₁ : 1 ≤ T) {s : Sharing ℝ E N T} (two : TwoBlock cut s) {φ : Sets N (T - 1) → E} {r : ℝ} (key : ∀ J, ⟪s.key, φ J⟫_ℝ = r)
    (blind : ∀ J, ∀ j ∈ J.1, ∀ v ∈ s.held j, ⟪v, φ J⟫_ℝ = 0) (S : Sets N T) {i} (hi : i ∈ S.1) (J) :
    ∑ σ ∈ renamings cut, ⟪s.part (moved σ S) (σ i), φ (moved σ J)⟫_ℝ = #(renamings cut) * r * target cut S i J := by
  refine pin S J hi (q := fun j => ∑ σ ∈ renamings cut, ⟪s.part (moved σ S) (σ j), φ (moved σ J)⟫_ℝ) (fun j hj a => sum_eq_zero fun σ _ => ?_) (fun j hj a => ?_) ?_
  · exact blind _ _ (mem_map_of_mem _ a) _ (s.part_held _ _ (mem_map_of_mem _ (mem_filter.1 hj).1))
  · obtain ⟨c, d⟩ := mem_sdiff.1 hj; obtain ⟨c, e⟩ := mem_filter.1 c
    have fix {k} (A : Sets N k) (x : i ∈ A.1 ↔ j ∈ A.1) : moved (Equiv.swap i j) A = A := Subtype.ext (ext fun l => by
      rw [moved, mem_map_equiv, Equiv.symm_swap, Equiv.swap_apply_def]; split_ifs with p q
      exacts [by rw [p, x], by rw [q, x], Iff.rfl])
    rw [← sum_shift (τ := Equiv.swap i j) (mem_renamings.2 fun l => by rw [Equiv.swap_apply_def]; split_ifs with p q; exacts [by rw [e, p], by rw [q, e], rfl])]
    simp only [← moved_mul, fix S (iff_of_true hi c), fix J (iff_of_false a d), Equiv.Perm.mul_apply, Equiv.swap_apply_right]
  · rw [sum_comm]
    refine (sum_congr rfl fun σ hσ => ?_).trans ((sum_const (if #(side cut J.1 (cut i)) < #(side cut S.1 (cut i)) then r else 0)).trans (by rw [nsmul_eq_mul, mul_ite, mul_zero]))
    have := block_sum h₁ two (moved σ J) (blind _) (moved σ S) (cut i)
    simpa only [moved, side_map hσ, card_map, sum_map, key, Equiv.coe_toEmbedding] using this
variable (cut) in
def gram (φ : Sets N k → E) : Matrix (Sets N k) (Sets N k) ℝ := fun J J' => (∑ σ ∈ renamings cut, ⟪φ (moved σ J), φ (moved σ J')⟫_ℝ) / #(renamings cut)
theorem gram_form (φ : Sets N k → E) (y : Sets N k → ℝ) : y ⬝ᵥ gram cut φ *ᵥ y = (∑ σ ∈ renamings cut, ‖∑ J, y J • φ (moved σ J)‖ ^ 2) / #(renamings cut) := by
  simp only [← real_inner_self_eq_norm_sq, sum_inner, inner_sum, inner_smul_left, inner_smul_right, dotProduct, mulVec, gram, sum_div, mul_sum, sum_mul, conj_trivial]
  rw [sum_comm (s := renamings cut)]
  exact sum_congr rfl fun J _ => sum_comm.trans (sum_congr rfl fun σ _ => sum_congr rfl fun J' _ => by rw [real_inner_comm]; ring)
theorem count_pos : (0 : ℝ) < #(renamings cut) := Nat.cast_pos.2 (card_pos.2 ⟨1, mem_renamings.2 fun _ => rfl⟩)
theorem gram_admits {φ : Sets N k → E} (short : ∀ J, ⟪φ J, φ J⟫_ℝ ≤ 1) : Admits cut (gram cut φ) := by
  refine ⟨.of_dotProduct_mulVec_nonneg (.ext fun J J' => by simp only [gram, star_trivial, real_inner_comm]) fun y => by rw [star_trivial, gram_form]; positivity,
    fun J => (div_le_one count_pos).2 ((sum_le_card_nsmul _ _ 1 fun σ _ => short _).trans_eq (by simp)), fun τ h J J' => ?_⟩
  simp only [gram, moved_mul]
  rw [sum_shift (mem_renamings.2 h) fun σ => ⟪φ (moved σ J), φ (moved σ J')⟫_ℝ]
theorem bound : Bound := fun N T cut E _ _ _ s V h₁ h₂ two under => by
  have V0 : 0 ≤ V := by
    obtain ⟨S⟩ := sets_nonempty h₂
    obtain ⟨i, hi⟩ : S.1.Nonempty := by rw [← card_pos, S.2]; omega
    exact (sq_nonneg _).trans (under S i hi)
  have r0 : 0 ≤ s.hidden := s.le_hidden h₂ fun _ _ _ _ => norm_nonneg _
  rcases r0.eq_or_lt with z | r0
  · rw [← z]; simpa using V0
  obtain ⟨φ, short, key, blind⟩ := blinds s r0
  have n0 := count_pos (cut := cut)
  have r2 := pow_pos r0 2
  rw [← le_div_iff₀ r2]
  refine csInf_le ⟨0, values_nonneg h₁ h₂⟩ ⟨_, gram_admits short, fun S i hi => (reads_iff (gram_admits short).1 (div_nonneg V0 r2.le) _).2 fun y => ?_⟩
  have e : #(renamings cut) * s.hidden * (target cut S i ⬝ᵥ y) = ∑ σ ∈ renamings cut, ⟪s.part (moved σ S) (σ i), ∑ J, y J • φ (moved σ J)⟫_ℝ := by
    simp only [inner_sum, inner_smul_right, dotProduct, mul_sum, ← mul_assoc, ← mean_target h₁ two key blind S hi, sum_mul]
    exact sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm ..)
  have c := (sq_sum_le_card_mul_sum_sq (s := renamings cut) (f := fun σ => ⟪s.part (moved σ S) (σ i), ∑ J, y J • φ (moved σ J)⟫_ℝ)).trans
    (mul_le_mul_of_nonneg_left (sum_le_sum (g := fun σ => V * ‖∑ J, y J • φ (moved σ J)‖ ^ 2) fun σ _ => by
      refine (sq_le_sq' (abs_le.1 (abs_real_inner_le_norm ..)).1 (real_inner_le_norm ..)).trans ?_
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right (under _ _ (mem_map_of_mem _ hi)) (sq_nonneg _)) n0.le)
  rw [← e, ← mul_sum] at c
  rw [gram_form, div_mul_div_comm, le_div_iff₀ (mul_pos r2 n0)]
  generalize ∑ σ ∈ renamings cut, ‖∑ J, y J • φ (moved σ J)‖ ^ 2 = A at c
  exact le_of_mul_le_mul_left (by linarith) n0
theorem public' : Public := by
  intro N T cut E _ _ _ W key held part ρ V h1 h2 hρ hheld hsum hkeep htwo hV
  let P : E →L[ℝ] E := Wᗮ.starProjection
  have hPW : ∀ w ∈ W, P w = 0 := fun w hw => by
    simpa [P] using (Submodule.starProjection_orthogonal_apply_eq_zero (K := W) hw)
  have hPx : ∀ x, x - P x ∈ W := fun x => by
    have := Submodule.sub_starProjection_mem_orthogonal (K := Wᗮ) x
    simpa [P] using this
  let s : Sharing ℝ E N T :=
    { key := P key
      held := fun i => (held i).map (P : E →ₗ[ℝ] E)
      part := fun S i => P (part S i)
      part_held := fun S i hi => by
        obtain ⟨a, ha, w, hw, e⟩ := Submodule.mem_sup.1 (hheld S i hi)
        exact ⟨a, ha, by simp [← e, hPW w hw]⟩
      sum_part := fun S => by
        have := hPW _ (hsum S)
        rw [map_sub, map_sum, sub_eq_zero] at this
        exact this.symm }
  have hs : least T cut * s.hidden ^ 2 ≤ V := bound N T cut E s V h1 h2
    (fun S S' i hi e => by
      have := hPW _ (htwo S S' i hi e)
      rw [map_sub, sub_eq_zero] at this
      exact this)
    (fun S i hi => le_trans (pow_le_pow_left₀ (norm_nonneg _) (Submodule.norm_starProjection_apply_le _ _) 2) (hV S i hi))
  have hne : Nonempty (Sets N (T - 1)) := by
    obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq (s := (univ : Finset (Fin N))) (n := T - 1) (by simp; omega)
    exact ⟨⟨S, hS⟩⟩
  have hh : ρ ≤ s.hidden := by
    refine le_ciInf fun J => ?_
    rw [Metric.le_infDist ⟨0, Submodule.zero_mem _⟩]
    intro y hy
    have hy' : y ∈ (⨆ j ∈ J.1, held j).map (P : E →ₗ[ℝ] E) := by
      simpa [Submodule.map_iSup, s] using hy
    obtain ⟨w, hw, rfl⟩ := hy'
    have := hkeep J (w + (key - w - P (key - w))) (Submodule.add_mem_sup hw (hPx _))
    rw [dist_eq_norm]
    have e : key - (w + (key - w - P (key - w))) = P key - P w := by rw [← map_sub]; abel
    rw [e] at this
    exact this
  have h0 : 0 ≤ least T cut := Real.sInf_nonneg (values_nonneg h1 h2)
  exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ hh 2) h0) hs

theorem values_nonempty : (values T cut).Nonempty := by
  refine ⟨∑ S : Sets N T, ∑ i, target cut S i ⬝ᵥ target cut S i, 1, ⟨PosSemidef.one, by simp, fun σ _ J J' => ?_⟩, fun S i _ => ⟨_, one_mulVec _, ?_⟩⟩
  · simp only [Matrix.one_apply, moved, Subtype.ext_iff, map_inj]
  · have nn (S : Sets N T) (i) : 0 ≤ target cut S i ⬝ᵥ target cut S i := sum_nonneg fun J _ => mul_self_nonneg _
    exact (single_le_sum (fun i _ => nn S i) (mem_univ i)).trans (single_le_sum (f := fun S : Sets N T => ∑ i, target cut S i ⬝ᵥ target cut S i) (fun S _ => sum_nonneg fun i _ => nn S i) (mem_univ S))
theorem least_mem (h₁ : 1 ≤ T) (h₂ : T ≤ N) : IsLeast (values T cut) (least T cut) := by
  obtain ⟨F₀, h₀⟩ := values_nonempty (T := T) (cut := cut)
  let K : Set ((Sets N (T - 1) → Sets N (T - 1) → ℝ) × ℝ) := (Set.pi .univ fun _ => Set.pi .univ fun _ => Set.Icc (-1) 1) ×ˢ Set.Icc 0 F₀ ∩
    {x | (∀ J J', x.1 J J' = x.1 J' J) ∧ (∀ y, 0 ≤ y ⬝ᵥ of x.1 *ᵥ y) ∧ (∀ σ ∈ renamings cut, ∀ J J', x.1 (moved σ J) (moved σ J') = x.1 J J') ∧
      ∀ S : Sets N T, ∀ i ∈ S.1, ∀ y, (target cut S i ⬝ᵥ y) ^ 2 ≤ x.2 * (y ⬝ᵥ of x.1 *ᵥ y)}
  have into {F} (h : F ∈ values T cut) (le : F ≤ F₀) : F ∈ Prod.snd '' K := by
    have F0 := values_nonneg h₁ h₂ F h
    obtain ⟨Γ, ⟨p, d, inv⟩, r⟩ := h
    exact ⟨(Γ, F), ⟨⟨fun J _ J' _ => abs_le.1 (entry_le p d J J'), F0, le⟩, fun J J' => by simpa using p.1.apply J' J, fun y => p.dotProduct_mulVec_nonneg y,
      fun σ h => inv σ (mem_renamings.1 h), fun S i hi => (reads_iff p F0 _).1 (r S i hi)⟩, rfl⟩
  have compact : IsCompact K := by
    refine ((isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc).prod isCompact_Icc).inter_right ?_
    simp only [Set.setOf_and, Set.setOf_forall, dotProduct, mulVec, of_apply]
    refine .inter ?_ (.inter ?_ (.inter ?_ ?_)) <;> repeat refine isClosed_iInter fun _ => ?_
    exacts [isClosed_eq (by fun_prop) (by fun_prop), isClosed_le (by fun_prop) (by fun_prop), isClosed_eq (by fun_prop) (by fun_prop), isClosed_le (by fun_prop) (by fun_prop)]
  obtain ⟨_, ⟨⟨Γ, F⟩, ⟨⟨box, F0, le⟩, sym, pos, inv, r⟩, rfl⟩, low⟩ := (compact.image continuous_snd).exists_isLeast ⟨_, into h₀ le_rfl⟩
  have p : (of Γ).PosSemidef := .of_dotProduct_mulVec_nonneg (.ext fun J J' => sym J' J) pos
  have l : IsLeast (values T cut) F := ⟨⟨of Γ, ⟨p, fun J => (box J trivial J trivial).2, fun σ h => inv σ (mem_renamings.2 h)⟩, fun S i hi => (reads_iff p F0 _).2 (r S i hi)⟩,
    fun F' h => (le_total F' F₀).elim (fun a => low (into h a)) le.trans⟩
  rwa [least, l.csInf_eq]
theorem target_zero {S : Sets N T} {i} {J : Sets N (T - 1)} (h : i ∈ J.1) : target cut S i J = 0 := if_neg fun a => a.2 h
/-- A sharing from any matrix that reads all targets, invariant or not. -/
theorem sharing_of (h₁ : 1 ≤ T) (h₂ : T ≤ N) {Γ : Matrix (Sets N (T - 1)) (Sets N (T - 1)) ℝ} (p : Γ.PosSemidef) (d : ∀ J, Γ J J ≤ 1) {F : ℝ}
    (r : ∀ S : Sets N T, ∀ i ∈ S.1, ∃ x, Γ *ᵥ x = target cut S i ∧ x ⬝ᵥ target cut S i ≤ F) :
    ∃ s : Sharing ℝ (EuclideanSpace ℝ (Sets N (T - 1))) N T, TwoBlock cut s ∧ 1 ≤ s.hidden ∧ Under s F := by
  obtain ⟨_, s, -, -, h⟩ := build h₁ h₂ p d r (fun i => {f | ∃ S : Sets N T, i ∈ S.1 ∧ target cut S i = f})
    (by rintro i _ ⟨S, hi, rfl⟩; exact ⟨(r S i hi).imp fun _ a => a.1, fun J => target_zero⟩) fun S i hi => Submodule.subset_span ⟨S, hi, rfl⟩
  exact ⟨s, h⟩
theorem attained : Attained := fun _ _ _ h₁ h₂ => ⟨least_mem h₁ h₂, have ⟨_, a, r⟩ := (least_mem h₁ h₂).1; sharing_of h₁ h₂ a.1 a.2.1 r⟩

end Glaze.BlockKeys.Proof
