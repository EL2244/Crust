import LastingTransfers.Proof.Basic
/-! # The check, tree by tree: proofs -/
noncomputable section
namespace LastingTransfers.Proof
open Classical Common
open scoped ENNReal

/-- An additive map onto a finite group takes each value equally often. -/
theorem chance_hom {G H : Type} [AddCommGroup G] [AddCommGroup H] [Fintype G] [Fintype H] (f : G →+ H)
    (hf : Function.Surjective f) (c : H) : chance (unif G) (fun g => f g = c) = 1 / (Fintype.card H : ℝ≥0∞) := by
  have same : ∀ c', chance (unif G) (fun g => f g = c') = chance (unif G) (fun g => f g = c) := fun c' => by
    obtain ⟨g₀, hg⟩ := hf (c - c')
    rw [chance_eq, chance_eq, ← mean_unif_equiv (Equiv.addRight g₀) fun g => ind (f g = c)]
    refine mean_congr _ fun g _ => ind_congr ?_
    simp only [Equiv.coe_addRight, map_add, hg]
    constructor <;> intro h
    · rw [h]; abel
    · rw [← sub_eq_zero] at h ⊢; rw [← h]; abel
  have total : ∑ c' : H, chance (unif G) (fun g => f g = c') = 1 := by
    simp only [chance_eq]
    rw [← mean_sum]
    refine (mean_congr _ fun g _ => ?_).trans (mean_const _ 1)
    simp [ind]
  simp only [same, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at total
  rw [one_div]
  exact ENNReal.eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact total)

theorem chance_exists_le {α ι : Type} (p : PMF α) (S : Finset ι) (E : ι → α → Prop) {ε : ℝ≥0∞}
    (h : ∀ i ∈ S, chance p (E i) ≤ ε) : chance p (fun a => ∃ i ∈ S, E i a) ≤ S.card * ε := by
  rw [chance_eq]
  refine (mean_ind_exists_le S p E).trans ?_
  rw [← nsmul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun i hi => (chance_eq p (E i)).ge.trans (h i hi)

theorem chance_single {α : Type} [Fintype α] [Nonempty α] (a : α) :
    chance (unif α) (fun u => u = a) = 1 / (Fintype.card α : ℝ≥0∞) := by
  rw [chance_eq, mean_ind_eq, unif_apply, one_div]

section
variable {F K V W B : Type} [Field F] [AddCommGroup K] [Module F K] [AddCommGroup V] [Module F V] [AddCommGroup W]
  [Module F W] [Fintype B] {m s : ℕ}

/-- A vector that is not zero on some block has all combinations zero with chance `|F|^-s`. -/
theorem chance_block [Fintype F] (z : B ⊕ Fin s → F) {b : B} (hb : z (.inl b) ≠ 0) :
    chance (unif (Fin s → B → F)) (fun ω => ∀ r, comb ω z r = 0) = 1 / (Fintype.card F : ℝ≥0∞) ^ s := by
  let f : (Fin s → B → F) →+ (Fin s → F) :=
    { toFun := fun ω r => ∑ b, ω r b • z (.inl b)
      map_zero' := by funext r; simp
      map_add' := fun ω ω' => by funext r; simp [add_mul, Finset.sum_add_distrib] }
  have hf : Function.Surjective f := fun y => ⟨fun r => Pi.single b (y r * (z (.inl b))⁻¹), by
    funext r
    show ∑ b', _ • z (.inl b') = y r
    rw [Finset.sum_eq_single b (fun b' _ h => by simp [Pi.single_eq_of_ne h]) (by simp)]
    simp [hb]⟩
  have := chance_hom f hf fun r => - z (.inr r)
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at this
  rw [← this]
  congr 1
  funext ω
  refine propext ⟨fun h => funext fun r => ?_, fun h r => ?_⟩
  · exact eq_neg_of_add_eq_zero_right (h r)
  · exact (congrArg (z (.inr r) + ·) (congrFun h r)).trans (add_neg_cancel _)

/-- A vector that is not zero, but zero on all blocks, has some combination that is not zero. -/
theorem masks_only (ω : Fin s → B → F) {z : B ⊕ Fin s → W} (hz : z ≠ 0) (hb : ∀ b, z (.inl b) = 0) :
    ¬ ∀ r, comb ω z r = 0 := fun h => hz (funext fun p => by
  rcases p with b | r
  · exact hb b
  · simpa [comb, hb] using h r)

theorem chance_ker [Fintype F] {z : B ⊕ Fin s → F} (hz : z ≠ 0) :
    chance (unif (Fin s → B → F)) (fun ω => ∀ r, comb ω z r = 0) ≤ 1 / (Fintype.card F : ℝ≥0∞) ^ s := by
  by_cases hb : ∀ b, z (.inl b) = 0
  · rw [chance_false _ fun ω => masks_only ω hz hb]; exact zero_le
  · obtain ⟨b, hb⟩ := not_forall.1 hb
    exact (chance_block z hb).le

omit [AddCommGroup K] [Module F K] in
theorem fits_comb (T : Tree F K V B s) (ω : Fin s → B → F) (v : B ⊕ Fin s → V) :
    T.Fits ω (comb ω v) ↔ ∀ r, comb ω (fun p => T.x p - T.e (v p)) r = 0 :=
  forall_congr' fun r => by rw [comb_sub, comb_map, sub_eq_zero]

omit [AddCommGroup K] [Module F K] [Fintype B] in
theorem encodes_iff (T : Tree F K V B s) (v : B ⊕ Fin s → V) : T.Encodes v ↔ (fun p => T.x p - T.e (v p)) = 0 :=
  ⟨fun h => funext fun p => sub_eq_zero.2 (h p), fun h p => sub_eq_zero.1 (congrFun h p)⟩

/-- The named tags are true once the columns that fit are those that encode. -/
theorem binds_of {T : Fin m → Tree F K V B s} {ω : Fin s → B → F} {v : B ⊕ Fin s → V}
    (h : ∀ t, (T t).Fits ω (comb ω v) → (T t).Encodes v) : Binds T ω v := by
  refine ⟨fun t => ⟨h t, fun e => e.fits ω⟩, fun τ d hd t p => ?_⟩
  rw [Tree.tagOn, Tree.key]
  by_cases hf : (T t).Fits ω (comb ω v)
  · rw [h t hf p]; simp
  · rw [← (T t).eq_digit ω _ _ hf (hd t), sub_smul]; abel

omit [AddCommGroup V] [Module F V] [AddCommGroup K] [Module F K] in
theorem comb_update (ω : Fin s → B → F) (M : B ⊕ Fin s → W) (b : B) (u : W) (r : Fin s) :
    comb ω (Function.update M (.inl b) u) r = comb ω M r + ω r b • (u - M (.inl b)) := by
  have : Function.update M (.inl b) u = fun p => M p + Pi.single (M := fun _ => W) (.inl b) (u - M (.inl b)) p := by
    funext p
    by_cases hp : p = .inl b
    · subst hp; simp
    · simp [Function.update_of_ne hp, Pi.single_eq_of_ne hp]
  rw [this, comb_add]
  congr 1
  rw [comb, Finset.sum_eq_single b (fun b' _ h => by simp [Pi.single_eq_of_ne (Sum.inl_injective.ne h)]) (by simp)]
  simp

/-- The row `r` of the test on other weights, as an equation for the fresh tag. -/
theorem split_row (T : Tree F K V B s) (ω ω' : Fin s → B → F) (y' : Fin s → V) (d u : K) (b : B) :
    (T.fresh b u).Passes ω' y' (comb ω (T.fresh b u).M) d ↔
      ∀ r, (ω r b - ω' r b) • (u - T.M (.inl b)) = T.gap ω' y' r • d - (comb ω T.M r - comb ω' T.M r) := by
  rw [Tree.passes_iff]
  refine forall_congr' fun r => ?_
  show T.gap ω' y' r • d = comb ω (Function.update T.M (.inl b) u) r - comb ω' (Function.update T.M (.inl b) u) r ↔ _
  rw [comb_update, comb_update, sub_smul]
  constructor <;> intro h
  · rw [h]; abel
  · rw [eq_sub_iff_add_eq] at h; rw [← h]; abel
end

theorem isTest : IsTest := by
  intro F K V B _ _ _ _ _ _ s T ω y τ
  have fit : T.Fits ω y → (∀ d, T.Passes ω y τ d) ∨ ∀ d, ¬ T.Passes ω y τ d := fun h => by
    rw [Tree.fits_iff] at h
    simp only [Tree.passes_iff, h, zero_smul]
    exact (_root_.em _).imp (fun a _ => a) fun a _ => a
  refine ⟨fit, fun h d hd => T.eq_digit ω y τ h hd, fun S => ?_⟩
  by_cases h : T.Fits ω y
  · rcases fit h with a | a
    · exact .inl (Set.eq_univ_of_forall fun d => a d)
    · exact .inr fun d hd => absurd hd (a d)
  · exact .inr fun d hd d' hd' => Subtype.ext ((T.eq_digit ω y τ h hd).trans (T.eq_digit ω y τ h hd').symm)

theorem complete : Complete := by
  intro F K V B _ _ _ _ _ _ s T v ω d h
  rw [Tree.passes_iff]
  intro r
  rw [(T.fits_iff ω _).1 (h.fits ω) r, zero_smul, sub_self]

theorem reference : Reference := by
  intro F K V B _ _ _ _ _ _ _ m s T v
  refine le_trans (chance_mono _ (E' := fun ω => ∃ t ∈ Finset.univ, (T t).Fits ω (comb ω v) ∧ ¬ (T t).Encodes v)
    fun ω h => ?_) ((chance_exists_le _ _ _ (ε := 1 / (Fintype.card F : ℝ≥0∞) ^ s) fun t _ => ?_).trans ?_)
  · by_contra hn
    exact h (binds_of fun t hf => by_contra fun he => hn ⟨t, Finset.mem_univ t, hf, he⟩)
  · by_cases he : (T t).Encodes v
    · rw [chance_false _ fun ω h => h.2 he]; exact zero_le
    · exact (chance_mono _ fun ω h => (fits_comb _ ω v).1 h.1).trans (chance_ker (mt (encodes_iff _ v).2 he))
  · simp [div_eq_mul_inv]

theorem noReference : NoReference := by
  intro F K B _ _ _ _ _ n m s T hT
  refine ⟨?_, fun h ω y τ hf d hd d' hd' => funext fun t =>
    ((T h t).eq_digit ω y _ (hf t) (hd t)).trans ((T h t).eq_digit ω y _ (hf t) (hd' t)).symm⟩
  let x : Fin n × Fin m → B ⊕ Fin s → F := fun i => (T i.1 i.2).x
  refine le_trans (chance_mono _ (E' := fun ω => ∃ P ∈ Finset.univ.powersetCard 2,
      ∃ i ∈ P, ∃ j ∈ P, x i ≠ x j ∧ comb ω (x i) = comb ω (x j)) fun ω h => ?_)
    ((chance_exists_le _ _ _ (ε := 1 / (Fintype.card F : ℝ≥0∞) ^ s) fun P hP => ?_).trans ?_)
  · by_contra hn
    have good : ∀ i j, comb ω (x i) = comb ω (x j) → x i = x j := fun i j hc => by_contra fun hx =>
      hn ⟨{i, j}, Finset.mem_powersetCard_univ.2 (Finset.card_pair fun e => hx (e ▸ rfl)), i, by simp, j, by simp, hx, hc⟩
    have fit : ∀ (i : Fin n × Fin m) y, (T i.1 i.2).Fits ω y ↔ comb ω (x i) = y := fun i y => by
      rw [Tree.Fits, hT, funext_iff]; rfl
    refine h fun y => ?_
    by_cases hy : ∃ i, comb ω (x i) = y
    · obtain ⟨i, rfl⟩ := hy
      refine ⟨x i, rfl, fun h => binds_of fun t hf p => ?_⟩
      rw [hT]
      exact congrFun (good (h, t) i ((fit (h, t) _).1 hf)) p
    · have hv : comb ω (Sum.elim (0 : B → F) y) = y := funext fun r => by simp [comb]
      exact ⟨_, hv, fun h => binds_of fun t hf => absurd ⟨(h, t), ((fit (h, t) _).1 hf).trans hv⟩ hy⟩
  · obtain ⟨i, j, -, rfl⟩ := Finset.card_eq_two.1 (Finset.mem_powersetCard_univ.1 hP)
    by_cases hx : x i = x j
    · rw [chance_false _ ?_]
      · exact zero_le
      · rintro ω ⟨a, ha, b, hb, hab, -⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all
    · refine (chance_mono _ fun ω h r => ?_).trans (chance_ker (z := fun p => x i p - x j p) fun h =>
        hx (funext fun p => sub_eq_zero.1 (congrFun h p)))
      obtain ⟨a, ha, b, hb, hab, hc⟩ := h
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rw [comb_sub, sub_eq_zero]
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hab
      · exact congrFun hc r
      · exact (congrFun hc r).symm
      · exact absurd rfl hab
  · simp [div_eq_mul_inv, Nat.mul_comm]

theorem honestProver : HonestProver := by
  intro F K V B _ _ _ _ _ _ _ n m s e k d x ω
  let c : Fin s → V := fun r => ∑ b, ω r b • x b
  conv_rhs => rw [← unif_map_equiv (Equiv.addRight c), PMF.map_comp]
  congr 1
  funext μ
  have hy : comb ω (Sum.elim x μ) = μ + c := funext fun r => rfl
  refine Prod.ext hy (funext fun h => funext fun t => funext fun r => ?_)
  show comb ω (fun p => k h t p + e h t (Sum.elim x μ p) • d h t) r = comb ω (k h t) r + e h t ((μ + c) r) • d h t
  rw [comb_add, comb_smul, comb_map, hy]

theorem splitViews : SplitViews := by
  intro F K V B _ _ _ _ _ _ _ m s T v ω y' d hT
  refine ⟨fun ω' r b hω => ?_, forall_congr' fun t => ?_⟩
  · have := chance_single fun t => (T t).M (.inl b) + (ω r b - ω' r b)⁻¹ •
      ((T t).gap ω' y' r • d t - (comb ω (T t).M r - comb ω' (T t).M r))
    rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at this
    refine (chance_mono _ fun u h => funext fun t => ?_).trans this.le
    rw [← (split_row _ ω ω' y' _ _ b).1 (h t) r, inv_smul_smul₀ (sub_ne_zero.2 hω), add_sub_cancel]
  · have gap : ∀ r, (T t).gap ω y' r = (T t).e (y' r - comb ω v r) := fun r => by
      rw [Tree.gap, map_sub, (hT t).fits ω r]
    simp only [Tree.passes_iff, gap, sub_self, smul_eq_zero]
    exact ⟨fun h ⟨r, hr⟩ => (h r).resolve_left hr, fun h r => or_iff_not_imp_left.2 fun hr => h ⟨r, hr⟩⟩

end LastingTransfers.Proof
