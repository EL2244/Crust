import Ogive.Proof.Terms.Ledger
/-! # Terms: bounds on the total of a tariff -/
noncomputable section
namespace Ogive.Terms
open Classical Function Common Common.Hop
open scoped ENNReal
variable {β : Type} {l : List β} {f : β → ℝ≥0∞} {p ε : ℝ≥0∞}

theorem sum_le_length (h : ∀ b ∈ l, f b ≤ p) : (l.map f).sum ≤ l.length * p := by
  simpa using List.sum_le_card_nsmul (l.map f) p (List.forall_mem_map.2 h)
theorem sum_eq_zero (h : ∀ b ∈ l, f b = 0) : (l.map f).sum = 0 := List.sum_eq_zero (List.forall_mem_map.2 h)
/-- At most k entries meet P and cost p, and the others cost ε. -/
theorem sum_le_count (P : β → Prop) {k : ℕ} (c : (l.filter P).length ≤ k) (h : ∀ b ∈ l, P b → f b ≤ p) (h' : ∀ b ∈ l, ¬ P b → f b ≤ ε) :
    (l.map f).sum ≤ k * p + l.length * ε := by
  rw [← ((List.filter_append_perm (fun b => decide (P b)) l).map f).sum_eq, List.map_append, List.sum_append]
  refine add_le_add ((sum_le_length fun b m => h b (List.mem_filter.1 m).1 (by simpa using (List.mem_filter.1 m).2)).trans (by gcongr))
    ((sum_le_length fun b m => h' b (List.mem_filter.1 m).1 (by simpa using (List.mem_filter.1 m).2)).trans ?_)
  gcongr; exact List.length_filter_le _ _
theorem length_filter_le_card (n : l.Nodup) (P : β → Prop) (F : Finset β) (h : ∀ b ∈ l, P b → b ∈ F) : (l.filter P).length ≤ F.card := by
  rw [← List.toFinset_card_of_nodup (n.filter _)]
  exact Finset.card_le_card fun b m => by
    have := List.mem_filter.1 (List.mem_toFinset.1 m); exact h b this.1 (by simpa using this.2)
/-- A map to a finite type tells the entries that meet P apart. -/
theorem length_filter_le_of_inj (n : l.Nodup) (P : β → Prop) {K : Type} [Fintype K] (κ : β → K)
    (h : ∀ b ∈ l, ∀ b' ∈ l, P b → P b' → κ b = κ b' → b = b') : (l.filter P).length ≤ Fintype.card K := by
  rw [← List.length_map κ]
  refine List.Nodup.length_le_card ((n.filter _).map_on fun b m b' m' e => ?_)
  exact h b (List.mem_filter.1 m).1 b' (List.mem_filter.1 m').1 (by simpa using (List.mem_filter.1 m).2) (by simpa using (List.mem_filter.1 m').2) e
theorem sum_le_finset (n : l.Nodup) (F : Finset β) (h : ∀ b ∈ l, b ∈ F → f b ≤ p) (h' : ∀ b ∈ l, b ∉ F → f b ≤ ε) :
    (l.map f).sum ≤ F.card * p + l.length * ε := sum_le_count (· ∈ F) (by convert length_filter_le_card n (· ∈ F) F fun _ _ m => m) h h'
theorem sum_le_inj (n : l.Nodup) (P : β → Prop) {K : Type} [Fintype K] (κ : β → K)
    (k : ∀ b ∈ l, ∀ b' ∈ l, P b → P b' → κ b = κ b' → b = b') (h : ∀ b ∈ l, P b → f b ≤ p) (h' : ∀ b ∈ l, ¬ P b → f b ≤ ε) :
    (l.map f).sum ≤ Fintype.card K * p + l.length * ε := sum_le_count P (length_filter_le_of_inj n P κ k) h h'
/-- At most one entry meets P. -/
theorem sum_le_one (n : l.Nodup) (P : β → Prop) (k : ∀ b ∈ l, ∀ b' ∈ l, P b → P b' → b = b') (h : ∀ b ∈ l, P b → f b ≤ p)
    (h' : ∀ b ∈ l, ¬ P b → f b ≤ ε) : (l.map f).sum ≤ p + l.length * ε := by
  simpa using sum_le_inj n P (fun _ => ()) (fun b m b' m' x y _ => k b m b' m' x y) h h'
/-- At most one entry has a cost. -/
theorem sum_le_single (n : l.Nodup) (k : ∀ b ∈ l, ∀ b' ∈ l, f b ≠ 0 → f b' ≠ 0 → b = b') (h : ∀ b ∈ l, f b ≤ p) : (l.map f).sum ≤ p := by
  simpa using sum_le_one (ε := 0) n (f · ≠ 0) k (fun b m _ => h b m) fun b _ e => (not_not.1 e).le

namespace Tariff
variable {𝒯 : Terms} (τ : 𝒯.Tariff) {s : 𝒯.State}
/-- Each handle against all others of the list. -/
theorem pairs_le {l : List 𝒯.H} (n : l.Nodup) : τ.pairs l ≤ (l.map fun h => ((l.filter (· ≠ h)).map (τ.pair h)).sum).sum := by
  induction l with
  | nil => exact le_rfl
  | cons h l ih =>
    have ⟨m, n⟩ := List.nodup_cons.1 n
    rw [pairs, List.map_cons, List.sum_cons]
    refine add_le_add (sum_sublist ?_ fun _ _ => le_rfl) ((ih n).trans (List.sum_le_sum fun d _ => sum_sublist ?_ fun _ _ => le_rfl))
    · rw [List.filter_cons_of_neg (by simp), List.filter_eq_self.2 fun d r => by simpa using fun e : d = h => m (e ▸ r)]
    · exact (List.sublist_cons_self h l).filter _
/-- A bound c h on the pairs of h, which is read on any part of the list without h. -/
theorem pairs_le_sum {l : List 𝒯.H} (n : l.Nodup) {c : 𝒯.H → ℝ≥0∞}
    (h : ∀ d ∈ l, ∀ l' : List 𝒯.H, l'.Nodup → d ∉ l' → (∀ e ∈ l', e ∈ l) → (l'.map (τ.pair d)).sum ≤ c d) : τ.pairs l ≤ (l.map c).sum :=
  (τ.pairs_le n).trans (List.sum_le_sum fun d m => h d m _ (n.filter _) (by simp) fun _ r => (List.mem_filter.1 r).1)
theorem pairs_eq_zero {l : List 𝒯.H} (n : l.Nodup) (h : ∀ d ∈ l, ∀ e ∈ l, d ≠ e → τ.pair d e = 0) : τ.pairs l = 0 :=
  le_antisymm ((τ.pairs_le_sum n (c := fun _ => 0) fun d m l' _ r k => (sum_eq_zero fun e u => h d m e (k e u) fun x => r (x ▸ u)).le).trans
    (sum_eq_zero fun _ _ => rfl).le) zero_le
theorem asks_le {c : ℝ≥0∞} (h : ∀ z ∈ s.asked, (s.made.map (τ.ask z)).sum ≤ c) : τ.asks s ≤ s.asked.length * c := sum_le_length h
/-- The total from a cost for each public call, each handle and each test, and from counts. -/
theorem total_le (t : s.Tidy) {c₁ c₂ c₃ : ℝ≥0∞} {n₁ n₂ n₃ n : ℕ} (h₁ : ∀ z ∈ s.asked, (s.made.map (τ.ask z)).sum ≤ c₁)
    (h₂ : ∀ d ∈ s.made, ∀ l' : List 𝒯.H, l'.Nodup → d ∉ l' → (∀ e ∈ l', e ∈ s.made) → (l'.map (τ.pair d)).sum ≤ c₂)
    (h₃ : ∀ u ∈ s.tried, τ.test u ≤ c₃) (k₁ : s.asked.length ≤ n₁) (k₂ : s.made.length ≤ n₂) (k₃ : s.tried.length ≤ n₃) (k : s.count ≤ n) :
    τ.total s ≤ n₁ * c₁ + n₂ * c₂ + n₃ * c₃ + τ.γ * (n ^ 2 / 2) := by
  unfold total
  gcongr
  · exact (τ.asks_le h₁).trans (by gcongr)
  · exact (τ.pairs_le_sum t.nodup h₂).trans ((sum_le_length fun _ _ => le_rfl).trans (by gcongr))
  · exact (sum_le_length h₃).trans (by gcongr)
  · exact (Nat.cast_le.2 (tri_mono k)).trans (tri_le n)
end Tariff

/-! ## The mass of a mark -/
variable {𝒯 : Terms} {ρ : PMF β} {m : β → Option 𝒯.D}
theorem peak_le (h : ∀ d, ρ.toOuterMeasure {y | m y = some d} ≤ p) : peak ρ m ≤ p := iSup_le h
theorem peak_none (h : ∀ y, m y = none) : peak ρ m = 0 := le_antisymm (peak_le fun d => by simp [h]) zero_le
/-- The mark reads a part of the answer, whose law has no mass above p. -/
theorem peak_le_of_map {γ : Type} (π : β → γ) (i : γ → 𝒯.D) (hi : Injective i) (e : ∀ y, m y = some (i (π y))) (h : ∀ c, ρ.map π c ≤ p) :
    peak ρ m ≤ p := peak_le fun d => by
  by_cases k : ∃ c, i c = d
  · obtain ⟨c, rfl⟩ := k
    have : {y | m y = some (i c)} = π ⁻¹' {c} := Set.ext fun y => by simp [e, hi.eq_iff]
    rw [this, ← PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply_singleton]; exact h c
  · have : {y | m y = some d} = ∅ := Set.eq_empty_of_forall_notMem fun y r => k ⟨π y, Option.some.inj ((e y).symm.trans r)⟩
    simp [this]
theorem peak_unif [Fintype β] [Nonempty β] {m : β → Option 𝒯.D} (i : β → 𝒯.D) (hi : Injective i) (e : ∀ y, m y = some (i y)) :
    peak (unif β) m ≤ (Fintype.card β : ℝ≥0∞)⁻¹ := peak_le_of_map id i hi e fun c => by rw [PMF.map_id, PMF.uniformOfFintype_apply]
end Ogive.Terms
