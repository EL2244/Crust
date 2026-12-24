import Rime.Mldsa87.Proof.ToolLookClashBase
noncomputable section
namespace Quantum.Deep.Looks
open Classical Finset Function
namespace Clashing
variable {C Y : Type} [Fintype C] [Fintype Y] {L : Finset C} {x : C} {D : DB C Y}
def Loose (L : Finset C) (x : C) (D : DB C Y) : Prop := ∃ c u, c ∉ L ∧ c ≠ x ∧ D c = some u ∧ D x = some u
def Listed (L : Finset C) (x : C) (D : DB C Y) : Prop := ∃ c u, c ∈ L ∧ D c = some u ∧ D x = some u
omit [Fintype C] [Fintype Y]
theorem off {c : C} {u : Y} (h : update D x none c = some u) : c ≠ x ∧ D c = some u := by
  have ne : c ≠ x := by rintro rfl; simp at h
  exact ⟨ne, by rwa [update_of_ne ne] at h⟩
theorem both_new (h : Both (insert x L) D) : Both L (update D x none) := by
  obtain ⟨c, c', u, n, n', ne, e, e'⟩ := h
  rw [mem_insert, not_or] at n n'
  exact ⟨c, c', u, n.2, n'.2, ne, by rwa [update_of_ne n.1], by rwa [update_of_ne n'.1]⟩
theorem one_new (h : One (insert x L) D) : One L (update D x none) ∨ ¬ One L (update D x none) ∧ Loose L x D := by
  refine or_iff_not_imp_left.2 fun r => ⟨r, ?_⟩
  obtain ⟨c, c', u, n, ne, e, e'⟩ := h
  rw [mem_insert, not_or] at n
  by_cases k : c' = x
  · exact ⟨c, u, n.2, n.1, e, k ▸ e'⟩
  · exact absurd ⟨c, c', u, n.2, ne, by rwa [update_of_ne n.1], by rwa [update_of_ne k]⟩ r
theorem clash_new (h : Clash x D) :
    ¬ One L (update D x none) ∧ Loose L x D ∨ ¬ One L (update D x none) ∧ Listed L x D := by
  obtain ⟨r, c, u, ne, e, e'⟩ := h
  have r' : ¬ One L (update D x none) := fun ⟨c, c', u, _, k⟩ => r ⟨c, c', u, notMem_empty c, k⟩
  by_cases k : c ∈ L
  exacts [.inr ⟨r', c, u, k, e, e'⟩, .inl ⟨r', c, u, k, ne, e, e'⟩]
theorem both_old (hx : x ∉ L) (h : Both L (update D x none) ∨ ¬ One L (update D x none) ∧ Loose L x D) : Both L D := by
  rcases h with ⟨c, c', u, n, n', ne, e, e'⟩ | ⟨-, c, u, n, ne, e, e'⟩
  exacts [⟨c, c', u, n, n', ne, (off e).2, (off e').2⟩, ⟨c, x, u, n, hx, ne, e, e'⟩]
theorem one_old (hx : x ∉ L) (h : One L (update D x none) ∨ ¬ One L (update D x none) ∧ Listed L x D) : One L D := by
  rcases h with ⟨c, c', u, n, ne, e, e'⟩ | ⟨-, c, u, n, e, e'⟩
  exacts [⟨c, c', u, n, ne, (off e).2, (off e').2⟩, ⟨x, c, u, hx, fun k => hx (k ▸ n), e', e⟩]
variable [Fintype C] [Fintype Y] [Nonempty Y]
theorem block (hS : Shrinks) (hx : x ∉ L) {m : ℕ} (w : DB C Y → ℂ) (hw : ∀ D, w D ≠ 0 → #{c | c ∉ L ∧ D c ≠ none} ≤ m) :
    heft (Clash x) (opened x w) + 2 * heft (One (insert x L)) (opened x w) + 6 * heft (Both (insert x L)) (opened x w) ≤
      2 * heft (One L) w + 6 * heft (Both L) w + (12 * m + 4 * #L) / Fintype.card Y * heft (fun _ => True) w := by
  have s0 : heft (fun D => Both L (update D x none)) (opened x w) ≤ heft (fun D => Both L (update D x none)) w :=
    hS C Y x w _ fun D o => by rw [update_idem]
  have s1 : heft (fun D => One L (update D x none)) (opened x w) ≤ heft (fun D => One L (update D x none)) w :=
    hS C Y x w _ fun D o => by rw [update_idem]
  have u := heft_opened x w (P := fun D => ¬ One L (update D x none) ∧ Loose L x D) (k := m)
    (fun D ⟨_, _, _, _, _, _, e⟩ => by simp [e]) fun D o h ho => by
      refine le_trans (card_le_card fun y hy => ?_) ((card_held D {c | c ∉ L ∧ update D x o c ≠ none}).trans (hw _ ho))
      obtain ⟨-, c, v, n, ne, e, e'⟩ := ((@mem_filter _ _ (_) _ _).1 hy).2
      rw [update_of_ne ne] at e; rw [update_self] at e'; cases e'
      exact mem_filter.2 ⟨mem_univ _, c, mem_filter.2 ⟨mem_univ _, n, by rw [update_of_ne ne, e]; simp⟩, e⟩
  have l := heft_opened x w (P := fun D => ¬ One L (update D x none) ∧ Listed L x D) (k := #L)
    (fun D ⟨_, _, _, _, _, e⟩ => by simp [e]) fun D o h _ => by
      refine le_trans (card_le_card fun y hy => ?_) (card_held D L)
      obtain ⟨-, c, v, n, e, e'⟩ := ((@mem_filter _ _ (_) _ _).1 hy).2
      rw [update_of_ne (by rintro rfl; exact hx n)] at e; rw [update_self] at e'; cases e'
      exact mem_filter.2 ⟨mem_univ _, c, n, e⟩
  have a := heft_cover (fun D => clash_new (L := L) (x := x) (D := D)) (opened x w)
  have b := heft_cover (fun D => one_new (L := L) (x := x) (D := D)) (opened x w)
  have c := heft_mono (fun D => both_new (L := L) (x := x) (D := D)) (opened x w)
  have d := heft_parts (fun D => both_old (D := D) hx) (fun D h ⟨c, c', u, n, _, k⟩ => h.1 ⟨c, c', u, n, k⟩) w
  have e := heft_parts (fun D => one_old (D := D) hx) (fun D h => h.1) w
  have f : (12 * m + 4 * #L) / Fintype.card Y * heft (fun _ => True) w = 3 * (4 * m / Fintype.card Y * heft (fun _ => True) w) +
      4 * (#L : ℕ) / Fintype.card Y * heft (fun _ => True) w := by ring
  linarith
end Clashing
open Quantum.Deep.Looks.Clashing in
theorem clashes (hS : Shrinks) : Clashes := by
  intro B C Y U A _ _ _ _ _ _ L x m ψ hx hψ ψ'
  have few (b Γ D) (h : ψ (b, D, Γ) ≠ 0) : #{c | c ∉ L ∧ D c ≠ none} ≤ m := by simpa [Few] using hψ _ h
  refine ⟨fun i hi => ?_, ?_, ?_⟩
  · have h : i.2.1 x ≠ none := fun e => hi (if_pos e)
    obtain ⟨o, ho⟩ : ∃ o, ψ (i.1, update i.2.1 x o, i.2.2) ≠ 0 := by
      by_contra n
      push Not at n
      have e := n (i.2.1 x)
      rw [update_eq_self] at e
      exact hi (by simp [ψ', openR, opened, e, n])
    refine le_trans (card_le_card fun c hc => ?_) (few _ _ _ ho)
    simp only [mem_filter, mem_univ, true_and, mem_insert, not_or] at hc ⊢
    exact ⟨hc.2.1.2, by rw [update_of_ne hc.2.1.1]; exact hc.2.2⟩
  · refine (pow_le_pow_iff_left₀ (Rot.len_nonneg _) (Rot.len_nonneg _) two_ne_zero).1 ?_
    rw [len_sq_eq, len_sq_eq]
    exact sum_le_sum fun b _ => sum_le_sum fun Γ _ => hS C Y x _ _ fun _ _ => Iff.rfl
  · simp only [size_sq, len_sq_eq, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun b _ => sum_le_sum fun Γ _ => block hS hx _ (few b Γ)
end Quantum.Deep.Looks
