import Adaptive.Statement.Pool
import Adaptive.Proof.Views

namespace Adaptive.Pool

variable {m : ℕ} {X M : Type} [AddCommMonoid M]

theorem order_nodup (as : List (Act m)) : (order as).Nodup := by
  induction as with
  | nil => simp [order]
  | cons a as ih =>
    cases a with
    | total => exact ih
    | corrupt i =>
      simp only [order]
      split
      · exact ih
      · rename_i hi
        rw [List.nodup_append]
        exact ⟨ih, by simp, by rintro a ha b hb rfl; simp at hb; exact hi (hb ▸ ha)⟩

theorem order_prefix (a : Act m) (as : List (Act m)) : order as <+: order (a :: as) := by
  cases a with
  | total => exact List.prefix_rfl
  | corrupt i =>
    simp only [order]
    split
    · exact List.prefix_rfl
    · exact List.prefix_append _ _

theorem mem_order (i : Fin (m + 1)) (as : List (Act m)) : i ∈ order (.corrupt i :: as) := by
  simp only [order]; split <;> simp [*]

theorem same (f : X → M) (h : Fin (m + 1)) (l : List (Fin (m + 1))) (hl : h ∉ l)
    (e : {i // i ≠ h} ≃ Fin m) (he : ∀ i, (e i : ℕ) = l.idxOf i.1) (t : {i // i ≠ h} → X)
    (as : List (Act m)) (hp : order as <+: l) :
    replay (owned f h) t as = replay (pooled f) (t ∘ e.symm) as := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [replay]
    rw [ih ((order_prefix a as).trans hp)]
    congr 2
    cases a with
    | total =>
      simp only [owned, pooled]
      congr 1
      exact Fintype.sum_equiv e _ _ fun i => by simp
    | corrupt i =>
      have hi := mem_order i as
      have hne : i ≠ h := by rintro rfl; exact hl (hp.subset hi)
      have hidx : (order (.corrupt i :: as)).idxOf i = (e ⟨i, hne⟩ : ℕ) := by
        obtain ⟨r, rfl⟩ := hp
        rw [he, List.idxOf_append_of_mem hi]
      have hlt : (order (.corrupt i :: as)).idxOf i < m := by rw [hidx]; exact (e _).2
      simp only [owned, pooled, dif_pos hne, dif_pos hlt]
      congr 1
      have : (⟨_, hlt⟩ : Fin m) = e ⟨i, hne⟩ := Fin.ext hidx
      simp [this]

theorem claim : Claim := by
  intro m X M _ _ f h env n W hW
  have hcard : Fintype.card {i // i ≠ h} = m := by simp
  refine chance_eq _ _ (fun as => h ∉ order as) (by simp) (fun as hA => ?_) env n W hW
  let rest := (List.finRange (m + 1)).filter fun i => i ∉ order as ∧ i ≠ h
  let l := order as ++ rest
  have hmem : ∀ i, i ∈ l ↔ i ≠ h := by
    intro i
    simp only [l, rest, List.mem_append, List.mem_filter, List.mem_finRange, true_and,
      decide_eq_true_eq]
    constructor
    · rintro (a | a)
      · rintro rfl; exact hA a
      · exact a.2
    · intro a; by_cases b : i ∈ order as <;> simp [a, b]
  have hnd : l.Nodup := by
    rw [List.nodup_append]
    refine ⟨order_nodup as, (List.nodup_finRange _).filter _, ?_⟩
    rintro a ha b hb rfl
    simp [rest, ha] at hb
  have hlen : l.length = m := by
    rw [← List.toFinset_card_of_nodup hnd]
    have : l.toFinset = Finset.univ.erase h := by ext i; simp [hmem]
    simp [this]
  let g : {i // i ≠ h} → Fin m := fun i =>
    ⟨l.idxOf i.1, lt_of_lt_of_eq (List.idxOf_lt_length_iff.mpr ((hmem _).mpr i.2)) hlen⟩
  have hg : Function.Bijective g := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun a b hab => Subtype.ext ?_, by simp⟩
    exact (List.idxOf_inj ((hmem _).mpr a.2)).mp (congrArg Fin.val hab)
  let e := Equiv.ofBijective g hg
  refine ⟨Equiv.arrowCongr e (Equiv.refl X), fun t => ?_⟩
  exact same f h l (by simp [hmem]) e (fun _ => rfl) t as (List.prefix_append _ _)

end Adaptive.Pool
