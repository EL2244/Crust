import Base.ResThm
namespace Frm.Ad.Pad
open Skel Skel.Prog Skel.Dist Comp
variable {L V α : Type} [DecidableEq L]

/-- A table on the labels in R. Other calls stop. -/
def fixedOn (R : List L) (f : L → V) : Step Unit L V := fun _ l => if l ∈ R then .pure (f l, ()) else .zero
def lazyOn (R : List L) (u : List V) : Step (Table L V) L V := fun τ l => if l ∈ R then lazy u τ l else .zero
def table (u : List V) (v : V) (R : List L) : Dist (L → V) := prodF (fun _ => unif u) (fun _ => v) R
def fill (τ : Table L V) (f : L → V) : L → V := fun l => (look τ l).getD (f l)
variable {u : List V} {v : V} {R : List L}

theorem table_again (hu : u ≠ []) (hn : R.Nodup) {l : L} (hl : l ∈ R) (G : (L → V) → Rat) :
    (table u v R).E G = (unif u).E fun x => (table u v R).E fun f => G (setAt f l x) := by
  unfold table
  rw [prodF_extract _ _ hn hl v]
  refine E_congr _ fun x => ?_
  refine Eq.trans ?_ (prodF_extract _ _ hn hl v fun f => G (setAt f l x)).symm
  simp only [setAt_setAt, E_const, mass_unif hu, Rat.one_mul]
theorem fixed_eq (hu : u ≠ []) (hn : R.Nodup) (T : Prog L V α) (g : α → Rat) : ∀ τ : Table L V,
    (table u v R).E (fun f => (T.run (fixedOn R (fill τ f)) ()).E fun r => g r.1) = (T.run (lazyOn R u) τ).E fun r => g r.1 := by
  induction T with
  | ret x =>
    intro τ; simp only [E_ret, E_const]
    rw [show (table u v R).mass = 1 from prodF_mass _ (fun _ => mass_unif hu) _, Rat.one_mul]
  | coin d k ih => intro τ; simp only [E_coin]; rw [E_comm]; exact E_congr _ fun b => ih b τ
  | ask l k ih =>
    intro τ
    simp only [E_ask, fixedOn, lazyOn]
    by_cases hl : l ∈ R
    · simp only [hl, if_true, E_pure]
      cases h : look τ l with
      | some y => rw [E_lazy_some h, ← ih]; simp only [fill, h, Option.getD_some]
      | none =>
        rw [E_lazy_none h, table_again hu hn hl]
        refine E_congr _ fun y => ?_
        rw [← ih]
        refine E_congr _ fun f => ?_
        have e : fill τ (setAt f l y) = fill ((l, y) :: τ) f := funext fun x => by
          by_cases c : l = x
          · subst c; simp [fill, look, h]
          · simp [fill, look, c, setAt_ne _ _ (Ne.symm c)]
        rw [e]; simp [fill, look]
    · simp only [hl, if_false, E_zero_dist, E_zero]
theorem lazyOn_le (T : Prog L V α) {g : α → Rat} (hg : ∀ x, 0 ≤ g x) (τ : Table L V) :
    (T.run (lazyOn R u) τ).E (fun r => g r.1) ≤ (T.run (lazy u) τ).E fun r => g r.1 :=
  run_sim (· = ·) (fun s s' q h f f' k n => by
    subst h; unfold lazyOn; split
    · exact E_mono _ fun r => k _ _ _ rfl
    · rw [E_zero_dist]; exact E_nonneg _ n) T τ τ rfl _ _ (fun _ _ _ _ => Rat.le_refl) fun _ => hg _
/-- A program asks on finitely many labels. -/
theorem covered (ha : ∀ y, y ∈ u) (T : Prog L V α) : ∃ R₀ : List L, ∀ R, R₀ ⊆ R → ∀ τ (g : α → Rat),
    (T.run (lazy u) τ).E (fun r => g r.1) = (T.run (lazyOn R u) τ).E fun r => g r.1 := by
  induction T with
  | ret x => exact ⟨[], fun _ _ _ _ => by simp only [E_ret]⟩
  | coin d k ih =>
    refine ⟨d.atoms.flatMap fun p => Classical.choose (ih p.1), fun R h τ g => ?_⟩
    simp only [E_coin]
    exact E_congr_supp fun b ⟨w, hw, _⟩ => Classical.choose_spec (ih b) R (fun x hx => h (List.mem_flatMap.2 ⟨_, hw, hx⟩)) τ g
  | ask l k ih =>
    refine ⟨l :: u.flatMap fun y => Classical.choose (ih y), fun R h τ g => ?_⟩
    simp only [E_ask, lazyOn, h List.mem_cons_self, if_true]
    exact E_congr _ fun r => Classical.choose_spec (ih r.1) R
      (fun x hx => h (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨_, ha _, hx⟩))) _ g

/-- To compare two programs over a table drawn at first use, compare them over tables drawn at the start. -/
theorem lazy_le {β : Type} (ha : ∀ y, y ∈ u) (v : V) (T : Prog L V α) (T' : Prog L V β) {g : α → Rat} {g' : β → Rat} (hg : ∀ x, 0 ≤ g' x)
    (h : ∀ R : List L, R.Nodup → (table u v R).E (fun f => (T.run (fixedOn R f) ()).E fun r => g r.1) ≤
      (table u v R).E fun f => (T'.run (fixedOn R f) ()).E fun r => g' r.1) :
    (T.run (lazy u) []).E (fun r => g r.1) ≤ (T'.run (lazy u) []).E fun r => g' r.1 := by
  obtain ⟨R₀, h0⟩ := covered ha T
  obtain ⟨R, hn, hR⟩ := exists_cover R₀
  have hu := List.ne_nil_of_mem (ha v)
  rw [h0 R hR, ← fixed_eq (v := v) hu hn]
  refine Rat.le_trans (h R hn) (Rat.le_trans (le_of_eq' (fixed_eq hu hn T' g' [])) (lazyOn_le T' hg []))

end Frm.Ad.Pad
