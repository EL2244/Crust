import Ogive.Proof.Plan.Terms
/-! # Cells read through a map -/
noncomputable section
namespace Ogive.Shifts
open Classical Function Common Common.Hop
open scoped ENNReal
variable {C : Type} {V : C → Type} {ν : (c : C) → PMF (V c)}

abbrev Maps (V : C → Type) := (c : C) → Option (V c → V c)
/-- The left table holds the values of the right one under their maps. -/
def Rel (s t : Maps V × Tab V) : Prop := s.1 = t.1 ∧ ∀ c, (s.1 c = none ∧ s.2 c = none ∧ t.2 c = none) ∨
  ∃ φ v, s.1 c = some φ ∧ t.2 c = some v ∧ s.2 c = some (φ v)
theorem law_eq (b : Bool) (x : Call ν) (s : Maps V × Tab V) : (game ν b).law x s = (lazyT ν (call x.c) s.2).map fun r =>
    (if b then (s.1 x.c).getD x.φ r.1 else r.1, update s.1 x.c (some ((s.1 x.c).getD x.φ)), r.2) := by
  have key {β : Type} (f : V x.c → V x.c × β) : (lazyT ν (raise (lower (f <$> call x.c))) s.2).map (fun r => (r.1.1, r.1.2, r.2)) =
      (lazyT ν (call x.c) s.2).map fun r => ((f r.1).1, (f r.1).2, r.2) := by rw [raise_lower, lazyT_map, PMF.map_comp]; rfl
  exact key _
theorem coupled (x : Call ν) {s t : Maps V × Tab V} (h : Rel s t) : ∃ (ρ : PMF (V x.c)) (u v : V x.c → V x.c × Maps V × Tab V),
    (game ν false).law x s = ρ.map u ∧ (game ν true).law x t = ρ.map v ∧ ∀ b, (u b).1 = (v b).1 ∧ Rel (u b).2 (v b).2 := by
  obtain ⟨m, S⟩ := s; obtain ⟨m', T⟩ := t; obtain ⟨rfl, h⟩ : m = m' ∧ _ := h
  rw [law_eq, law_eq]
  rcases h x.c with ⟨e, e₀, e₁⟩ | ⟨φ, v, e, e₁, e₀⟩
  · refine ⟨ν x.c, fun y => (x.φ y, update m x.c (some x.φ), update S x.c (some (x.φ y))),
      fun y => (x.φ y, update m x.c (some x.φ), update T x.c (some y)), ?_, ?_, fun y => ⟨rfl, rfl, fun c => ?_⟩⟩
    · rw [call, lazyT_ask_none _ e₀, PMF.map_bind]
      conv_lhs => arg 1; rw [← x.keeps]
      rw [PMF.bind_map]
      simp only [comp_def, lazyT_ret, PMF.pure_map, show m x.c = none from e, Option.getD_none]; rfl
    · rw [call, lazyT_ask_none _ e₁, PMF.map_bind]
      simp only [lazyT_ret, PMF.pure_map, show m x.c = none from e, Option.getD_none]; rfl
    · by_cases k : c = x.c
      · subst k; exact .inr ⟨x.φ, y, by simp, by simp, by simp⟩
      · simpa only [update_of_ne k] using h c
  · have k : update m x.c (some φ) = m := update_eq_self_iff.2 (show m x.c = _ from e).symm
    refine ⟨.pure v, fun _ => (φ v, m, S), fun _ => (φ v, m, T), ?_, ?_, fun _ => ⟨rfl, rfl, h⟩⟩
    · rw [call, lazyT_ask_some _ e₀]
      simp only [lazyT_ret, PMF.pure_map, show m x.c = _ from e, Option.getD_some, k]; rfl
    · rw [call, lazyT_ask_some _ e₁]
      simp only [lazyT_ret, PMF.pure_map, show m x.c = _ from e, Option.getD_some, k]; rfl
theorem rel_start : Rel (V := V) (fun _ => none, fun _ => none) (fun _ => none, fun _ => none) := ⟨rfl, fun _ => .inl ⟨rfl, rfl, rfl⟩⟩
end Shifts
open Common Common.Hop Shifts in
theorem shiftsCells : ShiftsCells := fun C V ν B => by
  refine le_antisymm (chance_le (game ν false) (game ν true) Rel (fun F F' e => ?_) (fun x s t F F' r k => ?_) (fun _ _ _ _ => le_rfl) B)
    (chance_le (game ν true) (game ν false) (fun t s => Rel s t) (fun F F' e => ?_) (fun x t s F F' r k => ?_) (fun _ _ _ _ => le_rfl) B)
  · exact (avg_pure _ _).trans_le ((e () _ _ rel_start).trans_eq (avg_pure (((), fun _ => none), fun _ => none) fun y => F' (y.1.1, y.1.2, y.2)).symm)
  · obtain ⟨ρ, u, v, e, e', h⟩ := coupled x r
    rw [e, e']
    exact (avg_map ρ u F).trans_le ((avg_le_avg fun b _ => (k _ _ _ (h b).2).trans_eq (congrArg F' (Prod.ext (h b).1 rfl))).trans_eq (avg_map ρ v F').symm)
  · exact (avg_pure _ _).trans_le ((e () _ _ rel_start).trans_eq (avg_pure (((), fun _ => none), fun _ => none) fun y => F' (y.1.1, y.1.2, y.2)).symm)
  · obtain ⟨ρ, u, v, e, e', h⟩ := coupled x r
    rw [e, e']
    exact (avg_map ρ v F).trans_le ((avg_le_avg fun b _ => (k _ _ _ (h b).2).trans_eq (congrArg F' (Prod.ext (h b).1.symm rfl))).trans_eq (avg_map ρ u F').symm)
end Ogive
