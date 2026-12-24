import Common.Hops.Proof.On
import Common.Tools.Prog
import Rime.Estimates.Repair.Model.Protocol
import Rime.Estimates.Repair.Proof.ToolSpec
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Still.Keygen.Shown.M
open Classical Function Shared.Games Common
open scoped ENNReal
variable {N P H X : Type} {Y : X → Type} (places : X → List P) (pos : H → P)
def tableHost : (c : Many.Call N places pos) → List (H × N) →
    Prog (Many.Cell N H X) (Many.Cell.Ans Y) (Many.Call.Reply Y places pos c × List (H × N))
  | .ask x ns, s => .ask (.point x (Many.marked places pos s x ns)) fun y => .ret (y, s)
  | .eval x ns _, s => .ask (.point x ns) fun y => .ret (y, s)
  | .reveal h, s => .ask (.name h) fun n => .ret (n, if h ∈ s.map (·.1) then s else s ++ [(h, n)])
variable [Fintype N] [Nonempty N] (νY : (x : X) → PMF (Y x))
def tabled : Game Unit (Many.Call.Reply (N := N) Y places pos) Bool :=
  Hop.box (V := Many.Cell.Ans Y) (Many.Cell.law νY) [] (tableHost places pos) fun _ => True
def Names (s t : List (H × N) × Tab (Many.Cell.Ans (N := N) (H := H) Y)) : Prop := s.1 = t.1 ∧
  (∀ x ns, s.2 (.point x ns) = t.2 (.point x ns)) ∧ ∀ h, t.2 (.name h) = (s.1.find? (·.1 = h)).map (·.2)
theorem names_cell {s t : List (H × N) × Tab (Many.Cell.Ans (N := N) (H := H) Y)} (r : Names s t) (c : Many.Cell N H X)
    (hc : ∀ h, c ≠ .name h) (F F' : c.Ans Y × _ → ℝ≥0∞) (u : ∀ y s' t', Names s' t' → F (y, s') ≤ F' (y, t')) :
    avg ((lazyT (Many.Cell.law νY) (.ask c fun y => .ret (y, s.1)) s.2).map fun r => (r.1.1, r.1.2, r.2)) F ≤
    avg ((lazyT (Many.Cell.law νY) (.ask c fun y => .ret (y, t.1)) t.2).map fun r => (r.1.1, r.1.2, r.2)) F' := by
  have e : s.2 c = t.2 c := by
    cases c with
    | point x ns => exact r.2.1 x ns
    | name h => exact (hc h rfl).elim
  cases h : s.2 c with
  | some y =>
    rw [lazyT_ask_some _ h, lazyT_ask_some _ (e ▸ h), lazyT_ret, lazyT_ret, PMF.pure_map, PMF.pure_map, avg_pure, avg_pure]
    exact u _ _ _ r
  | none =>
    rw [lazyT_ask_none _ h, lazyT_ask_none _ (e ▸ h)]
    simp only [lazyT_ret, PMF.map_bind, PMF.pure_map, avg_bind, avg_pure]
    refine ENNReal.tsum_le_tsum fun y => mul_le_mul_right (u y (s.1, update s.2 c (some y)) (t.1, update t.2 c (some y)) ⟨r.1, fun x ns => ?_, fun h => ?_⟩) _
    · by_cases e : Many.Cell.point x ns = c
      · subst e; simp
      · simp only [update_of_ne e]; exact r.2.1 x ns
    · simp only [update_of_ne (hc h).symm]; exact r.2.2 h
theorem names_show {l : List (H × N)} {T T' : Tab (Many.Cell.Ans (N := N) (H := H) Y)} (r : Names (l, T) (l, T')) (h : H)
    (F F' : N × _ → ℝ≥0∞) (u : ∀ y s' t', Names s' t' → F (y, s') ≤ F' (y, t')) :
    avg ((lazyT (Many.Cell.law νY) (match l.find? (·.1 = h) with
      | some p => .ret (p.2, l)
      | none => .draw (unif N) fun n => .ret (n, l ++ [(h, n)])) T).map fun r => (r.1.1, r.1.2, r.2)) F ≤
    avg ((lazyT (Many.Cell.law νY) (tableHost places pos (.reveal h) l) T').map fun r => (r.1.1, r.1.2, r.2)) F' := by
  have e : T' (.name h) = _ := r.2.2 h
  simp only [tableHost]
  cases hf : l.find? (·.1 = h) with
  | some p =>
    have hm : h ∈ l.map (·.1) := List.mem_map.2 ⟨p, List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf⟩
    rw [hf] at e
    rw [lazyT_ask_some _ e, if_pos hm, lazyT_ret, lazyT_ret, PMF.pure_map, PMF.pure_map, avg_pure, avg_pure]
    exact u _ _ _ r
  | none =>
    have hm : h ∉ l.map (·.1) := by
      intro hm; obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm; simpa using List.find?_eq_none.1 hf p hp
    rw [hf] at e
    rw [lazyT_ask_none _ e, lazyT_draw]
    simp only [if_neg hm, lazyT_ret, PMF.map_bind, PMF.pure_map, avg_bind, avg_pure]
    refine ENNReal.tsum_le_tsum fun y => mul_le_mul_right (u y (l ++ [(h, y)], T) (l ++ [(h, y)], update T' (.name h) (some y))
      ⟨rfl, fun x ns => ?_, fun h' => ?_⟩) _
    · exact (r.2.1 x ns).trans (update_of_ne (by simp) _ _).symm
    · by_cases e' : h' = h
      · subst e'; simp [List.find?_append, hf]
      · refine (update_of_ne (by simpa using e') _ _).trans ((r.2.2 h').trans ?_)
        simp [List.find?_append, Ne.symm e']
theorem late_le (B : Caller (Many.Call.Reply (N := N) Y places pos)) :
    (Many.late places pos νY).chance B ≤ (tabled places pos νY).chance B := by
  refine chance_le _ _ (Names (Y := Y)) (fun F F' u => ?_) (fun x s t F F' r u => ?_) (fun a s t r => le_rfl) B
  · show avg (PMF.pure _) _ ≤ avg (PMF.pure _) _
    rw [avg_pure, avg_pure]; exact u _ _ _ ⟨rfl, fun _ _ => rfl, fun _ => rfl⟩
  · obtain ⟨l, T⟩ := s; obtain ⟨l', T'⟩ := t; obtain rfl : l = l' := r.1
    simp only [Game.law, Many.late, tabled, Hop.box, Game.on, raise_lower]
    cases x with
    | ask x ns => exact names_cell νY r (.point x _) (by simp) F F' u
    | eval x ns ok => exact names_cell νY r (.point x ns) (by simp) F F' u
    | reveal h => exact names_show places pos νY r h F F' u
end Rime.Estimates.Repair.Still.Keygen.Shown.M
