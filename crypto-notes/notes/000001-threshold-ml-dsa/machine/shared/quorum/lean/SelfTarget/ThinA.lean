import SelfTarget.ThinSym
import SelfTarget.Deg
import Model.Base
/-! Independent marks on a list of places. -/
namespace Threshold.Target.Th
open Skel Skel.Dist Classical
variable {T W C J α β : Type}

noncomputable def marks (d : Dist β) (b : β) (l : List W) : Dist (W → β) := prodF (fun _ => d) (fun _ => b) l
theorem marks_cons (d : Dist β) (b : β) (x : W) (l : List W) (F : (W → β) → Rat) :
    (marks d b (x :: l)).E F = d.E fun v => (marks d b l).E fun e => F (setAt e x v) := by
  simp only [marks, prodF, E_bind, E_map]
theorem marks_nil (d : Dist β) (b : β) (F : (W → β) → Rat) : (marks d b ([] : List W)).E F = F fun _ => b := by
  simp only [marks, prodF, E_pure]
theorem marks_mass {d : Dist β} (h : d.mass = 1) (b : β) (l : List W) : (marks d b l).mass = 1 := prodF_mass _ (fun _ => h) l
theorem marks_congr {d d' : Dist β} (h : Eqv d d') (b : β) (l : List W) (F : (W → β) → Rat) :
    (marks d b l).E F = (marks d' b l).E F := prodF_congr _ (fun _ _ => h) F
theorem marks_map (d : Dist α) (φ : α → β) (a : α) (l : List W) (F : (W → β) → Rat) :
    (marks (d.map φ) (φ a) l).E F = (marks d a l).E fun e => F fun w => φ (e w) := by
  induction l generalizing F with
  | nil => rw [marks_nil, marks_nil]
  | cons x l ih =>
    rw [marks_cons, marks_cons, E_map]
    refine E_congr _ fun v => (ih _).trans (E_congr _ fun e => congrArg F (funext fun w => ?_))
    unfold setAt
    split <;> rfl
theorem marks_row (d : Dist β) (b : β) (c : C) (m : List J) (rest : List (C × J)) (F : (C × J → β) → Rat) :
    (marks d b (m.map (c, ·) ++ rest)).E F = (marks d b m).E fun y => (marks d b rest).E fun z =>
      F fun w => if w.1 = c ∧ w.2 ∈ m then y w.2 else z w := by
  induction m generalizing F with
  | nil =>
    rw [marks_nil]
    exact E_congr _ fun z => congrArg F (funext fun w => (if_neg fun h => nomatch h.2).symm)
  | cons j m ih =>
    rw [List.map_cons, List.cons_append, marks_cons, marks_cons]
    refine E_congr _ fun v => (ih _).trans (E_congr _ fun y => E_congr _ fun z => congrArg F (funext fun w => ?_))
    obtain ⟨w1, w2⟩ := w
    unfold setAt
    by_cases h1 : w1 = c <;> by_cases h2 : w2 = j <;> simp [h1, h2]
theorem marks_pairs (d : Dist β) (b : β) (l : List C) {m : List J} (hm : ∀ j, j ∈ m) (F : (C × J → β) → Rat) :
    (marks d b (MM.pairs l m)).E F = (marks (marks d b m) (fun _ => b) l).E fun z => F fun w => z w.1 w.2 := by
  induction l generalizing F with
  | nil => exact (marks_nil ..).trans (marks_nil (W := C) (marks d b m) (fun _ => b) fun z => F fun w => z w.1 w.2).symm
  | cons c l ih =>
    rw [MM.pairs_cons, marks_row, marks_cons]
    refine E_congr _ fun y => (ih _).trans (E_congr _ fun z => congrArg F (funext fun w => ?_))
    unfold setAt
    by_cases h : w.1 = c <;> simp [h, hm]
theorem swp_swp (a b x : W) : swp a b (swp a b x) = x := by
  unfold swp
  by_cases h1 : x = a <;> by_cases h2 : x = b <;> by_cases h3 : b = a <;> simp_all
theorem marks_swap (d : Dist β) (b₀ : β) {u : List W} {a b : W} (ha : a ∈ u) (hb : b ∈ u) (F : (W → β) → Rat) :
    (marks d b₀ u).E (fun z => F fun w => z (swp a b w)) = (marks d b₀ u).E F := by
  by_cases e : b = a
  · subst e
    refine E_congr _ fun z => congrArg F (funext fun w => congrArg z ?_)
    unfold swp
    split
    · next h => exact h.symm
    · rfl
  · have hb' := (List.mem_erase_of_ne e).2 hb
    unfold marks
    rw [prod_pull d b₀ ha, prod_pull d b₀ ha]
    simp only [prod_pull d b₀ hb']
    rw [E_comm]
    refine E_congr _ fun x => E_congr _ fun y => E_congr _ fun z => congrArg F (funext fun w => ?_)
    have e' : ¬ a = b := fun h => e h.symm
    unfold swp setAt
    by_cases h1 : w = a
    · simp [h1, e]
    · by_cases h2 : w = b
      · simp [h2, e]
      · simp [h1, h2]
theorem filter_swap {u : List W} (hu : u.Nodup) (all : ∀ w, w ∈ u) (a b : W) (z : W → Bool) :
    ((u.filter z).map (swp a b)).Perm (u.filter fun w => z (swp a b w)) := by
  refine (List.perm_ext_iff_of_nodup (MM.nodup_map_of_injOn _ (hu.filter _) fun x _ y _ h => ?_) (hu.filter _)).2 fun w => ?_
  · rw [← swp_swp a b x, h, swp_swp]
  · rw [List.mem_map, List.mem_filter]
    refine ⟨fun ⟨x, hx, e⟩ => ⟨all _, ?_⟩, fun h => ⟨_, List.mem_filter.2 ⟨all _, h.2⟩, swp_swp ..⟩⟩
    rw [← e, swp_swp]
    exact (List.mem_filter.1 hx).2
/-- Injections into the marked places. -/
theorem mixed (d : Dist Bool) (w₀ : W) {l : List T} (hl : l.Nodup) {u : List W} (hu : u.Nodup) (all : ∀ w, w ∈ u)
    {f : (T → W) → Rat} (loc : Local l f) : ((marks d false u).E fun z => (inj w₀ l (u.filter z)).E f) =
      ((marks d false u).E fun z => (inj w₀ l (u.filter z)).mass) * (inj w₀ l u).E f := by
  have s := sym w₀ hl hu ((marks d false u).bind fun z => inj w₀ l (u.filter z)) (fun ι h => by
    obtain ⟨z, -, hz⟩ := supp_bind h
    exact ⟨fun x _ => all _, (inj_supp w₀ hl (hu.filter _) hz).2⟩) (fun a ha b hb g lg => by
    rw [E_bind, E_bind, ← marks_swap d false ha hb fun z => (inj w₀ l (u.filter z)).E g]
    refine E_congr _ fun z => ?_
    rw [inj_map (swp a b) w₀ l _ g, inj_base _ w₀ l _ lg, inj_perm w₀ l (filter_swap hu all a b z)]) loc
  rw [E_bind] at s
  rw [s, Dist.mass, E_bind]
  rfl
theorem count_rows (z : C × J → Bool) (c : C) {l : List C} (hl : l.Nodup) (m : List J) :
    (((MM.pairs l m).filter z).map (·.1)).count c = if c ∈ l then (m.map fun j => z (c, j)).count true else 0 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have n := List.nodup_cons.1 hl
    have row : ((((m.map (x, ·)).filter z).map (·.1)).count c) = if x = c then (m.map fun j => z (c, j)).count true else 0 := by
      clear ih
      induction m with
      | nil => simp
      | cons j m ih =>
        rw [List.map_cons, List.filter_cons]
        by_cases e : x = c
        · subst e
          cases h : z (x, j) <;> simp_all
        · cases h : z (x, j) <;> simp_all
    rw [MM.pairs_cons, List.filter_append, List.map_append, List.count_append, row, ih n.2]
    by_cases e : x = c
    · subst e; simp [n.1]
    · have e' : ¬ c = x := fun h => e h.symm
      simp [e, e']
theorem tree_all (v₀ : W) (l : List T) {g : (T → W) → Rat} (hg : Test g) (loc : Local l g) : Tree l.length 1 g := by
  induction l generalizing g with
  | nil =>
    rw [show g = fun _ => g fun _ => v₀ from funext fun F => loc _ _ fun _ h => nomatch h]
    exact .leaf _ (hg _).1 (hg _).2
  | cons x l ih =>
    have e : g = fun F => (fun s G => g (setAt G x s)) (F x) F := funext fun F => congrArg g (funext fun y => by
      unfold setAt
      split
      · next h => rw [h]
      · rfl)
    rw [e]
    refine .read x (fun s G => g (setAt G x s)) fun s => ih (g := fun G => g (setAt G x s)) (fun _ => hg _) fun F F' h =>
      loc _ _ fun y hy => ?_
    unfold setAt
    split
    · rfl
    · next n => exact h y ((List.mem_cons.1 hy).resolve_left n)
end Threshold.Target.Th
