import AllLive.Proof.Box.LateAskLaw
import AllLive.Proof.Box.FreshBind
/-! # Binds, flags and responses on the two laws of states -/
noncomputable section
namespace AllLive.Proof.Late
open Classical Common Common.Hop Function
open Finset hiding image
open scoped ENNReal
open Rime.Core.Late (prodL from_at length_of)
open Rime.Core.Anew (fixed_sample)
variable {r : Row} {C S : Finset r.Party} {qs : ℕ} {G : Bytes → Out} {m : Held.State r} {n : ℕ} {i : r.Party}

theorem left_at {v b} (hv : v ∈ (prodL (m.contents.map (leftLaw C m.k.a.2 m.k.x))).support) (hb : v[n]? = some b) :
    ∃ c Y, m.contents[n]? = some c ∧ b = again c Y := by
  obtain ⟨c, hc, e⟩ := from_at hv hb; obtain ⟨Y, -, rfl⟩ := mem_left e; exact ⟨c, Y, hc, rfl⟩
theorem right_at {v b} (hv : v ∈ (prodL (m.contents.map (rightLaw C m.k.a.2 m.k.x))).support) (hb : v[n]? = some b) :
    ∃ c pl, m.contents[n]? = some c ∧ b = { bare m.k.a.2 c with plan := pl } := by
  obtain ⟨c, hc, e⟩ := from_at hv hb; obtain ⟨pl, rfl, -⟩ := mem_right e; exact ⟨c, pl, hc, rfl⟩
theorem left_room {v} (hv : v ∈ (prodL (m.contents.map (leftLaw C m.k.a.2 m.k.x))).support) : Held.Room qs v i ↔ Held.Room qs m.contents i := by
  rw [Held.Room, Held.Room, count_of hv fun c b hb => by obtain ⟨Y, -, rfl⟩ := mem_left hb; exact again_some Y i]
theorem right_room {v} (hv : v ∈ (prodL (m.contents.map (rightLaw C m.k.a.2 m.k.x))).support) : Inner.Room qs v i ↔ Held.Room qs m.contents i := by
  rw [Inner.Room, Held.Room, count_of (P := fun c => (c.y i).isSome) hv fun c b hb => by obtain ⟨pl, rfl, -⟩ := mem_right hb; simp [bare]]
theorem all_put {α : Type} {f : r.Party → Option α} {a : α} : (∀ j ∉ C, (update f i (some a) j).isSome) ↔ ∀ j ∉ C, j ≠ i → (f j).isSome :=
  forall₂_congr fun j _ => by
    by_cases e : j = i
    · subst e; simp
    · simp [e]

theorem step_bind (off : r.Wraps) : StepLe (C := C) (S := S) qs G (.bind n i off) := by
  intro m F F' hm H
  by_cases h : ∃ c ∈ m.contents[n]?, ¬ m.k.lost ∧ i ∉ C ∧ c.y i = none ∧ Held.Room qs m.contents i
  swap
  · refine idle hm H none (fun v hv => ?_) fun v hv => ?_
    · simp only [lstep, Held.answer, fill]
      rcases hb : v[n]? with _ | b
      · rfl
      obtain ⟨c, Y, hc, rfl⟩ := left_at hv hb
      exact congrArg (fixed G) (if_neg fun u => h ⟨c, hc, u.1, u.2.1, (again_none Y i).1 u.2.2.1, (left_room hv).1 u.2.2.2⟩)
    · simp only [rstep, staging, rightOf]
      rcases hb : v[n]? with _ | b
      · rfl
      obtain ⟨c, pl, hc, rfl⟩ := right_at hv hb
      exact congrArg (fixed G) (if_neg fun u => h ⟨c, hc, u.1, u.2.1, Option.map_eq_none_iff.1 u.2.2.1, (right_room hv).1 u.2.2.2⟩)
  obtain ⟨c, hc, nl, hi, hy, room⟩ := h
  have ok := hm.1 c (List.mem_of_getElem? hc)
  have cl {v} (hv : v ∈ (prodL (m.contents.map (leftLaw C m.k.a.2 m.k.x))).support) (Y) :
      ¬ m.k.lost ∧ i ∉ C ∧ (again c Y).y i = none ∧ Held.Room qs v i := ⟨nl, hi, (again_none Y i).2 hy, (left_room hv).2 room⟩
  have cr {v} (hv : v ∈ (prodL (m.contents.map (rightLaw C m.k.a.2 m.k.x))).support) :
      ¬ m.k.lost ∧ i ∉ C ∧ (bare m.k.a.2 c).w i = none ∧ Inner.Room qs v i := ⟨nl, hi, by simp [bare, hy], (right_room hv).2 room⟩
  have el (Y y) : (¬ c.spoilt ∧ ∀ j ∉ C, (update (again c Y).y i (some y) j).isSome) ↔ c.spoilt = false ∧ ∀ j ∉ C, j ≠ i → (c.y j).isSome := by
    simp only [all_put, again_some, Bool.not_eq_true]
  have er (w) : (¬ c.spoilt ∧ ∀ j ∉ C, (update (bare m.k.a.2 c).w i (some w) j).isSome) ↔ c.spoilt = false ∧ ∀ j ∉ C, j ≠ i → (c.y j).isSome := by
    simp only [all_put, bare, Option.isSome_map, Bool.not_eq_true]
  let re (w : Fin r.K → Vec 6 Fq) : Option r.Wraps := some fun k => r.cell (w k)
  by_cases last : c.spoilt = false ∧ ∀ j ∉ C, j ≠ i → (c.y j).isSome
  · refine lift hm H hc (fun v hv b hb => ?_) (fun v hv b hb => ?_) (core_last ok hi hy last.1 last.2 (unif (Fin r.K → Fin 8 → Out)) re
      (fun w o k => pickOn (r := r) (tab m) m.k.t (Inner.cellsAt m.k.a.2 (off k) (w k)) (o k))
      fun w o => m.set.puts (fun k => Inner.points c.mu (Inner.cellsAt m.k.a.2 (off k) (w k))) o)
    · obtain ⟨c', Y, hc', rfl⟩ := left_at hv hb
      obtain rfl : c = c' := Option.some.inj (hc.symm.trans hc')
      have := Fresh.answer_done C qs G (g := tab m) (st := fill m v) (off := off) hb (cl hv Y) ((el Y 0).2 last) m.set true
      rw [show ({ fill m v with g := some (tab m), set := m.set } : Held.State r) = fill m v by rw [← g_some hm]; rfl] at this
      rw [lstep, this, PMF.map_bind]
      refine congrArg _ (funext fun y => ?_)
      rw [if_pos rfl, PMF.map_comp]
      refine congrArg (PMF.map · _) (funext fun o => ?_)
      simp only [Fresh.doneState, fill, ← g_some hm, if_true]; rfl
    · obtain ⟨c', pl, hc', rfl⟩ := right_at hv hb
      obtain rfl : c = c' := Option.some.inj (hc.symm.trans hc')
      simp only [rstep, staging, rightOf, hb]
      refine (congrArg (fixed G) (if_pos (cr hv))).trans ?_
      rw [fixed_bind, fixed_sample, PMF.map_bind]
      refine congrArg _ (funext fun w => (congrArg (fixed G) (if_pos ((er w).2 last))).trans ?_)
      rw [fixed_bind, fixed_sample, PMF.map_bind]
      refine congrArg _ (funext fun o => ?_)
      rw [fixed_bind, fixed_sample, PMF.map_comp]; rfl
  · refine lift hm H hc (fun v hv b hb => ?_) (fun v hv b hb => ?_) (core_some ok hi hy re m.set)
    · obtain ⟨c', Y, hc', rfl⟩ := left_at hv hb
      obtain rfl : c = c' := Option.some.inj (hc.symm.trans hc')
      simp only [lstep, Held.answer, fill, hb]
      refine (congrArg (fixed G) (if_pos (cl hv Y))).trans ?_
      rw [fixed_bind, fixed_sample, PMF.map_comp]
      exact congrArg _ (funext fun y => congrArg (fixed G) (if_neg fun u => last ((el Y y).1 u)))
    · obtain ⟨c', pl, hc', rfl⟩ := right_at hv hb
      obtain rfl : c = c' := Option.some.inj (hc.symm.trans hc')
      simp only [rstep, staging, rightOf, hb]
      refine (congrArg (fixed G) (if_pos (cr hv))).trans ?_
      rw [fixed_bind, fixed_sample, PMF.map_comp]
      exact congrArg _ (funext fun w => congrArg (fixed G) (if_neg fun u => last ((er w).1 u)))

theorem step_flag (hV : 0 < r.V) (streams) : StepLe (C := C) (S := S) qs G (.flag n i streams) := by
  intro m F F' hm H
  by_cases h : ∃ c ∈ m.contents[n]?, (c.y i).isSome ∧ c.flags i = none
  swap
  · refine idle hm H none (fun v hv => ?_) fun v hv => ?_
    · simp only [lstep, Held.answer, fill]
      rcases hb : v[n]? with _ | b
      · rfl
      obtain ⟨c, Y, hc, rfl⟩ := left_at hv hb
      dsimp only; split
      · rename_i y e1 e2; exact (h ⟨c, hc, (again_some Y i).symm.trans (by rw [e1]; rfl), e2⟩).elim
      · rfl
    · simp only [rstep, staging, rightOf]
      rcases hb : v[n]? with _ | b
      · rfl
      obtain ⟨c, pl, hc, rfl⟩ := right_at hv hb
      exact congrArg (fixed G) (if_neg fun u => h ⟨c, hc, by simpa [bare] using u.1, u.2⟩)
  obtain ⟨c, hc, hy, nf⟩ := h
  have ok := hm.1 c (List.mem_of_getElem? hc)
  have core : Core C m.k.a.2 m.k.x c (fun b => (flags r (m.k.x i) (fun k => c.picks.elim (Inner.steered streams k) fun p => (p k).map (·.c))
      (ys b i)).map fun f => (some f, mark b i f, m.set))
      fun b => (flagsW m.k.a.2 (m.k.x i) i (Inner.steered streams) b).map fun f => (some f, markW b i f, m.set) := by
    rcases hp : c.picks with _ | p
    · exact core_open hV ok hy nf hp _ _
    · exact core_done ok hy nf hp _ _
  refine lift hm H hc (fun v hv b hb => ?_) (fun v hv b hb => ?_) core
  · obtain ⟨c', Y, hc', rfl⟩ := left_at hv hb
    obtain rfl : c = c' := Option.some.inj (hc.symm.trans hc')
    have e : (again c Y).y i = some (ys (again c Y) i) := by
      obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 ((again_some Y i).trans hy); rw [ys, e]; rfl
    have f : (again c Y).flags i = none := nf
    rw [← test_flags, PMF.map_comp, PMF.map_comp]
    generalize ys (again c Y) i = y at e
    simp only [lstep, Held.answer, fill, hb, e, f]
    rw [fixed_bind, fixed_sample]; rfl
  · obtain ⟨c', pl, hc', rfl⟩ := right_at hv hb
    obtain rfl : c = c' := Option.some.inj (hc.symm.trans hc')
    simp only [rstep, staging, rightOf, hb]
    refine (congrArg (fixed G) (if_pos ⟨by simpa [bare] using hy, nf⟩)).trans ?_
    rw [fixed_map, fixed_sample, PMF.map_comp]; rfl

theorem step_respond (hV : 0 < r.V) (want) : StepLe (C := C) (S := S) qs G (.respond n i want) := by
  intro m F F' hm H
  by_cases h : ∃ c ∈ m.contents[n]?, c.asked i = none ∧ ∃ f ∈ c.flags i, Wanted f want
  swap
  · refine idle hm H none (fun v hv => ?_) fun v hv => ?_
    · simp only [lstep, Held.answer, fill]
      rcases hb : v[n]? with _ | b
      · rfl
      obtain ⟨c, Y, hc, rfl⟩ := left_at hv hb
      exact congrArg PMF.pure (if_neg fun u => h ⟨c, hc, u⟩)
    · simp only [rstep, staging, rightOf]
      rcases hb : v[n]? with _ | b
      · rfl
      obtain ⟨c, pl, hc, rfl⟩ := right_at hv hb
      exact congrArg (fixed G) (if_neg fun u => h ⟨c, hc, u⟩)
  obtain ⟨c, hc, na, f, hf, w⟩ := h
  refine lift hm H hc (fun v hv b hb => ?_) (fun v hv b hb => ?_) (core_ask hV (hm.1 c (List.mem_of_getElem? hc)) na hf w m.set)
  · obtain ⟨c', Y, hc', rfl⟩ := left_at hv hb
    obtain rfl : c = c' := Option.some.inj (hc.symm.trans hc')
    simp only [lstep, Held.answer, fill, hb]
    rw [PMF.pure_map]
    exact congrArg PMF.pure (if_pos ⟨na, f, hf, w⟩)
  · obtain ⟨c', pl, hc', rfl⟩ := right_at hv hb
    obtain rfl : c = c' := Option.some.inj (hc.symm.trans hc')
    simp only [rstep, staging, rightOf, hb]
    refine (congrArg (fixed G) (if_pos ⟨na, f, hf, w⟩)).trans ?_
    rw [fixed_map, fixed_sample, PMF.map_comp]; rfl
end AllLive.Proof.Late
