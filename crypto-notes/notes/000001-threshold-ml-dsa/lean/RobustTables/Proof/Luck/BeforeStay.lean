import RobustTables.Proof.Luck.Plan

/-! # What stays while a batch runs -/
noncomputable section
namespace RobustTables.Luck
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open Firm
variable {p : Profile} {X : Firm p} {C C' : Finset p.Party} {key : Key} {Z : X.Cheats} {g : X.Fixed} {σ σ' σ'' : St Z}

/-- The roots and the names of a batch stay in a step that does not lock it. -/
theorem locked_beside {D : Act → Name → Prop} {b slot roots} (h : Locked C key b slot roots σ) (f : Fit C key σ') (s : Beside C D σ σ')
    (n : ¬ D .locks b) : Locked C key b slot roots σ' :=
  ⟨f, fun a ha => let ⟨m, e, t⟩ := h.named a ha; ⟨m, s.later.names _ _ e, t⟩, fun j hj => by rw [s.roots b n]; exact h.sent j hj⟩
/-- The true values of a named attempt stay. -/
theorem truth_later {s t : X.State} (h : Sane C key s) (l : Later s t) {a : Name} (n : s.1.names (some (.attempt a)) ≠ none) :
    g.truth C' t.1 t.2.2 a = g.truth C' s.1 s.2.2 a := by
  obtain ⟨m, e⟩ := Option.ne_none_iff_exists'.1 n
  funext j
  simp only [Fixed.truth, Front.at', e, l.names _ _ e, l.nonces a (h.named _ n)]
theorem honest_later {s t : X.State} (h : Sane C key s) (l : Later s t) {a : Name} (n : s.1.names (some (.attempt a)) ≠ none) :
    g.honest C' key t.1 t.2.2 a = g.honest C' key s.1 s.2.2 a := by
  funext j; simp only [Fixed.honest, truth_later h l n]
/-- A named attempt whose roots stay is foul later exactly if it is foul now. -/
theorem foul_beside (h : Sane C key σ.2.1) (l : Later σ.2.1 σ'.2.1) {a : Name} (n : σ.2.1.1.names (some (.attempt a)) ≠ none)
    (r : σ'.1.roots (X.batch (.attempt a)) = σ.1.roots (X.batch (.attempt a))) : Foul C C' key g σ' a ↔ Foul C C' key g σ a := by
  unfold Foul; rw [honest_later h l n]; simp only [Clean, r]
theorem later_trans {s t u : X.State} (h : Later s t) (h' : Later t u) : Later s u where
  key k e := h'.key k (h.key k e)
  made := h.made.trans h'.made
  names y m e := h'.names y m (h.names y m e)
  points a n := by
    obtain ⟨m, e⟩ := Option.ne_none_iff_exists'.1 n
    rw [h'.points a (by simp [h.names _ _ e]), h.points a n]
  desk y m e := h'.desk y m (h.desk y m e)
  nonces a n := (h'.nonces a (h.made n)).trans (h.nonces a n)
  kits a n := (h'.kits a (h.made n)).trans (h.kits a n)
  coins a n := (h'.coins a (h.made n)).trans (h.coins a n)
  shifts x y e := h'.shifts x y (h.shifts x y e)
  called j := (h.called j).trans (h'.called j)
  seen j n o e := by
    obtain ⟨o', e', l, c⟩ := h.seen j n o e
    obtain ⟨o'', e'', l', c'⟩ := h'.seen j n o' e'
    exact ⟨o'', e'', l'.trans l, c.trans c'⟩
/-- An attempt of a batch belongs to this batch. -/
theorem batch_of_mem {ε : ℝ} (ok : X.Ok ε) {a b : Name} : a ∈ X.attempts b ↔ X.batch (.attempt a) = b := by
  rw [← (ok.items b).2, attempts, List.mem_filterMap]
  exact ⟨fun ⟨y, hy, e⟩ => by cases y <;> simp_all, fun h => ⟨_, h, rfl⟩⟩

end RobustTables.Luck
