import RimeCapped.Levers.Proof.Any.Rejection.Facts
/-! # How each public update moves the views -/
noncomputable section
namespace RimeCapped.Levers.Any.Teams
open Classical Finset Function Common Levers.Row
open Any.Core (Record Attempt Team Stage)
variable {G : Sharing} {κ : Choice} {A : Mat} {g : Seed → Out} {key : Key G} {t t' : Shared G} {n : Name G} {u : Try G}

theorem view_put {u' : Try G} (ha : t'.log.attempts = update t.log.attempts n (some u')) (ht : t'.taken = t.taken) (hn : n ∉ t.taken) :
    t'.view = update t.view n u'.view := funext fun i => by
  by_cases e : i = n
  · subst e; rw [update_self, Shared.view, ht, if_neg hn, ha, update_self]; rfl
  · rw [update_of_ne e, Shared.view, Shared.view, ht, ha, update_of_ne e]
theorem view_drawn (W : Wf key t) (i ℓ join l keys) : (t.drawn κ i ℓ join l keys).view = update t.view (t.next i) (.fresh l) := funext fun m => by
  have team (o : Option (Try G)) : (o.map fun u => if ∃ x ∈ join, m.1 ∈ x.S.honest ∧ m.2 = x.num m.1 then { u with team := some (t.next i) } else u).elim
      View.gone Try.view = o.elim .gone Try.view := by
    rcases o with _ | u
    · rfl
    · simp only [Option.map_some, Option.elim_some]; split_ifs <;> rfl
  rw [Shared.view, Shared.drawn, drawn_attempts, team]
  by_cases e : m = t.next i
  · subst e; rw [if_neg (W.next_not_taken i), update_self, update_self]; rfl
  · rw [update_of_ne e, update_of_ne e]; rfl
theorem view_fresh (W : Wf key t) (h : t.log.attempts n = some u) (s : u.stage = .drawn) : t.view n = .fresh u.val.low := by
  rw [W.view_eq h (by simp [s]), Try.view, s, W.unkept n u h (by simp [s]), W.untried n u h s]; rfl
theorem view_dropped (W : Wf key t) (h : t.log.attempts n = some u) (s : u.stage = .drawn) : (t.dropped n u).view = t.view := by
  rw [view_put (t := t) (t' := t.dropped n u) rfl rfl (W.not_taken h (by simp [s])), update_eq_self_iff, view_fresh W h s, Try.view, W.untried n u h s]; rfl
theorem view_refined (W : Wf key t) (h : t.log.attempts n = some u) (s : u.stage = .drawn) (e I b) :
    (t.refined κ n u e I b).view = update t.view n (.refined u.val.low I b) := by
  rw [view_put (t := t) (t' := t.refined κ n u e I b) rfl rfl (W.not_taken h (by simp [s]))]; cases b <;> rfl
theorem view_unkept (W : Wf key t) (h : t.log.attempts n = some u) (s : u.stage ∈ [.drawn, .dropped, .kept]) (k : u.kept = none) :
    t.view n = u.val.tried.elim (.fresh u.val.low) (.refined u.val.low · false) := by
  have e : u.stage ≠ .answered := by rintro e; simp [e] at s
  rw [W.view_eq h e, Try.view, k]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at s
  rcases s with s | s | s <;> rw [s]
theorem view_kept (W : Wf key t) (h : t.log.attempts n = some u) (s : u.stage ∈ [.drawn, .dropped, .kept]) {v} (k : u.kept = some v) :
    t.view n = .refined u.val.low v.I true := by
  have e : u.stage ≠ .answered := by rintro e; simp [e] at s
  rw [W.view_eq h e, Try.view, k]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at s
  rcases s with s | s | s <;> rw [s]
theorem view_ended (hn : n ∉ t.taken) : (t.ended n u).view = update t.view n .gone := view_put (t := t) (t' := t.ended n u) rfl rfl hn
theorem view_revealed (hn : n ∉ t.taken) {v} (hv : u.kept = some v) (aim I k r o) :
    (t.revealed g n u aim I k r o).view = update t.view n (.aimed v.I (point k + modq r)) := by
  have e : Try.view { u with stage := .shown, val := { u.val with w := point k + modq r } } = .aimed v.I (point k + modq r) := by
    rw [Try.view, hv]
  rw [← e, Shared.revealed]
  rcases t.log.aims n u aim with _ | z
  · exact view_put (t := t) rfl rfl hn
  · simp only [Option.elim_some]; split_ifs <;> exact view_put (t := t) rfl rfl hn
theorem view_shown (W : Wf key t) (h : t.log.attempts n = some u) (s : u.stage = .shown) {v} (hv : u.kept = some v) :
    t.view n = .aimed v.I u.val.w := by rw [W.view_eq h (by simp [s]), Try.view, s, hv]
theorem view_flagged (hn : n ∉ t.taken) {v} (hv : u.kept = some v) (T I y b) : (t.flagged κ key n u T I y b).view =
    update t.view n (if b then .flagged v.I u.val.w T.val (key.rest n.1 T.S) else .gone) := by
  rw [view_put (t := t) (t' := t.flagged κ key n u T I y b) rfl rfl hn]
  cases b
  · rfl
  · simp only [if_true, Try.view, hv]
theorem view_answered (W : Wf key t) (h : t.log.attempts n = some u) (s : u.stage = .flagged) (T I) : (t.answered n u T I).view = t.view := by
  rw [view_put (t := t) (t' := t.answered n u T I) rfl rfl (W.not_taken h (by simp [s])), update_eq_self_iff, W.view_eq h (by simp [s]), Try.view, Try.view, s]
  cases u.kept <;> rfl
theorem view_released (W : Wf key t) (h : t.log.attempts n = some u) (s : u.stage = .flagged) (T I) :
    (t.released κ key n u T I).view = fun i => if i ∈ members T then .gone else t.view i := funext fun i => by
  rw [← view_answered W h s T I, Shared.view, Shared.view]
  by_cases m : i ∈ members T
  · rw [if_pos m]; exact if_pos (List.mem_append_left _ m)
  · rw [if_neg m]; exact if_congr (List.mem_append.trans (or_iff_right m)) rfl rfl
end RimeCapped.Levers.Any.Teams
