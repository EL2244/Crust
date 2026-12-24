import Gyre.Async.Proof.Model.OutputPosition
import Gyre.Async.Statement.Model.Values

set_option linter.unusedSectionVars false

namespace Gyre.Async

namespace Secret

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]

theorem corrupt_positions {c : Ctx K A P} {s : Sid P A} {hs : List ℕ} (hr : c.committeeOk s.committee = true)
    (hset : positionSet s.n hs = true) (hc : ∀ h ∈ hs, c.honest s h = false) : hs.length ≤ s.f := by
  refine Nat.le_of_not_lt fun hlt => ?_
  obtain ⟨j, hj, p, hp, hq⟩ := Output.exists_honest c hr hset hlt
  have := hc j hj
  simp [Ctx.honest, Sid.party, hp, hq] at this

theorem corrupt_positions' {c : Ctx K A P} {s : Sid P A} {hs : List ℕ} (hr : c.committeeOk s.hd.target = true)
    (hset : positionSet s.n' hs = true) (hc : ∀ h ∈ hs, c.honest' s h = false) : hs.length ≤ s.f' := by
  refine Nat.le_of_not_lt fun hlt => ?_
  obtain ⟨j, hj, p, hp, hq⟩ := Output.exists_honest c hr hset hlt
  have := hc j hj
  simp [Ctx.honest', Sid.party', hp, hq] at this

theorem positionSet_filter {n : ℕ} {js : List ℕ} (p : ℕ → Bool) (h : positionSet n js = true) :
    positionSet n (js.filter p) = true := by
  simp only [positionSet, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h ⊢
  exact ⟨h.1.filter p, fun j hj => h.2 j (List.mem_of_mem_filter hj)⟩

theorem filter_split {α : Type} (p : α → Bool) (l : List α) :
    (l.filter p).length + (l.filter fun a => !p a).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases h : p a <;> simp [h] <;> omega

end Secret

end Gyre.Async
