import Gyre.Async.Proof.Model.BasicGroup
set_option linter.unusedSectionVars false
namespace Gyre.Async.Quantum
open Gyre.Async Gyre.Async.Basic
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
def isDealt (y : Fact P A) : Bool := y matches .dealt ..
def count (xs : List (Proc P A)) : ℕ := (xs.map fun x => x.mem.countP isDealt).sum
theorem kind_six {y : Fact P A} (h : isDealt y) : factKind y = 6 := by
  cases y <;> first | rfl | cases h
theorem none_dealt {l : List (Fact P A)} (h : ∀ y ∈ l, factKind y ≠ 6) : l.countP isDealt ≤ 1 := by
  rw [List.countP_eq_zero.2 fun y hy e => h y hy (kind_six e)]; omega
theorem act_dealt {c : Ctx K A P} {F au x b r} (h : c.act F au x b = some r) : r.facts.countP isDealt ≤ 1 := by
  by_cases hb : 6 ∈ actKinds b
  · rcases b with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ | _ | (_ | _ | _ | _ | _) | _ | _ | _ | _ <;>
      simp [actKinds, dealKinds, calcKinds, outKinds] at hb
    simp only [Ctx.act, Ctx.actDealing, Ctx.actDeal, Option.bind_eq_some_iff] at h
    obtain ⟨y, -, prev, -, h⟩ := h
    obtain ⟨-, rfl⟩ := ite_some h
    simp [isDealt, List.countP_cons, List.countP_eq_zero]
  · exact none_dealt fun y hy e => hb (e ▸ act_kinds h y hy)
theorem count_set {xs : List (Proc P A)} {i x y k} (hx : xs[i]? = some x)
    (h : y.mem.countP isDealt ≤ x.mem.countP isDealt + k) : count (xs.set i y) ≤ count xs + k := by
  induction xs generalizing i with
  | nil => simp at hx
  | cons z xs ih =>
    cases i with
    | zero => obtain rfl : z = x := by simpa using hx
              simp only [count, List.set_cons_zero, List.map_cons, List.sum_cons]; omega
    | succ i => have := ih (i := i) (by simpa using hx)
                simp only [count, List.set_cons_succ, List.map_cons, List.sum_cons] at this ⊢; omega
theorem count_add {σ : State P A} {pid x} (hx : σ.running pid = some x) {r : Res P A}
    (h : r.facts.countP isDealt ≤ 1) : count (σ.add pid x r).procs ≤ count σ.procs + 1 :=
  count_set (filter_some hx) (by simp only [List.countP_append]; omega)
theorem step_count {c : Ctx K A P} {F a σ σ'} (h : c.step F a σ = some σ') : count σ'.procs ≤ count σ.procs + 1 := by
  have take {au x q m} : (c.take F au x q m).countP isDealt ≤ 1 :=
    none_dealt fun y hy => by have := take_kinds y hy; omega
  cases a <;> simp only [Ctx.step, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  · obtain ⟨-, rfl⟩ := ite_none_some h; simp [count]
  · obtain ⟨x, hx, rfl⟩ := h; exact count_set (filter_some hx) (by simp)
  · obtain ⟨x, hx, h⟩ := h; obtain ⟨-, rfl⟩ := ite_some h; exact count_add hx List.countP_le_length
  · obtain ⟨x, hx, r, h, rfl⟩ := h; exact count_add hx (act_dealt h)
  · obtain ⟨x, hx, y, -, h⟩ := h; obtain ⟨-, rfl⟩ := ite_some h; exact count_add hx take
  · obtain ⟨x, hx, h⟩ := h; obtain ⟨-, rfl⟩ := ite_some h; exact count_add hx take
  · obtain ⟨x, hx, h⟩ := h; obtain ⟨-, rfl⟩ := ite_some h; exact count_set (filter_some hx) (by simp)
end Gyre.Async.Quantum
