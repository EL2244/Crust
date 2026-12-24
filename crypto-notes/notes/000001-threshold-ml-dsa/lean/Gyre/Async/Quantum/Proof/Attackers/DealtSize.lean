import Gyre.Async.Proof.Model.BasicGroup
set_option linter.unusedSectionVars false
namespace Gyre.Async.Quantum
open Gyre.Async Gyre.Async.Basic
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
def Small : Fact P A → Prop
  | .ok (.committee r) => r.n ≤ 128 ∧ r.f < r.n
  | .joined s .. => s.n ≤ 128 ∧ s.f < s.n
  | .dealt _ ks _ => ks.length ≤ 128 ∧ ∀ k ∈ ks, k.length ≤ 128
  | _ => True
def AllSmall (xs : List (Proc P A)) : Prop := ∀ x ∈ xs, ∀ y ∈ x.mem, Small y
theorem small_of_kind {y : Fact P A} (h : factKind y ≠ 0 ∧ factKind y ≠ 2 ∧ factKind y ≠ 6) : Small y := by
  cases y <;> first | trivial | simp [factKind] at h
theorem act_small {c : Ctx K A P} {F au x b r} (h : c.act F au x b = some r) (h1 : F .joinUnapproved = false)
    (h2 : F .taskAnyCommittee = false) (hx : ∀ y ∈ x.mem, Small y) : ∀ y ∈ r.facts, Small y := by
  intro y hy
  have k := act_kinds h y hy
  by_cases e : factKind y ≠ 0 ∧ factKind y ≠ 2 ∧ factKind y ≠ 6
  · exact small_of_kind e
  have e : factKind y = 0 ∨ factKind y = 2 ∨ factKind y = 6 := by omega
  rcases b with (_ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ | _ | (_ | _ | _ | _ | _) | _ | _ | _ | _ <;>
    simp only [actKinds, dealKinds, calcKinds, outKinds, List.mem_cons, List.not_mem_nil, or_false] at k <;>
    try (exfalso; omega)
  · simp only [Ctx.act, Ctx.actDealing, Ctx.actDeal, Option.bind_eq_some_iff] at h
    obtain ⟨z, hz, prev, -, h₁⟩ := h
    obtain ⟨t, rfl⟩ := ite_some h₁
    have j := hx _ (live_some hz).2
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at t
    simp only [List.cons_append, List.mem_cons, List.nil_append, List.mem_map] at hy
    rcases hy with rfl | rfl | rfl | rfl | ⟨l, -, rfl⟩ <;> try trivial
    exact ⟨t.1.1.1.2 ▸ j.1, fun g hg => by have := t.1.1.2 g hg; have := j.1; have := j.2; omega⟩
  · obtain ⟨j, sh, -, -, -, -, t, -, rfl⟩ := actJoin_some h
    simp only [h1, h2, Bool.false_or, Bool.false_eq_true, if_false, Proc.approvesTask, Proc.has, Bool.and_eq_true,
      decide_eq_true_eq] at t
    obtain rfl := List.mem_singleton.1 hy
    exact hx (.ok (.committee _)) t.1.1
theorem small_set {xs : List (Proc P A)} {i} {y : Proc P A} (h : AllSmall xs) (hy : ∀ z ∈ y.mem, Small z) :
    AllSmall (xs.set i y) := fun x hx => (List.mem_or_eq_of_mem_set hx).elim (h x) fun e => e ▸ hy
theorem small_running {σ : State P A} {pid x} (h : AllSmall σ.procs) (hx : σ.running pid = some x) : ∀ y ∈ x.mem, Small y :=
  h x (List.mem_of_getElem? (filter_some hx))
theorem small_add {σ : State P A} {pid x} (h : AllSmall σ.procs) (hx : σ.running pid = some x) {r : Res P A}
    (hr : ∀ y ∈ r.facts, Small y) : AllSmall (σ.add pid x r).procs :=
  small_set h fun z hz => (List.mem_append.1 hz).elim (hr z) (small_running h hx z)
theorem step_small {c : Ctx K A P} {a σ σ'} (h : c.step .none a σ = some σ') (hσ : AllSmall σ.procs) : AllSmall σ'.procs := by
  have take {au x q m} : ∀ y ∈ c.take .none au x q m, Small y := fun y hy => small_of_kind (by have := take_kinds y hy; omega)
  cases a <;> simp only [Ctx.step, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  · obtain ⟨-, rfl⟩ := ite_none_some h
    exact fun x hx => (List.mem_append.1 hx).elim (hσ x) fun e => by obtain rfl := List.mem_singleton.1 e; simp
  · obtain ⟨x, hx, rfl⟩ := h; exact small_set hσ (small_running (x := x) hσ hx)
  · obtain ⟨x, hx, h₁⟩ := h
    obtain ⟨t, rfl⟩ := ite_some h₁
    refine small_add hσ hx fun y hy => ?_
    obtain rfl := List.mem_singleton.1 hy
    rename_i y
    cases y <;> try trivial
    simp only [Ctx.looseCommittee_none, Ctx.mayApprove, Ctx.committeeOk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at t
    rcases t with (t | t) | t <;> first | cases t; done | exact ⟨t.1.1.1.2.2, by have := t.1.1.2; omega⟩
  · obtain ⟨x, hx, r, h₁, rfl⟩ := h; exact small_add hσ hx (act_small h₁ rfl rfl (small_running hσ hx))
  · obtain ⟨x, hx, y, -, h₁⟩ := h; obtain ⟨-, rfl⟩ := ite_some h₁; exact small_add hσ hx take
  · obtain ⟨x, hx, h₁⟩ := h; obtain ⟨-, rfl⟩ := ite_some h₁; exact small_add hσ hx take
  · obtain ⟨x, hx, h₁⟩ := h; obtain ⟨-, rfl⟩ := ite_some h₁; exact small_set hσ (small_running (x := x) hσ hx)
end Gyre.Async.Quantum
