import Gyre.Async.Proof.Runs.CorruptSame
import Gyre.Async.Proof.Runs.CorruptSigned

set_option linter.unusedSectionVars false

namespace Gyre.Async
namespace Corrupt
open Gyre.Async.Basic

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]

def idle (p g : P) (x : Proc P A) : Proc P A := if x.party = p then ⟨g, x.life, true, fun _ => [], []⟩ else x

def asCorrupt (p g : P) (σ : State P A) : State P A :=
  ⟨σ.procs.map (idle p g), σ.net.filter fun y => decide (y.p ≠ p), σ.sigs.filter fun y => decide (y.p ≠ p)⟩

variable {c : Ctx K A P} {p g : P} {σ : State P A}

theorem running_keep {a : ℕ} {x : Proc P A} (hx : σ.running a = some x) (hp : x.party ≠ p) :
    (asCorrupt p g σ).running a = some x := by
  obtain ⟨h1, h2⟩ := running_some.1 hx
  exact running_some.2 ⟨by simp [asCorrupt, h1, idle, hp], h2⟩

theorem auth_wider (hcor : ∀ q, c.cor q = false) :
    Wider (c.auth σ) ((c.withCor fun q => decide (q = p)).auth (asCorrupt p g σ)) := by
  intro q b h
  simp only [Ctx.auth, hcor, Bool.false_or, List.any_eq_true, decide_eq_true_eq] at h
  obtain ⟨y, hy, rfl, rfl⟩ := h
  by_cases e : y.p = p
  · simp [Ctx.auth, Ctx.withCor, e]
  · simp only [Ctx.auth, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq]
    exact .inr ⟨y, List.mem_filter.2 ⟨hy, by simpa using e⟩, rfl, rfl⟩

theorem set_idle {a : ℕ} {x x' : Proc P A} (hx : σ.procs[a]? = some x) (hp : x.party = p) (h1 : x'.party = x.party)
    (h2 : x'.life = x.life) : (σ.procs.set a x').map (idle p g) = σ.procs.map (idle p g) := by
  obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.1 hx
  rw [List.map_set, show idle p g x' = (σ.procs.map (idle p g))[a]'(by simpa using hl) by simp [idle, h1, h2, hp],
    List.set_getElem_self]

theorem add_idle {a : ℕ} {x : Proc P A} (hx : σ.running a = some x) (hp : x.party = p) (r : Res P A) :
    asCorrupt p g (σ.add a x r) = asCorrupt p g σ := by
  simp only [asCorrupt, State.add, set_idle (x' := { x with mem := r.facts ++ x.mem }) (running_some.1 hx).1 hp rfl rfl,
    List.filter_append, State.mk.injEq, true_and]
  constructor
  · refine List.append_right_eq_self.2 (List.filter_eq_nil_iff.2 fun y hy => ?_)
    obtain ⟨z, -, rfl⟩ := List.mem_map.1 hy
    simp [hp]
  · rw [List.filter_eq_nil_iff.2 (by simp [hp]), List.nil_append]

theorem add_keep {a : ℕ} {x : Proc P A} (hp : x.party ≠ p) (r : Res P A) :
    asCorrupt p g (σ.add a x r) = (asCorrupt p g σ).add a x r := by
  simp only [asCorrupt, State.add, List.map_set, List.filter_append, State.mk.injEq]
  refine ⟨by simp [idle, hp], ?_, ?_⟩
  · congr 1
    refine List.filter_eq_self.2 fun y hy => ?_
    obtain ⟨z, -, rfl⟩ := List.mem_map.1 hy
    simp [hp]
  · congr 1
    exact List.filter_eq_self.2 (by simp [hp])

theorem add_nothing {a : ℕ} {x : Proc P A} (hx : σ.running a = some x) : σ.add a x { facts := [] } = σ := by
  obtain ⟨hl, rfl⟩ := List.getElem?_eq_some_iff.1 (running_some.1 hx).1
  simp only [State.add, List.nil_append, List.map_nil, List.append_nil]
  rw [show ({ σ.procs[a] with mem := σ.procs[a].mem } : Proc P A) = σ.procs[a] from rfl, List.set_getElem_self]

theorem mayApprove_one {y : Task P A} (h : c.mayApprove y = true) :
    (c.withCor fun q => decide (q = p)).mayApprove y = true := by
  cases y with
  | committee r =>
    simp only [Ctx.mayApprove, Ctx.committeeOk, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    refine ⟨h.1, le_trans ?_ h.1.1.2.1⟩
    have := List.nodup_iff_count_le_one.1 h.1.1.1.1 p
    rw [List.count_eq_countP, List.countP_eq_length_filter] at this
    exact this
  | _ => rfl

theorem had_of_asCorrupt {y : Fact P A} (h : (asCorrupt p g σ).Had y) : σ.Had y := by
  obtain ⟨x', hx', hy⟩ := h
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hx'
  unfold idle at hy
  split at hy
  · cases hy
  · exact ⟨x, hx, hy⟩

end Corrupt
end Gyre.Async
