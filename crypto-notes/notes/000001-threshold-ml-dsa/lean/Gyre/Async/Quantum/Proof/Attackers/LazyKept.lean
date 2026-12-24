import Gyre.Async.Quantum.Proof.Attackers.LazyKeptStep
import Gyre.Async.Quantum.Proof.Attackers.LazyPlan
open Gyre.Async.Hashed Gyre.Async.Quantum.Lazy.Keep Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Quantum.Lazy
open Gyre.Async.Arith Gyre.Async Gyre.Async.Basic Gyre.Async.Base Gyre.Async.Game Gyre.Async.Quantum.Lazy.Keep Classical
variable {L : Type} [Field L] [Algebra Fq L] {p : Game.Setup L}
theorem ranged (hp : p.Ok) {s : Sd L} (h : Sound s) : Ranged p s := by
  obtain ⟨⟨r1, r2, r3⟩, t, m1, m2⟩ := h
  have h1 := members_le s
  have h2 : s.a ≤ s.f := Nat.min_le_left _ _
  refine ⟨⟨h1.trans r1, r2, m1, by omega, fun hk => ?_, (degree_le _).2, hp.2.1⟩, r1⟩
  obtain ⟨k1, k2, k3⟩ := t hk
  have k4 : s.hd.target.a ≤ s.hd.target.f := Nat.min_le_left _ _
  exact ⟨k1, by unfold Sid.d' Committee.d; omega⟩
theorem held (hp : p.Ok) {x : Proc ℕ (V L)} (k : Keep.Inv x) : Held (Ranged p) x := by
  refine ⟨fun s y h => ranged hp (k.need _ (joinedAt_some h)).2, fun s v h => ?_,
    fun s keys H h => ⟨ranged hp (k.need _ h).1, (k.need _ h).2⟩, fun s l H key item h => ranged hp (k.need _ h)⟩
  obtain ⟨z, hz, e⟩ := List.exists_of_findSome?_eq_some h
  have := k.need z hz
  split at e
  · obtain ⟨-, rfl⟩ := ite_some e
    exact this
  · cases e
theorem resolve_deal {τ ς} {σ : State ℕ (V L)} {a b} (h : p.resolve τ ς σ a = some b) : dealAct b = dealAct a := by
  unfold Setup.resolve at h
  split at h
  · obtain ⟨-, rfl⟩ := ite_some h; rfl
  · cases h; rfl
  · cases h; rfl
  unfold Setup.resolve₂ at h
  split at h
  · obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.1 h; rfl
  · obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.1 h; rfl
  · obtain ⟨x, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨z, -, e⟩ := List.exists_of_findSome?_eq_some h
    split at e
    · obtain ⟨-, rfl⟩ := ite_some e; rfl
    · cases e
  · cases h; rfl
  unfold resolve at h
  split at h
  · obtain ⟨-, rfl⟩ := ite_some h; rfl
  · split at h
    · obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.1 h; rfl
    · cases h
  all_goals first | (cases h; rfl) | cases h
theorem named_deal {τ ς} {σ : State ℕ (V L)} {a b} (h : named p τ ς σ a = some b) : dealAct b = dealAct a := by
  unfold named at h
  split at h
  · obtain ⟨x, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨z, -, e⟩ := List.exists_of_findSome?_eq_some h
    split at e
    · obtain ⟨-, rfl⟩ := ite_some e; rfl
    · cases e
  · cases h; rfl
  · exact resolve_deal h
variable {σ σ' : State ℕ (V L)} (k : ∀ x ∈ σ.procs, Keep.Inv x)
include k
theorem ideal_loc {u H τ τ' υ π m pid b} (h : p.play u H τ τ' υ π m (.loc pid b) σ = some σ') :
    Moves (isDeal b) σ σ' := by
  obtain ⟨x, hx, h₁⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨r, h₂, e⟩ := Option.map_eq_some_iff.1 h₁
  exact e ▸ moves_add k hx (good_act (k x (List.mem_of_getElem? (filter_some hx))) (by cases b <;> simp [isJoin]) h₂)
theorem ideal_move {u H τ τ' υ ς π m a} (h : p.move τ ς (p.play u H τ τ' υ π m) a σ = some σ') :
    Moves (dealAct a) σ σ' := by
  obtain ⟨b, e, h⟩ := Option.bind_eq_some_iff.1 (filter_some h)
  rw [← resolve_deal e]
  cases b
  case loc pid b => exact ideal_loc k h
  all_goals (unfold Setup.play at h; exact moves_step k h)
theorem real_loc {u H h h' τ τ' π m way pid b} (e : play p u H h h' τ τ' π m way (.loc pid b) σ = some σ') :
    Moves (isDeal b) σ σ' := by
  obtain ⟨x, hx, h₁⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨r, h₂, e⟩ := Option.map_eq_some_iff.1 h₁
  exact e ▸ moves_add k hx (good_real (k x (List.mem_of_getElem? (filter_some hx))) (by cases b <;> simp [isJoin]) h₂)
theorem real_move {u H h h' τ τ' ς π m way a}
    (e : move p τ ς (play p u H h h' τ τ' π m way) a σ = some σ') : Moves (dealAct a) σ σ' := by
  obtain ⟨b, n, e⟩ := Option.bind_eq_some_iff.1 (filter_some e)
  rw [← named_deal n]
  cases b
  case loc pid b => exact real_loc k e
  all_goals (unfold play at e; exact moves_step k e)
omit k in
theorem kept : Kept L := fun _ hp => by
  refine ⟨fun σ => ∀ x ∈ σ.procs, Keep.Inv x, nofun, fun _ k x hx => held hp (k x hx), fun _ _ σ σ' m a τ τ' ς π k h => ?_⟩
  obtain ⟨i, new, n1, n2, n3, n4⟩ : Moves (dealAct a) σ σ' :=
    h.elim (fun ⟨_, h⟩ => ideal_move k h) fun ⟨_, _, _, h⟩ => real_move k h
  refine ⟨i, new, by omega, le_of_eq_of_le (List.countP_congr fun y _ => ?_) n2, fun na => n3 ?_, fun x' hx y hy s hs => n4 x' hx y hy s ?_⟩
  · rcases y with ⟨y, _⟩; cases y <;> simp [Keep.isDealt]
  · cases a <;> try rfl
    rename_i b
    cases b <;> first | rfl | simp at na
  · rw [← hs]
    cases y <;> try rfl
    rename_i pay
    cases pay <;> rfl
end Gyre.Async.Quantum.Lazy
