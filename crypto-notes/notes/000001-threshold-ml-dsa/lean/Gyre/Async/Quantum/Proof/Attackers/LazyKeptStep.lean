import Gyre.Async.Quantum.Proof.Attackers.LazyKeptAct
import Gyre.Async.Quantum.Statement.HashedActs
set_option linter.unusedSectionVars false
namespace Gyre.Async.Quantum.Lazy.Keep
open Gyre.Async Gyre.Async.Basic
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
variable {c : Ctx K A P} {F : Faults} {au : P → Signed P A → Bool} {x : Proc P A} {r : Res P A} {d : Bool}
theorem kind_toPosition {s : Sid P A} {j l pay} (h : payKind pay ≠ 1) : factKind (toPosition s j l pay) ∉ [0, 2, 6, 20, 101] := by
  unfold toPosition
  split <;> simp [factKind] <;> omega
theorem kind_toAll {s : Sid P A} {j} {pay : ℕ → Pay P A} (h : ∀ l, payKind (pay l) ≠ 1) :
    ∀ y ∈ toAll s j pay, factKind y ∉ [0, 2, 6, 20, 101] :=
  forall_mem_toAll.2 fun l _ => ⟨fun _ => by simp [factKind]; omega, fun _ => by have := h l; simp [factKind]; omega⟩
open Gyre.Async.Hashed in
theorem good_dealing (k : Inv x) {D way a} (h : dealing D c au x way a = some r) : Good true x r.facts := by
  cases a with
  | deal s b keys N =>
    simp only [dealing, Option.bind_eq_some_iff] at h
    obtain ⟨y, hy, prev, -, h⟩ := h
    obtain ⟨t, rfl⟩ := ite_some h
    simp only [Bool.and_eq_true] at t
    exact good_deal k hy t.1.2 rfl (fs := [_, _, _]) (by simp [factKind]) (g := fun l => (_, _))
  | good s i H =>
    simp only [dealing, Option.bind_eq_some_iff] at h
    obtain ⟨y, -, z, -, h⟩ := h
    split at h
    · obtain ⟨-, rfl⟩ := ite_some h
      exact quiet (by simp [Ctx.goodFacts, factKind])
    · cases h
  | answer s b j =>
    simp only [dealing, Option.bind_eq_some_iff] at h
    obtain ⟨y, -, z, -, w, -, h⟩ := h
    split at h
    · obtain ⟨-, rfl⟩ := ite_some h
      exact quiet (List.forall_mem_singleton.2 (kind_toPosition (by simp [payKind])))
    · cases h
  | forward s b i l =>
    simp only [dealing, Option.bind_eq_some_iff] at h
    obtain ⟨y, -, z, -, w, -, h⟩ := h
    split at h
    · obtain ⟨lf, -, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨-, rfl⟩ := ite_some h
      exact quiet (List.forall_mem_singleton.2 (kind_toPosition (by simp [payKind])))
    · cases h
  | rebuild s b i hs =>
    simp only [dealing, Option.bind_eq_some_iff] at h
    obtain ⟨y, -, H, -, q, -, h⟩ := h
    split at h
    · split at h <;> cases h
      · exact quiet (by simp [factKind])
      · refine quiet ?_
        simp only [List.forall_mem_cons, List.forall_mem_map]
        exact ⟨by simp [factKind], fun _ _ => kind_toPosition (by simp [payKind])⟩
    · cases h
  | confirm s b i l =>
    simp only [dealing, Option.bind_eq_some_iff] at h
    obtain ⟨y, -, H, -, q, -, zs, -, h⟩ := h
    obtain ⟨-, rfl⟩ := ite_some h
    exact quiet (by simp [factKind])
  | relay s b i l hs =>
    simp only [dealing, Option.bind_eq_some_iff] at h
    obtain ⟨y, -, H, -, q, -, h⟩ := h
    obtain ⟨-, rfl⟩ := ite_some h
    exact quiet (List.forall_mem_singleton.2 (kind_toPosition (by simp [payKind])))
  | _ => exact good_act (b := .deal _) k (.inl rfl) h
open Gyre.Async.Hashed in
theorem good_real (k : Inv x) {D way b} (hF : F = .none ∨ isJoin b ∧ F = .only .joinAnyShare)
    (h : act D c F au x way b = some r) : Good (isDeal b) x r.facts := by
  unfold act at h
  split at h
  · exact good_dealing k h
  · simp only [mulSend, Option.bind_eq_some_iff] at h
    obtain ⟨y, -, pub, -, h⟩ := h
    obtain ⟨-, rfl⟩ := ite_some h
    refine quiet ?_
    simp only [List.forall_mem_cons]
    refine ⟨by simp [factKind], by simp [factKind], ?_⟩
    split
    · split <;> simp [factKind]
    · exact List.forall_mem_append.2 ⟨kind_toAll (by simp [payKind]), kind_toAll (by simp [payKind])⟩
  · simp only [mulKing, Option.bind_eq_some_iff] at h
    obtain ⟨y, -, pub, -, zs, -, h⟩ := h
    obtain ⟨-, rfl⟩ := ite_some h
    refine quiet ?_
    simp only [List.cons_append, List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map]
    exact ⟨by simp [factKind], fun _ _ => by simp [factKind], kind_toAll (by simp [payKind])⟩
  · exact good_act k hF h
def Moves (d : Bool) (σ σ' : State P A) : Prop := (∀ x ∈ σ'.procs, Inv x) ∧
  ∃ new : List (Fact P A × Option (ℕ × Share A)), new.length ≤ 128 ∧ new.countP (isDealt ·.1) ≤ 1 ∧ (d = false → new = []) ∧
  ∀ x' ∈ σ'.procs, ∀ y ∈ x'.mem, ∀ s, sees y = some s → (y, x'.joinedAt s) ∈ new ∨
    ∃ x ∈ σ.procs, y ∈ x.mem ∧ x.joinedAt s = x'.joinedAt s
theorem joinedAt_append {fs : List (Fact P A)} (g : Good d x fs) {s} (h : Joined x s) {x' : Proc P A}
    (em : x'.mem = fs ++ x.mem) : x.joinedAt s = x'.joinedAt s := by
  obtain ⟨j, sh, h⟩ := h
  unfold Proc.joinedAt
  rw [em, List.findSome?_append, (List.findSome?_eq_none_iff (l := fs)).2 fun y hy => ?_]
  · rfl
  · split
    · rw [if_neg]
      rintro rfl
      exact g.fresh _ _ _ hy _ _ h
    · rfl
theorem moves_set {σ σ' : State P A} (k : ∀ x ∈ σ.procs, Inv x) {pid} (hx : σ.running pid = some x) {fs} (g : Good d x fs)
    {x' : Proc P A} (e : σ'.procs = σ.procs.set pid x') (em : x'.mem = fs ++ x.mem)
    (el : ∀ w s, Entry.opn s ∈ x'.logs w → Ctx.openOk .none s = true) : Moves d σ σ' := by
  have mem : x ∈ σ.procs := List.mem_of_getElem? (filter_some hx)
  have few := g.few
  have up {s} : Joined x s → Joined x' s := fun ⟨j, sh, h⟩ => ⟨j, sh, em ▸ List.mem_append_right _ h⟩
  refine ⟨fun z hz => ?_, (fs.filter seen).map fun y => (y, (sees y).bind x'.joinedAt), ?_, ?_, ?_, fun z hz y hy s hs => ?_⟩
  · rcases List.mem_or_eq_of_mem_set (e ▸ hz) with hz | rfl
    · exact k z hz
    · refine ⟨el, em ▸ List.forall_mem_append.2 ⟨g.need, (k x mem).need⟩, fun y hy s hs => up ?_⟩
      exact (List.mem_append.1 (em ▸ hy)).elim (g.home y · s hs) ((k x mem).home y · s hs)
  · rw [List.length_map, ← List.countP_eq_length_filter]
    split at few <;> omega
  · rw [List.countP_map]
    exact ((List.filter_sublist (l := fs)).countP_le).trans g.one
  · rintro rfl
    rw [List.countP_eq_length_filter] at few
    rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 few)]; rfl
  · rcases List.mem_or_eq_of_mem_set (e ▸ hz) with hz | rfl
    · exact .inr ⟨z, hz, hy, rfl⟩
    · refine (List.mem_append.1 (em ▸ hy)).imp (fun hy => ?_) fun hy => ⟨x, mem, hy, joinedAt_append g ((k x mem).home y hy s hs) em⟩
      exact List.mem_map.2 ⟨y, List.mem_filter.2 ⟨hy, seen_of hs⟩, by rw [hs]; rfl⟩
def dealAct : Act P A → Bool | .loc _ b => isDeal b | _ => false
theorem moves_add {σ : State P A} (k : ∀ x ∈ σ.procs, Inv x) {pid} (hx : σ.running pid = some x) (g : Good d x r.facts) :
    Moves d σ (σ.add pid x r) :=
  moves_set k hx g rfl rfl (k x (List.mem_of_getElem? (filter_some hx))).logs
theorem moves_step {σ σ' : State P A} (k : ∀ x ∈ σ.procs, Inv x) {a} (h : c.step .none a σ = some σ') :
    Moves (dealAct a) σ σ' := by
  have take {au x q m} : Good false x (c.take .none au x q m) := quiet fun y hy => by
    have := take_kinds y hy; simp; omega
  have nil {x : Proc P A} : Good false x [] := quiet (by simp)
  have inv {pid x} (hx : σ.running pid = some x) : Inv x := k x (List.mem_of_getElem? (filter_some hx))
  cases a <;> simp only [Ctx.step, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  · obtain ⟨-, rfl⟩ := ite_none_some h
    refine ⟨fun z hz => ?_, [], by simp, by simp, by simp, fun z hz y hy _ _ => ?_⟩ <;> rcases List.mem_append.1 hz with hz | hz
    · exact k z hz
    · obtain rfl := List.mem_singleton.1 hz
      exact ⟨by simp, by simp, by simp⟩
    · exact .inr ⟨z, hz, hy, rfl⟩
    · obtain rfl := List.mem_singleton.1 hz
      cases hy
  · obtain ⟨x, hx, rfl⟩ := h; exact moves_set k hx nil rfl rfl (inv hx).logs
  · obtain ⟨x, hx, h⟩ := h
    obtain ⟨t, rfl⟩ := ite_some h
    refine moves_add k hx (unseen (List.forall_mem_singleton.2 ?_) (by simp [seen]) (by simp))
    rename_i y
    cases y <;> try trivial
    simp only [none_apply, Ctx.looseCommittee_none, Bool.false_or, Ctx.mayApprove, Ctx.committeeOk, Bool.and_eq_true,
      decide_eq_true_eq] at t
    exact ⟨t.1.1.1.2.2, t.1.1.2.2⟩
  · obtain ⟨x, hx, r, h, rfl⟩ := h; exact moves_add k hx (good_act (inv hx) (.inl rfl) h)
  · obtain ⟨x, hx, y, -, h⟩ := h; obtain ⟨-, rfl⟩ := ite_some h; exact moves_add k hx take
  · obtain ⟨x, hx, h⟩ := h; obtain ⟨-, rfl⟩ := ite_some h; exact moves_add k hx take
  · obtain ⟨x, hx, h⟩ := h
    obtain ⟨t, rfl⟩ := ite_some h
    refine moves_set k hx nil rfl rfl fun w' s hs => ?_
    dsimp only at hs
    split_ifs at hs with e0
    · rcases List.mem_append.1 hs with hs | hs
      · exact (inv hx).logs _ s hs
      · obtain rfl := List.mem_singleton.1 hs
        simp only [none_apply, Bool.false_or, Ctx.valid, Bool.and_eq_true] at t
        exact t.2
    · exact (inv hx).logs _ s hs
end Gyre.Async.Quantum.Lazy.Keep
