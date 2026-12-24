import Runs.Run
import Runs.Shows
import Processor.Clean
/-! What a move shows, what a cleared state is, and what a call out leaves. -/
namespace MlDsa.Processor
open Lang Isa Isa.Core Control

variable {c : Call} {s t : State}
theorem out_shows {k l} (e : c.out k s = some (l, t)) : ∃ r, l = .leak (s.rip.toNat :: c.T.seen.map (val s)) :: r := by
  unfold Call.out at e
  obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e
  dsimp only at e
  split at e
  · cases e; exact ⟨_, rfl⟩
  · obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e
    cases e; exact ⟨_, rfl⟩
theorem hash_shows {O d k l} (e : (c.hash (m := Id) O d k s).run = some (l, t)) : ∃ w r, l = .leak (s.rip.toNat :: w) :: r := by
  have b : ∀ {α β : Type} {x : OptionT Id α} {f : α → OptionT Id β} {y}, (x >>= f).run = some y → ∃ a, (f a).run = some y := fun {_ _ x _ _} h => by
    cases x with
    | none => cases h
    | some a => exact ⟨a, h⟩
  unfold Call.hash at e
  obtain ⟨_, e⟩ := b e
  obtain ⟨_, e⟩ := b e
  obtain ⟨_, e⟩ := b e
  obtain ⟨_, e⟩ := b e
  cases e; exact ⟨_, _, rfl⟩
theorem move_shows {O l} (e : c.move O s = some (l, t)) :
    ∃ w r, l = .leak (s.rip.toNat :: w) :: r ∧ (s.rip.toNat ∈ c.P.shell.drop 1 → w = c.T.seen.map (val s)) := by
  have st : c.step s = some (l, t) → ∃ w r, l = .leak (s.rip.toNat :: w) :: r := fun h =>
    have ⟨_, _, _, _, _, _, _, _, _, q, _⟩ := stepped h
    ⟨_, _, q⟩
  unfold Call.move at e
  split at e
  · obtain ⟨r, q⟩ := out_shows e; exact ⟨_, r, q, fun _ => rfl⟩
  · have no := List.idxOf?_eq_none_iff.1 ‹_›
    split at e
    · obtain ⟨w, r, q⟩ := hash_shows e; exact ⟨w, r, q, fun m => absurd m no⟩
    · obtain ⟨w, r, q⟩ := st e; exact ⟨w, r, q, fun m => absurd m no⟩
  · obtain ⟨w, r, q⟩ := st e; exact ⟨w, r, q, fun m => absurd m (List.idxOf?_eq_none_iff.1 ‹_›)⟩
theorem cleared (h : c.last s = [.leak c.clean]) : val s c.T.sp = c.top + c.over ∧
    (∀ r ∈ c.T.seen, r ≠ c.T.sp →
      s.reg r = if r ∈ c.T.held ++ c.T.link.toList then c.P.regs r else if r ∈ c.T.equal then 1 else 0) ∧
    ∀ a, inside [(c.top - c.I.stack, c.I.stack), (c.P.work, c.work)] a 1 = true → s.mem (.ofNat 64 a) = 0 := by
  unfold Call.last at h
  split at h
  · next g =>
    obtain ⟨x, y⟩ := List.append_inj (Ev.leak.inj (List.cons.inj h).1) (by simp)
    refine ⟨g.1, fun r m n => BitVec.eq_of_toNat_eq ?_, fun a i => BitVec.eq_of_toNat_eq ?_⟩
    · have := List.map_inj_left.1 x r m
      rw [if_neg n] at this
      rw [show (s.reg r).toNat = _ from this]
      split
      · rfl
      · split <;> rfl
    · obtain ⟨r, m, p, q⟩ := inside_iff.1 i
      refine List.eq_of_mem_replicate (n := c.I.stack + c.work) (y ▸ List.mem_flatMap.2 ⟨r, m, List.mem_map.2 ⟨a - r.1, List.mem_range.2 (by omega), ?_⟩⟩)
      rw [show r.1 + (a - r.1) = a by omega]
  · cases h
theorem leftovers {k l} (e : c.out k s = some (l, t)) (j : State) :
    ∃ t', Call.out { c with junk := fun _ => j } k s = some (l, t') ∧ (∀ r, r ∉ c.T.held → t'.reg r = j.reg r) ∧
      ∀ a : Isa.W, c.top - c.I.stack ≤ a.toNat ∧ a.toNat < val s c.T.sp ∨
        (∀ r ∈ c.rights.stack :: c.rights.read ++ c.rights.write, a.toNat < r.1 ∨ r.1 + r.2 ≤ a.toNat) → t'.mem a = j.mem a := by
  have far : ∀ a, (∀ r ∈ c.rights.stack :: c.rights.read ++ c.rights.write, a < r.1 ∨ r.1 + r.2 ≤ a) → c.foreign a = true := fun a h => by
    rw [Call.foreign, Bool.not_eq_true', Bool.eq_false_iff]
    intro i; obtain ⟨r, m, p, q⟩ := inside_iff.1 i; have := h r m; omega
  have lv : ∀ t, c.leave s c.T.held c.foreign = some t → ∃ t', Call.leave { c with junk := fun _ => j } s c.T.held c.foreign = some t' ∧
      (∀ r, r ∉ c.T.held → t'.reg r = j.reg r) ∧ ∀ a : Isa.W, c.top - c.I.stack ≤ a.toNat ∧ a.toNat < val s c.T.sp ∨
        (∀ r ∈ c.rights.stack :: c.rights.read ++ c.rights.write, a.toNat < r.1 ∨ r.1 + r.2 ≤ a.toNat) → t'.mem a = j.mem a := fun t h => by
    unfold Call.leave at h ⊢
    dsimp only at h ⊢
    split at h
    · exact ⟨_, rfl, fun r n => if_neg n, fun a y => if_pos (y.imp id (far _))⟩
    · split at h
      · next g => exact ⟨_, if_pos g, fun r n => (if_neg fun y => n (by rw [y]; exact List.mem_cons_self)).trans (if_neg n), fun a y => if_pos (y.imp id (far _))⟩
      · cases h
  unfold Call.out at e ⊢
  obtain ⟨_, e1, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨_, e2, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨_, e3, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨t', e4, r⟩ := lv _ e3
  refine ⟨t', Option.bind_eq_some_iff.2 ⟨_, e1, Option.bind_eq_some_iff.2 ⟨_, e2, Option.bind_eq_some_iff.2 ⟨_, e4, ?_⟩⟩⟩, r⟩
  dsimp only at e ⊢
  split at e
  · next g => cases e; exact if_pos g
  · next g =>
    obtain ⟨_, e5, e⟩ := Option.bind_eq_some_iff.1 e
    cases e
    exact (if_neg g).trans (Option.bind_eq_some_iff.2 ⟨_, e5, rfl⟩)
end MlDsa.Processor
