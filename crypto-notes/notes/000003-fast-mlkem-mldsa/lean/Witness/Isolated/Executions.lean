import Witness.Isolated.Search
import TCB.Steps
/-! # Tests on runs of the machine -/
set_option synthInstance.maxSize 100000
namespace PQ.Isolated.Executions
open Isa Isa.Core Isa.X86

/-- Candidates for an existential quantifier. -/
class Tries (α : Type) where
  list : List α

instance (priority := 200) {α} [t : Tries α] {φ : α → Prop} [∀ x, Shown (φ x)] : Shown (∃ x, φ x) := .among t.list
instance {α} {φ : α → Prop} : Shown (∀ x, φ x ∨ True) := ⟨true, fun _ _ => .inr trivial⟩
instance {α} {o : Option α} {φ : α → Prop} [a : ∀ x, Shown (φ x)] : Shown (∃ x, o = some x ∧ φ x) :=
  ⟨o.any fun x => (a x).test, fun h => let ⟨x, e, h⟩ := (Option.any_eq_true ..).1 h; ⟨x, e, (a x).sound h⟩⟩

/-- The two states differ in the listed registers and bytes at most. -/
class Since (s' : State) (s : outParam State) where
  locs : List Loc
  bytes : List W
  reg : ∀ l, l ∉ locs → s'.reg l = s.reg l
  mem : ∀ a, a ∉ bytes → s'.mem a = s.mem a

/-- A state with such lists. Tests on the end of a run are looked up for `r.state`. -/
structure Later (s : State) where
  state : State
  since : Since state s

instance {s} {r : Later s} : Since r.state s := r.since

def written (env : Env) (e : Event) : List Loc := (((env.code e.rip).bind (sem ·.1)).map fun μ => μ.sets.map (·.1) ++ μ.undef).getD []
def stored (e : Event) : List W := if e.isStore then (List.range e.size).map (e.addr + .ofNat 64 ·) else []

theorem setAll_other {l} : ∀ {r : List (Loc × W)} {reg}, l ∉ r.map (·.1) → setAll reg r l = reg l
  | [], _, _ => rfl
  | (k, v) :: r, reg, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [setAll, setAll_other h.2, ite_eq_right h.1]

theorem step_other {env u s s1 e} (h : step env u s = some (s1, e)) :
    (∀ l, l ∉ written env e → s1.reg l = s.reg l) ∧ ∀ a, a ∉ stored e → s1.mem a = s.mem a := by
  unfold step at h
  split at h
  · cases h
  split at h
  · cases h
  rename_i c _ μ m
  obtain ⟨acc, sets, undef, leaks, require, next⟩ := μ
  simp only [Micro.step, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨-, rfl, rfl⟩ := h
  refine ⟨fun l hl => setAll_other ?_, fun a ha => ?_⟩
  · cases acc <;> simpa [written, c, m, Function.comp_def] using hl
  · rcases acc with _ | x
    · rfl
    · dsimp only at ha ⊢
      split
      · rfl
      · rename_i st
        refine ite_eq_right fun lt => ha ?_
        simp only [stored, st, Bool.not_false, ite_true, List.mem_map, List.mem_range]
        exact ⟨_, lt, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]⟩

theorem run_other {env} : ∀ {n u s s' t}, run env n u s = some (s', t) →
    (∀ l, l ∉ t.flatMap (written env) → s'.reg l = s.reg l) ∧ ∀ a, a ∉ t.flatMap stored → s'.mem a = s.mem a
  | 0, _, _, _, _, h => by cases h; exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  | n + 1, _, _, _, _, h => by
    rw [run] at h
    split at h
    · cases h
    split at h
    · cases h
    rename_i a _ _ _ b
    cases h
    simp only [List.flatMap_cons, List.mem_append, not_or]
    exact ⟨fun l k => ((run_other b).1 l k.2).trans ((step_other a).1 l k.1), fun x k => ((run_other b).2 x k.2).trans ((step_other a).2 x k.1)⟩

@[reducible] def Since.of {env n u s} {r : State × List Event} (h : run env n u s = some r) : Since r.1 s :=
  ⟨r.2.flatMap (written env), r.2.flatMap stored, (run_other h).1, (run_other h).2⟩

theorem run_none {env} : ∀ {n k u s}, run env n u s = none → n ≤ k → run env k u s = none
  | n + 1, k + 1, u, s, h, le => by
    rw [run] at h ⊢
    split
    · rfl
    · rename_i e
      simp only [e] at h
      split at h
      · rw [run_none ‹_› (by omega)]
      · cases h

/-- Equality of events, by fields. -/
def same (e e' : Event) : Bool := e.rip == e'.rip && e.addr == e'.addr && e.size == e'.size && e.isStore == e'.isStore && e.leaks == e'.leaks

theorem same_eq {e e'} (h : same e e' = true) : e = e' := by cases e; cases e'; simpa [same, and_assoc] using h

section
variable {env : Env} {u : Nat → Loc → W} {s : State}

/-- The test on the run of `n` steps, or `no` if there is none. -/
def after (env : Env) (u : Nat → Loc → W) (s : State) (no : Bool) (φ : State → List Event → Prop) [a : ∀ (r : Later s) t, Shown (φ r.state t)] (n : Nat) : Bool :=
  match h : run env n u s with
  | some r => (a ⟨r.1, .of h⟩ r.2).test
  | none => no

theorem after_sound {no φ} {a : ∀ (r : Later s) t, Shown (φ r.state t)} {n} (h : @after env u s no φ a n = true) :
    run env n u s = none ∧ no = true ∨ ∃ s' t, run env n u s = some (s', t) ∧ φ s' t := by
  unfold after at h
  split at h
  · exact .inr ⟨_, _, ‹_›, (a ⟨_, .of ‹_›⟩ _).sound h⟩
  · exact .inl ⟨‹_›, h⟩

/-- Some run of fewer than 80 steps, the longest first. -/
@[reducible] def someRun (φ : State → List Event → Prop) [∀ (r : Later s) t, Shown (φ r.state t)] : Shown (∃ s' t, Steps env u s s' t ∧ φ s' t) :=
  ⟨(List.range 80).reverse.any (after env u s false φ), fun h =>
    let ⟨n, _, h⟩ := List.any_eq_true.1 h
    (after_sound h).elim (nomatch ·.2) fun ⟨s', t, r, k⟩ => ⟨s', t, steps_iff.2 ⟨n, r⟩, k⟩⟩

instance {T} {φ : State → Prop} [∀ r : Later s, Shown (φ r.state)] : Shown (∃ s', Steps env u s s' T ∧ φ s') :=
  ⟨after env u s false (fun s' t => t = T ∧ φ s') T.length, fun h =>
    by
    rcases after_sound h with ⟨-, e⟩ | ⟨s', _, r, rfl, k⟩
    · cases e
    · exact ⟨s', steps_iff.2 ⟨_, r⟩, k⟩⟩

instance {φ : State → Prop} [∀ r : Later s, Shown (φ r.state)] : Shown (∃ s', (∃ t, Steps env u s s' t) ∧ φ s') :=
  @Shown.of _ _ (someRun fun s' _ => φ s') fun ⟨s', t, r, k⟩ => ⟨s', ⟨t, r⟩, k⟩

/-- All runs, if the machine stops within 40 steps. -/
instance {φ : State → List Event → Prop} [∀ (r : Later s) t, Shown (φ r.state t)] : Shown (∀ s' t, Steps env u s s' t → φ s' t) :=
  ⟨(run env 40 u s).isNone && (List.range 40).all (after env u s true φ), fun h s' t k => by
    obtain ⟨n, r⟩ := steps_iff.1 k
    rw [Bool.and_eq_true, Option.isNone_iff_eq_none, List.all_eq_true] at h
    have lt : n < 40 := Nat.lt_of_not_le fun le => nomatch r.symm.trans (run_none h.1 le)
    rcases after_sound (h.2 n (List.mem_range.2 lt)) with ⟨e, -⟩ | ⟨_, _, e, k⟩ <;> cases r.symm.trans e
    exact k⟩

/-- The trace of the longest run of fewer than 80 steps. -/
def trace (env : Env) (s : State) : List Event := (((List.range 80).reverse.findSome? (run env · (fun _ _ => 0) s)).map (·.2)).getD []
end

section
variable {s s' t : State}

instance [a : Since t s] [b : Since s' s] : Shown (t.reg = s'.reg) :=
  ⟨(a.locs ++ b.locs).all fun l => t.reg l = s'.reg l, fun h => funext fun l => by
    by_cases m : l ∈ a.locs ++ b.locs
    · simpa using List.all_eq_true.1 h l m
    · rw [List.mem_append, not_or] at m; rw [a.reg l m.1, b.reg l m.2]⟩

instance {ψ : W → Prop} [a : Since t s] [b : Since s' s] [c : ∀ x, Shown (ψ x)] : Shown (∀ x, t.mem x = s'.mem x ∨ ψ x) :=
  ⟨(a.bytes ++ b.bytes).all fun x => (c x).test || t.mem x = s'.mem x, fun h x => by
    by_cases m : x ∈ a.bytes ++ b.bytes
    · exact (Bool.or_eq_true_iff.1 (List.all_eq_true.1 h x m)).elim (.inr <| (c x).sound ·) (.inl <| of_decide_eq_true ·)
    · rw [List.mem_append, not_or] at m; exact .inl (by rw [a.mem x m.1, b.mem x m.2])⟩

theorem window {d : W} {n} {φ : W → Prop} (h : ∀ i < n, φ (d + .ofNat 64 i)) (x : W) (lt : (x - d).toNat < n) : φ x := by
  have := h _ lt
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at this

instance {d : W} {n} {f : Mem} : Shown (∀ x, s'.mem x = if (x - d).toNat < n then f x else s'.mem x) :=
  @Shown.of (∀ i < n, s'.mem (d + .ofNat 64 i) = f (d + .ofNat 64 i)) _ _ fun h x => by
    split
    · exact window (φ := fun x => s'.mem x = f x) h x ‹_›
    · rfl

instance {d : W} {n} {f : Mem} [a : Since s' s] : Shown (∀ x, s'.mem x = if (x - d).toNat < n then f x else s.mem x) :=
  @Shown.of ((∀ i < n, s'.mem (d + .ofNat 64 i) = f (d + .ofNat 64 i)) ∧ ∀ x ∈ a.bytes, (x - d).toNat < n ∨ s'.mem x = s.mem x) _ _ fun h x => by
    split
    · exact window (φ := fun x => s'.mem x = f x) h.1 x ‹_›
    · by_cases m : x ∈ a.bytes
      · exact (h.2 x m).resolve_left ‹_›
      · exact a.mem x m
end

section
variable {env : Env} {β : Nat → W} {x y : List W}

instance {v : Val} {w} : Decidable (v.Is env β x y w) := by cases v <;> dsimp only [Val.Is] <;> infer_instance
instance {r : Region} {b o} : Decidable (r.Has b o) := inferInstanceAs (Decidable (_ ∧ _))
instance {rs m b k w} : Decidable (CellIs β rs m b k w) := inferInstanceAs (Decidable (∀ r ∈ rs, ∀ j < 8, _))

instance {rs s} : ∀ e, Shown (Place.Is env β rs x y s e)
  | (.reg l, v) => inferInstanceAs (Shown (v.Is env β x y (s.reg l)))
  | (.cell b k, _) => .among [s.mem.word (addr β b (8 * k)) 8 0]

instance {rs : List Region} {e : Event} : Shown (Event.Safe β rs e) :=
  ⟨decide (e.size = 0 ∨ ∃ r ∈ rs, ∃ o ≤ r.hi, r.lo ≤ o ∧ o + e.size ≤ r.hi ∧ e.addr = addr β r.base o ∧ (e.isStore = true → r.w = true)),
    fun h => (of_decide_eq_true h).imp_right fun ⟨r, m, o, _, h⟩ => ⟨r, m, o, h⟩⟩

instance {p s s'} {c : Contract} [a : Since s' s] : Shown (c.Post env p β x y s s') :=
  @Shown.of (c.exit.Is env β x y s'.rip ∧ (∀ e ∈ c.post, Place.Is env β (c.all p) x y s' e) ∧
      (∀ l ∈ a.locs, s'.reg l = s.reg l ∨ ∃ e ∈ c.post, e.1 = .reg l) ∧ ∀ b ∈ a.bytes, s'.mem b = s.mem b ∨
        ∃ r ∈ c.regions, r.w = true ∧ ∃ o ∈ List.range r.hi, r.Has r.base o ∧ b = addr β r.base o ∧ ∃ e ∈ c.post, e.1 = .cell r.base (o / 8)) _ _
    fun ⟨h1, h2, h3, h4⟩ => ⟨h1, h2, fun l no => if m : l ∈ a.locs then (h3 l m).resolve_right fun ⟨e, he, q⟩ => no e.2 (q ▸ he) else a.reg l m,
      fun b => if m : b ∈ a.bytes then (h4 b m).imp_right fun ⟨r, hr, w, o, _, has, at', e, he, q⟩ => ⟨r, hr, w, o, has, at', e.2, q ▸ he⟩
        else .inl (a.mem b m)⟩
end

end PQ.Isolated.Executions
