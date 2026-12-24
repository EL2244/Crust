import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Signer.Whole.AlgRingRoot
import MoulinMajority.Proof.Packed.SizeForms
import MoulinMajority.Proof.Simulation.ShapeDigest
import MoulinMajority.WithoutKeyFile.Proof.Approvals.Plan
noncomputable section
namespace MoulinMajority.WithoutKeyFile.Approvals.Wire
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open MoulinMajority.Linking (passAt)
variable {G : Setup}

def runAt (z : GameState G) (a : ℕ ⊕ ℕ) : Option (Party G × Transcript G) := a.elim ((early z)[·]?) ((late z)[·]?)
structure Rides (z : GameState G) (l : Link G) : Prop where
  run : ∃ d, runAt z l.runBelow = some (l.party, d) ∧ d.task = l.task ∧ (l.isOpen → l.task.attempts = 0 → d.past.length = l.n)
  left : l.isOpen → l.task.attempts = 0 → l.runBelow.isLeft → l.n < passAt l.task
  tries : l.task.attempts = 0 → l.attempts = 0
  zero : l.n = 0 → l.attempts = 0 ∧ l.runBelow.isLeft
  rid : l.n ≠ 0 → l.sid.length = 64
def Named (l : Link G) (a : Party G × Transcript G) : Prop :=
  l.party = a.1 ∧ l.task = a.2.task ∧ l.n ≠ 0 ∧ l.sid = List.ofFn (a.2.reply 1).sid
variable (o : Oracles) (h : Bytes → Dig) (I : GameState G → Prop)
def Listed' (s : Wires G) : Prop := (∀ x ∈ s.committees, x.2.2 = hashOf h "cohort" [x.2.1] ∧ x.2.1.length < 2 ^ 100) ∧
  s.committees.Pairwise fun x y => x.1 ≠ y.1 ∧ x.2.1 ≠ y.2.1
structure Tied (s : Wires G) (z : GameState G) : Prop where
  core : I z
  rides : ∀ l ∈ s.links, Rides z l
  apart : ∀ (c c' : ℕ) (l l' : Link G), s.links[c]? = some l → s.links[c']? = some l' → l.runBelow = l'.runBelow → c = c'
  reads : ∀ l ∈ s.links, Reads o h (s, z) l
  rosters : Listed' h s
  recs : ∀ x ∈ s.stored, x.2.1.length = 64 ∧ ∃ j, (j, x.2.2.1) ∈ pubs z
  rids : ∀ a ∈ early z, a.2.past ≠ [] → a.2.task.attempts = 0 → ∃ l ∈ s.links, Named l a
variable {o h I} {s s' : Wires G} {z z' : GameState G} {l l' : Link G}
theorem hashOf_length (w p) : (hashOf h w p).length = 64 := List.length_ofFn
theorem facts_of (c : ∀ z, I z → CoreFacts z) (i : Tied o h I s z) : WireFacts o h (s, z) :=
  ⟨c _ i.core, i.reads, i.rosters, fun a m tz => ⟨List.ofFn (a.2.reply 1).sid, fun j mj => by
    obtain ⟨b, mb, e₁, e₂, n, e₃⟩ := (c _ i.core).passed a m tz j mj
    obtain ⟨l, ml, u⟩ := i.rids b mb n (e₂ ▸ tz)
    exact ⟨l, ml, u.1.trans e₁, u.2.1.trans e₂, u.2.2.1, e₃ ▸ u.2.2.2⟩⟩⟩
theorem inv_first (i : I .init) (pk) : Tied o h I { pk := pk } .init :=
  ⟨i, by simp, by simp, by simp, ⟨by simp, .nil⟩, by simp, by simp [early, GameState.init]⟩
theorem Rides.keep (r : Rides z l) (u : ∀ v, runAt z l.runBelow = some v → runAt z' l.runBelow = some v) : Rides z' l :=
  ⟨let ⟨d, e, v⟩ := r.run; ⟨d, u _ e, v⟩, r.left, r.tries, r.zero, r.rid⟩
theorem _root_.MoulinMajority.WithoutKeyFile.Approvals.Reads.keep (r : Reads o h (s, z) l) (a : s.committees ⊆ s'.committees) (b : pubs z ⊆ pubs z') (e₁ : l'.party = l.party)
    (e₂ : l'.parts = l.parts) (e₃ : l'.task = l.task) : Reads o h (s', z') l' := by
  unfold Reads at r ⊢
  rw [e₁, e₂, e₃]
  obtain ⟨r₁, r₂, r₃, v, K, ro, se, na, r₄⟩ := r
  refine ⟨r₁, r₂, r₃, v, K, ro, se, na, ?_⟩
  have home {y ρ} (u : Home s y ρ) : Home s' y ρ := let ⟨d, m⟩ := u; ⟨d, a m⟩
  revert r₄
  cases l.task with
  | keygen => exact fun u => ⟨u.1, home u.2⟩
  | batch => exact fun u => ⟨u.1, home u.2⟩
  | reshare => exact fun ⟨n, u₁, u₂, u₃, j, u₄⟩ => ⟨n, u₁, home u₂, home u₃, j, b u₄⟩
theorem _root_.MoulinMajority.WithoutKeyFile.Approvals.Reads.turn (hG : G.Ok) (r : Reads o h (s, z) l) (a : s.committees ⊆ s'.committees) (b : pubs z ⊆ pubs z')
    (k : l.task.slots ≠ 0) (kp : l.party ∈ l.task.signers) (e₁ : l'.party = l.party) (e₂ : l'.parts = l.parts) (e₃ : l'.task = l.task.afterCommit) :
    Reads o h (s', z') l' := by
  have r' := r.keep a b (l' := { l with task := l.task }) rfl rfl rfl
  unfold Reads at r' ⊢
  rw [e₁, e₂, e₃]
  obtain ⟨r₁, r₂, r₃, v, K, ro, se, na, r₄⟩ := r'
  refine ⟨r₁.after hG, ?_, r₃, v, K, ro, se, na, ?_⟩
  · rw [honest, Task.after_old, Task.after_new]
    exact Finset.mem_sdiff.2 ⟨Finset.mem_union_left _ kp, (Finset.mem_sdiff.1 r₂).2⟩
  · revert r₄; dsimp only
    obtain ⟨S, key, K', k', w, e⟩ := Task.packed k
    rw [e]; exact id
structure Holds (z z' : GameState G) : Prop where
  runs : ∀ a v, runAt z a = some v → runAt z' a = some v
  old : ∀ a ∈ early z', a.2.past ≠ [] → a ∈ early z
  pubs : pubs z' = pubs z
theorem holds_of (a : early z' = early z) (b : z'.2 = z.2) : Holds z z' :=
  ⟨fun x v e => by cases x <;> simpa [runAt, a, late, b] using e, fun _ m _ => a ▸ m, by simp [pubs, b]⟩
theorem Holds.refl : Holds z z := holds_of rfl rfl
theorem inv_same (i : Tied o h I s z) (c : I z') (u : Holds z z') (e : s'.links = s.links) (a : s.committees ⊆ s'.committees)
    (r : Listed' h s') (e' : s'.stored = s.stored) : Tied o h I s' z' :=
  ⟨c, fun l m => (i.rides l (e ▸ m)).keep (u.runs _), e ▸ i.apart,
    fun l m => (i.reads l (e ▸ m)).keep a (u.pubs ▸ fun _ => id) rfl rfl rfl, r, by rw [e', u.pubs]; exact i.recs,
    fun a m n tz => e ▸ i.rids a (u.old a m n) n tz⟩
theorem inv_push (i : Tied o h I s z) (c : I z') (u : Holds z z') (e : s'.links = s.links ++ [l']) (a : s'.committees = s.committees)
    (e' : s'.stored = s.stored) (new : runAt z l'.runBelow = none) (r : Rides z' l') (d : Reads o h (s', z') l') : Tied o h I s' z' := by
  have fresh (c : ℕ) (l : Link G) (m : s.links[c]? = some l) : l.runBelow ≠ l'.runBelow := fun v => by
    obtain ⟨d, w, -⟩ := (i.rides l (List.mem_of_getElem? m)).run
    rw [v, new] at w; cases w
  have get {c l} (m : s'.links[c]? = some l) : s.links[c]? = some l ∨ c = s.links.length ∧ l = l' := by
    rw [e, List.getElem?_append] at m
    split_ifs at m with w
    · exact .inl m
    · obtain ⟨v, m⟩ := List.getElem?_eq_some_iff.1 m
      simp at v m; exact .inr ⟨by omega, m.symm⟩
  refine ⟨c, fun l m => ?_, fun c c' l₁ l₂ m₁ m₂ v => ?_, fun l m => ?_, by unfold Listed'; rw [a]; exact i.rosters,
    by rw [e', u.pubs]; exact i.recs, fun a m n tz => let ⟨l, ml, v⟩ := i.rids a (u.old a m n) n tz; ⟨l, e ▸ List.mem_append_left _ ml, v⟩⟩
  · rcases List.mem_append.1 (e ▸ m) with m | m
    exacts [(i.rides l m).keep (u.runs _), List.mem_singleton.1 m ▸ r]
  · rcases get m₁ with m₁ | ⟨rfl, rfl⟩ <;> rcases get m₂ with m₂ | ⟨e₂, e₃⟩
    exacts [i.apart _ _ _ _ m₁ m₂ v, (fresh _ _ m₁ (e₃ ▸ v)).elim, (fresh _ _ m₂ v.symm).elim, e₂.symm]
  · rcases List.mem_append.1 (e ▸ m) with m | m
    exacts [(i.reads l m).keep (a ▸ fun _ => id) (u.pubs ▸ fun _ => id) rfl rfl rfl, List.mem_singleton.1 m ▸ d]
theorem inv_set {c : ℕ} (i : Tied o h I s z) (m : s.links[c]? = some l) (k : I z') (e : s'.links = s.links.set c l')
    (a : s'.committees = s.committees) (p : pubs z ⊆ pubs z') (recs : ∀ x ∈ s'.stored, x ∈ s.stored ∨ x.2.1.length = 64 ∧ ∃ j, (j, x.2.2.1) ∈ pubs z')
    (e₁ : l'.party = l.party) (e₂ : l'.parts = l.parts) (e₃ : l'.task = l.task ∨ l.task.slots ≠ 0 ∧ l'.task = l.task.afterCommit) (rd : Reads o h (s', z') l')
    (r : Rides z' l')
    (runs : ∀ a v, a ≠ l.runBelow → runAt z a = some v → runAt z' a = some v) (at' : l'.runBelow = l.runBelow ∨ runAt z l'.runBelow = none)
    (rid : l.n ≠ 0 → l'.n ≠ 0 ∧ l'.sid = l.sid)
    (old : ∀ a ∈ early z', a.2.past ≠ [] → a.2.task.attempts = 0 → Named l' a ∨ ∃ b ∈ early z, b.2.past ≠ [] ∧ b.2.task.attempts = 0 ∧
      ∀ l, Named l b → Named l a) :
    Tied o h I s' z' := by
  have lt : c < s.links.length := (List.getElem?_eq_some_iff.1 m).1
  have get {c' l₁} (u : s'.links[c']? = some l₁) : c' ≠ c ∧ s.links[c']? = some l₁ ∨ c' = c ∧ l₁ = l' := by
    rw [e, List.getElem?_set] at u
    split_ifs at u with w
    exacts [.inr ⟨w.symm, (Option.some.inj u).symm⟩, .inl ⟨fun v => w v.symm, u⟩]
  have here : l' ∈ s'.links := e ▸ List.mem_set lt _
  have other {c' l₁} (n : c' ≠ c) (u : s.links[c']? = some l₁) : l₁.runBelow ≠ l.runBelow ∧ l₁.runBelow ≠ l'.runBelow := by
    have x : l₁.runBelow ≠ l.runBelow := fun v => n (i.apart _ _ _ _ u m v)
    refine ⟨x, fun v => at'.elim (fun w => x (v.trans w)) fun w => ?_⟩
    obtain ⟨d, y, -⟩ := (i.rides _ (List.mem_of_getElem? u)).run
    rw [v, w] at y; cases y
  refine ⟨k, fun l₁ u => ?_, fun c₁ c₂ l₁ l₂ m₁ m₂ v => ?_, fun l₁ u => ?_, by unfold Listed'; rw [a]; exact i.rosters,
    fun x u => (recs x u).elim (fun u => let ⟨w, j, y⟩ := i.recs x u; ⟨w, j, p y⟩) id, fun b u n tz => ?_⟩
  · obtain ⟨c', u⟩ := List.mem_iff_getElem?.1 u
    rcases get u with ⟨n, u⟩ | ⟨-, rfl⟩
    exacts [(i.rides _ (List.mem_of_getElem? u)).keep fun v => runs _ v (other n u).1, r]
  · rcases get m₁ with ⟨n₁, m₁⟩ | ⟨rfl, rfl⟩ <;> rcases get m₂ with ⟨n₂, m₂⟩ | ⟨e₄, e₅⟩
    exacts [i.apart _ _ _ _ m₁ m₂ v, ((other n₁ m₁).2 (e₅ ▸ v)).elim, ((other n₂ m₂).2 v.symm).elim, e₄.symm]
  · obtain ⟨c', u⟩ := List.mem_iff_getElem?.1 u
    rcases get u with ⟨n, u⟩ | ⟨-, rfl⟩
    exacts [(i.reads _ (List.mem_of_getElem? u)).keep (a ▸ fun _ => id) p rfl rfl rfl, rd]
  · rcases old b u n tz with v | ⟨b', mb, n', tb, v⟩
    · exact ⟨l', here, v⟩
    obtain ⟨l₁, u₁, w⟩ := i.rids b' mb n' tb
    obtain ⟨c', u₁⟩ := List.mem_iff_getElem?.1 u₁
    by_cases x : c' = c
    · subst x; rw [m] at u₁; cases u₁
      have e₃' : l'.task = l.task := e₃.elim id fun u =>
        absurd (Task.plain_of_tries (i.reads l (List.mem_of_getElem? m)).1 (w.2.1 ▸ tb)) u.1
      exact ⟨l', here, v _ ⟨e₁.trans w.1, e₃'.trans w.2.1, (rid w.2.2.1).1, (rid w.2.2.1).2.trans w.2.2.2⟩⟩
    · exact ⟨l₁, e ▸ List.mem_of_getElem? (i := c') (by rw [List.getElem?_set_ne (Ne.symm x)]; exact u₁), v _ w⟩
theorem inv_close {c : ℕ} (i : Tied o h I s z) (m : s.links[c]? = some l) :
    Tied o h I { s with links := s.links.set c { l with isOpen := false } } z :=
  have r := i.rides l (List.mem_of_getElem? m)
  inv_set i m i.core rfl rfl (fun _ => id) (fun _ => .inl) rfl rfl (.inl rfl)
    ((i.reads l (List.mem_of_getElem? m)).keep (fun _ => id) (fun _ => id) rfl rfl rfl)
    ⟨let ⟨d, e, v, _⟩ := r.run; ⟨d, e, v, by simp⟩, by simp, r.tries, r.zero, r.rid⟩ (fun _ _ _ => id) (.inl rfl) (fun n => ⟨n, rfl⟩)
    fun a u n tz => .inr ⟨a, u, n, tz, fun _ => id⟩
end MoulinMajority.WithoutKeyFile.Approvals.Wire
