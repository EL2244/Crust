import Refine.RimeEarned.Statement.Host
/-! # What the host of the specification keeps -/
noncomputable section
namespace Refine.RimeEarned.Hosting
open Classical Rust RimeCapped Host
open Fips204 (Bytes)
variable {φ : Fns} {p p' : Process} {h : Host} {account gid b : Bytes}
theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {y} (h : x >>= f = .ok y) : ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩
theorem must_ok {α : Type} {w} {o : Option α} {a} (h : must w o = .ok a) : o = some a := by
  cases o <;> cases h; rfl
theorem need_ok {q : Prop} {w u} (h : need q w = .ok u) : q := by
  by_contra c; rw [need, if_neg c] at h; cases h
theorem key_gid {k} (h : p.key gid = some k) : k.a.g.gid = gid := by simpa using List.find?_some h
theorem key_eq (e : p'.keys = p.keys) (gid) : p'.key gid = p.key gid := by unfold Process.key; rw [e]
/-- A step leaves the process, or gives a next state with the process that its lines give. -/
theorem runs {α : Type} (n : Name) (p account) (r : Except Why (α × Bytes × Process)) :
    ((n.runs p account r).2 = p ∧ ∀ x b, (n.runs p account r).1 ≠ .next x b) ∨
      ∃ x b q, r = .ok (x, b, q) ∧ n.runs p account r = (.next x b, q) := by
  unfold Name.runs
  split_ifs
  · exact .inl ⟨rfl, fun _ _ e => by cases e⟩
  rcases r with w | ⟨y, c, q⟩
  exacts [.inl ⟨rfl, fun _ _ e => by cases e⟩, .inr ⟨y, c, q, rfl, rfl⟩]

def owner : State → Option Name
  | .committed d => some d.owner | .opened d => some d.owner | .refined d => some d.owner | .revealed d => some d.owner
  | .flagged d => some d.owner | .ended => none
/-- The most replies that a session in this state has stored. -/
def room : State → ℕ
  | .committed _ => 1 | .opened _ => 2 | .refined _ => 3 | .revealed _ => 4 | .flagged d => 5 + min d.given 4 | .ended => 9
theorem room_le (x : State) : room x ≤ 9 := by cases x <;> simp only [room] <;> omega
/-- The step keeps the keys, and a next state keeps the name and has room for one more reply. -/
def Keeps (p : Process) (x : State) (r : Step State × Process) : Prop :=
  r.2.keys = p.keys ∧ ∀ x' reply, r.1 = .next x' reply → owner x' = owner x ∧ room x < room x'
theorem keeps_runs {α : Type} {n : Name} {r : Except Why (α × Bytes × Process)} {x : State} (f : α → State)
    (hr : ∀ y c q, r = .ok (y, c, q) → q.keys = p.keys ∧ owner (f y) = owner x ∧ room x < room (f y)) :
    Keeps p x ((n.runs p account r).map (.map f) id) ∧ Keeps p x ((n.runs p account r).1.map f, p) := by
  rcases runs n p account r with ⟨e, k⟩ | ⟨y, c, q, e, e'⟩
  · have : ∀ x' reply, (n.runs p account r).1.map f ≠ .next x' reply := fun x' reply => by
      generalize (n.runs p account r).1 = s at k
      cases s with
      | next y c => exact absurd rfl (k y c)
      | _ => intro e; cases e
    exact ⟨⟨congrArg _ e, fun _ _ e => absurd e (this _ _)⟩, rfl, fun _ _ e => absurd e (this _ _)⟩
  · obtain ⟨h1, h2⟩ := hr y c q e
    rw [e']
    exact ⟨⟨h1, fun _ _ e => by cases e; exact h2⟩, rfl, fun _ _ e => by cases e; exact h2⟩
theorem step_keeps (a : ℕ) (x : State) : Keeps h.proc x (h.step φ account gid a b x) := by
  have no {s : Step State} (hs : ∀ x' reply, s ≠ .next x' reply) : Keeps h.proc x (s, h.proc) := ⟨rfl, fun _ _ e => absurd e (hs _ _)⟩
  cases x with
  | committed d =>
    simp only [Host.step]
    split
    · refine (keeps_runs _ fun y c q e => ?_).1
      iterate 7 obtain ⟨_, -, e⟩ := bind_ok e
      cases e; exact ⟨rfl, rfl, by simp [room]⟩
    · exact no fun _ _ e => by cases e
  | opened d =>
    simp only [Host.step]
    cases h.file a gid d.fd
    · exact no fun _ _ e => by cases e
    refine (keeps_runs _ fun y c q e => ?_).2
    iterate 6 obtain ⟨_, -, e⟩ := bind_ok e
    cases e; exact ⟨rfl, rfl, by simp [room]⟩
  | refined d =>
    simp only [Host.step]
    generalize Option.filter _ _ = o
    cases o
    · exact no fun _ _ e => by cases e
    refine (keeps_runs _ fun y c q e => ?_).2
    iterate 6 obtain ⟨_, -, e⟩ := bind_ok e
    cases e; exact ⟨rfl, rfl, by simp [room]⟩
  | revealed d =>
    refine (keeps_runs _ fun y c q e => ?_).2
    iterate 4 obtain ⟨_, -, e⟩ := bind_ok e
    cases e; exact ⟨rfl, rfl, by simp [room]⟩
  | flagged d =>
    simp only [Host.step, Flagged.respond]
    split
    · exact no fun _ _ e => by cases e
    refine (keeps_runs _ fun y c q e => ?_).1
    obtain ⟨_, -, e⟩ := bind_ok e
    obtain ⟨l, hl, e⟩ := bind_ok e
    obtain ⟨_, hn, e⟩ := bind_ok e
    obtain ⟨_, -, e⟩ := bind_ok e
    cases e
    have h1 : l ≠ [] := by
      have hl := must_ok hl
      unfold decode at hl; split at hl
      · next c => cases hl; exact c.choose_spec.1.1
      · cases hl
    have h2 := (need_ok hn).2
    have := List.length_pos_iff.2 h1
    exact ⟨rfl, rfl, by simp only [room]; omega⟩
  | ended => exact no fun _ _ e => by cases e
theorem commit_keeps (fresh) : (commit φ p account fresh b).2.keys = p.keys ∧
    ∀ d reply, (commit φ p account fresh b).1 = .ok (d, reply) → ∃ k ∈ p.key d.owner.gid, k.a.g.ρ = d.owner.ρ := by
  unfold commit
  split
  · exact ⟨rfl, fun _ _ e => by cases e⟩
  next x hx =>
  refine ⟨rfl, fun d reply e => ?_⟩
  iterate 2 obtain ⟨_, -, hx⟩ := bind_ok hx
  obtain ⟨k, hk, hx⟩ := bind_ok hx
  obtain ⟨_, -, hx⟩ := bind_ok hx
  cases hx
  obtain ⟨_, -, e⟩ := bind_ok e
  obtain ⟨⟨_, _⟩, -, e⟩ := bind_ok e
  obtain ⟨⟨_, _, _⟩, -, e⟩ := bind_ok e
  cases e
  have hk := must_ok hk
  exact ⟨x, by show p.key x.a.g.gid = _; rw [key_gid hk, hk], rfl⟩

/-- Each state was made under the row of a held key, and each file for the format of a held key. -/
def SlotOk (p : Process) (s : Slot) : Prop := (∀ n ∈ owner s.state, ∃ k ∈ p.key n.gid, k.a.g.ρ = n.ρ) ∧ s.replies.length ≤ room s.state
def FilesOk (p : Process) (c : Caller) : Prop := ∀ F ∈ c.files, ∃ k ∈ p.key F.gid, F.k = k.a.g.ρ.k
def CallerOk (p : Process) (c : Caller) : Prop := FilesOk p c ∧ ∀ t, (c.ration t).isSome → ∃ gid, ∃ k ∈ p.key gid, k.a.g.key = t
def Sound (h : Host) : Prop := (∀ s ∈ h.slots, SlotOk h.proc s) ∧ ∀ c ∈ h.callers, CallerOk h.proc c
def Grows (p p' : Process) : Prop := ∀ gid, ∀ k ∈ p.key gid, k ∈ p'.key gid
theorem Grows.of_eq (e : p'.keys = p.keys) : Grows p p' := fun gid _ hk => key_eq e gid ▸ hk
theorem SlotOk.grow {s} (h : SlotOk p s) (g : Grows p p') : SlotOk p' s :=
  ⟨fun n hn => let ⟨k, a, b⟩ := h.1 n hn; ⟨k, g _ _ a, b⟩, h.2⟩
theorem CallerOk.grow {c} (h : CallerOk p c) (g : Grows p p') : CallerOk p' c :=
  ⟨fun F hF => let ⟨k, a, b⟩ := h.1 F hF; ⟨k, g _ _ a, b⟩, fun t ht => let ⟨n, k, a, b⟩ := h.2 t ht; ⟨n, k, g _ _ a, b⟩⟩
theorem CallerOk.put {c k} (h : CallerOk p c) (hk : p.key gid = some k) (n) : CallerOk p (c.put k.a.g.key n) :=
  ⟨h.1, fun t ht => if e : t = k.a.g.key then ⟨gid, k, hk, e.symm⟩ else h.2 t (by simpa [Caller.put, e] using ht)⟩
theorem Sound.of {h' : Host} (hs : Sound h) (g : Grows h.proc h'.proc) (h1 : ∀ s ∈ h'.slots, s ∈ h.slots ∨ SlotOk h'.proc s)
    (h2 : ∀ c ∈ h'.callers, c ∈ h.callers ∨ CallerOk h'.proc c) : Sound h' :=
  ⟨fun s m => (h1 s m).elim (fun k => (hs.1 s k).grow g) id, fun c m => (h2 c m).elim (fun k => (hs.2 c k).grow g) id⟩
theorem grows_takeUp (a date) : Grows p (p.takeUp a date).2 := fun gid k hk => by
  unfold Process.takeUp
  split
  · exact hk
  · show List.find? _ (p.keys ++ _) = _
    rw [List.find?_append, show List.find? _ p.keys = some k from hk]; rfl
theorem keys_admit (account) : (p.admit account).keys = p.keys := by unfold Process.admit; split <;> rfl
theorem slot_get (hs : Sound h) (i : ℕ) : SlotOk h.proc h.slots[i]! := by
  by_cases c : i < h.slots.length
  · rw [getElem!_pos _ i c]; exact hs.1 _ (List.getElem_mem c)
  · rw [getElem!_neg _ i c]; exact ⟨fun _ e => (by cases e), Nat.zero_le _⟩
theorem caller_get (hs : Sound h) (i : ℕ) : CallerOk h.proc h.callers[i]! := by
  by_cases c : i < h.callers.length
  · rw [getElem!_pos _ i c]; exact hs.2 _ (List.getElem_mem c)
  · rw [getElem!_neg _ i c]; exact ⟨fun _ e => (by cases e), fun _ e => by cases e⟩
end Refine.RimeEarned.Hosting
