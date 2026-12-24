import Graupel.Moves.Quantum.Proof.KeyTwin
/-! # Two states of the stores that differ in the name of one handle: reads -/
noncomputable section
namespace Graupel.Reshare.Moves.Named.Free
open Classical Finset Common Common.Hop Graupel.Reshare.Moves.Rare
open Function hiding eval
variable {E : Evaluator} {L : Line} {kem : Kem}

section
variable (i : ℕ) (e : Option (Seat L × Seat L))
/-- The level hides the name, and its ends are those of the handle. -/
def Near (h : Label L kem.CT) : Prop := Steady.Shut i h ∧ ∃ p ∈ e, Alike p h.ends
/-- No end of the handle is corrupted. -/
def Live (v : Vault L kem) : Prop := ∀ p ∈ e, p.1 ∉ v.fallen ∧ p.2 ∉ v.fallen
/-- Two events that differ in such a key, or in a record. -/
def Close (a a' : Event L kem.CT) : Prop := a = a' ∨
  (∃ h k k' x, a = .used h k x true ∧ a' = .used h k' x true ∧ Near i e h) ∨ ∃ y y', a = .recorded y ∧ a' = .recorded y'
/-- The places of a store whose keys may differ. -/
def Apart' (v : Vault L kem) (a : Seat L) (u : Under kem.CT) : Prop := (∃ j, u = .held j ∧ v.Stray a j) ∨ ∃ h ∈ v.label a u, Near i e h
/-- The forms of a name and an input whose value holds the name of the handle. -/
def Form (l : List (Mark L kem.CT)) (h : Label L kem.CT) (x : PrfIn kem.CT) : Prop := ∃ p ∈ e,
  (∃ s a b, h = .hk s ∧ x = .coinKey a b ∧ p = (s, s) ∧ i = 2) ∨
  (∃ ct a b m n tid lo hi r, h = .capsule ct a b ∧ x = .pair m n tid lo hi ∧ p = (a, b) ∧ .aimed a r m n tid b ∈ l ∧ i = 4) ∨
  ∃ tid lo hi a b rid m n c, h = .link tid lo hi a b ∧ x = .stored rid m n ∧ Alike p (a, b) ∧ Alike p ((c, m), c, n) ∧ i = 5
structure Low (v v' : Vault L kem) : Prop where
  keys : v'.keys = v.keys
  fallen : v'.fallen = v.fallen
  dest : v'.dest = v.dest
  link : v'.link = v.link
  origin : v'.origin = v.origin
  marked : v'.inner = v.inner
  dk : ∀ a, (v'.ring a).dk = (v.ring a).dk
  sent : ∀ a, (v'.ring a).sent = (v.ring a).sent
  key : ∀ a u, keyAt (v'.ring a) u = keyAt (v.ring a) u ∨ Apart' i e v a u
  start : ∀ a, (∀ p ∈ e, a ≠ p.1 ∧ a ≠ p.2) → v'.start a = v.start a
  log : List.Forall₂ (Close i e) v.log v'.log
/-- The values of reads agree off the names and inputs that X marks. -/
structure Agree (X : Label L kem.CT → PrfIn kem.CT → Prop) (g g' : Val L kem) : Prop where
  shut : ∀ h k k' x, Steady.Shut i h → ¬ X h x → worth g' k' x (some h) = worth g k x (some h)
  coin : ∀ s k k' a b b', ¬ X (.hk s) (.coinKey a b) → worth g' k' (.coinKey a b') (some (.hk s)) = worth g k (.coinKey a b) (some (.hk s))
  plain : ∀ r k x, within i r = none → worth g' k x r = worth g k x r
end
variable {i : ℕ} {e e' : Option (Seat L × Seat L)} {v v' w : Vault L kem} {l : List (Mark L kem.CT)} {h : Label L kem.CT} {x : PrfIn kem.CT}
  {s : Seat L} {u : Under kem.CT} {k k' : Key} {X : Label L kem.CT → PrfIn kem.CT → Prop} {g g' : Val L kem}
theorem Live.hidden (o : Live e v) {p} (m : p ∈ e) (a : Alike p h.ends) : v.Hidden h := by
  have := o p m
  rcases a with rfl | rfl; exacts [this, this.symm]
theorem Near.hidden (n : Near i e h) (o : Live e v) : v.Hidden h := let ⟨_, _, m, a⟩ := n; o.hidden m a
theorem Form.hidden (n : Form i e l h x) (o : Live e v) : v.Hidden h := by
  obtain ⟨p, m, ⟨_, _, _, rfl, -, rfl, -⟩ | ⟨_, _, _, _, _, _, _, _, _, rfl, -, rfl, -⟩ | ⟨_, _, _, _, _, _, _, _, _, rfl, -, a, -⟩⟩ := n
  exacts [o.hidden m (.inl rfl), o.hidden m (.inl rfl), o.hidden m a]
theorem Near.mono (n : Near i e h) (m : ∀ p ∈ e, p ∈ e') : Near i e' h := ⟨n.1, n.2.imp fun p z => ⟨m p z.1, z.2⟩⟩
theorem Low.mono (r : Low i e v v') (m : ∀ p ∈ e, p ∈ e') : Low i e' v v' := { r with
  key := fun a u => (r.key a u).imp_right (.imp_right (.imp fun _ z => ⟨z.1, z.2.mono m⟩))
  start := fun a z => r.start a fun p n => z p (m p n)
  log := r.log.imp fun _ _ z => z.imp_right (.imp_left fun ⟨h, k, k', x, a, b, n⟩ => ⟨h, k, k', x, a, b, n.mono m⟩) }
theorem findSome_close {β : Type} {n n' : List (Event L kem.CT)} (r : List.Forall₂ (Close i e) n n') {f : Event L kem.CT → Option β}
    (a : ∀ h k x, Near i e h → f (.used h k x true) = none) (b : ∀ y, f (.recorded y) = none) : n'.findSome? f = n.findSome? f := by
  induction r with
  | nil => rfl
  | cons r _ ih =>
    rw [List.findSome?_cons, List.findSome?_cons, ih]
    rcases r with rfl | ⟨_, _, _, _, rfl, rfl, n⟩ | ⟨_, _, rfl, rfl⟩
    · rfl
    · rw [a _ _ _ n, a _ _ _ n]
    · rw [b, b]
theorem used_close {n n' : List (Event L kem.CT)} (r : List.Forall₂ (Close i e) n n') :
    (∃ k, .used h k x true ∈ n') ↔ ∃ k, .used h k x true ∈ n := by
  induction r with
  | nil => rfl
  | cons r _ ih =>
    simp only [List.mem_cons, exists_or, ih]
    refine or_congr_left ?_
    rcases r with rfl | ⟨_, _, _, _, rfl, rfl, -⟩ | ⟨_, _, rfl, rfl⟩ <;> simp
theorem within_some : within i (some h) = if Steady.Shut i h then some h else none := by simp [within, Option.filter]
namespace Low
variable (r : Low i e v v')
include r
theorem inner : v'.Inner = v.Inner := by funext o; simp only [Vault.Inner, r.marked]
theorem hidden : v'.Hidden = v.Hidden := by funext h; simp only [Vault.Hidden, r.fallen]
theorem stray : v'.Stray = v.Stray := by funext s j; simp only [Vault.Stray, r.origin]
theorem label : v'.label s u = v.label s u := by
  cases u <;> simp only [Vault.label, r.origin, r.dest, r.link]
  exact findSome_close r.log (fun _ _ _ _ => rfl) fun _ => rfl
theorem like : Like v v' := ⟨r.keys, r.fallen, r.dest, r.link, r.origin, r.marked, r.dk, r.sent, fun _ _ => r.label, fun _ _ => used_close r.log⟩
variable (o : Live e v)
include o
theorem shown : v'.shown k x = v.shown k x := by
  simp only [Vault.shown, r.hidden]
  exact findSome_close r.log (fun h _ _ n => if_neg fun z => z.2.2 (n.hidden o)) fun _ => rfl
theorem ask (a : Agree i X g g') (f : ∀ h x, X h x → Form i e l h x) : worth g' k x (v'.shown k x) = worth g k x (v.shown k x) := by
  rw [r.shown o]
  rcases z : v.shown k x with _ | h
  · exact a.plain _ _ _ rfl
  by_cases c : Steady.Shut i h
  · exact a.shut _ _ _ _ c fun n => (shown_spec z).1 ((f _ _ n).hidden o)
  · exact a.plain _ _ _ (by rw [within_some, if_neg c])
variable (c : k' = k ∨ ∃ h ∈ v.label s u, Near i e h)
include c
/-- The read has one hidden name in both states, or it is the same read. -/
theorem seen : (∃ h ∈ v.label s u, v.Hidden h ∧ Steady.Shut i h ∧ aim v s u k x = some h ∧ aim v' s u k' x = some h) ∨
    k' = k ∧ aim v' s u k x = aim v s u k x ∧ ∀ h ∈ v.label s u, v.Hidden h → ¬ Steady.Shut i h := by
  by_cases z : ∃ h ∈ v.label s u, v.Hidden h ∧ Steady.Shut i h
  · obtain ⟨h, m, p, q⟩ := z
    exact .inl ⟨h, m, p, q, aim_shut m p, aim_shut (r.label.trans m) (r.hidden ▸ p)⟩
  · refine .inr ⟨c.resolve_right fun ⟨h, m, n⟩ => z ⟨h, m, n.hidden o, n.1⟩, ?_, fun h m p q => z ⟨h, m, p, q⟩⟩
    simp only [aim, r.label, r.hidden, r.shown o]
theorem peek (a : Agree i X g g') (f : ∀ h x, X h x → Form i e l h x) (n : ∀ h ∈ v.label s u, v.Hidden h → ¬ X h x) :
    peek g' v' s u k' x = peek g v s u k x := by
  rcases r.seen o c (x := x) with ⟨h, m, p, q, z, z'⟩ | ⟨rfl, z, q⟩
  · rw [Named.peek, Named.peek, z, z']; exact a.shut _ _ _ _ q (n h m p)
  rw [Named.peek, Named.peek, z]
  by_cases p : ∃ h ∈ v.label s u, v.Hidden h
  · obtain ⟨h, m, p⟩ := p
    rw [aim_shut m p]; exact a.plain _ _ _ (by rw [within_some, if_neg (q h m p)])
  · rw [aim_open fun h m z => p ⟨h, m, z⟩]
    exact (congrArg _ (r.shown o).symm).trans (r.ask o a f)
theorem marks : List.Forall₂ (Close i e) (marks v s u k x) (marks v' s u k' x) := by
  rcases c with rfl | ⟨h, m, n⟩
  · simp only [Rare.marks, r.label, r.hidden]; exact List.forall₂_same.2 fun _ _ => .inl rfl
  · simp only [Rare.marks, r.label, r.hidden, show v.label s u = some h from m, n.hidden o, if_true]
    split; exacts [.nil, .cons (.inr (.inl ⟨h, _, _, _, rfl, rfl, n⟩)) .nil]
end Low
/-- A place whose name stays. -/
theorem carry {a : Seat L} {g g' : Ring kem} (c : keyAt g' u = keyAt g u ∨ Apart' i e v a u) (o : ∀ j, u = .held j → w.origin a = v.origin a)
    (n : ∀ r k, u = .made r k → w.link a r k = v.link a r k) : keyAt g' u = keyAt g u ∨ Apart' i e w a u := by
  rcases u with _ | j | _ | _ | ⟨r, k⟩
  · exact c.imp_right (.imp (fun ⟨_, z, _⟩ => nomatch z) id)
  · refine c.imp_right (.imp (fun ⟨_, z, p⟩ => ⟨_, z, by cases z; rwa [Vault.Stray, o j rfl]⟩) fun z => ?_)
    simpa only [Vault.label, o j rfl] using z
  · exact .inl rfl
  · exact .inl rfl
  · exact c.imp_right (.imp (fun ⟨_, z, _⟩ => nomatch z) fun z => by simpa only [Vault.label, n r k rfl] using z)
end Graupel.Reshare.Moves.Named.Free
