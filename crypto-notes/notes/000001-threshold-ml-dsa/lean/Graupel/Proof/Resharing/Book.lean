import Graupel.Proof.Resharing.BookEff
import Graupel.Statement.Resharing.Thin
/-! # Graupel across resharing: what holds of all runs of resharing -/
noncomputable section
namespace Graupel.Reshare.Runs
open Classical Finset Function Common Common.Threshold
open Graupel.Reshare.Out (hashed drawn Hid)
variable {E : Evaluator} {L : Line} {kem : Kem}

/-- What each run has done so far: its nonce, its role with the run's identifier, and the view that it tagged. -/
structure Past (L : Line) where
  (nonce : Seat L → ℕ → Option Digest) (joined : Seat L → ℕ → Option (Role L × Digest)) (view : Seat L → ℕ → Option Digest)
def set {γ : Type} (f : Seat L → ℕ → γ) (s : Seat L) (r : ℕ) (x : γ) : Seat L → ℕ → γ := update f s (update (f s) r x)
theorem set_same {γ : Type} (f : Seat L → ℕ → γ) (s r x) : set f s r x s r = x := by simp [set]
theorem set_ne {γ : Type} (f : Seat L → ℕ → γ) {s s' : Seat L} {r r' : ℕ} (x) (h : ¬ (s' = s ∧ r' = r)) : set f s r x s' r' = f s' r' := by
  by_cases e : s' = s
  · subst e; simp [set, update_of_ne fun u => h ⟨rfl, u⟩]
  · simp [set, update_of_ne e]
variable (F : Prims E L kem.CT) (C : Finset (Seat L)) (P : Past L) (core : Seat L → Core E L) (l : Trace E L)
  (v : Vault L kem.CT) (table : Table)
/-- The input is listed, and d is its hash. -/
def Listed (x : RunInput L) (d : Digest) : Prop := .inl x ∈ l.runs ∧ d = F.hash (.inr x)
def Valid (s : Seat L) (o : Role L) : Prop := s ∉ C ∧ o.q.Admits ∧ s = o.q.seat o.me ∧ (o.q.Old o.me ∨ o.q.New o.me)
/-- d names the run on the request q with the nonces u. -/
def Ran (q : Request L) (d : Digest) (u : Number → Option Digest) : Prop :=
  ∃ tid, Out.Names F l q tid ∧ Listed F l (.run tid u) d ∧ On (fun k => q.Old k ∨ q.New k) u
/-- An old signer holds the sharing that the request names. -/
def Owns (s : Seat L) (o : Role L) : Prop := o.me.val < 128 → ∃ st ∈ (core s).held, st.secrets.handle = o.q.handle
/-- Each other honest new party tagged the view w in the run d, under the key that the run r of s holds. -/
def Heard (s : Seat L) (r : ℕ) (o : Role L) (d w : Digest) : Prop := ∀ k, o.q.New k → k ≠ o.me → o.q.seat k ∉ C →
  ∃ r' o', P.joined (o.q.seat k) r' = some (o', d) ∧ o'.me = k ∧ P.view (o.q.seat k) r' = some w ∧
    (v.ring (o.q.seat k)).made r' o.me = (v.ring s).made r k
def Tie (s : Seat L) (r : ℕ) : Stage L → Prop
  | .idle => True
  | .greeted o tid x => Valid C s o ∧ Owns core s o ∧ Out.Names F l o.q tid ∧ P.nonce s r = some x ∧ P.joined s r = none ∧
      ∀ k, o.q.Keyed o.me k → ∃ y ∈ (v.ring s).sent r k, (y.2.1.isRight ↔ o.q.seat k ∉ C)
  | .joined o d => P.joined s r = some (o, d) ∧ P.view s r = none ∧ Owns core s o
  | .added o d .. => P.joined s r = some (o, d) ∧ P.view s r = none ∧ 128 ≤ o.me.val
  | .weighed o d w .. => P.joined s r = some (o, d) ∧ P.view s r = some w
  | .listed o d w .. => P.joined s r = some (o, d) ∧ P.view s r = some w ∧ Heard C P v s r o d w
/-- The stored share of the honest machine s comes from the dealer, or from one of its runs. -/
def Holds (s : Seat L) (p : Secrets) : Prop := p.id = s.2 ∧ p.T = L.t s.1 ∧ p.N = L.n s.1 ∧ p.table = table ∧ p.keys = 0 ∧
  (s.1 = 0 ∧ p.handle = first F table ∧ (v.ring s).rid = 0 ∧ (∀ j, if (0, j) ∈ C then ((v.ring s).held j).isLeft
      else (v.ring s).held j = .inr (.dealt (min s.2 j) (max s.2 j))) ∨
    ∃ r o w h ls, P.joined s r = some (o, (v.ring s).rid) ∧ o.me = newNo s.2 ∧ P.view s r = some w ∧
      Heard C P v s r o (v.ring s).rid w ∧ Listed F l (.handle w ls) h ∧
      Listed F l (.group table.toPublished (L.t s.1) (L.n s.1) h) p.handle ∧ Stores s (v.ring s) r (v.ring s).rid h (v.ring s).held)
structure Book (Begun : Seat L → ℕ → Prop) : Prop where
  seat : ∀ s, (core s).seat = s ∧ (core s).table = table
  hid : Hid C v
  sharing : .sharing table.toPublished (L.t 0) (L.n 0) ∈ l.base
  begun : ∀ s r x, P.nonce s r = some x → Begun s r ∧ .inr x ∈ l.runs
  idle : ∀ s r, P.nonce s r = none → (core s).runs r = .idle ∧ P.joined s r = none
  apart : ∀ s r s' r' x, P.nonce s r = some x → P.nonce s' r' = some x → s = s' ∧ r = r'
  joined : ∀ s r o d, P.joined s r = some (o, d) → Valid C s o ∧ (∃ u, Ran F l o.q d u ∧ u o.me = P.nonce s r) ∧
    ∀ k, o.q.Keyed o.me k → (((v.ring s).made r k).isRight ↔ o.q.seat k ∉ C)
  made : ∀ s r k, ((v.ring s).made r k).isRight → ∃ o d, P.joined s r = some (o, d) ∧ o.q.Keyed o.me k
  view : ∀ s r w, P.view s r = some w → ∃ o d b, P.joined s r = some (o, d) ∧ 128 ≤ o.me.val ∧ Listed F l (.view d b) w
  tags : ∀ e ∈ v.sent, 128 ≤ e.2.sender.val → ∃ s r o k, P.joined s r = some (o, e.2.rid) ∧ o.me = e.2.sender ∧
    e.2.lo = min o.me k ∧ e.2.hi = max o.me k ∧ (v.ring s).made r k = .inr e.1 ∧ (e.2.name = .weights → P.view s r = some e.2.view)
  senders : ∀ e ∈ v.sent, ∃ s r o, P.joined s r = some (o, e.2.rid) ∧ o.me = e.2.sender
  stage : ∀ s r, Tie F C P core l v s r ((core s).runs r)
  held : ∀ s ∉ C, ∀ st ∈ (core s).held, Holds F C P l v table s st.secrets
  tasks : ∀ h t, .task h t ∈ l.base → ∃ s ∉ C, ∃ st ∈ (core s).held, st.secrets.handle = h
  titled : ∀ s, Out.Titled F l (core s).names
  one : ∀ T N r k T' N' k', .inl (.committee T N r k) ∈ l.runs → .inl (.committee T' N' r k') ∈ l.runs → k = k'

variable {F C P core l v table} {l' : Trace E L} {P' : Past L} {v' : Vault L kem.CT} {core' : Seat L → Core E L}
  {Begun Begun' : Seat L → ℕ → Prop} {s s' : Seat L} {r r' : ℕ} {o o' : Role L} {d d' w : Digest}
/-! ## Numbers and parties -/
theorem party_new (i : Party) : (newNo i).party = i := Fin.ext (by simp [newNo, Number.party, Fin.ofNat])
theorem party_old (i : Party) : (oldNo i).party = i := Fin.ext (by simp [oldNo, Number.party, Fin.ofNat])
theorem new_ge (i : Party) : 128 ≤ (newNo i).val := by simp [newNo]
theorem old_lt (i : Party) : (oldNo i).val < 128 := by simp [oldNo]
theorem new_party {k : Number} (h : 128 ≤ k.val) : newNo k.party = k :=
  Fin.ext (by simp [newNo, Number.party, Fin.ofNat]; omega)
theorem old_party {k : Number} (h : k.val < 128) : oldNo k.party = k :=
  Fin.ext (by simp [oldNo, Number.party, Fin.ofNat]; omega)
theorem seat_new (q : Request L) {k : Number} (h : 128 ≤ k.val) : q.seat k = (q.new, k.party) := by
  simp [Request.seat, Nat.not_lt.2 h]
theorem seat_old (q : Request L) {k : Number} (h : k.val < 128) : q.seat k = (q.old, k.party) := by simp [Request.seat, h]
theorem new_inj {i j : Party} (h : newNo i = newNo j) : i = j := by rw [← party_new i, h, party_new]
theorem other_eq {a b c : Number} (lo : min a b = min b c) (hi : max a b = max b c) : c = a := by
  have := congrArg Fin.val lo; have := congrArg Fin.val hi
  simp only [Fin.coe_min, Fin.coe_max] at *
  exact Fin.ext (by omega)

/-! ## Equal hashes -/
theorem mem_hashed {x : RunInput L} (h : .inl x ∈ l.runs) : .inr x ∈ l.hashed :=
  List.mem_append_right _ (List.mem_map.2 ⟨x, List.mem_filterMap.2 ⟨_, h, rfl⟩, rfl⟩)
theorem mem_hashed' {x : HashInput E} (h : x ∈ l.base) : .inl x ∈ l.hashed := List.mem_append_left _ (List.mem_map.2 ⟨x, h, rfl⟩)
theorem Listed.inj (ap : Apart F l) {x y} (a : Listed F l x d) (b : Listed F l y d) : x = y :=
  Sum.inr.inj (ap _ (mem_hashed a.1) _ (mem_hashed b.1) (a.2.symm.trans b.2))
theorem Listed.mono {x} (a : Listed F l x d) (sub : l.runs ⊆ l'.runs) : Listed F l' x d := ⟨sub a.1, a.2⟩
theorem Ran.mono {q u} (a : Ran F l q d u) (sub : l.runs ⊆ l'.runs) : Ran F l' q d u :=
  let ⟨t, x, y, z⟩ := a; ⟨t, x.mono sub, y.mono sub, z⟩
theorem Ran.inj (ap : Apart F l) {q q' u u'} (a : Ran F l q d u) (b : Ran F l q' d u') : q = q' ∧ u = u' := by
  obtain ⟨t, x, y, -⟩ := a; obtain ⟨t', x', y', -⟩ := b
  cases y.inj ap y'
  exact ⟨x.inj ap x', rfl⟩
namespace Book
variable (B : Book F C P core l v table Begun)
include B
theorem request (ap : Apart F l) (a : P.joined s r = some (o, d)) (b : P.joined s' r' = some (o', d)) : o.q = o'.q :=
  let ⟨_, ⟨_, x, _⟩, _⟩ := B.joined _ _ _ _ a; let ⟨_, ⟨_, y, _⟩, _⟩ := B.joined _ _ _ _ b; (x.inj ap y).1
/-- A request has one name. -/
theorem named {q t t'} (a : Out.Names F l q t) (b : Out.Names F l q t') : t = t' := by
  obtain ⟨n, x, -, rfl⟩ := a; obtain ⟨n', y, -, rfl⟩ := b
  obtain rfl : n = n' := funext fun r => by
    obtain ⟨_, m, e⟩ := x r; obtain ⟨_, m', e'⟩ := y r
    rw [e, e', B.one _ _ _ _ _ _ _ m m']
  rfl
/-- A run's identifier and a number name one run of one machine. -/
theorem unique (ap : Apart F l) (a : P.joined s r = some (o, d)) (b : P.joined s' r' = some (o', d)) (e : o.me = o'.me) :
    s = s' ∧ r = r' := by
  obtain ⟨-, ⟨u, x, y⟩, -⟩ := B.joined _ _ _ _ a; obtain ⟨-, ⟨u', x', y'⟩, -⟩ := B.joined _ _ _ _ b
  obtain ⟨-, rfl⟩ := x.inj ap x'
  cases n : P.nonce s r with
  | none => exact absurd ((B.idle _ _ n).2.symm.trans a) nofun
  | some z => exact B.apart _ _ _ _ z n (by rw [← y', ← e, y, n])
/-- A tag from a new party that was sent names this party's run, whose key is the same. -/
theorem sender (ap : Apart F l) (a : P.joined s r = some (o, d)) {k : Number} (new : 128 ≤ k.val) {n name}
    (m : (n, o.tagIn d name w k k) ∈ v.sent) : ∃ r' o', P.joined (o.q.seat k) r' = some (o', d) ∧ o'.me = k ∧
      (v.ring (o.q.seat k)).made r' o.me = .inr n ∧ (name = .weights → P.view (o.q.seat k) r' = some w) := by
  obtain ⟨s', r', o', k', j, me, lo, hi, key, vw⟩ := B.tags _ m new
  dsimp only [Role.tagIn] at j me lo hi key vw
  rw [me] at lo hi
  obtain rfl := other_eq lo hi
  obtain rfl : s' = o.q.seat k := by rw [(B.joined _ _ _ _ j).1.2.2.1, me, B.request ap a j]
  exact ⟨r', o', j, me, key, vw⟩
end Book

/-! ## What a step leaves alone -/
/-- The past only grows, and the keys of runs that have joined stay. -/
structure Later (P P' : Past L) (v v' : Vault L kem.CT) : Prop where
  joined : ∀ s r x, P.joined s r = some x → P'.joined s r = some x ∧ (v'.ring s).made r = (v.ring s).made r
  view : ∀ s r x, P.view s r = some x → P'.view s r = some x
theorem Heard.later (h : Heard C P v s r o d w) (a : Later P P' v v') (j : P.joined s r = some (o', d')) :
    Heard C P' v' s r o d w := fun k x y z =>
  let ⟨r', o', e, f, g, u⟩ := h k x y z
  ⟨r', o', (a.joined _ _ _ e).1, f, a.view _ _ _ g, by rw [(a.joined _ _ _ e).2, (a.joined _ _ _ j).2, u]⟩
theorem Holds.later {p} (h : Holds F C P l v table s p) (a : Later P P' v v') (sub : l.runs ⊆ l'.runs)
    (rid : (v'.ring s).rid = (v.ring s).rid) (held : (v'.ring s).held = (v.ring s).held) : Holds F C P' l' v' table s p := by
  obtain ⟨x1, x2, x3, x4, x5, h⟩ := h
  refine ⟨x1, x2, x3, x4, x5, h.imp (by rw [rid, held]; exact id) fun ⟨r, o, w, h, ls, j, me, vw, hd, l1, l2, st⟩ => ?_⟩
  rw [rid, held]
  exact ⟨r, o, w, h, ls, (a.joined _ _ _ j).1, me, a.view _ _ _ vw, hd.later a j, l1.mono sub, l2.mono sub,
    by unfold Stores at *; rw [(a.joined _ _ _ j).2]; exact st⟩
/-- Stored shares stay. -/
def Stay (core core' : Seat L → Core E L) : Prop := ∀ s, ∀ st ∈ (core s).held, ∃ st' ∈ (core' s).held, st'.secrets = st.secrets
theorem Owns.stay (h : Owns core s o) (a : Stay core core') : Owns core' s o := fun m =>
  let ⟨st, x, y⟩ := h m; let ⟨st', z, u⟩ := a s st x; ⟨st', z, u ▸ y⟩
theorem Tie.later {x} (h : Tie F C P core l v s r x) (a : Later P P' v v') (st : Stay core core') (sub : l.runs ⊆ l'.runs)
    (nonce : P'.nonce s r = P.nonce s r) (joined : P'.joined s r = P.joined s r) (view : P'.view s r = P.view s r)
    (sent : (v'.ring s).sent r = (v.ring s).sent r) : Tie F C P' core' l' v' s r x := by
  cases x <;> simp only [Tie, nonce, joined, view, sent] at h ⊢
  case greeted => exact ⟨h.1, h.2.1.stay st, h.2.2.1.mono sub, h.2.2.2⟩
  case joined => exact ⟨h.1, h.2.1, h.2.2.stay st⟩
  case listed => exact ⟨h.1, h.2.1, h.2.2.later a h.1⟩
  all_goals exact h
end Graupel.Reshare.Runs
