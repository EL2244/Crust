import OneRound.Primitives

/-! The two-round protocol (Figure 1), for one name. -/

open scoped BigOperators Classical
open Finset

namespace OneRound.Tickets

variable {X : Type} (Y : X → Type) (Server W V Key : Type) (T L B : ℕ)

abbrev Ticket := Sets Server T × Fin L

/-- The inputs `(0, z)` and `(1, z, d)` of the PRF. -/
abbrev Input := Ticket Server T L ⊕ Ticket Server T L × V

/-- The inputs of `H₁`: a ticket, the parts of its salt, a password. -/
abbrev Salted := Ticket Server T L × (Server → Option V) × W

/-- The calls that parties make: to the oracle from which the PRF may be built, to `H₁`, to `H₂`, and to the PRF under
the key of server `k`. -/
inductive Call (X Server W V Key : Type) (T L : ℕ)
  | pub (x : X)
  | h₁ (p : Salted Server W V T L)
  | h₂ (p : V × W)
  | prf (k : Server) (key : Key) (x : Input Server V T L)

@[reducible] def Value : Call X Server W V Key T L → Type
  | .pub x => Y x
  | .h₁ _ => V
  | .h₂ _ => V × V
  | .prf .. => V

structure Stored where
  key : Key
  C : V
  c : Ticket Server T L → Option V

inductive Req
  | salt (S : Sets Server T) (j : Option (Fin L))
  | digest (z : Ticket Server T L) (d : V)

/-- The reply of line 1. -/
structure Part where
  j : Fin L
  (u c C : V)
  earlier : Finset (Fin L)

abbrev Rep := Part V L ⊕ V

/-- What a client knows after the test of line 3. -/
structure Agreed where
  z : Ticket Server T L
  u : Server → Option V
  (c C : V)
  tried : List W

inductive Client
  | fresh (S : Sets Server T)
  | opened (S : Sets Server T)
  | again (S : Sets Server T) (j : Fin L) (first : Server → Option (Part V L))
  | asked (a : Agreed Server W V T L) (pw : W)
  | failed (a : Agreed Server W V T L)
  | done

variable {Y Server W V Key T L}
variable [Fintype Server] [AddCommGroup V]

local notation "Alg'" => Alg (Value Y Server W V Key T L)

def h₁ (p : Salted Server W V T L) : Alg' V := Alg.query (Y := Value Y Server W V Key T L) (.h₁ p)
def h₂ (p : V × W) : Alg' (V × V) := Alg.query (Y := Value Y Server W V Key T L) (.h₂ p)
def prf (k : Server) (key : Key) (x : Input Server V T L) : Alg' V :=
  Alg.query (Y := Value Y Server W V Key T L) (.prf k key x)

noncomputable def setup (pw : W) : V × (Server → Key) → Alg' (V × (Server → Stored Server V Key T L))
  | (s, σ) => do
    let (C, K) ← h₂ (s, pw)
    let c ← Alg.each fun z : Ticket Server T L => do
      let u ← Alg.each fun k => if k ∈ z.1.1 then some <$> prf k (σ k) (.inl z) else pure none
      let d ← h₁ (z, u, pw)
      let r ← Alg.each fun k => if k ∈ z.1.1 then prf k (σ k) (.inr (z, d)) else pure 0
      pure (s + ∑ k, r k)
    pure (K, fun k => ⟨σ k, C, fun z => if k ∈ z.1.1 then some (c z) else none⟩)

/-- The least index outside a set. -/
noncomputable def leastOutside (J : Finset (Fin L)) : Option (Fin L) := Jᶜ.min

/-- Lines 1, 2 and 4. The state is the marks and the count; a session holds the tickets whose salt it was sent. -/
noncomputable def serve (k : Server) (st : Stored Server V Key T L) (state : Finset (Ticket Server T L) × ℕ)
    (held : Finset (Ticket Server T L)) :
    Req Server V T L → Alg' (Option (Rep V L) × (Finset (Ticket Server T L) × ℕ) × Finset (Ticket Server T L))
  | .salt S asked =>
    let earlier := univ.filter fun j => (S, j) ∈ state.1
    match asked.or (leastOutside earlier) with
    | none => pure (none, state, held)
    | some j =>
      match st.c (S, j) with
      | none => pure (none, state, held)
      | some c =>
        if j ∈ earlier then pure (none, state, held) else do
          let u ← prf k st.key (.inl (S, j))
          pure (some (.inl ⟨j, u, c, st.C, earlier⟩), (insert (S, j) state.1, state.2), insert (S, j) held)
  | .digest z d =>
    if z ∈ held ∧ state.2 < B then do
      let r ← prf k st.key (.inr (z, d))
      pure (some (.inr r), (state.1, state.2 + 1), held)
    else pure (none, state, held)

/-- The index of line 2: the largest proposed one if it is no earlier mark, else the least index in no reply. -/
noncomputable def pick (parts : Server → Option (Part V L)) : Option (Fin L) :=
  let proposed := univ.filter fun j => ∃ k p, parts k = some p ∧ p.j = j
  let earlier := univ.filter fun j => ∃ k p, parts k = some p ∧ j ∈ p.earlier
  match (proposed.max : Option (Fin L)) with
  | none => none
  | some j => if j ∈ earlier then leastOutside (proposed ∪ earlier) else some j

abbrev Step (Server W V : Type) (T L : ℕ) :=
  Client Server W V T L × (Server → Option (Req Server V T L)) × Option (Option V)

/-- Return `⊥`. -/
def stop : Step Server W V T L := (.done, fun _ => none, some none)

/-- The digest of line 3, for a password that is new on the ticket. -/
noncomputable def digest (a : Agreed Server W V T L) (pw : W) : Alg' (Step Server W V T L) :=
  if pw ∈ a.tried then pure (.failed a, fun _ => none, none) else do
    let d ← h₁ (a.z, a.u, pw)
    pure (.asked { a with tried := pw :: a.tried } pw, fun k => if k ∈ a.z.1.1 then some (.digest a.z d) else none, none)

/-- Line 3. -/
noncomputable def agree (S : Sets Server T) (parts : Server → Option (Part V L)) (pw : W) : Alg' (Step Server W V T L) :=
  if h : ∃ t : Fin L × V × V, ∀ k ∈ S.1, ∃ p, parts k = some p ∧ (p.j, p.c, p.C) = t then
    digest ⟨(S, h.choose.1), fun k => if k ∈ S.1 then (parts k).map (·.u) else none, h.choose.2.1, h.choose.2.2, []⟩ pw
  else pure stop

noncomputable def next (now : Client Server W V T L) (pw : W) (replies : Server → Option (Rep V L)) :
    Alg' (Step Server W V T L) :=
  let parts (k : Server) := (replies k).bind Sum.getLeft?
  let answers (k : Server) := (replies k).bind Sum.getRight?
  match now with
  | .fresh S => pure (.opened S, fun k => if k ∈ S.1 then some (.salt S none) else none, none)
  | .opened S =>
    if ∃ k ∈ S.1, parts k = none then pure stop
    else if ∃ j, ∀ k ∈ S.1, (parts k).map (·.j) = some j then agree S parts pw
    else match pick parts with
      | none => pure stop
      | some j => pure (.again S j parts,
          fun k => if k ∈ S.1 ∧ (parts k).map (·.j) ≠ some j then some (.salt S (some j)) else none, none)
  | .again S j first => agree S (fun k => if (first k).map (·.j) = some j then first k else parts k) pw
  | .asked a tried =>
    if ∃ k ∈ a.z.1.1, answers k = none then pure stop else do
      let (C, K) ← h₂ (a.c - ∑ k ∈ a.z.1.1, (answers k).getD 0, tried)
      pure (if C = a.C then (.done, fun _ => none, some (some K)) else (.failed a, fun _ => none, some none))
  | .failed a => digest a pw
  | .done => pure (.done, fun _ => none, none)

variable (Y Server W V Key T L) [Fintype V] [Fintype Key] [Nonempty Key]

/-- The channels show the adversary every request of an honest client in full. -/
@[reducible] noncomputable def scheme : Scheme (Value Y Server W V Key T L) Server T W V where
  Stored := Stored Server V Key T L
  State := Finset (Ticket Server T L) × ℕ
  Session := Finset (Ticket Server T L)
  Req := Req Server V T L
  Rep := Rep V L
  Shown := Req Server V T L
  Client := Client Server W V T L
  Coins₀ := V × (Server → Key)
  Coins := Unit
  Public x := match x with | .prf .. => False | _ => True
  Counted x := match x with | .h₁ _ | .h₂ _ => True | _ => False
  setup := setup
  state := (∅, 0)
  session := ∅
  serve := serve B
  Last req := match req with | .digest .. => True | _ => False
  shown := id
  start := .fresh
  next now pw _ := next now pw

/-- The random oracles `H₁` and `H₂`. -/
abbrev Hashes := (Salted Server W V T L → V) × (V × W → V × V)

variable {Y Server W V Key T L} (F : Key → Input Server V T L → Alg Y V)

def oracle : Oracle Y × Hashes Server W V T L → Oracle (Value Y Server W V Key T L)
  | (O, _, _), .pub x => O x
  | (_, H₁, _), .h₁ p => H₁ p
  | (_, _, H₂), .h₂ p => H₂ p
  | (O, _, _), .prf _ key x => (F key x).run O

variable [Fintype X] [∀ x, Fintype (Y x)] [Fintype W]

/-- The game with the corrupt servers `M`. -/
@[reducible] noncomputable def game (M : Finset Server) (C : Type) {D I : Type} [Fintype C] [Fintype D] (word : D ↪ W)
    (typed : I → D → W) : (scheme Y Server W V Key T L B).Game :=
  { D, C, I, M, word, typed, Ω := Oracle Y × Hashes Server W V T L, oracle := oracle F }

variable {B F} {M : Finset Server} {C D I : Type} [Fintype C] [Fintype D] {word : D ↪ W} {typed : I → D → W}
  (A : (game B F M C word typed).Adversary)

/-- The adversary against the PRFs of all honest servers: it runs the game, stopped at the bounds, and sends the calls
under the keys of honest servers to its second oracle. -/
noncomputable def keys (qS qH qU : ℕ) (real : Bool) :
    Hashes Server W V T L × (game B F M C word typed).Draw → Alg (Both Y fun _ : ↥Mᶜ × Input Server V T L => V) Bool
  | ((H₁, H₂), draw) => Prod.fst <$> (Scheme.Game.play A (·.Within qS qH qU) real draw).sub fun
    | .pub x => .inl x
    | .h₁ p => .ret (H₁ p)
    | .h₂ p => .ret (H₂ p)
    | .prf k key x => if h : k ∈ Mᶜ then .inr (⟨k, h⟩, x) else (F key x).left

end OneRound.Tickets
