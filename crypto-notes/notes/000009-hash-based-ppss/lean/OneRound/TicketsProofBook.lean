import OneRound.Tickets
import OneRound.TicketsProofTools

/-! The two-round game with bookkeeping only: the values that the adversary sees come from a record `Vals`, and
honest clients hold 0 in place of the values of honest servers. -/

open scoped BigOperators Classical
open Finset

set_option linter.unusedSectionVars false

namespace OneRound.Tickets

variable {X : Type} {Y : X → Type} [Fintype X] [∀ x, Fintype (Y x)] {Server W V Key : Type} [Fintype Server]
  [Fintype W] [AddCommGroup V] [Fintype V] [Fintype Key] [Nonempty Key] {T L B : ℕ}
  {F : Key → Input Server V T L → Alg Y V} {M : Finset Server} {C D I : Type} [Fintype C] [Fintype D] {word : D ↪ W}
  {typed : I → D → W}

local notation "𝒢" => game B F M C word typed

/-- What a server does with a request. -/
inductive Act (Server V : Type) (T L : ℕ)
  | refuse
  | salt (z : Ticket Server T L) (earlier : Finset (Fin L))
  | answer (z : Ticket Server T L) (d : V)

noncomputable def act (B : ℕ) (k : Server) (state : Finset (Ticket Server T L) × ℕ) (held : Finset (Ticket Server T L)) :
    Req Server V T L → Act Server V T L
  | .salt S asked =>
    let earlier := univ.filter fun j => (S, j) ∈ state.1
    match asked.or (leastOutside earlier) with
    | none => .refuse
    | some j => if k ∈ S.1 ∧ j ∉ earlier then .salt (S, j) earlier else .refuse
  | .digest z d => if z ∈ held ∧ state.2 < B then .answer z d else .refuse

def Act.reply (t : Input Server V T L → V) (C : V) (c : Ticket Server T L → V) : Act Server V T L → Option (Rep V L)
  | .refuse => none
  | .salt z earlier => some (.inl ⟨z.2, t (.inl z), c z, C, earlier⟩)
  | .answer z d => some (.inr (t (.inr (z, d))))

noncomputable def Act.state (state : Finset (Ticket Server T L) × ℕ) : Act Server V T L → Finset (Ticket Server T L) × ℕ
  | .refuse => state
  | .salt z _ => (insert z state.1, state.2)
  | .answer .. => (state.1, state.2 + 1)

noncomputable def Act.held (held : Finset (Ticket Server T L)) : Act Server V T L → Finset (Ticket Server T L)
  | .salt z _ => insert z held
  | _ => held

theorem run_serve (Q : Oracle (Value Y Server W V Key T L)) (k : Server) (key : Key) (C : V) (c state held req) :
    (serve B k ⟨key, C, fun z => if k ∈ z.1.1 then some (c z) else none⟩ state held req).run Q =
      ((act B k state held req).reply (fun x => Q (.prf k key x)) C c, (act B k state held req).state state,
        (act B k state held req).held held) := by
  cases req with
  | salt S asked =>
    simp only [serve, act]
    generalize asked.or _ = o
    cases o with
    | none => rfl
    | some j =>
      by_cases hk : k ∈ S.1 <;> by_cases hj : (S, j) ∈ state.1 <;>
        simp [hk, hj, Act.reply, Act.state, Act.held, prf]
  | digest z d =>
    simp only [serve, act]
    split_ifs <;> simp [Act.reply, Act.state, Act.held, prf]

theorem act_salt {k : Server} {state held} {req : Req Server V T L} {z earlier}
    (h : act B k state held req = .salt z earlier) : (∃ j, req = .salt z.1 j) ∧ k ∈ z.1.1 ∧ z ∉ state.1 := by
  cases req with
  | salt S asked =>
    simp only [act] at h
    split at h
    · cases h
    · split_ifs at h with hk
      cases h
      exact ⟨⟨_, rfl⟩, hk.1, by simpa using hk.2⟩
  | digest z d => simp only [act] at h; split_ifs at h

theorem act_answer {k : Server} {state held} {req : Req Server V T L} {z d} :
    act B k state held req = .answer z d ↔ req = .digest z d ∧ z ∈ held ∧ state.2 < B := by
  cases req with
  | salt S asked =>
    simp only [act]
    split
    · simp
    · split_ifs <;> simp
  | digest z' d' =>
    simp only [act]
    split_ifs with h
    · simp only [Act.answer.injEq, Req.digest.injEq]
      exact ⟨fun e => ⟨e, e.1 ▸ h⟩, And.left⟩
    · simp only [Req.digest.injEq, false_iff]
      rintro ⟨⟨rfl, -⟩, h'⟩
      exact h h'

/-- The ticket and the parts of the salt on which a client passed line 3. -/
abbrev Met (Server V : Type) (T L : ℕ) := Ticket Server T L × (Server → Option V)

inductive BClient (Server V I : Type) (T L : ℕ)
  | fresh (S : Sets Server T)
  | opened (S : Sets Server T)
  | again (S : Sets Server T) (j : Fin L) (first : Server → Option (Part V L))
  | asked (a : Met Server V T L) (tried : List I) (m : I) (d : V)
  | failed (a : Met Server V T L) (tried : List I)
  | done (a : Option (Met Server V T L))

def BClient.met : BClient Server V I T L → Option (Met Server V T L)
  | .asked a .. | .failed a _ => some a
  | .done a => a
  | _ => none

structure Vals (Y : X → Type) (Server W V Key I : Type) (T L : ℕ) where
  ask : Oracle (Value Y Server W V Key T L)
  tab : Server → Input Server V T L → V
  C : V
  c : Ticket Server T L → V
  digest : Met Server V T L → I → V
  accept : Met Server V T L → I → V → V → Option V

abbrev BStep (Server V I : Type) (T L : ℕ) :=
  BClient Server V I T L × (Server → Option (Req Server V T L)) × Option (Option V)

noncomputable def chosen {α : Type} (p : α → Prop) : Option α := if h : ∃ a, p a then some h.choose else none

theorem chosen_spec {α : Type} {p : α → Prop} {a} (h : chosen p = some a) : p a := by
  unfold chosen at h
  split_ifs at h with e
  cases h
  exact e.choose_spec

theorem chosen_eq_none {α : Type} {p : α → Prop} : chosen p = none ↔ ∀ a, ¬ p a := by
  unfold chosen
  split_ifs with e <;> simpa using e

variable (v v' : Vals Y Server W V Key I T L)

noncomputable def bdigest (a : Met Server V T L) (tried : List I) (m : I) : BStep Server V I T L :=
  if m ∈ tried then (.failed a tried, fun _ => none, none) else
    (.asked a (m :: tried) m (v.digest a m), fun k => if k ∈ a.1.1.1 then some (.digest a.1 (v.digest a m)) else none, none)

noncomputable def bagree (S : Sets Server T) (parts : Server → Option (Part V L)) (m : I) : BStep Server V I T L :=
  match chosen fun t : Fin L × V × V => ∀ k ∈ S.1, ∃ p, parts k = some p ∧ (p.j, p.c, p.C) = t with
  | some t => bdigest v ((S, t.1), fun k => if k ∈ S.1 then (parts k).map (·.u) else none) [] m
  | none => (.done none, fun _ => none, some none)

variable (M) in
/-- The sum of the answers of the corrupt servers. -/
noncomputable def corrupt (S : Sets Server T) (replies : Server → Option (Rep V L)) : V :=
  ∑ k ∈ S.1 ∩ M, ((replies k).bind Sum.getRight?).getD 0

variable (M) in
noncomputable def bnext (now : BClient Server V I T L) (m : I) (replies : Server → Option (Rep V L)) :
    BStep Server V I T L :=
  let parts (k : Server) := (replies k).bind Sum.getLeft?
  match now with
  | .fresh S => (.opened S, fun k => if k ∈ S.1 then some (.salt S none) else none, none)
  | .opened S =>
    if ∃ k ∈ S.1, parts k = none then (.done none, fun _ => none, some none)
    else if ∃ j, ∀ k ∈ S.1, (parts k).map (·.j) = some j then bagree v S parts m
    else match pick parts with
      | none => (.done none, fun _ => none, some none)
      | some j => (.again S j parts,
          fun k => if k ∈ S.1 ∧ (parts k).map (·.j) ≠ some j then some (.salt S (some j)) else none, none)
  | .again S j first => bagree v S (fun k => if (first k).map (·.j) = some j then first k else parts k) m
  | .asked a tried m' d =>
    if ∃ k ∈ a.1.1.1, (replies k).bind Sum.getRight? = none then (.done (some a), fun _ => none, some none) else
      match v.accept a m' d (corrupt M a.1.1 replies) with
      | some K => (.done (some a), fun _ => none, some (some K))
      | none => (.failed a tried, fun _ => none, some none)
  | .failed a tried => bdigest v a tried m
  | .done a => (.done a, fun _ => none, none)

structure Book (X Server W V Key C I : Type) (T L : ℕ) where
  state : Server → Finset (Ticket Server T L) × ℕ
  session : Server → ℕ ⊕ C → Finset (Ticket Server T L)
  client : C → Option (BClient Server V I T L)
  sent : C → Server → Option (Req Server V T L)
  inbox : C → Server → Option (Option (Rep V L))
  asked : List (Call X Server W V Key T L)
  requests : List (Server × Req Server V T L × Bool)
  tests : ℕ

local notation "Book'" => Book X Server W V Key C I T L

def Book.init : Book' := ⟨fun _ => (∅, 0), fun _ _ => ∅, fun _ => none, fun _ _ => none, fun _ _ => none, [], [], 0⟩

variable (B) in
noncomputable def Book.act (b : Book') (k : Server) (n : ℕ ⊕ C) (req : Req Server V T L) : Act Server V T L :=
  Tickets.act B k (b.state k) (b.session k n) req

noncomputable def Book.apply (b : Book') (k : Server) (n : ℕ ⊕ C) (a : Act Server V T L) : Book' :=
  { b with state := Function.update b.state k (a.state (b.state k))
           session := Function.update b.session k (Function.update (b.session k) n (a.held (b.session k n))) }

noncomputable def Book.keep (b : Book') (c : C) (k : Server) (rep : Option (Rep V L)) : Book' :=
  { b with inbox := Function.update b.inbox c (Function.update (b.inbox c) k (some rep)) }

noncomputable def Book.replies (b : Book') (c : C) (k : Server) : Option (Rep V L) :=
  if b.sent c k = none then none else (b.inbox c k).join

def Book.Waits (b : Book') (c : C) : Prop := ∃ k, b.sent c k ≠ none ∧ b.inbox c k = none

def Book.Test (b : Book') (c : C) : Prop :=
  (∃ k z d, b.sent c k = some (.digest z d)) ∧ ∀ k, b.sent c k ≠ none → b.inbox c k ≠ some none

noncomputable def Book.moved (b : Book') (c : C) (r : BStep Server V I T L) : Book' :=
  { b with client := Function.update b.client c (some r.1)
           sent := Function.update b.sent c r.2.1
           inbox := Function.update b.inbox c fun _ => none
           tests := if b.Test c then b.tests + 1 else b.tests }

noncomputable def Book.step (b : Book') : ∀ move : (𝒢).Move, move.Seen × Book'
  | .query x _ => (v.ask x, { b with asked := x :: b.asked })
  | .request k n req =>
    if k ∈ M then (none, b) else
      let a := b.act B k (.inl n) req
      (a.reply (v.tab k) v.C v.c,
        { b.apply k (.inl n) a with requests := (k, req, (a.reply (v.tab k) v.C v.c).isSome) :: b.requests })
  | .start c S => ((), if b.client c = none then { b with client := Function.update b.client c (some (.fresh S)) } else b)
  | .deliver c k =>
    match b.sent c k with
    | none => (false, b)
    | some req =>
      if k ∈ M ∨ b.inbox c k ≠ none then (false, b) else
        let a := b.act B k (.inr c) req
        ((a.reply 0 v.C v.c).isSome, (b.apply k (.inr c) a).keep c k (a.reply 0 v.C v.c))
  | .reply c k rep => ((), if k ∈ M ∧ b.inbox c k = none then b.keep c k (some rep) else b)
  | .refuse c k => ((), b.keep c k none)
  | .advance c m =>
    match b.client c with
    | none => ((fun _ => none, none), b)
    | some now =>
      if b.Waits c then ((fun _ => none, none), b) else
        let r := bnext M v now m (b.replies c)
        ((fun k => (r.2.1 k).map fun req => if k ∈ M then .inl req else .inr req, r.2.2), b.moved c r)

def Req.Last : Req Server V T L → Prop
  | .digest .. => True
  | _ => False

def Call.Counted : Call X Server W V Key T L → Prop
  | .h₁ _ | .h₂ _ => True
  | _ => False

noncomputable def Book.answers (b : Book') : ℕ := b.requests.countP fun r => r.2.2 ∧ r.2.1.Last

noncomputable def Book.hashes (b : Book') : ℕ := b.asked.countP fun x => x.Counted

def Book.Within (qS qH qU : ℕ) (b : Book') : Prop := b.answers ≤ qS ∧ b.hashes ≤ qH ∧ b.tests ≤ qU

end OneRound.Tickets
