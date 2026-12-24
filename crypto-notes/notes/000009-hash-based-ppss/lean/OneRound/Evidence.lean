import OneRound.Tickets
import OneRound.Sharing

/-! Adversaries in the full game, and broken variants of the protocols. Since the primitives here use no oracle, the
adversary evaluates them itself. -/

open scoped BigOperators Classical
open Finset

namespace OneRound

/-- An oracle with no points. -/
abbrev Nil : Empty → Type := fun _ => Unit

def nil : Oracle Nil := fun _ => ()

/-- The adversary makes a move. -/
abbrev Scheme.Game.make {X : Type} {Y : X → Type} {Server W K : Type} {T : ℕ} {P : Scheme Y Server T W K} {G : P.Game}
    (x : G.Move) : Alg (Move.Seen (G := G)) x.Seen := Alg.query x

/-! Two servers, both needed, one ticket, one answer; the server `true` is corrupt. -/
namespace Tickets

variable {W V Key D : Type} [Fintype W] [AddCommGroup V] [Fintype V] [Fintype Key] [Nonempty Key] [Fintype D]

local notation "Alg'" => Alg (Value Nil Bool W V Key 2 1)
local notation "Marks" => Finset (Ticket Bool 2 1)

abbrev Serve (W V Key : Type) := Bool → Stored Bool V Key 2 1 → Marks × ℕ → Marks → Req Bool V 2 1 →
  Alg (Value Nil Bool W V Key 2 1) (Option (Rep V 1) × (Marks × ℕ) × Marks)

abbrev Next (W V Key : Type) := Client Bool W V 2 1 → W → (Bool → Option (Rep V 1)) →
  Alg (Value Nil Bool W V Key 2 1) (Step Bool W V 2 1)

/-- The game for the protocol with another server or client. -/
@[reducible] noncomputable def arena (serve' : Serve W V Key) (next' : Next W V Key)
    (F : Key → Input Bool V 2 1 → Alg Nil V) (word : D ↪ W) :
    Scheme.Game { scheme Nil Bool W V Key 2 1 1 with serve := serve', next now pw _ := next' now pw } :=
  { game 1 F {true} Unit word fun _ : Unit => word with }

/-- A server that answers on a ticket in any session. -/
noncomputable def anySession : Serve W V Key := fun k st state held req =>
  serve 1 k st state (match req with | .digest z _ => insert z held | _ => held) req

/-- A server that forgets its marks. -/
noncomputable def noMarks : Serve W V Key := fun k st state => serve 1 k st (∅, state.2)

/-- A client that does not compare the check values in line 5. -/
noncomputable def noCheck : Next W V Key := fun now pw replies =>
  match now with
  | .asked a tried => do
    let (_, K) ← h₂ (a.c - ∑ k ∈ a.z.1.1, ((replies k).bind Sum.getRight?).getD 0, tried)
    pure (.done, fun _ => none, some (some K))
  | now => next now pw replies

def pair : Sets Bool 2 := ⟨univ, rfl⟩

def ticket : Ticket Bool 2 1 := (pair, 0)

def saltOf (r : Option (Rep V 1)) : V := ((r.bind Sum.getLeft?).map (·.u)).getD 0

def answerOf (r : Option (Rep V 1)) : V := (r.bind Sum.getRight?).getD 0

/-- The digest in the request that reached the corrupt server. -/
def digestOf : Option (Req Bool V 2 1 ⊕ Req Bool V 2 1) → V
  | some (.inl (.digest _ d)) => d
  | _ => 0

variable {serve' : Serve W V Key} {next' : Next W V Key} (F : Key → Input Bool V 2 1 → Alg Nil V) (word : D ↪ W)

local notation "𝔾" => arena serve' next' F word
local notation "move" => Scheme.Game.make (G := 𝔾)

/-- Runs a recovery on the word `d₀` and compares the key with the challenge. -/
noncomputable def guess (d₀ : D) : (𝔾).Adversary := fun challenge st => do
  let st := st ⟨true, by simp⟩
  let p ← move (.request false 0 (.salt pair none))
  let d ← move (.query (.h₁ (ticket, fun k => some (if k then (F st.key (.inl ticket)).run nil else saltOf p), word d₀)) trivial)
  let r ← move (.request false 0 (.digest ticket d))
  let y ← move (.query (.h₂ ((st.c ticket).getD 0 - ((F st.key (.inr (ticket, d))).run nil + answerOf r), word d₀)) trivial)
  pure (decide (y.2 = challenge))

/-- Lets an honest client run up to its digest, and returns the digest. -/
noncomputable def overhear (st : Stored Bool V Key 2 1) : Alg (Scheme.Game.Move.Seen (G := 𝔾)) V := do
  let _ ← move (.start () pair)
  let _ ← move (.advance () ())
  let _ ← move (.deliver () false)
  let _ ← move (.reply () true (.inl ⟨0, (F st.key (.inl ticket)).run nil, (st.c ticket).getD 0, st.C, ∅⟩))
  let seen ← move (.advance () ())
  pure (digestOf (seen.1 true))

/-- Sends the digest of an honest client in its own session, then searches the dictionary. -/
noncomputable def replay : (𝔾).Adversary := fun challenge st => do
  let st := st ⟨true, by simp⟩
  let d ← overhear F word st
  let _ ← move (.request false 0 (.salt pair (some 0)))
  let r ← move (.request false 0 (.digest ticket d))
  let s := (st.c ticket).getD 0 - ((F st.key (.inr (ticket, d))).run nil + answerOf r)
  let y ← Alg.each fun d' => move (.query (.h₂ (s, word d')) trivial)
  pure (decide (∃ d', (y d').2 = challenge))

/-- Lets an honest client finish, with the answer of the corrupt server shifted by `δ`, and compares the output with the
challenge. -/
noncomputable def watch (δ : V) : (𝔾).Adversary := fun challenge st => do
  let st := st ⟨true, by simp⟩
  let d ← overhear F word st
  let served ← move (.deliver () false)
  let _ ← move (.reply () true (.inr ((F st.key (.inr (ticket, d))).run nil + δ)))
  let seen ← move (.advance () ())
  pure (served && decide (seen.2 = some (some challenge)))

/-- Makes an honest client read a refusal from the honest server, after seeing what the channel to it shows. -/
noncomputable def cut : (𝔾).Adversary := fun _ _ => do
  let _ ← move (.start () pair)
  let sent ← move (.advance () ())
  let _ ← move (.refuse () false)
  let early ← move (.advance () ())
  let _ ← move (.refuse () true)
  let seen ← move (.advance () ())
  pure (decide (sent.1 false = some (.inr (.salt pair none)) ∧ early.2 = none ∧ seen.2 = some none))

/-- Makes an honest client read a refusal in place of an answer. -/
noncomputable def starve : (𝔾).Adversary := fun _ st => do
  let _ ← overhear F word (st ⟨true, by simp⟩)
  let _ ← move (.refuse () false)
  let _ ← move (.reply () true (.inr 0))
  let seen ← move (.advance () ())
  pure (decide (seen.2 = some none))

end Tickets

/-! Three servers, all needed, two answers each; the server 2 is corrupt. -/
namespace Sharing

variable {F V Key D Ctx : Type} [Field F] [Fintype F] [Fintype V] [Fintype Key] [Nonempty Key] [Fintype D]
  (point : Fin 3 ↪ F) (Com : Commitment Nil Ctx F) (ctx : Sets (Fin 3) 3 → Fin 3 → Ctx)

@[reducible] def three : Params Nil (Fin 3) F := ⟨3, 1, 2, Fin.valEmbedding, point, Ctx, Com, ctx⟩

local notation "π₃" => three point Com ctx

variable (V Key) in
abbrev Serve := Fin 3 → Stored π₃ V Key → ℕ → Bool → Req π₃ → Alg (Value π₃ V Key) (Option (V × F) × ℕ × Bool)

variable {point Com ctx}

/-- The game for the protocol with another server. -/
@[reducible] noncomputable def arena (serve' : Serve V Key point Com ctx) (PRF : Key → Label π₃ → Alg Nil F) (word : D ↪ F) :
    Scheme.Game { scheme π₃ V Key with serve := serve' } :=
  { game π₃ V PRF {2} Unit word fun _ : Unit => word with }

/-- A server that does not test the opening. -/
noncomputable def noOpening : Serve V Key point Com ctx := fun k st count replied req =>
  if replied = false ∧ count < 2 then do
    let r ← value π₃ k st req.ℓ req.x
    pure (some (st.C, r), count + 1, true)
  else pure (none, count, true)

def trio : Sets (Fin 3) 3 := ⟨univ, rfl⟩

variable {serve' : Serve V Key point Com ctx} (PRF : Key → Label (three point Com ctx) → Alg Nil F) (word : D ↪ F)

local notation "𝔾" => arena serve' PRF word
local notation "move" => Scheme.Game.make (G := 𝔾)

/-- The value of the corrupt server. -/
noncomputable def own (st : Stored π₃ V Key) (ℓ : Label π₃) (x : F) : F :=
  (value π₃ 2 st ℓ x).run (oracle π₃ PRF (nil, fun _ => (st.C, st.C)))

/-- Sends the share `x` to both honest servers in the session `n`, under commitments to `y`, and adds up the values. -/
noncomputable def total (st : Stored π₃ V Key) (n : ℕ) (x y : F) : Alg (Scheme.Game.Move.Seen (G := 𝔾)) F := do
  let made (k : Fin 3) := (Com.commit (ctx trio k) y (Classical.arbitrary _)).run nil
  let ℓ : Label π₃ := (trio, fun k => some (made k).1)
  let r₀ ← move (.request 0 n ⟨ℓ, x, (made 0).2⟩)
  let r₁ ← move (.request 1 n ⟨ℓ, x, (made 1).2⟩)
  pure ((r₀.map Prod.snd).getD 0 + (r₁.map Prod.snd).getD 0 + own PRF st ℓ x)

/-- Runs a recovery on the word `d₀` and compares the key with the challenge. -/
noncomputable def guess (d₀ : D) : (𝔾).Adversary := fun challenge st => do
  let t ← total PRF word (st ⟨2, by simp⟩) 0 (word d₀) (word d₀)
  let y ← move (.query (.h₂ (t, word d₀)) trivial)
  pure (decide (y.2 = challenge))

/-- Asks twice on one label, with the shares 0 and 1, finds `a`, then searches the dictionary. -/
noncomputable def twice : (𝔾).Adversary := fun challenge st => do
  let t₀ ← total PRF word (st ⟨2, by simp⟩) 0 0 0
  let t₁ ← total PRF word (st ⟨2, by simp⟩) 1 1 0
  let y ← Alg.each fun d => move (.query (.h₂ (t₀ - (t₀ - t₁) * word d, word d)) trivial)
  pure (decide (∃ d, (y d).2 = challenge))

/-- Lets an honest client finish and compares the output with the challenge. -/
noncomputable def watch : (𝔾).Adversary := fun challenge st => do
  let st := st ⟨2, by simp⟩
  let _ ← move (.start () trio)
  let sent ← move (.advance () ())
  let _ ← move (.deliver () 0)
  let _ ← move (.deliver () 1)
  let r := match sent.1 2 with
    | some (.inl req) => own PRF st req.ℓ req.x
    | _ => 0
  let _ ← move (.reply () 2 (st.C, r))
  let seen ← move (.advance () ())
  pure (decide (seen.2 = some (some challenge)))

end Sharing

end OneRound
