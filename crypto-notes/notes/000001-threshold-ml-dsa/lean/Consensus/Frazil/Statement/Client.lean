import Consensus.Statement.Group
import Consensus.Statement.Start
/-! # The chain's part of safety for a client

The game is that of `Consensus.GroupClient`: any threshold scheme signs beside the game of lists, and its parties ask their
nodes before they approve. Beyond that claim, this file adds older headers that a
client takes by parent digests, and the turns and views of honest places. One event holds all of it, at the same
reductions and with no further term. Robust Frazil with its moves is not shown to be an instance of the scheme, so no claim here covers the rules of its parties or sizes the first term.

What the game gives for free, or leaves out. Premise 4 of the theorem in `ideas/chain/group-key-on-a-chain.md` stays inside `M.valid`: commands to make or
move the key pass the node with no test, one honest consent to a committee out of bounds ends the claim on the client,
and nothing ties moves to passed turns, so the views and the client are two parts of one event. A node answers its party
truly. It is the first game of lists (one view for each leader, full tests). The application's test reads two headers, so
it cannot carry the tests of `Registration`, which read bodies and the path, and a header names one committee where a turn there forms two lists. No context
string and no verifier of FIPS 204 appear. The terms for lists count all vote keys
of the run, about 2^20.5 a year if 25 keys are new in each term of 4,000 blocks at 7.5 a second. -/
noncomputable section
namespace Consensus.Frazil
open Common Common.Threshold Classical

variable (G : Setting) (n : ℕ) (log : Log)
/-- The message for a header: its height in eight bytes, then its digest. -/
def message (h : Header) : Bytes := be 8 h.height ++ (digest (S G) h).1
/-- The digest that a message names. -/
def named (m : Bytes) : Option Digest := if e : (m.drop 8).length = 48 then some ⟨m.drop 8, e⟩ else none
/-- A remark for the instance in which messages are bytes and `names` is `named`, which `Client` does not fix: the message for
a header names its digest, and two headers with one message have one height and one digest. -/
def Format : Prop := ∀ (G : Setting) (h h' : Header), named (message G h) = some (digest (S G) h) ∧
  (message G h = message G h' → h.height = h'.height ∧ digest (S G) h = digest (S G) h')

/-- Honest nodes passed this header on attestations of a quorum, term by term from genesis, and each term on the way had few
faulty members at its pass or is settled. -/
def Passed (t : Header) : Prop := ∃ g, Did log (.launch g) ∧ Entered log g t
/-- Headers below x, the newest first, each taken as the parent of the one above it by the call `fetch`. That call tests
the parent digest and that the upper header is above height 0. -/
def Below (x : Header) (older : List Header) : Prop := (x :: older).IsChain fun a b => Did log (.fetch a b)
/-- The header is covered by finality, stands on the launched genesis by valid links, and lies on one chain with each
header that was trusted at some time and each one that was passed. -/
def OnChain (y : Header) : Prop := FinalUnder G log y ∧ (∃ g, Did log (.launch g) ∧ Above G log g y) ∧
  ∀ x, Once log x ∨ Passed log x → Above G log x y ∨ Above G log y x
/-- The header and all that was taken below it are on the chain, what was taken lies under it by valid links, and a list
that reaches height 0 misses no header under it. -/
def Stands (x : Header) : Prop := OnChain G log x ∧ ∀ older, Below log x older →
  (∀ y ∈ older, OnChain G log y ∧ Above G log y x) ∧
  ((∃ y ∈ x :: older, y.height = 0) → ∀ z, Above G log z x → z ∈ x :: older)
/-- The views of honest places: each passed header stands, and each digest on which a node's test passed while the
premises held is that of a header that was trusted then and stands. -/
def Views {ι : Type} (tests : List (ι × Digest × Log)) : Prop := (∀ t, Passed log t → Stands G log t) ∧
  ∀ a d early, (a, d, early) ∈ tests → Covered G early d → ∃ h, digest (S G) h = d ∧ Trusted early h ∧ Stands G log h

variable {τ : Types} {O : Type} {RO : O → Type} (TS : Scheme τ O RO) (M : Model TS) (sg : Signing TS)
/-- The views fail, or a client accepts a header as in `Consensus.clientWrong` that was never trusted or does not stand. -/
def wrong (late : Bool) (level : Fin 5) : Goal TS ((Forgery τ × Header) × Record (Tag τ)) :=
  fun ((f, h), log, tests) g => do
    let ok ← M.valid g.log level f
    pure (¬ Views G log tests ∨ ok ∧ sg.names f.msg = some (digest (S G) h) ∧
      M.New g.log (Misled TS G sg late tests g.log) late level f ∧ ¬ (Once log h ∧ Stands G log h))

/-- **Client and views.** The bound of `Consensus.GroupClient` holds for this larger event, at the same forgers and finder. -/
def Client : Prop := ∀ (τ : Types) (O : Type) (RO : O → Type) (TS : Scheme τ O RO) (M : Model TS) (E : Env O RO)
  (C : Finset τ.Id) (G : Setting) (n : ℕ) (sg : Signing TS) (J : Joint TS) (late : Bool) (level : Fin 5),
  2 ≤ G.length → sg.Gates TS late →
  M.adv E C (wrong G TS M sg late level) (embed TS G n sg J) ≤
    M.adv E C (if late then M.unanswered level else M.unapproved level) (groupForger TS G n sg J) +
      listsTerm G n (around TS M sg E C J)

end Consensus.Frazil
