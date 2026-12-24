import Pingo.Engine.Statement.Lemmas

/-! # Pingo's engine: an honest run passes

An environment that follows the protocol: it names any streams for the groups with a corrupt member, runs the signers' code
for the corrupt signers on these streams, and adds all messages as an honest coordinator does. In the real world all honest
signers then pass, with the true masked coins and one digest, unless the coin of a level is a node.

**Model.** The run is the first one of the game, so each signer draws its bytes once and each call of the chain is new. The
claim holds for all hidden streams, and for any number of corrupt signers up to `f`. It asks that each layout and list has an
input of the hash of names, and that each message of a round has a string that reads as it. -/
noncomputable section
namespace Pingo.Engine
open Common Finset Function Classical
open scoped ENNReal

namespace Setting
variable {G : Setting}

variable (G) in
/-- What the environment fixes before the run: the known streams, the layout, the bytes of the corrupt signers, the input
that names the pool for each list of bytes, and the string for each message of a round. -/
structure Plan where
  known : G.Table
  L : G.Lay
  own : Fin G.T → G.Nonce
  name : (Fin G.T → G.Nonce) → G.Name
  write : ℕ → G.Msg → G.Str

/-- The message of a round in an answer. -/
def Out.msg : G.Out → G.Msg
  | .round m => m
  | _ => 0

/-- The messages of Verdict in an answer. -/
def Out.targets : G.Out → Fin G.T → G.F
  | .verdict m => m
  | _ => 0

namespace Plan
variable (p : G.Plan)

/-- Signers read the inputs and strings as they were written. -/
def Fits : Prop :=
  (∀ ν, G.parse (p.name ν) = some (p.L, ν)) ∧ ∀ r m, keep p.L r m = m → G.read p.L r (p.write r m) = some m

/-- One action for each honest signer in turn, and the value `z` at the other places. -/
def ask {β : Type} (z : β) (f : Fin G.T → Prog G.Call (Call.Ans G) β) : Prog G.Call (Call.Ans G) (Fin G.T → β) :=
  each G.T fun j => if Honest p.L j then f j else pure z

/-- `n` rounds from the view `v` on, where `o` holds the honest messages. The corrupt signers keep the view by a signer's steps
and add their messages, and the sum goes to all signers. -/
def rounds (ν : Fin G.T → G.Nonce) :
    ℕ → G.View → (Fin G.T → G.Out) → Prog G.Call (Call.Ans G) (Option (G.View × (Fin G.T → G.Out)))
  | 0, v, o => pure (some (v, o))
  | n + 1, v, o => do
    let e := p.write (v.len + 1) (∑ j, if Honest p.L j then (o j).msg else message p.L v p.known j)
    match ← advance (fun z => call (Call.hash z)) p.L v e with
    | none => pure none
    | some v' => do
      let o' ← p.ask .stop fun j => call (Call.reply (p.L.S j) (ν j) e)
      rounds ν n v' o'

/-- Verdict: each honest target gets the sum of the messages toward it. Then the outputs are read. -/
def close (ν : Fin G.T → G.Nonce) (v : G.View) (o : Fin G.T → G.Out) :
    Prog G.Call (Call.Ans G) (Fin G.T → Option G.Output) := do
  let _ ← p.ask () fun w => call (Call.verdict (p.L.S w) (ν w)
    (∑ j ∈ univ.erase w, if Honest p.L j then (o j).targets w else toward p.L v p.known w j))
  p.ask none fun j => call (Call.result (p.L.S j) (ν j))

/-- The whole run. It returns the name of the pool and the outputs by place. -/
def run : Prog G.Call (Call.Ans G) (G.Dg × (Fin G.T → Option G.Output)) := do
  let _ ← call (Call.fix p.known)
  let d ← p.ask none fun j => call (Call.draw (p.L.S j))
  let ν := fun j => (d j).getD (p.own j)
  let pid : G.Dg ← call (Call.hash (.name (p.name ν)))
  let a ← p.ask none fun j => call (Call.start (p.L.S j) (ν j) (p.name ν))
  match ← p.rounds ν (last p.L) ⟨pid, []⟩ fun j => ((a j).map Prod.snd).getD .stop with
  | none => pure (pid, fun _ => none)
  | some y => (pid, ·) <$> p.close ν y.1 y.2

/-- All honest signers have passed with one digest and with the masked coins that the streams `t` define under the name. -/
def Passed (t : G.Table) (r : G.Dg × (Fin G.T → Option G.Output)) : Prop :=
  ∃ g, ∀ j, Honest p.L j → r.2 j = some (Pool.masked ⟨p.L, coinsOf p.L (t.fair r.1), ∅, none⟩ (t.bits r.1), g)

end Plan
end Setting
open Setting

/-- **An honest run passes.** For all hidden streams, the honest signers pass with the true masked coins and one digest, but
for the chance `15 / |F|` at each level that the coin is a node. -/
def Passes : Prop := ∀ G : Setting, G.Ok → G.circ.Good → ∀ p : G.Plan, p.Fits → ∀ hid : G.Table,
  mean (lawWith G.real.answer p.run (⟨hid, none, fun _ _ => .unused⟩, fun _ => none))
    (fun r => ind (¬ p.Passed (hid.mix p.known) r.1)) ≤ 15 * levels (count p.L) / Fintype.card G.F

end Pingo.Engine
