import Block.Requests.Statement
import Block.Controls.Statement
/-! # A relay that gets a signature from a request with a list of attempts

Parties 0 and 1 hold the key at `T = 2`, and party 1 is corrupt. Party 3 is corrupt too and takes no part. The printed relay makes
a key, has party 0 join a session, asks for the coin, loads the block and sends one request with any list of attempts. It returns each part of each sum as
read, and finishes one listed attempt `a`. The events are those of `Statement/Controls`, read on the true values of that attempt. -/
noncomputable section
namespace Block.Requests.Relay
open Common Common.Threshold Common.Channels Moulin Finset Classical Function
open MoulinUnaided hiding Slot
open IdealSigner (Oracle)
open MoulinTracked.Signer (Kit Slot row noise lines18)
section
variable [kit : Kit]

def caps : Caps := ⟨1, 1, kit.m, 1⟩
def pair : Committee τ' := ⟨2, {0, 1}, 0⟩
/-- The relay stops when a message or a sum that it waits for is missing. -/
abbrev Net := OptionT (Prog (Move (lists caps)) Move.Reply)
def move (x : Move (lists caps)) : Net x.Reply := OptionT.lift (call x)
/-- A step of party 0 in its run `n`, with the values that it lists. -/
def go (n : ℕ) (x : Command τ' ⊕ In ⊕ Reply) : Net (Fin 21 → Fq) := do
  pure ((((← move (.step 0 n x)).bind (·.1)).map (·.2.2)).getD 0)
def name (sid : ℕ) (t : Task) : Net Unit := do let _ ← move (.ideal none (.inl (.name sid t ⟨0, 0, 0, 0, 0, 0, 0⟩)))
/-- The last act since the relay looked. -/
def last : Net (Act rounds' Unit Unit) := do OptionT.mk (pure ((← move (.ideal none (.inr (.inr .heads)))).bind (·.getLast?)))
/-- The honest sum at the place of the last message. -/
def read : Net (Val × (Slot → Val)) := do
  let .send a _ ← last | failure
  OptionT.mk (pure (← move (.ideal none (.inr (.inr (.sum a))))).join)
def round (n : ℕ) (x : Command τ' ⊕ In ⊕ Reply) : Net ((Fin 21 → Fq) × Val × (Slot → Val)) := do let l ← go n x; pure (l, ← read)
/-- A reply that a check follows, up to the release of the check share. The check share of party 1 is 0. -/
def vow (n : ℕ) (x : In) : Net Unit := do
  let _ ← go n (.inr (.inl x))
  let .commit a _ ← last | failure
  let _ ← move (.ideal none (.inr (.inr (.offer 0 (some (a, 0)) (some a))))); let _ ← go n (.inr (.inl .committed))
/-- Key generation in run 0. It gives the key and `dq`, the share of `s₁` of party 1. -/
def keygen : Net (Key × Vec 5 ℤ) := do
  name 0 (.keygen (com pair))
  let (_, v, _) ← round 0 (.inl (.keygen pair (.inl (.keygen 0))))
  let (_, u, _) ← round 0 (.inr (.inl (.sums (v .load) (v .conv).1 (v .conv).2))); let sd : LateSeed := ungroup (u .seed)
  vow 0 (.seed sd)
  let (l, o, _) ← round 0 (.inr (.inl .go)); let t := invFun slotsAt (o .opened).2.2
  vow 0 (.opened (ungroup (o .opened).1) (o .opened).2.1 t)
  let _ ← go 0 (.inr (.inl (.listed fun j => if j = 0 then l else 0)))
  pure (keyOf sd t, dqOf (v .load) (v .conv).1)
def request (key : Key) (msg : Bytes) (l : List Slot) : Request τ' := ⟨⟨key, pair⟩, {0, 1}, msg, .inr (2, l)⟩
/-- Party 0 joins the session in its run 4, and the relay asks for the coin. -/
def toss : Net kit.Pub := do
  let _ ← go 4 (.inl (.other (.inl (.coin 2 0)))); OptionT.mk (pure (← move (.ideal none (.inl (.coin 2)))).join)
/-- A block on the coin `κ` in run 1 and the request in run 2. It gives `W` and the sum of the responses of attempt `a`. -/
def sign (κ : kit.Pub) (key : Key) (dq : Vec 5 ℤ) (msg : Bytes) (l : List Slot) (a : Slot) : Net ((Fin 768 → Fp) × Vec 5 Fp) := do
  name 2 (.batch 0 ⟨key, com pair⟩ {0, 1} κ)
  let (_, d, _) ← round 1 (.inl (.other (.inl (.batch 2 0 {0, 1} κ))))
  vow 1 (.loaded (d .load) (d .dw)); let _ ← go 1 (.inr (.inl .go))
  let (_, _, w) ← round 2 (.inl (.sign (request key msg l)))
  let (_, _, v) ← round 2 (.inr (.inr (.W fun a => w a .W)))
  let (_, _, u) ← round 2 (.inr (.inr (.v fun a => v a .v)))
  let (_, _, z) ← round 2 (.inr (.inr (.sum fun a => u a .masked)))
  let p ← OptionT.mk ((Core.pickOn call key msg (unpack (w a .W))).via fun z => call (Move.oracle (S := lists caps) z))
  pure (w a .W, z a .z + embed (scale p.c (-modq dq)))
/-- Party 0 also coordinates, in its run 3. -/
def relay (msg : Bytes) (l : List Slot) (a : Slot) : Adversary (lists caps) (Session τ' × Request τ') := fun _ =>
  (fun key => let k := key.getD default; (⟨⟨k, pair⟩, 0, 3⟩, request k msg l)) <$> OptionT.run do
    let (key, dq) ← keygen; let (W, Z) ← sign (← toss) key dq msg l a
    let _ ← go 3 (.inl (.coordinate (request key msg l))); let _ ← go 3 (.inr (.inl (.last 0 W Z))); pure key
/-- The run on true values of `Controls.trial`, at attempt `a` of the block. -/
def trial (msg : Bytes) (a : Slot) : Prog Oracle Oracle.Answer Controls.Trial := do
  let s ← sample Stock.key; let x ← sample (Keying.law (authOf s <$> unif F)); let x' ← sample (Keying.law (unif Auth))
  let κ ← sample (unif kit.Pub); let y := (← sample (Batch.law κ)).tries a; let A ← call (Oracle.expandA x.sd.rho)
  pure ⟨s, x, x', y, A, ← Core.pickOn call (keyOf x.sd (maskedImage A s x.κ)) msg (phase (A.app (Controls.nonce y).1 + (Controls.nonce y).2))⟩
def passes (msg : Bytes) (a : Slot) : ℝ := (Env.random Oracle.law).Pr (Controls.Trial.Passes <$> trial msg a)
/-- **A request with a list of attempts delivers** a signature from each listed attempt, unless one of the named events fails for it.
These events have a positive chance. -/
def Delivers : Prop := ∀ msg a, 0 < passes msg a ∧ ∀ l : List Slot, l.Nodup → a ∈ l →
  (model' caps).Reaches (.random Oracle.law) {1, 3} (relay msg l a) (1 - passes msg a)
end
/-- At both kits on lines. -/
def Lines : Prop := @Delivers lines18 ∧ @Delivers wide18
end Block.Requests.Relay
