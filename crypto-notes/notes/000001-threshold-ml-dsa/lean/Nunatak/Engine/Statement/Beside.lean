import Nunatak.Engine.Statement.Delivers
/-! # A batch beside a corrupt signer

An honest signer hears a corrupt one through the ask `body` alone, which the schedule of `Statement.Delivers` never uses. A fault
that stopped each batch with a corrupt signer would leave the bound on forgers true for two of the three roles. This file
states that such a batch is delivered if the corrupt signer sends the honest values, and gives three controls in which the
honest signer must refuse.

**The schedule.** The network holds one signer, `E₁` or `E₂`, with its two seeds. It opens the honest signer's run, tags the
request, gets the honest dealer's message and gives the honest signer its part. Then it computes each body of the corrupt
signer by the signers' own algorithm (`Inputs.nextBody`), applies a *change* to it, and gives it to the honest signer, until that
run is delivered or refuses (`beside`).

**With no change the batch is delivered**, and it joins signing with true records and no slip (`BesideDelivers`).

**The controls.** Each changes one value and follows Algorithm 7 in all else. The honest signer takes all bodies before the
one whose test reads the false value, refuses that body, and nothing joins signing.

* One flipped bit in the last half, which is the top bit of `ŵ₁` at one coordinate, is refused by the test of the signer's proof
  at its fifth level, but for chance `1/|E|` over the weights (`FalseHalfRefused`).
* A coin of the honest signer's proof with a tag that does not fit it is refused on every path (`FalseCoinRefused`).
* A false end is refused on every path (`FalseEndRefused`).

**Modelling choices, the model's and not the design's.** The corrupt signer tests nothing that it receives. Its 32 bytes are
any fixed value. It kept the true rounding of each old nonce (`trueRoundings`). The oracles' tables are empty at the start, so no
earlier call has read the weights of the signer's proof. The form of the claims and the other choices are those of
`Statement.Delivers`.

**What is not covered.** Signing beside a corrupt signer. A signer that adapts its proof to a false half, or that guesses the
key of the tags on coins, which `Statement.Bound` bounds in the game with random seeds (`FirstSlip .signerRel` and
`FirstSlip .coin`). Halves flipped at other places or in several lanes. Other orders of delivery, and batches side by side. -/
noncomputable section
namespace Nunatak.Engine.Delivery
open Classical Finset Function Common Nunatak.Protocol
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000

/-! ## The network with a corrupt signer -/
section Network
/-- What the corrupt signer does to a body before it sends it, from its inputs and its exchange so far. -/
abbrev Change (F : Field₂) (M : EtaMac) := Inputs F M → RunState F M → Body F → Body F
variable {W : World} {F : Field₂} {M : EtaMac}
/-- At most `n` bodies of the corrupt signer, with the inputs `I` and the part `P`, to run `i`. Each is its next body with the
change, and the run's answer joins the bodies that it received. They stop when the run refuses, with the answer `false`, or
when it is delivered, with the answer `true`. -/
def bodies (I : Inputs F M) (P : Part F M) (change : Change F M) (i : ℕ) : ℕ → RunState F M → Net W F M Bool
  | 0, _ => pure false
  | n + 1, st => do
    let b := change I st (← Net.hash (I.nextBody P st))
    match ← Net.ask (.body i b) with
    | none => pure false
    | some (out, done) =>
      if done then pure true else bodies I P change i n { st with mine := st.mine ++ [b], theirs := st.theirs ++ out.toList }
/-- The honest signer's run opens as run `i`, beside the corrupt signer `me` with the bytes `n`: `E₂` joins, or `E₁` starts and
adopts. It returns the request and the honest signer's tag on it. -/
def opening (me : Signer) (n : B32) (plan : Plan) (i : ℕ) : Net W F M (Option (Request × B32)) :=
  if me = 0 then (·.map fun x => (⟨plan, n, x.1⟩, x.2)) <$> Net.ask (.join plan n)
  else do
    match ← Net.ask (.start plan) with
    | none => pure none
    | some n₁ => (·.map fun t => (⟨plan, n₁, n⟩, t)) <$> Net.ask (.adopt i n)
/-- **The schedule beside the corrupt signer `me`**, which holds the seeds `seedD` (with the dealer) and `seedC` (with the other
signer), the roundings `g` of old nonces and the bytes `n`. The honest signer's run gets the number `i`. The steps are the
opening, the name of the request, the dealer's message on both tags, the honest signer's part, and at most 22 bodies. The
corrupt signer reads its own part after its pad. The schedule returns the request, its name and whether the honest run was
delivered, or `none` if the honest signer refuses the plan or the dealer the request. -/
def beside (me : Signer) (A : Mat) (seedD seedC : Sid → Seed F M) (g : ℕ → Vec 5 (ZMod 8)) (n : B32) (change : Change F M)
    (plan : Plan) (i : ℕ) : Net W F M (Option (Request × Sid × Bool)) := do
  match ← opening me n plan i with
  | none => pure none
  | some (rq, t) =>
  let sd ← Net.hash (ask' (.sid rq))
  let own := (seedD sd).requestTag me
  match ← Net.ask (.deal rq (if me = 0 then own else t) (if me = 0 then t else own)) with
  | none => pure none
  | some (one, two) =>
  let P : Part F M := if me = 0 then .inl ((one.1 - (seedD sd).padOne).restrict rq)
    else .inr ((two.1 - (seedD sd).padTwo (toCount rq.plan.fresh) (toCount rq.plan.attempts.length)).restrict rq)
  let first ← Net.ask (.part i (if me = 0 then .inr two.1 else .inl one.1) (if me = 0 then two.2 else one.2))
  let ok ← bodies ⟨A, rq, sd, me, seedD, seedC, g⟩ P change i 22 ⟨some P, [], (first.bind (·.1)).toList, false⟩
  pure (some (rq, sd, ok))
variable (Fpr : PairKey → Sid → Seed F M) (key : Party → PairKey)
/-- The true rounding of each old nonce of a plan, by its place, and zero at other places. -/
def trueRoundings (plan : Plan) (j : ℕ) : Vec 5 (ZMod 8) :=
  (plan.oldAt j).elim 0 fun x => gOf fun K => (seedOf F M Fpr key plan.roles K x.1).nonce x.2
/-- The schedule beside the corrupt signer `me`, on its own two seeds, against the honest dealer and the honest signer, from
the states `z` and `st`. -/
def playBeside [EarlyRule] (W : World) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair) (me : Signer) (n : B32)
    (change : Change F M) (plan : Plan) (z : RState F M) (st : Protocol.State M) :
    W.Prog (Option (Request × Sid × Bool) × RState F M × Protocol.State M) :=
  play W ⟨plan.roles (roleOf me), true⟩ a s piece Fpr key
    (beside me a.2 (seedOf F M Fpr key plan.roles (pieceOf me)) (seedOf F M Fpr key plan.roles 2) (trueRoundings Fpr key plan) n
      change plan z.runs.length) z st
/-- The honest signer `i` can run the plan: it is well formed, and `i` holds each old nonce, of which signing holds a record. -/
def Runs (z : RState F M) (st : Protocol.State M) (plan : Plan) (i : Signer) : Prop :=
  plan.Ok ∧ ∀ x ∈ plan.old, HeldBy Fpr key z plan.roles x i ∧ Recorded Fpr key z st plan.roles x
/-- The count of bodies that signer `i` sends in a whole exchange. -/
def bodyCount (plan : Plan) (i : Signer) : ℕ := (if 0 < plan.fresh then 22 else 14) - i.val
/-- The batch of request `rq` with name `sd` was **delivered to the honest signer `i`** between the states `z`, `st` and `z'`, `st'`. -/
structure DeliveredTo (A : Mat) (piece : Party → ModPair) (i : Signer) (rq : Request) (sd : Sid) (z : RState F M)
    (st : Protocol.State M) (z' : RState F M) (st' : Protocol.State M) : Prop where
  /-- There is one new run, of signer `i` on this request and name. It is delivered and did not fail, and it sent and took
  the bodies of a whole exchange. -/
  run : ∃ r : Run F M, z'.runs = z.runs ++ [r] ∧ r.me = i ∧ r.party = rq.plan.roles (roleOf i) ∧ r.request = some rq ∧
    r.sid = some sd ∧ r.done = true ∧ r.st.delivered ∧ r.st.failed = false ∧ r.st.mine.length = bodyCount rq.plan i ∧
    r.st.theirs.length = bodyCount rq.plan (1 - i)
  /-- The batch joined signing. -/
  settled : z'.settled = z.settled ++ [sd]
  /-- Its records are true, and signing is otherwise as it was. -/
  records : st' = joined A piece Fpr key rq sd z st
  /-- The signer holds each fresh nonce of the batch, and signing holds a record of it. -/
  fresh : ∀ k : Fin cap, k.val < rq.plan.fresh →
    HeldBy Fpr key z' rq.plan.roles (sd, k) i ∧ Recorded Fpr key z' st' rq.plan.roles (sd, k)
  /-- Each nonce that a signer held it still holds, and each record stays. -/
  old : ∀ roles x, (∀ j, HeldBy Fpr key z roles x j → HeldBy Fpr key z' roles x j) ∧
    (Recorded Fpr key z st roles x → Recorded Fpr key z' st' roles x)
  /-- No slip came, if the honest signer's fresh bytes are new. -/
  slips : (∀ r ∈ z.runs, r.own ≠ ![rq.n₁, rq.n₂] i) → z'.slips = z.slips
/-- Between the states `z`, `st` and the end `r` of the schedule, the one new run **refused**: it failed with an exchange that
meets `took`, and nothing joined signing. -/
def RefusedWith (took : RunState F M → Prop) (z : RState F M) (st : Protocol.State M)
    (r : Option (Request × Sid × Bool) × RState F M × Protocol.State M) : Prop :=
  ∃ run : Run F M, r.2.1.runs = z.runs ++ [run] ∧ run.st.failed = true ∧ took run.st ∧ r.2.1.settled = z.settled ∧ r.2.2 = st

/-! ## The changes -/
/-- Flips the bit of attempt `k` and coordinate `c` in the signer's last half, which opens the top bit of `ŵ₁`. -/
def flipLast (k : Fin cap) (c : Fin (Side.coords .commit)) : Change F M := fun I st b =>
  { b with halves := b.halves.mapIdx fun o h =>
      if (Inputs.halvesOf st true).length + o + 1 = I.total then h + Pi.single k (Pi.single c 1) else h }
/-- Adds `d` to coin number `k` that the signer shows, value and tag. -/
def shiftCoin (k : ℕ) (d : F.E × F.E) : Change F M := fun _ st b =>
  if Inputs.coinsOut st = k then { b with coin := b.coin.map (· + d) } else b
/-- Adds `d` to the signer's end. -/
def shiftEnd (d : B32) : Change F M := fun _ _ b => { b with fin := b.fin.map (· + d) }
end Network

/-! ## The claims -/
/-- **A batch beside a corrupt signer that sends the honest values is delivered.** Let signer `me` be corrupt and send its bodies
with no change. Take any states and a plan that the honest signer can run. On every path the schedule returns a request on
this plan with its name, and if the engine had not met that name, the honest run is delivered and the batch joins signing
with true records. -/
def BesideDelivers : Prop := ∀ [EarlyRule] (W : World) (F : Field₂) (M : EtaMac) (Fpr : PairKey → Sid → Seed F M)
    (key : Party → PairKey) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair) (me : Signer) (n : B32) (plan : Plan)
    (z : RState F M) (st : Protocol.State M),
  Runs Fpr key z st plan (1 - me) →
  Leaves (fun r => ∃ rq sd ok, r.1 = some (rq, sd, ok) ∧ rq.plan = plan ∧
      (Unused z sd → ok = true ∧ DeliveredTo Fpr key a.2 piece (1 - me) rq sd z st r.2.1 r.2.2))
    (playBeside Fpr key W a s piece me n (fun _ _ b => b) plan z st)

/-- **The test of a signer's proof refuses a false half.** Let the corrupt signer flip one bit of its last half, at an attempt
of the plan. Take any states and a plan that the honest signer can run. Under random oracles the honest run takes four levels
of the corrupt signer's proof and fails at the fifth, and nothing joins signing, but for chance at most `1/|E|`. The chance is
over the weights alone, since a prover that does not adapt its levels to one false lane fails at all points that are no nodes. -/
def FalseHalfRefused : Prop := ∀ [EarlyRule] (H : Bytes → Out) (expandA : Rho → Mat) (F : Field₂) (M : EtaMac)
    (Fpr : PairKey → Sid → Seed F M) (key : Party → PairKey) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair)
    (me : Signer) (n : B32) (plan : Plan) (k : Fin cap) (c : Fin (Side.coords .commit)) (z : RState F M)
    (st : Protocol.State M),
  Runs Fpr key z st plan (1 - me) → k.val < plan.attempts.length →
  let W : World := .plain H expandA
  W.Pr ((fun r => ¬ RefusedWith (fun x => (Inputs.levelsIn x).length = 4) z st r) <$>
    playBeside Fpr key W a s piece me n (flipLast k c) plan z st) ≤ 1 / Fintype.card F.E

/-- **The tag refuses a false coin.** Let the corrupt signer add `d` to the value and tag of coin `k` of the honest signer's proof.
On every path, if `d` does not fit the key `Δ` of the tags (`d₂ ≠ Δ d₁`), the honest run takes the bodies before the one with coin
`k` (the five coins come in the five bodies from the sixth last on) and fails at that body, and nothing joins signing. A false tag on the true coin never fits, and a false coin under the true tag fits only if `Δ = 0`. -/
def FalseCoinRefused : Prop := ∀ [EarlyRule] (W : World) (F : Field₂) (M : EtaMac) (Fpr : PairKey → Sid → Seed F M)
    (key : Party → PairKey) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair) (me : Signer) (n : B32) (plan : Plan)
    (k : ℕ) (d : F.E × F.E) (z : RState F M) (st : Protocol.State M),
  Runs Fpr key z st plan (1 - me) → k < 5 →
  Leaves (fun r => ∃ rq sd ok, r.1 = some (rq, sd, ok) ∧
      (d.2 ≠ ((seedOf F M Fpr key plan.roles (pieceOf (1 - me)) sd).coinKeys (1 - me)).1 * d.1 →
        RefusedWith (fun x => (Inputs.coinsIn x).length = k ∧ x.theirs.length + 6 = bodyCount plan me + k) z st r))
    (playBeside Fpr key W a s piece me n (shiftCoin k d) plan z st)

/-- **The MAC refuses a false end.** Let the corrupt signer add `d ≠ 0` to its end. On every path the honest run takes all bodies
but the last and fails at the last, and nothing joins signing. -/
def FalseEndRefused : Prop := ∀ [EarlyRule] (W : World) (F : Field₂) (M : EtaMac) (Fpr : PairKey → Sid → Seed F M)
    (key : Party → PairKey) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair) (me : Signer) (n : B32) (plan : Plan)
    (d : B32) (z : RState F M) (st : Protocol.State M),
  Runs Fpr key z st plan (1 - me) → d ≠ 0 →
  Leaves (RefusedWith (fun x => x.theirs.length + 1 = bodyCount plan me) z st)
    (playBeside Fpr key W a s piece me n (shiftEnd d) plan z st)
end Nunatak.Engine.Delivery
