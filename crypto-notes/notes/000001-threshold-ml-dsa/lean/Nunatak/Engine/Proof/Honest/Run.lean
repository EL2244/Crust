import Nunatak.Engine.Statement.Real
/-! # The engine when both signers of a batch are honest

When both signers of a batch are honest, the link between them is private, so the forger sees of their exchange only the
shape of each body and each verdict. This file fixes the host in which such runs no longer compute the values that nobody
sees. It writes the engine's taking of a part and of a body once, over a record `Play` of the computations of a run, and
gives three cases.

* `Play.real` is the engine's own computation; the engine over it is the engine.
* `Play.dealer` serves a batch whose dealer is corrupt. The run keeps the calls of the public oracles, its first part and
  the coins that it shows with their tags. Its halves, levels and ends are zeros, and it reads nothing of seed `C`. The test
  of the other signer's proof becomes a test on the gap `δ` between the dealer's pair and the true pair: it passes if
  `δ₁ v = δ₂` for a fresh uniform `v`.
* `Play.quiet` serves a batch with no corrupt party. The run reads of the seeds only the key of the MAC on the dealer's part,
  makes no other call, and runs on shapes alone.
 -/
noncomputable section
namespace Nunatak.Engine
open Classical Finset Function Common Nunatak.Protocol

variable {F : Field₂} {M : EtaMac}

/-- Both signers are honest under the roles. -/
def BothHonest (c : Corruption) (roles : Roles) : Prop := ¬ c.At roles 1 ∧ ¬ c.At roles 2

/-! ## Shapes -/
namespace Inputs
/-- The openings whose halves the next body holds, among `n` openings: those not yet sent whose earlier openings are all known. -/
def nextOpenings (n : ℕ) (st : RunState F M) : List ℕ :=
  (List.range n).filter fun o => (halvesOf st true).length ≤ o ∧ o ≤ (halvesOf st false).length
/-- The next body holds a coin of the other signer's proof. -/
def sendsCoin (n : ℕ) (st : RunState F M) : Prop :=
  (halvesOf st false).length = n ∧ (halvesOf st true).length + (nextOpenings n st).length = n ∧ coinsOut st < 5 ∧
    (coinsOut st = 0 ∨ coinsOut st ≤ (levelsIn st).length)
/-- The next body holds a level of the signer's own proof. -/
def sendsLevel (st : RunState F M) : Prop := levelsOut st < 5 ∧ levelsOut st + 1 ≤ (coinsIn st).length
/-- The next body holds the signer's end. -/
def sendsEnd (st : RunState F M) : Prop :=
  ¬ (st.mine.filterMap (·.fin)).length > 0 ∧ (levelsIn st).length = 5 ∧ st.theirs ≠ [] ∧
    levelsOut st + (if sendsLevel st then 1 else 0) = 5
/-- The shape of the next body, among `n` openings: the parts that it holds, each with the value zero. -/
def nextShape (n : ℕ) (st : RunState F M) : Body F :=
  ⟨if st.mine = [] then some 0 else none, (nextOpenings n st).map fun _ => 0, if sendsCoin n st then some 0 else none,
    if sendsLevel st then some 0 else none, if sendsEnd st then some 0 else none⟩
/-- The checks of a body that read its shape alone, among `n` openings: it holds something; it has a first part exactly
when it is the first; its halves stay within the openings; and its coin, level and end come in their order. -/
def shapeOk (n : ℕ) (st : RunState F M) (b : Body F) : Prop :=
  (b.first.isSome ∨ b.halves ≠ [] ∨ b.coin.isSome ∨ b.level.isSome ∨ b.fin.isSome) ∧
  (b.first.isSome ↔ st.theirs = []) ∧ (halvesOf st false).length + b.halves.length ≤ n ∧
  (b.coin.isSome → (coinsIn st).length < 5 ∧ if (coinsIn st).length = 0 then (halvesOf st false).length + b.halves.length = n
    else (coinsIn st).length ≤ levelsOut st) ∧
  (b.level.isSome → (levelsIn st).length < 5 ∧ (levelsIn st).length + 1 ≤ coinsOut st) ∧
  (b.fin.isSome → st.theirs.filterMap (·.fin) = [])
variable (I : Inputs F M) (P : Part F M) (st : RunState F M)
/-- The halves of the next body, each on the openings before it. -/
def nextHalves : List (Opening .commit) :=
  (nextOpenings I.total st).foldl
    (fun acc o => acc ++ [I.myHalf P { st with mine := st.mine ++ [⟨none, acc, none, none, none⟩] } o]) []
/-- The coin of the other signer's proof at the place that comes next, with the dealer's tag on it as read in the part. -/
def nextCoin : F.E × F.E :=
  (shown ((I.seedD I.sid).coins I.other) ⟨coinsOut st % 5, Nat.mod_lt _ (by norm_num)⟩,
    (otherFromPart P).2 ⟨coinsOut st % 5, Nat.mod_lt _ (by norm_num)⟩)
/-- The checks of a first part against the signer's own, `first`: equal last points, and the test of the dealer's proof. -/
def firstOk (first : F.E × FinalPair F) (b : Body F) : Prop :=
  ∀ x ∈ b.first, x.1 = first.1 ∧ if I.me = 0 then Check.Field.test F first.2 x.2 else Check.Field.test F x.2 first.2
/-- The checks of the value of a coin: a point is no node, and the tag holds. -/
def coinOk (b : Body F) : Prop :=
  ∀ x ∈ b.coin, ((coinsIn st).length ≠ 0 → ∀ i, x.1 ≠ F.nd i) ∧
    x.2 = ((I.seedD I.sid).coinKeys I.me).1 * x.1 +
      ((I.seedD I.sid).coinKeys I.me).2 ⟨(coinsIn st).length % 5, Nat.mod_lt _ (by norm_num)⟩
/-- The gap between the dealer's pair of the other signer's proof, as read in the part, and the true pair, on the weights
`w`: the pair on the tables that the other signer (with inputs `J` and part `P'`) forms, its stream with the dealer and the
points of the signer's seed. -/
def gap (J : Inputs F M) (P' : Part F M) (w : ℕ → F.E) : FinalPair F :=
  let u := J.firstTables P' st
  (otherFromPart P).1 - Check.Field.pair₁ F u.1 u.2.1 u.2.2 w ((J.seedD J.sid).proof J.me) (points ((I.seedD I.sid).coins I.other))
/-- The part that a signer reads from the padded part `x`: the part less the pad, if its tags decode. -/
def unpad (x : Part F M) : Option (Part F M) :=
  let P : Part F M := match x with
    | .inl p => .inl ((p - (I.seedD I.sid).padOne).restrict I.rq)
    | .inr p => .inr ((p - (I.seedD I.sid).padTwo (toCount I.rq.plan.fresh) (toCount I.rq.plan.attempts.length)).restrict I.rq)
  if (Part.tags F M P).isSome then some P else none
end Inputs

/-! ## The computations of a run -/
variable (F M) in
/-- The computations of a run that a host may change, given the run's inputs `I`, the other signer's inputs `J`, the run's
part and the other's:

* `view`, what the run reads of the seeds of each piece;
* `plain`, the part that it holds, from the padded part (`none` if it refuses it);
* `digests`, the digests of the dealer's proof that it holds;
* `next`, its next body;
* `accepts`, whether it takes the other's next body;
* `trueCoin`, whether the coin of that body is the true one (for the slips);
* `g`, the rounding that it keeps of a fresh nonce. -/
structure Play where
  view : (Piece → Sid → Seed F M) → Piece → Sid → Seed F M
  plain : Inputs F M → Part F M → Option (Part F M)
  digests : Inputs F M → Part F M → Ask F M (Fin 6 → B64)
  next : Inputs F M → Part F M → RunState F M → Ask F M (Body F)
  accepts : Inputs F M → Inputs F M → Part F M → Part F M → RunState F M → Body F → Ask F M Prop
  trueCoin : Inputs F M → Inputs F M → RunState F M → Body F → Prop
  g : Inputs F M → RunState F M → Fin cap → Vec 5 (ZMod 8)
namespace Play
/-- The engine's own computations. -/
def real : Play F M where
  view seed := seed
  plain I x := I.unpad x
  digests I P := I.digests P
  next I P st := I.nextBody P st
  accepts I _ P _ st b := I.accepts P st b
  trueCoin I J st b := ∀ x ∈ b.coin,
    x.1 = shown ((J.seedD J.sid).coins I.me) ⟨(Inputs.coinsIn st).length % 5, Nat.mod_lt _ (by norm_num)⟩
  g I st := I.gFresh st
/-- The computations of a run under a corrupt dealer, with the test of the other signer's proof on the gap of the dealer's
pair, given what the run reads of the seeds (`view`), the halves of its next body (`halves`), the value `v` of the test
(`vhat`) and the roundings that it keeps (`g`). The levels and ends are zeros, and no end is called. -/
def shifted (view : (Piece → Sid → Seed F M) → Piece → Sid → Seed F M)
    (halves : Inputs F M → Part F M → RunState F M → List (Opening .commit))
    (vhat : Inputs F M → RunState F M → (ℕ → F.E) → PMF F.E) (g : Inputs F M → RunState F M → Fin cap → Vec 5 (ZMod 8)) :
    Play F M where
  view := view
  plain I x := I.unpad x
  digests I P := I.digests P
  next I P st := do
    let _ ← I.digests P
    let first ← (if st.mine = [] then some <$> I.firstPart P st else pure none)
    let _ ← (if Inputs.sendsLevel st then weightsOf ((Inputs.coinsIn st).getD 0 (0, 0)).1 else pure 0)
    let sh := Inputs.nextShape I.total st
    pure ⟨first, halves I P st, sh.coin.map fun _ => I.nextCoin P st, sh.level, sh.fin⟩
  accepts I J P P' st b := do
    let _ ← I.digests P
    let first ← I.firstPart P st
    let pass ← (if b.level.isSome ∧ (Inputs.levelsIn st).length = 4 then do
        let w ← weightsOf ((I.seedD I.sid).coins I.other).1
        let v ← sample (vhat I st w)
        pure ((I.gap P st J P' w).1 * v = (I.gap P st J P' w).2)
      else pure True)
    pure (Inputs.shapeOk I.total st b ∧ I.firstOk first b ∧ I.coinOk st b ∧ pass)
  trueCoin _ _ _ _ := True
  g := g
/-- The computations of a run under a corrupt dealer: it reads seeds `A` and `B` alone, its halves and the roundings that it
keeps are zeros, and the value of the test of the other signer's proof is a fresh uniform draw. -/
def dealer : Play F M :=
  shifted (fun seed => ![seed 0, seed 1, fun _ => Classical.arbitrary _]) (fun I _ st => (Inputs.nextShape I.total st).halves)
    (fun _ _ _ => unif F.E) fun _ _ _ => 0
/-- The computations of a run when no party is corrupt: it reads of the seeds only the keys of the MACs on the dealer's
parts, holds a part and digests of zeros, makes no call, and checks and sends shapes. -/
def quiet : Play F M where
  view seed K s := { (Classical.arbitrary _ : Seed F M) with linkMac := (seed K s).linkMac }
  plain _ x := some (x.map 0 0)
  digests _ _ := pure 0
  next I _ st := pure (Inputs.nextShape I.total st)
  accepts I _ _ _ st b := pure (Inputs.shapeOk I.total st b)
  trueCoin _ _ _ _ := True
  g _ _ _ := 0
variable (π : Play F M) (I J : Inputs F M) (P P' : Part F M) (st : RunState F M)
/-- The run sends its next body. -/
def send : Ask F M (Body F × RunState F M) := do
  let b ← π.next I P st
  pure (b, { st with mine := st.mine ++ [b] })
/-- The run takes the other's next body, as `Inputs.take` does. -/
def take (b : Body F) : Ask F M (Option (Option (Body F) × Bool) × RunState F M) := do
  if ← π.accepts I J P P' st b then
    let st := { st with theirs := st.theirs ++ [b] }
    if (st.mine.filterMap (·.fin)) ≠ [] then pure (some (none, decide st.delivered), st)
    else do
      let (out, st') ← π.send I P st
      if out = ⟨none, [], none, none, none⟩ ∧ ¬ st'.delivered then pure (none, { st with failed := true })
      else pure (some (some out, decide st'.delivered), st')
  else pure (none, { st with failed := true })
end Play

/-! ## The engine over the computations of a run -/
section Engine
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {W : World} {Q : Type} {R : Q → Type} {σ : Type}
/-- The inputs of the other signer of run `r`, from the seeds of each piece. -/
def Run.otherInputs (A : Mat) (r : Run F M) (rq : Request) (sd : Sid) (seed : Piece → Sid → Seed F M) : Inputs F M :=
  ⟨A, rq, sd, 1 - r.me, seed (pieceOf (1 - r.me)), seed 2, r.gOld⟩
/-- The part that the other signer's run of the name holds, or `P` if there is none. -/
def RState.otherPart (z : RState F M) (r : Run F M) (sd : Sid) (P : Part F M) : Part F M :=
  ((z.runs.find? fun r' => r'.me = 1 - r.me ∧ r'.sid = some sd).bind (·.st.part)).getD P
/-- A delivered run keeps its fresh nonces with the roundings `g`. -/
def RState.keepWith (z : RState F M) (r : Run F M) (sd : Sid) (g : Fin cap → Vec 5 (ZMod 8)) : RState F M :=
  { z with kept := z.kept ++ (List.range r.plan.fresh).map fun k => (r.party, sd, k, r.plan.roles, g (toCap k)) }
variable (π : Play F M) (h : Hook F M W Q R σ) (A : Mat) (c : Corruption)
/-- Run `i` (which is `r`) takes its part, after the seeds are read; it reads the seeds `seed`. -/
def Play.partAfter (seed : Piece → Sid → Seed F M) (i : ℕ) (r : Run F M) (rq : Request) (sd : Sid) (x : Part F M) (mac : B32)
    (z : RState F M) (s : σ) : Prog Q R (Option (Option (Body F) × Bool) × (RState F M × σ)) := do
  let I := Run.inputs F M A r rq sd seed
  let x : Part F M := match x with | .inl p => .inl (p.restrict rq) | .inr p => .inr (p.restrict rq)
  let (mac', s) ← h.run (ask' (.mac (I.seedD sd).linkMac (match x with | .inl p => .one p | .inr p => .two p))) s
  let given : Prop := ¬ c.At rq.plan.roles 0 → ∃ d ∈ z.dealt, d.1 = rq ∧ d.2.1 = sd ∧
    (match x with | .inl p => d.2.2.1 = (p, mac) | .inr p => d.2.2.2 = (p, mac))
  let z := z.slip .part (mac = mac' ∧ ¬ given)
  match (if mac = mac' then π.plain I x else none) with
  | some P => do
    let st := { r.st with part := some P }
    let (gs, s) ← h.run (π.digests I P) s
    let r := { r with st := st, gs := some gs }
    if r.me = 0 then do
      let ((out, st), s) ← h.run (π.send I P st) s
      pure (some (some (z.seen c rq I out), false), (z.setRun i { r with st := st }, s))
    else pure (some (none, false), (z.setRun i r, s))
  | none => pure (none, (z.setRun i { r with st := { r.st with failed := true } }, s))
/-- Run `i` (which is `r`, with part `P`) takes the other signer's next body, after the seeds are read; it reads the seeds
`seed`, and the batch joins signing with the seeds `seedS`. -/
def Play.takeAfter (seed seedS : Piece → Sid → Seed F M) (i : ℕ) (r : Run F M) (rq : Request) (sd : Sid) (P : Part F M)
    (b : Body F) (z : RState F M) (s : σ) : Prog Q R (Option (Option (Body F) × Bool) × (RState F M × σ)) := do
  let I := Run.inputs F M A r rq sd seed
  let J := r.otherInputs A rq sd seed
  let ((out, st), s) ← h.run (π.take I J P (z.otherPart r sd P) r.st b) s
  let z := ((z.slip .coin (out.isSome ∧ ¬ π.trueCoin I J r.st b)).slip .dealerRel
    (st.delivered ∧ falseDealerAt c A z seed rq sd { r with st := st } P)).slip .signerRel
    (st.delivered ∧ falseSignerAt c A seed rq sd { r with st := st })
  let r' := { r with st := st, done := decide (st.delivered ∧ ¬ st.failed) }
  let z' := z.setRun i r'
  match out with
  | none => pure (none, (if r.st.mine = [] then z' else z'.drop r.party r.plan, s))
  | some o =>
    let o := (o.1.map (z.seen c rq I), o.2)
    if st.delivered then
      let z' := z'.keepWith r' sd (π.g I st)
      if z'.ready c rq sd then do
        let (s, idx) ← h.settle seedS rq sd z' s
        pure (some o, (z'.join rq sd idx, s))
      else pure (some o, (z', s))
    else pure (some o, (z', s))
/-- The computations of run `r`: `π` if both signers of its plan are honest, and the engine's own otherwise. -/
def Play.pick (r : Run F M) : Play F M := if BothHonest c r.plan.roles then π else Play.real
end Engine
end Nunatak.Engine
