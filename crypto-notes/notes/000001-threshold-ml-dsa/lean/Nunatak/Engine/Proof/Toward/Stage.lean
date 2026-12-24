import Nunatak.Engine.Proof.Toward.Eager
import Nunatak.Engine.Proof.Honest.Play
import Nunatak.Engine.Proof.Facts.Claims
import Nunatak.Engine.Statement.CheckEngine
/-! # The engine toward a corrupt signer, over plug-ins

After the steps of the proof on links, the honest dealer answers each name once and stores what the honest signer reads of its
answer, and the honest signer of a batch with a corrupt signer runs on the stored values. This file writes that engine once
(`Ops.stage`), over a record of plug-ins (`Plug`) that hold every read of a secret field of a hidden seed: what the corrupt
signer sees of the dealer's tags and dealt halves (`view`), the dealer's proof (`dealerProof`), the dealer's pair of the honest
signer's proof (`pair`), the honest signer's halves (`half`) and levels (`level`), and the joining of a batch to signing
(`settle`). All else reads the hidden seeds with their secret fields set to zero (`Seed.stay`). The steps for batches whose two
signers are honest, the forger's oracle calls, the names, the reads of seeds and signing are those of a base (`base`).

Three sets of plug-ins are fixed here. `plugFive` computes each value from the seeds. `plugSix` simulates the dealer's proof, and
`plugSeven` also simulates the honest signer's proof. In `plugSeven` the table of seeds is read with its secret fields only by
`view`, `half` and `settle`. -/
noncomputable section
namespace Nunatak.Engine
open Classical Finset Function Common Nunatak.Protocol
open Nunatak.Adder (Bit)
open scoped ENNReal

section Stage
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac}

/-- A seed with its secret fields set to zero: the signing fields, the halves of the adder, the streams of the proofs and the
pads. The salt, the coins, the keys of the coins' tags, the request tags and the MAC keys stay. -/
def Seed.stay (v : Seed F M) : Seed F M :=
  { v with
    nonce := 0, attempt := 0, eta := 0, halves := 0, halvesB := 0, proofDealer := 0, proof := 0, padOne := 0, padTwo := 0,
    batchKey := 0, attemptKey := 0 }
/-- The tables of one verifier: the shape, the factors and the linear parts. -/
abbrev Tabs := List ℕ × (ℕ → Bit) × (ℕ → Bit)
/-- Halves for both sides of the adder. -/
abbrev Dealt := (s : Side) → Halves s
/-- The dealer's answer: its padded parts with their MACs. -/
abbrev Answer (F : Field₂) (M : EtaMac) := (PartOne F M × B32) × (PartTwo F M × B32)

/-- What the host stores at the first answer of the dealer under a name: the request, the digests of the dealer's proof, the
honest signer's first part (the last point and its final pair of the dealer's proof), the dealer's final pair of the corrupt
signer's proof with the tags on that proof's coins, the dealt halves that a corrupt second signer sees, the dealer's final pair
of the honest signer's proof, and the answer. With no corrupt signer only the request, the digests and the answer matter. -/
structure Stored (F : Field₂) (M : EtaMac) where
  (rq : Request) (gs : Fin 6 → B64) (first : F.E × FinalPair F) (other : FinalPair F × (Fin 5 → F.E)) (dealt : Dealt)
  (pair : FinalPair F) (out : Answer F M)
/-- The stored values, by name. -/
abbrev Store (F : Field₂) (M : EtaMac) := Sid → Option (Stored F M)
/-- The part that the honest signer `me` holds: the stored values that it reads, and zeros elsewhere. -/
def Stored.part (S : Stored F M) (me : Signer) : Part F M :=
  if me = 0 then .inl (S.gs, S.other.1, S.other.2, 0, 0) else .inr (0, 0, S.other.1, S.other.2, 0, 0)

/-- What the step that forms a level of the honest signer's proof is given: the tables of the second verifier, the weights,
the second verifier's pad, the points that the signer took, the points of the seed, the dealer's final pair of this proof, the
levels sent so far, and the number of the level. -/
structure LevelArgs (F : Field₂) where
  (v : Tabs) (w : ℕ → F.E) (pv : F.E) (pts seedPts : Fin 5 → F.E) (pair : FinalPair F) (sent : List (LevelVals F)) (i : Fin 5)

variable (F M) in
/-- The plug-ins of the engine toward a corrupt signer, as programs with calls `Q` over a state `σ` of the base:

* `ora`, a call of the engine's oracles by an honest party;
* `settle`, the joining of a batch to signing;
* `view`, the dealt halves (zero for a corrupt first signer) and the tags for signing that the corrupt signer sees, from the
  request, its name, the corrupt signer and its piece of the key;
* `dealerProof`, the levels (zero for a corrupt first signer), the digests, the last point and the honest signer's final pair of
  the dealer's proof, from the seeds with secret fields zero, the request, its name, the corrupt signer and the dealt halves;
* `pair`, the dealer's final pair of the honest signer's proof, from the request, its name, the honest signer, the weights and
  the points;
* `half`, the honest signer's half of an opening, from the request, its name, the signer, its kept roundings, the halves sent and
  received, and the number of the opening;
* `level`, the honest signer's next level, from the request, its name, the signer and `LevelArgs`. -/
structure Plug (Q : Type) (R : Q → Type) (σ : Type) where
  ora : (y : Call F M) → Prog Q R (Call.Reply F M y)
  settle : Request → Sid → RState F M → σ → Prog Q R (σ × List ℕ)
  view : Request → Sid → Signer → ModPair → Prog Q R (Dealt × Laws.Tags M)
  dealerProof : (Piece → Sid → Seed F M) → Request → Sid → Signer → Dealt →
    Ask F M ((Fin 5 → LevelVals F) × (Fin 6 → B64) × F.E × FinalPair F)
  pair : Request → Sid → Signer → (ℕ → F.E) → (Fin 5 → F.E) → Prog Q R (FinalPair F)
  half : Request → Sid → Signer → (ℕ → Vec 5 (ZMod 8)) → List (Opening .commit) → List (Opening .commit) → ℕ →
    Prog Q R (Opening .commit)
  level : Request → Sid → Signer → LevelArgs F → Prog Q R (LevelVals F)

/-- The tables of signer `i`'s relations that the dealer holds, from the seeds and the dealt halves `h`. They read seed `A` for
the first signer, and seed `B` and `h` for the second. -/
def ownTabs (A : Mat) (rq : Request) (sd : Sid) (seed : Piece → Sid → Seed F M) (h : Dealt) (i : Signer) : Tabs :=
  batchTables rq fun side k c => Adder.signerRel₁ side.shape i (Facts.localWith A rq sd (seed 0) (seed 1) h i side k c)
/-- The tables of the dealer's relations that signer `i` holds, from the seeds and the dealt halves `h`. -/
def dealerTabs (A : Mat) (rq : Request) (sd : Sid) (seed : Piece → Sid → Seed F M) (h : Dealt) (i : Signer) : Tabs :=
  batchTables rq fun side k c =>
    if i = 0 then Adder.dealerRel₁ side.shape (Facts.localWith A rq sd (seed 0) (seed 1) h 0 side k c)
    else Adder.dealerRel₂ side.shape (Facts.localWith A rq sd (seed 0) (seed 1) h 1 side k c)
/-- The coins of the dealer's proof under the name `sd`, from its digests: the weights and the five points. -/
def coinsAt (A : Mat) (rq : Request) (sd : Sid) (seed : Piece → Sid → Seed F M) (gs : Fin 6 → B64) :
    Ask F M ((ℕ → F.E) × (Fin 5 → F.E)) :=
  Inputs.dealerCoins ⟨A, rq, sd, 0, seed 0, seed 2, fun _ => 0⟩ gs

variable {W : World} {Q : Type} {R : Q → Type} {σ : Type} (X : Plug F M Q R σ) (A : Mat)
namespace Plug
/-- A program of the honest parties with its oracle calls answered by the plug-in. -/
def run {α : Type} (p : Ask F M α) : Prog Q R α := p.via X.ora

/-- The dealer's first answer under a name when the first signer is corrupt and holds the piece `key` of the key: its part is
padded by seed `A`, and the honest second signer's padded part is uniform. -/
def dealOne (rq : Request) (sd : Sid) (seed : Piece → Sid → Seed F M) (key : ModPair) : Prog Q R (Stored F M) := do
  let vw ← X.view rq sd 0 key
  let pf ← X.run (X.dealerProof seed rq sd 0 vw.1)
  let c₁ := (seed 1 sd).coins 0; let c₂ := (seed 0 sd).coins 1
  let w₁ ← X.run (weightsOf c₁.1)
  let w₂ ← X.run (weightsOf c₂.1)
  let own := ownTabs A rq sd seed vw.1 0
  let other := Check.Field.pair₁ F own.1 own.2.1 own.2.2 w₁ ((seed 0 sd).proof 0) (points c₁)
  let pair ← X.pair rq sd 1 w₂ (points c₂)
  let one : PartOne F M := (pf.2.1, pair, coinTags ((seed 1 sd).coinKeys 1) c₂, fun k => encodeTag (vw.2.1 k),
    fun a => encodeAttempt (vw.2.2 a))
  let one' := (one + (seed 0 sd).padOne).restrict rq
  let two' := (← sample (unif (PartTwo F M))).restrict rq
  let m₁ ← X.ora (.mac (seed 0 sd).linkMac (.one one'))
  let m₂ ← X.ora (.mac (seed 1 sd).linkMac (.two two'))
  pure ⟨rq, pf.2.1, pf.2.2, (other, coinTags ((seed 0 sd).coinKeys 0) c₁), vw.1, pair, ((one', m₁), (two', m₂))⟩
/-- The dealer's first answer under a name when the second signer is corrupt and holds the piece `key` of the key: its part is
padded by seed `B`, and the honest first signer's padded part is uniform. -/
def dealTwo (rq : Request) (sd : Sid) (seed : Piece → Sid → Seed F M) (key : ModPair) : Prog Q R (Stored F M) := do
  let vw ← X.view rq sd 1 key
  let pf ← X.run (X.dealerProof seed rq sd 1 vw.1)
  let c₁ := (seed 1 sd).coins 0; let c₂ := (seed 0 sd).coins 1
  let w₁ ← X.run (weightsOf c₁.1)
  let w₂ ← X.run (weightsOf c₂.1)
  let own := ownTabs A rq sd seed vw.1 1
  let other := Check.Field.pair₁ F own.1 own.2.1 own.2.2 w₂ ((seed 1 sd).proof 1) (points c₂)
  let pair ← X.pair rq sd 0 w₁ (points c₁)
  let two : PartTwo F M := ((vw.1 .nonce, vw.1 .commit), pf.1, pair, coinTags ((seed 0 sd).coinKeys 0) c₁,
    fun k => encodeTag (vw.2.1 k), fun a => encodeAttempt (vw.2.2 a))
  let one' := (← sample (unif (PartOne F M))).restrict rq
  let two' := (two + (seed 1 sd).padTwo (toCount rq.plan.fresh) (toCount rq.plan.attempts.length)).restrict rq
  let m₁ ← X.ora (.mac (seed 0 sd).linkMac (.one one'))
  let m₂ ← X.ora (.mac (seed 1 sd).linkMac (.two two'))
  pure ⟨rq, pf.2.1, pf.2.2, (other, coinTags ((seed 1 sd).coinKeys 1) c₂), vw.1, pair, ((one', m₁), (two', m₂))⟩
/-- The dealer's first answer under a name when no party is corrupt: the digests are uniform, the calls of the coins and the
weights are made, and both padded parts are uniform. -/
def dealNone (rq : Request) (sd : Sid) (seed : Piece → Sid → Seed F M) : Prog Q R (Stored F M) := do
  let gs ← sample (unif (Fin 6 → B64))
  let _ ← X.run (coinsAt A rq sd seed gs)
  let _ ← X.run (weightsOf ((seed 1 sd).coins 0).1)
  let _ ← X.run (weightsOf ((seed 0 sd).coins 1).1)
  let one' := (← sample (unif (PartOne F M))).restrict rq
  let two' := (← sample (unif (PartTwo F M))).restrict rq
  let m₁ ← X.ora (.mac (seed 0 sd).linkMac (.one one'))
  let m₂ ← X.ora (.mac (seed 1 sd).linkMac (.two two'))
  pure ⟨rq, gs, 0, 0, 0, 0, ((one', m₁), (two', m₂))⟩
/-- The honest dealer's first answer under a name, by which signer is corrupt, with the pieces `pc` of the key. -/
def dealFirst (c : Corruption) (pc : Party → ModPair) (rq : Request) (sd : Sid) (seed : Piece → Sid → Seed F M) :
    Prog Q R (Stored F M) :=
  if c.At rq.plan.roles 1 then X.dealOne A rq sd seed (keyPieceAt pc rq.plan.roles 0)
  else if c.At rq.plan.roles 2 then X.dealTwo A rq sd seed (keyPieceAt pc rq.plan.roles 1)
  else X.dealNone A rq sd seed
end Plug

namespace Inputs
variable (I : Inputs F M) (P : Part F M) (st : RunState F M)
/-- `Inputs.accepts` with the digests `gs` and the signer's first part `first` given. -/
def acceptsWith (gs : Fin 6 → B64) (first : F.E × FinalPair F) (b : Body F) : Ask F M Prop := do
  let okFirst : Prop := match b.first with
    | none => st.theirs ≠ []
    | some (pt, pair) => st.theirs = [] ∧ pt = first.1 ∧
        (if I.me = 0 then Check.Field.test F first.2 pair else Check.Field.test F pair first.2)
  let nHalves := (halvesOf st false).length + b.halves.length
  let k := (coinsIn st).length
  let κ := (I.seedD I.sid).coinKeys I.me
  let okCoin : Prop := match b.coin with
    | none => True
    | some (x, tag) => k < 5 ∧ (if k = 0 then nHalves = I.total else k ≤ levelsOut st ∧ ∀ i, x ≠ F.nd i) ∧
        tag = κ.1 * x + κ.2 ⟨k % 5, Nat.mod_lt _ (by norm_num)⟩
  let j := (levelsIn st).length
  let okLevel ← match b.level with
    | none => pure True
    | some lv => do
      let pass ← (if j = 4 then I.otherPasses P st (levelsIn st ++ [lv]) else pure True)
      pure (j < 5 ∧ j + 1 ≤ coinsOut st ∧ pass)
  let okFin ← match b.fin with
    | none => pure True
    | some t => do
      let T := I.transcript gs st.mine st.theirs
      pure ((st.theirs.filterMap (·.fin)) = [] ∧
        t = (← ask' (.mac (I.seedC I.sid).exchangeMac (.fin I.other (T.1, T.2 ++ [{ b with fin := none }])))))
  let nonEmpty : Prop := b.first.isSome ∨ b.halves ≠ [] ∨ b.coin.isSome ∨ b.level.isSome ∨ b.fin.isSome
  pure (nonEmpty ∧ okFirst ∧ nHalves ≤ I.total ∧ okCoin ∧ okLevel ∧ okFin)
end Inputs

namespace Plug
variable (I : Inputs F M) (S : Stored F M) (cs : Coins F) (st : RunState F M)
/-- The halves of the honest signer's next body, one after the other. -/
def nextHalves : Prog Q R (List (Opening .commit)) :=
  (Inputs.nextOpenings I.total st).foldlM (fun acc o => do
    let x ← X.half I.rq I.sid I.me I.gOld (Inputs.halvesOf st true ++ acc) (Inputs.halvesOf st false) o
    pure (acc ++ [x])) []
/-- What the step that forms the next level is given, after the halves `hs` of this body and with the weights `w`, where `cs`
are the coins of the signer's own proof in the seed. -/
def levelArgs (hs : List (Opening .commit)) (w : ℕ → F.E) : LevelArgs F :=
  ⟨I.secondTables { st with mine := st.mine ++ [⟨none, hs, none, none, none⟩] } I.me, w, (I.seedC I.sid).proof I.me 0,
    fun k => ((Inputs.coinsIn st).getD (k.val + 1) (0, 0)).1, points cs, S.pair, st.mine.filterMap (·.level),
    ⟨Inputs.levelsOut st % 5, Nat.mod_lt _ (by norm_num)⟩⟩
/-- The level of the honest signer's next body, if its coin came. -/
def nextLevel (hs : List (Opening .commit)) : Prog Q R (Option (LevelVals F)) :=
  if Inputs.sendsLevel st then do
    let w ← X.run (weightsOf ((Inputs.coinsIn st).getD 0 (0, 0)).1)
    some <$> X.level I.rq I.sid I.me (levelArgs I S cs st hs w)
  else pure none
/-- The body `b` with the signer's end, if it is due. -/
def withEnd (b : Body F) : Prog Q R (Body F) :=
  if Inputs.sendsEnd st then do
    let T := I.transcript S.gs st.mine st.theirs
    pure { b with fin := some (← X.ora (.mac (I.seedC I.sid).exchangeMac (.fin I.me (T.1, T.2 ++ [b])))) }
  else pure b
/-- The honest signer's next body, as `Inputs.nextBody` forms it, on the stored values and the plug-ins. -/
def nextBody : Prog Q R (Body F) := do
  let hs ← X.nextHalves I st
  let level ← X.nextLevel I S cs st hs
  X.withEnd I S st ⟨if st.mine = [] then some S.first else none, hs,
    if Inputs.sendsCoin I.total st then some (I.nextCoin (S.part I.me) st) else none, level, none⟩
/-- The honest signer takes the corrupt signer's next body, as `Inputs.take` does, on the stored values and the plug-ins. -/
def take (b : Body F) : Prog Q R (Option (Option (Body F) × Bool) × RunState F M) := do
  if ← X.run (I.acceptsWith (S.part I.me) st S.gs S.first b) then
    let st := { st with theirs := st.theirs ++ [b] }
    if (st.mine.filterMap (·.fin)) ≠ [] then pure (some (none, decide st.delivered), st)
    else do
      let out ← X.nextBody I S cs st
      let st' := { st with mine := st.mine ++ [out] }
      if out = ⟨none, [], none, none, none⟩ ∧ ¬ st'.delivered then pure (none, { st with failed := true })
      else pure (some (some out, decide st'.delivered), st')
  else pure (none, { st with failed := true })
end Plug

variable (base : Ops F M W Q R σ) (c : Corruption) (pc : Party → ModPair)
/-- The honest dealer's step: the first answer under a name is formed and stored, and a later one is the stored answer. -/
def stageDeal (rq : Request) (t₁ t₂ : B32) (z : RState F M) (s : σ) (G : Store F M) :
    Prog Q R (Option (Answer F M) × (RState F M × σ × Store F M)) := do
  let (sd, s) ← base.sid rq (z, s)
  let (seed, z, s) ← base.seeds rq sd (z.named rq sd, s)
  if t₁ = (seed 0 sd).requestTag 0 ∧ t₂ = (seed 1 sd).requestTag 1 then
    match G sd with
    | some S => pure (some S.out, ({ z with dealt := z.dealt ++ [(rq, sd, S.out)] }, s, G))
    | none => do
      let S ← X.dealFirst A c pc rq sd seed
      pure (some S.out, ({ z with dealt := z.dealt ++ [(rq, sd, S.out)] }, s, update G sd (some S)))
  else pure (none, (z, s, G))
/-- The honest signer of a batch with a corrupt signer takes the dealer's part: if it is the dealer's answer and its MAC holds,
the run holds the stored values, and else it fails. -/
def stagePart (i : ℕ) (r : Run F M) (rq : Request) (sd : Sid) (x : Part F M) (mac : B32) (z : RState F M) (s : σ)
    (G : Store F M) : Prog Q R (Option (Option (Body F) × Bool) × (RState F M × σ)) := do
  let (seed, z, s) ← base.seeds rq sd (z, s)
  let I := Run.inputs F M A r rq sd seed
  let x : Part F M := match x with | .inl p => .inl (p.restrict rq) | .inr p => .inr (p.restrict rq)
  let mac' ← X.ora (.mac (I.seedD sd).linkMac (match x with | .inl p => .one p | .inr p => .two p))
  let given : Prop := ¬ c.At rq.plan.roles 0 → ∃ d ∈ z.dealt, d.1 = rq ∧ d.2.1 = sd ∧
    (match x with | .inl p => d.2.2.1 = (p, mac) | .inr p => d.2.2.2 = (p, mac))
  let z := z.slip .part (mac = mac' ∧ ¬ given)
  match G sd with
  | some S =>
    if mac = mac' ∧ given then
      let st := { r.st with part := some (S.part r.me) }
      let r := { r with st := st, gs := some S.gs }
      if r.me = 0 then do
        let out ← X.nextBody I S ((seed (pieceOf I.other) sd).coins I.me) st
        pure (some (some out, false), (z.setRun i { r with st := { st with mine := st.mine ++ [out] } }, s))
      else pure (some (none, false), (z.setRun i r, s))
    else pure (none, (z.setRun i { r with st := { r.st with failed := true } }, s))
  | none => pure (none, (z.setRun i { r with st := { r.st with failed := true } }, s))
/-- The end of the honest signer's taking of a body, once its answer `out` and new state `st` are formed: the slips, the
nonces dropped or kept, and the joining of the batch to signing. -/
def stageClose (i : ℕ) (r : Run F M) (b : Body F) (rq : Request) (sd : Sid) (seed : Piece → Sid → Seed F M) (S : Stored F M)
    (out : Option (Option (Body F) × Bool)) (st : RunState F M) (z : RState F M) (s : σ) :
    Prog Q R (Option (Option (Body F) × Bool) × (RState F M × σ)) :=
  let I := Run.inputs F M A r rq sd seed
  let trueCoin : Prop := ∀ x ∈ b.coin,
    x.1 = shown ((seed (pieceOf I.other) sd).coins I.me) ⟨(Inputs.coinsIn r.st).length % 5, Nat.mod_lt _ (by norm_num)⟩
  let z := (z.slip .coin (out.isSome ∧ ¬ trueCoin)).slip .signerRel
    (st.delivered ∧ FalseRel (ownTabs A rq sd seed S.dealt I.other) (I.secondTables st I.other))
  let r' := { r with st := st, done := decide (st.delivered ∧ ¬ st.failed) }
  let z' := z.setRun i r'
  match out with
  | none => pure (none, (if r.st.mine = [] then z' else z'.drop r.party r.plan, s))
  | some o =>
    if st.delivered then
      let z' := z'.keep r' I
      if z'.ready c rq sd then do
        let (s, idx) ← X.settle rq sd z' s
        pure (some o, (z'.join rq sd idx, s))
      else pure (some o, (z', s))
    else pure (some o, (z', s))
/-- The honest signer of a batch with a corrupt signer takes that signer's next body, as `RState.takeBody` does. -/
def stageTake (i : ℕ) (r : Run F M) (b : Body F) (z : RState F M) (s : σ) (G : Store F M) :
    Prog Q R (Option (Option (Body F) × Bool) × (RState F M × σ)) :=
  match r.request, r.sid, r.st.part with
  | some rq, some sd, some _ =>
    if ¬ r.st.failed ∧ ¬ r.done then do
      let (seed, z, s) ← base.seeds rq sd (z, s)
      match G sd with
      | some S => do
        let I := Run.inputs F M A r rq sd seed
        let (out, st) ← X.take I S ((seed (pieceOf I.other) sd).coins I.me) r.st b
        stageClose X A c i r b rq sd seed S out st z s
      | none => pure (none, (z, s))
    else pure (none, (z, s))
  | _, _, _ => pure (none, (z, s))
/-- A result over the base's state, with the stored values `G` beside it. -/
def beside {α : Type} (G : Store F M) (r : α × (RState F M × σ)) : α × (RState F M × σ × Store F M) := (r.1, r.2.1, r.2.2, G)
/-- **The engine's operations toward a corrupt signer**, over a base and plug-ins, with the stored values beside the base's
state. The dealer's step and the steps of a run under roles with a corrupt signer are those above, and the rest are the base's. -/
def Ops.stage : Ops F M W Q R (σ × Store F M) where
  ora y u := beside u.2.2 <$> base.ora y (u.1, u.2.1)
  sid rq u := (fun r => (r.1, r.2, u.2.2)) <$> base.sid rq (u.1, u.2.1)
  seeds rq sd u := beside u.2.2 <$> base.seeds rq sd (u.1, u.2.1)
  deal rq t₁ t₂ u := stageDeal X A base c pc rq t₁ t₂ u.1 u.2.1 u.2.2
  part i r rq sd x mac u := beside u.2.2 <$>
    if BothHonest c r.plan.roles then base.part i r rq sd x mac (u.1, u.2.1) else stagePart X A base c i r rq sd x mac u.1 u.2.1 u.2.2
  take i r b u := beside u.2.2 <$>
    if BothHonest c r.plan.roles then base.take i r b (u.1, u.2.1) else stageTake X A base c i r b u.1 u.2.1 u.2.2
  sign x u := (fun r => (r.1, r.2, u.2.2)) <$> base.sign x (u.1, u.2.1)
end Stage

/-! ## The plug-ins -/
section Plugs
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac} (A : Mat)
/-- What the corrupt signer `i` with the piece `key` of the key sees of the honest dealer's values, from the whole seeds `raw`:
the dealt halves if it is the second signer, and the tags on its values under the keys of the hidden seed, zero past the
plan's attempts. -/
def viewOf (rq : Request) (sd : Sid) (raw : Piece → Sid → Seed F M) (i : Signer) (key : ModPair) : Dealt × Laws.Tags M :=
  let T := signingTags A rq sd (raw (pieceOf i)) (raw (pieceOf (1 - i))) (pieceOf i) key
  (if i = 1 then dealtHalves A rq sd (raw 0) (raw 1) else 0,
    T.1, fun a => if a.val < rq.plan.attempts.length then T.2 a else 0)
/-- The honest signer's part, by what its halves and tables read of it: the dealt halves, for the second signer. -/
def partOfSeeds (rq : Request) (sd : Sid) (raw : Piece → Sid → Seed F M) (me : Signer) : Part F M :=
  if me = 0 then .inl 0 else .inr ((dealtHalves A rq sd (raw 0) (raw 1) .nonce, dealtHalves A rq sd (raw 0) (raw 1) .commit), 0)
/-- The honest signer's half of opening `o`, from the whole seeds. -/
def halfOf (rq : Request) (sd : Sid) (raw : Piece → Sid → Seed F M) (me : Signer) (gOld : ℕ → Vec 5 (ZMod 8))
    (mine theirs : List (Opening .commit)) (o : ℕ) : Opening .commit :=
  Inputs.myHalf ⟨A, rq, sd, me, raw (pieceOf me), raw 2, gOld⟩ (partOfSeeds A rq sd raw me) (Laws.runState mine theirs) o
/-- The tables of the honest signer's relations that the dealer holds, from the whole seeds. -/
def rawOwn (rq : Request) (sd : Sid) (raw : Piece → Sid → Seed F M) (me : Signer) : Tabs :=
  ownTabs A rq sd raw (dealtHalves A rq sd (raw 0) (raw 1)) me
/-- The dealer's proof from the whole seeds `raw`, with `st` the stream `proofDealer` of the hidden seed. Toward a corrupt second
signer it is `proveFS` with the first signer's final pair. Toward a corrupt first signer the digests are uniform, and the second
signer's final pair is formed on the levels at the points that they give. -/
def proofReal (seed raw : Piece → Sid → Seed F M) (st : Stream F) (rq : Request) (sd : Sid) (i : Signer) (h : Dealt) :
    Ask F M ((Fin 5 → LevelVals F) × (Fin 6 → B64) × F.E × FinalPair F) :=
  if i = 1 then do
    let t₁ := dealerTabs A rq sd raw h 0; let t₂ := dealerTabs A rq sd seed h 1
    let g0 ← ask' (.digest (seed 1 sd).salt sd (.dealt (h .nonce, h .commit)))
    let out ← proveFS t₁.1 t₁.2.1 t₂.2.1 t₁.2.2 t₂.2.2 st ((seed 1 sd).proofDealer 0) (seed 1 sd).salt sd g0
    pure (out.1, out.2.1, out.2.2.1 4, Check.Field.pair₁ F t₁.1 t₁.2.1 t₁.2.2 out.2.2.2 st out.2.2.1)
  else do
    let t₁ := dealerTabs A rq sd seed h 0; let t₂ := dealerTabs A rq sd raw (dealtHalves A rq sd (raw 0) (raw 1)) 1
    let gs ← sample (unif (Fin 6 → B64))
    let co ← coinsAt A rq sd seed gs
    let lv (k : Fin 5) := Check.Field.level F t₁.1 t₁.2.1 t₂.2.1 t₁.2.2 t₂.2.2 co.1 (seed 0 sd).proofDealer (st 0) co.2 k
    pure (0, gs, co.2 4, Check.Field.pair₂ F t₂.1 t₂.2.1 t₂.2.2 co.1 lv (st 0) co.2)
/-- The simulated proof of the dealer, which reads the corrupt signer's values alone. Toward a corrupt second signer it is
`fsSim`. Toward a corrupt first signer the second signer's pair is `(v̂, û v̂ - ĝ₁)` for a uniform `v̂` and the first signer's own
pair `(û, ĝ₁)`. -/
def proofSim (seed : Piece → Sid → Seed F M) (rq : Request) (sd : Sid) (i : Signer) (h : Dealt) :
    Ask F M ((Fin 5 → LevelVals F) × (Fin 6 → B64) × F.E × FinalPair F) :=
  if i = 1 then do
    let t₂ := dealerTabs A rq sd seed h 1
    let g0 ← ask' (.digest (seed 1 sd).salt sd (.dealt (h .nonce, h .commit)))
    let out ← fsSim t₂.1 t₂.2.1 t₂.2.2 ((seed 1 sd).proofDealer 0) (seed 1 sd).salt sd g0
    pure (out.1.1, out.1.2.1, out.1.2.2.1 4, out.2)
  else do
    let t₁ := dealerTabs A rq sd seed h 0
    let gs ← sample (unif (Fin 6 → B64))
    let co ← coinsAt A rq sd seed gs
    let vh ← sample (unif F.E)
    let a := Check.Field.pair₁ F t₁.1 t₁.2.1 t₁.2.2 co.1 (seed 0 sd).proofDealer co.2
    pure (0, gs, co.2 4, (vh, a.1 * vh - a.2))
/-- The values `m` with zeros past the count of level `i`. -/
def cutLevel (ns : ℕ) (i : Fin 5) (m : LevelVals F) : LevelVals F := fun p => if p.val < Check.count ns i then m p else 0
/-- The simulated next level of the honest signer's proof: uniform values below the level's count, and at the last level the
first value set so that the test passes with the dealer's pair and the levels sent before. It reads the second verifier's
values and the points of the seed alone. -/
def simLevel (a : LevelArgs F) : PMF (LevelVals F) :=
  (unif (LevelVals F)).map fun m =>
    let m := cutLevel a.v.1.sum a.i m
    if a.i = 4 then
      let b := Check.Field.pair₂ F a.v.1 a.v.2.1 a.v.2.2 a.w (fun k => if k = 4 then update m 0 0 else a.sent.getD k 0) a.pv a.seedPts
      update m 0 ((a.pair.1 * b.1 - a.pair.2 - b.2) /
        Check.lag (Check.Field.nodes F) 0 (2 * Check.width a.v.1.sum 4) 0 (a.seedPts 4))
    else m

variable [EarlyRule] (H : Bytes → Out) (E : Rho → Mat) (Fpr : PairKey → Sid → Seed F M) (c : Corruption) (a : Rho × Mat)
  (s : Pair) (named : Party → ModPair) (keys : Party → PairKey) (κ : FieldKernel F M) (Θ : SeedTable F M)
/-- A batch joins signing from the whole seeds of the table. -/
def settleAt (rq : Request) (sd : Sid) (z : RState F M) (st : EagerState F M) :
    Prog ((EW H E).Q ⊕ Call F M) (Two (EW H E).R (Call.Reply F M)) (EagerState F M × List ℕ) :=
  (hookEager H E Fpr c a s named keys κ Θ).settle (fetched c Fpr keys Θ rq sd) rq sd z st
/-- The hook whose reads give the hidden seeds with their secret fields zero, and which joins a batch to signing from the whole
seeds of the table. -/
def hookStay : Hook F M (EW H E) ((EW H E).Q ⊕ Call F M) (Two (EW H E).R (Call.Reply F M)) (EagerState F M) :=
  { hookEager H E Fpr c a s named keys κ (fun n => (Θ n).stay) with
    settle := fun _ rq sd z st => settleAt H E Fpr c a s named keys κ Θ rq sd z st }
/-- The plug-ins that compute each value from the whole seeds of the table. -/
def plugFive : Plug F M ((EW H E).Q ⊕ Call F M) (Two (EW H E).R (Call.Reply F M)) (EagerState F M) where
  ora y := call (R := Two (EW H E).R (Call.Reply F M)) (Sum.inr y)
  settle := settleAt H E Fpr c a s named keys κ Θ
  view rq sd i key := pure (viewOf a.2 rq sd (fetched c Fpr keys Θ rq sd) i key)
  dealerProof seed rq sd i h := proofReal a.2 seed (fetched c Fpr keys Θ rq sd) (Θ (c.party, sd)).proofDealer rq sd i h
  pair rq sd me w pts := let u := rawOwn a.2 rq sd (fetched c Fpr keys Θ rq sd) me
    pure (Check.Field.pair₁ F u.1 u.2.1 u.2.2 w ((Θ (c.party, sd)).proof me) pts)
  half rq sd me gOld mine theirs o := pure (halfOf a.2 rq sd (fetched c Fpr keys Θ rq sd) me gOld mine theirs o)
  level rq sd me x := let u := rawOwn a.2 rq sd (fetched c Fpr keys Θ rq sd) me
    pure (Check.Field.level F u.1 u.2.1 x.v.2.1 u.2.2 x.v.2.2 x.w ((Θ (c.party, sd)).proof me) x.pv x.pts x.i)
/-- The plug-ins with the dealer's proof simulated. -/
def plugSix : Plug F M ((EW H E).Q ⊕ Call F M) (Two (EW H E).R (Call.Reply F M)) (EagerState F M) :=
  { plugFive H E Fpr c a s named keys κ Θ with dealerProof := proofSim a.2 }
/-- The plug-ins with the dealer's proof and the honest signer's proof simulated. They read the secret fields of the table only
in `view`, `half` and `settle`. -/
def plugSeven : Plug F M ((EW H E).Q ⊕ Call F M) (Two (EW H E).R (Call.Reply F M)) (EagerState F M) :=
  { plugSix H E Fpr c a s named keys κ Θ with
    pair := fun _ _ _ _ _ => sample (unif (FinalPair F))
    level := fun _ _ _ x => sample (simLevel x) }
/-- **The engine toward a corrupt signer** in the world with a fixed hash and a fixed ExpandA, over a base and plug-ins. -/
def hostStage (pc : Party → ModPair)
    (base : Ops F M (EW H E) ((EW H E).Q ⊕ Call F M) (Two (EW H E).R (Call.Reply F M)) (EagerState F M))
    (X : Plug F M ((EW H E).Q ⊕ Call F M) (Two (EW H E).R (Call.Reply F M)) (EagerState F M)) : (x : FCall (EW H E) F M) →
    (RState F M × EagerState F M × Store F M) × Table F M →
      PMF (FReply (EW H E) F M x × (RState F M × EagerState F M × Store F M) × Table F M) :=
  under (oracles H E) (engineWith c (Ops.stage X a.2 base c pc))
/-- The base: the engine with two honest signers on shapes, over the hook whose reads give the secret fields zero. -/
def baseStay (pc : Party → ModPair) :
    Ops F M (EW H E) ((EW H E).Q ⊕ Call F M) (Two (EW H E).R (Call.Reply F M)) (EagerState F M) :=
  Ops.honest (hookStay H E Fpr c a s named keys κ Θ) a.2 c pc
/-- The host after the steps on links, over the table `Θ`: every value toward a corrupt signer is computed from the seeds. -/
def hostFive (pc : Party → ModPair) (Θ : SeedTable F M) :=
  hostStage H E c a pc (baseStay H E Fpr c a s named keys κ Θ pc) (plugFive H E Fpr c a s named keys κ Θ)
/-- The host with the dealer's proof toward a corrupt signer simulated. -/
def hostSix (pc : Party → ModPair) (Θ : SeedTable F M) :=
  hostStage H E c a pc (baseStay H E Fpr c a s named keys κ Θ pc) (plugSix H E Fpr c a s named keys κ Θ)
/-- The host with the dealer's proof and the honest signer's proof toward a corrupt signer simulated. -/
def hostSeven (pc : Party → ModPair) (Θ : SeedTable F M) :=
  hostStage H E c a pc (baseStay H E Fpr c a s named keys κ Θ pc) (plugSeven H E Fpr c a s named keys κ Θ)
/-- The first state of the engine toward a corrupt signer. -/
def startStage : (RState F M × EagerState F M × Store F M) × Table F M :=
  ((RState.init F M, EagerState.init, fun _ => none), fun _ => none)
/-- What the tests read of a state of the engine toward a corrupt signer: the log of signing and the count of slips. -/
def seenStage (u : (RState F M × EagerState F M × Store F M) × Table F M) : Log × ℕ := (u.1.2.1.proto.log, u.1.1.slips.length)
end Plugs

/-- **The dealer's proof toward a corrupt signer can be simulated.** For every framed kernel and all pieces of the honest dealer,
the host that computes the dealer's proof from the seeds and the host that simulates it agree on live runs, in the mean over a
uniform table of seeds. -/
def DealerProofHop : Prop := ∀ [EarlyRule] (H : Bytes → Out) (E : Rho → Mat) (F : Field₂) (M : EtaMac)
    (Fpr : PairKey → Sid → Seed F M) (c : Corruption) (a : Rho × Mat) (s : Pair) (named : Party → ModPair)
    (keys : Party → PairKey) (κ : FieldKernel F M), κ.Reads c → ∀ pc : Party → ModPair,
  SameMix (hostFive H E Fpr c a s named keys κ pc) startStage seenStage (hostSix H E Fpr c a s named keys κ pc) startStage seenStage

/-- **The honest signer's proof toward a corrupt signer can be simulated.** For every framed kernel and all pieces of the honest
dealer, the host that computes the honest signer's proof from the seeds and the host that simulates it agree on live runs, in
the mean over a uniform table of seeds. -/
def SignerProofHop : Prop := ∀ [EarlyRule] (H : Bytes → Out) (E : Rho → Mat) (F : Field₂) (M : EtaMac)
    (Fpr : PairKey → Sid → Seed F M) (c : Corruption) (a : Rho × Mat) (s : Pair) (named : Party → ModPair)
    (keys : Party → PairKey) (κ : FieldKernel F M), κ.Reads c → ∀ pc : Party → ModPair,
  SameMix (hostSix H E Fpr c a s named keys κ pc) startStage seenStage (hostSeven H E Fpr c a s named keys κ pc) startStage seenStage
end Nunatak.Engine
