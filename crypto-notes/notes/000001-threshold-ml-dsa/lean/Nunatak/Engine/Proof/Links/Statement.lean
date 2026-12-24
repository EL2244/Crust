import Nunatak.Engine.Proof.Honest.Statement
import Nunatak.Engine.Proof.Toward.Stage
/-! # The steps of the proof on links: hosts and claims

These steps lead from the engine with two honest signers on shapes (`hostHonest`) to the engine toward a corrupt signer
(`hostFive`), over a uniform table of hidden seeds. All three hosts after the first share their code but for the honest
dealer's first answer under a name.

* In `hostThree` the dealer forms its first answer under a name as the engine does and stores what the honest signer reads of
  it. A later request under the name gets the stored answer, and the honest signer of a batch with a corrupt signer runs on the
  stored values (`ReplayHop`).
* In `hostFour` the six digests of the dealer's proof under a salt that the forger lacks are uniform draws, with no call
  (`DigestHop`).
* In `hostFive` a part under a pad that the forger lacks is a uniform draw (`PadHop`).

`LinksAgree` joins the three, and `PieceUnread` says that the hosts from `hostFive` on do not read the piece of the key that the
corrupt party lacks. -/
noncomputable section
namespace Nunatak.Engine.Links
open Classical Finset Function Common Nunatak.Protocol
open scoped ENNReal

section Dealer
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac} (A : Mat) (rq : Request) (sd : Sid) (seed : Piece → Sid → Seed F M)

/-- What the dealer's proof gives: the five levels, the six digests, the five points and the weights. -/
abbrev Proved (F : Field₂) := (Fin 5 → LevelVals F) × (Fin 6 → B64) × (Fin 5 → F.E) × (ℕ → F.E)
/-- The tables of the dealer's relations that the first signer holds, as the dealer forms them. -/
def tabOne : Tabs :=
  batchTables rq fun side k i => Adder.dealerRel₁ side.shape (localAtDealer A rq sd (seed 0) (seed 1) 0 side k i)
/-- The tables of the dealer's relations that the second signer holds, as the dealer forms them. -/
def tabTwo : Tabs :=
  batchTables rq fun side k i => Adder.dealerRel₂ side.shape (localAtDealer A rq sd (seed 0) (seed 1) 1 side k i)
/-- The tables of signer `j`'s relations that the dealer holds. -/
def tabOwn (j : Signer) : Tabs :=
  batchTables rq fun side k i => Adder.signerRel₁ side.shape j (localAtDealer A rq sd (seed 0) (seed 1) j side k i)
/-- The dealt halves of both sides. -/
def dealtPair : Halves .nonce × Halves .commit :=
  (dealtHalves A rq sd (seed 0) (seed 1) .nonce, dealtHalves A rq sd (seed 0) (seed 1) .commit)
/-- The dealer's proof as the engine runs it, with its digests called under the salt. -/
def proveCalled : Ask F M (Proved F) := do
  let t₁ := tabOne A rq sd seed; let t₂ := tabTwo A rq sd seed
  let g0 ← ask' (.digest (seed 1 sd).salt sd (.dealt (dealtPair A rq sd seed)))
  proveFS t₁.1 t₁.2.1 t₂.2.1 t₁.2.2 t₂.2.2 (seed 0 sd).proofDealer ((seed 1 sd).proofDealer 0) (seed 1 sd).salt sd g0
/-- The dealer's proof with its six digests drawn uniformly: the coins come from the digests, and the levels are those at the
points that they give. -/
def proveDrawn : Ask F M (Proved F) := do
  let t₁ := tabOne A rq sd seed; let t₂ := tabTwo A rq sd seed
  let gs ← sample (unif (Fin 6 → B64))
  let co ← coinsAt A rq sd seed gs
  pure (fun k => Check.Field.level F t₁.1 t₁.2.1 t₂.2.1 t₁.2.2 t₂.2.2 co.1 (seed 0 sd).proofDealer
    ((seed 1 sd).proofDealer 0) co.2 k, gs, co.2, co.1)
/-- The dealer's final pair of signer `j`'s proof, on the weights `w`. -/
def pairOf (j : Signer) (w : ℕ → F.E) : FinalPair F :=
  let u := tabOwn A rq sd seed j
  Check.Field.pair₁ F u.1 u.2.1 u.2.2 w ((seed (pieceOf j) sd).proof j) (points ((seed (pieceOf (1 - j)) sd).coins j))
/-- The dealer's tags on the coins of signer `j`'s proof. -/
def tagsOf (j : Signer) : Fin 5 → F.E := coinTags ((seed (pieceOf j) sd).coinKeys j) ((seed (pieceOf (1 - j)) sd).coins j)
/-- The dealer's plain part for the first signer, with its piece `key` of the key and the weights `w₂` of the second signer's
proof. -/
def plainOne (key : ModPair) (pf : Proved F) (w₂ : ℕ → F.E) : PartOne F M :=
  let tags := signingTags A rq sd (seed 0) (seed 1) 0 key
  (pf.2.1, pairOf A rq sd seed 1 w₂, tagsOf sd seed 1, fun k => encodeTag (tags.1 k), fun a => encodeAttempt (tags.2 a))
/-- The dealer's plain part for the second signer, with its piece `key` of the key and the weights `w₁` of the first signer's
proof. -/
def plainTwo (key : ModPair) (pf : Proved F) (w₁ : ℕ → F.E) : PartTwo F M :=
  let tags := signingTags A rq sd (seed 1) (seed 0) 1 key
  (dealtPair A rq sd seed, pf.1, pairOf A rq sd seed 0 w₁, tagsOf sd seed 0, fun k => encodeTag (tags.1 k),
    fun a => encodeAttempt (tags.2 a))
/-- What the host stores of the dealer's answer `out`, by which signer is corrupt. -/
def storedOf (c : Corruption) (pf : Proved F) (w₁ w₂ : ℕ → F.E) (out : Answer F M) : Stored F M :=
  let t₁ := tabOne A rq sd seed; let t₂ := tabTwo A rq sd seed
  if c.At rq.plan.roles 1 then
    ⟨rq, pf.2.1, (pf.2.2.1 4, Check.Field.pair₂ F t₂.1 t₂.2.1 t₂.2.2 pf.2.2.2 pf.1 ((seed 1 sd).proofDealer 0) pf.2.2.1),
      (pairOf A rq sd seed 0 w₁, tagsOf sd seed 0), 0, pairOf A rq sd seed 1 w₂, out⟩
  else if c.At rq.plan.roles 2 then
    ⟨rq, pf.2.1, (pf.2.2.1 4, Check.Field.pair₁ F t₁.1 t₁.2.1 t₁.2.2 pf.2.2.2 (seed 0 sd).proofDealer pf.2.2.1),
      (pairOf A rq sd seed 1 w₂, tagsOf sd seed 1), dealtHalves A rq sd (seed 0) (seed 1), pairOf A rq sd seed 0 w₁, out⟩
  else ⟨rq, pf.2.1, 0, 0, 0, 0, out⟩
/-- The rest of the dealer's answer after its proof, with the pieces `pc` of the key and the pads `p₁` and `p₂`: the weights of
the signers' proofs, the padded parts and their MACs. -/
def finish (c : Corruption) (pc : Party → ModPair) (p₁ : PartOne F M) (p₂ : PartTwo F M) (pf : Proved F) :
    Ask F M (Stored F M) := do
  let w₁ ← weightsOf ((seed 1 sd).coins 0).1
  let w₂ ← weightsOf ((seed 0 sd).coins 1).1
  let one' := (plainOne A rq sd seed (keyPieceAt pc rq.plan.roles 0) pf w₂ + p₁).restrict rq
  let two' := (plainTwo A rq sd seed (keyPieceAt pc rq.plan.roles 1) pf w₁ + p₂).restrict rq
  let m₁ ← ask' (.mac (seed 0 sd).linkMac (.one one'))
  let m₂ ← ask' (.mac (seed 1 sd).linkMac (.two two'))
  pure (storedOf A rq sd seed c pf w₁ w₂ ((one', m₁), (two', m₂)))
/-- The honest dealer's first answer under a name, from the whole seeds, with the digests drawn if `drawn` holds. -/
def firstAnswer (drawn : Prop) (c : Corruption) (pc : Party → ModPair) : Ask F M (Stored F M) := do
  let pf ← (if drawn then proveDrawn A rq sd seed else proveCalled A rq sd seed)
  finish A rq sd seed c pc (seed 0 sd).padOne
    ((seed 1 sd).padTwo (toCount rq.plan.fresh) (toCount rq.plan.attempts.length)) pf

variable {W : World} {Q : Type} {R : Q → Type} {σ : Type}
/-- The honest dealer's step, as `stageDeal` with the first answer under a name formed by `first`. -/
def dealWith (base : Ops F M W Q R σ) (first : Request → Sid → (Piece → Sid → Seed F M) → Prog Q R (Stored F M))
    (rq : Request) (t₁ t₂ : B32) (z : RState F M) (s : σ) (G : Store F M) :
    Prog Q R (Option (Answer F M) × (RState F M × σ × Store F M)) := do
  let (sd, s) ← base.sid rq (z, s)
  let (seed, z, s) ← base.seeds rq sd (z.named rq sd, s)
  if t₁ = (seed 0 sd).requestTag 0 ∧ t₂ = (seed 1 sd).requestTag 1 then
    match G sd with
    | some S => pure (some S.out, ({ z with dealt := z.dealt ++ [(rq, sd, S.out)] }, s, G))
    | none => do
      let S ← first rq sd seed
      pure (some S.out, ({ z with dealt := z.dealt ++ [(rq, sd, S.out)] }, s, update G sd (some S)))
  else pure (none, (z, s, G))
/-- The operations toward a corrupt signer, with the first answer under a name formed by `first`. -/
def opsWith (X : Plug F M Q R σ) (A : Mat) (base : Ops F M W Q R σ) (c : Corruption) (pc : Party → ModPair)
    (first : Request → Sid → (Piece → Sid → Seed F M) → Prog Q R (Stored F M)) : Ops F M W Q R (σ × Store F M) :=
  { Ops.stage X A base c pc with deal := fun rq t₁ t₂ u => dealWith base first rq t₁ t₂ u.1 u.2.1 u.2.2 }
end Dealer

section Hosts
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable [EarlyRule] (H : Bytes → Out) (E : Rho → Mat) {F : Field₂} {M : EtaMac} (Fpr : PairKey → Sid → Seed F M)
  (c : Corruption) (a : Rho × Mat) (s : Pair) (named : Party → ModPair) (keys : Party → PairKey) (κ : FieldKernel F M)
/-- The operations toward a corrupt signer over the table `Θ`, with the dealer's first answer formed from the whole seeds and
its digests drawn for the requests that `drawn` marks. -/
def opsAt (drawn : Request → Prop) (pc : Party → ModPair) (Θ : SeedTable F M) :
    Ops F M (EW H E) ((EW H E).Q ⊕ Call F M) (Two (EW H E).R (Call.Reply F M)) (EagerState F M × Store F M) :=
  opsWith (plugFive H E Fpr c a s named keys κ Θ) a.2 (baseStay H E Fpr c a s named keys κ Θ pc) c pc fun rq sd _ =>
    (plugFive H E Fpr c a s named keys κ Θ).run (firstAnswer a.2 rq sd (fetched c Fpr keys Θ rq sd) (drawn rq) c pc)
/-- **The engine with stored answers**: the dealer's first answer under a name is the engine's own, and is stored. -/
def hostThree (pc : Party → ModPair) (Θ : SeedTable F M) : (x : FCall (EW H E) F M) →
    (RState F M × EagerState F M × Store F M) × Table F M →
      PMF (FReply (EW H E) F M x × (RState F M × EagerState F M × Store F M) × Table F M) :=
  under (oracles H E) (engineWith c (opsAt H E Fpr c a s named keys κ (fun _ => False) pc Θ))
/-- **The engine with drawn digests**: as `hostThree`, with the digests of the dealer's proof drawn uniformly unless the
second signer, who holds their salt, is corrupt. -/
def hostFour (pc : Party → ModPair) (Θ : SeedTable F M) : (x : FCall (EW H E) F M) →
    (RState F M × EagerState F M × Store F M) × Table F M →
      PMF (FReply (EW H E) F M x × (RState F M × EagerState F M × Store F M) × Table F M) :=
  under (oracles H E) (engineWith c (opsAt H E Fpr c a s named keys κ (fun rq => ¬ c.At rq.plan.roles 2) pc Θ))
end Hosts

/-- **The dealer's answers may be stored and replayed.** For every table of seeds, framed kernel and pieces of the honest
dealer, the engine with two honest signers on shapes agrees on live runs with the engine with stored answers. It says nothing
of runs with a slip. -/
def ReplayHop : Prop := ∀ [EarlyRule] (H : Bytes → Out) (E : Rho → Mat) (F : Field₂) (M : EtaMac)
    (Fpr : PairKey → Sid → Seed F M) (c : Corruption) (a : Rho × Mat) (s : Pair) (named : Party → ModPair)
    (keys : Party → PairKey) (κ : FieldKernel F M), κ.Reads c → ∀ (pc : Party → ModPair) (Θ : SeedTable F M),
  SameLive (hostHonest H E Fpr c a s named keys pc κ Θ) startEager seenEager
    (hostThree H E Fpr c a s named keys κ pc Θ) startStage seenStage

/-- **The digests under a hidden salt are uniform draws.** For every table of seeds, kernel and pieces of the honest dealer,
the engine with stored answers agrees on live runs with the engine with drawn digests. It says nothing of runs with a slip. -/
def DigestHop : Prop := ∀ [EarlyRule] (H : Bytes → Out) (E : Rho → Mat) (F : Field₂) (M : EtaMac)
    (Fpr : PairKey → Sid → Seed F M) (c : Corruption) (a : Rho × Mat) (s : Pair) (named : Party → ModPair)
    (keys : Party → PairKey) (κ : FieldKernel F M) (pc : Party → ModPair) (Θ : SeedTable F M),
  SameLive (hostThree H E Fpr c a s named keys κ pc Θ) startStage seenStage
    (hostFour H E Fpr c a s named keys κ pc Θ) startStage seenStage

/-- **A part under a hidden pad is a uniform draw.** For every framed kernel and pieces of the honest dealer, the engine with
drawn digests agrees with the engine toward a corrupt signer, in the mean over a uniform table of seeds. -/
def PadHop : Prop := ∀ [EarlyRule] (H : Bytes → Out) (E : Rho → Mat) (F : Field₂) (M : EtaMac)
    (Fpr : PairKey → Sid → Seed F M) (c : Corruption) (a : Rho × Mat) (s : Pair) (named : Party → ModPair)
    (keys : Party → PairKey) (κ : FieldKernel F M), κ.Reads c → ∀ pc : Party → ModPair,
  SameMix (hostFour H E Fpr c a s named keys κ pc) startStage seenStage
    (hostFive H E Fpr c a s named keys κ pc) startStage seenStage

/-- **The steps on links, joined.** For every framed kernel and pieces of the honest dealer, the engine with two honest signers
on shapes agrees on live runs with the engine toward a corrupt signer, in the mean over a uniform table of seeds. It says
nothing of runs with a slip. -/
def LinksAgree : Prop := ∀ [EarlyRule] (H : Bytes → Out) (E : Rho → Mat) (F : Field₂) (M : EtaMac)
    (Fpr : PairKey → Sid → Seed F M) (c : Corruption) (a : Rho × Mat) (s : Pair) (named : Party → ModPair)
    (keys : Party → PairKey) (κ : FieldKernel F M), κ.Reads c → ∀ pc : Party → ModPair,
  SameMix (hostHonest H E Fpr c a s named keys pc κ) startEager seenEager
    (hostFive H E Fpr c a s named keys κ pc) startStage seenStage

/-- **The piece of the key that the corrupt party lacks is not read.** For all plug-ins, the engine toward a corrupt signer
is the same for two lists of pieces of the honest dealer that agree off the party `c.party`. -/
def PieceUnread : Prop := ∀ [EarlyRule] (H : Bytes → Out) (E : Rho → Mat) (F : Field₂) (M : EtaMac)
    (Fpr : PairKey → Sid → Seed F M) (c : Corruption) (a : Rho × Mat) (s : Pair) (named : Party → ModPair)
    (keys : Party → PairKey) (κ : FieldKernel F M) (Θ : SeedTable F M) (pc pc' : Party → ModPair),
    (∀ p, p ≠ c.party → pc p = pc' p) →
    ∀ X : Plug F M ((EW H E).Q ⊕ Call F M) (Two (EW H E).R (Call.Reply F M)) (EagerState F M),
  hostStage H E c a pc (baseStay H E Fpr c a s named keys κ Θ pc) X =
    hostStage H E c a pc' (baseStay H E Fpr c a s named keys κ Θ pc') X
end Nunatak.Engine.Links
