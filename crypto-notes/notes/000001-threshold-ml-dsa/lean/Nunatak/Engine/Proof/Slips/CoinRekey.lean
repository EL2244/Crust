import Nunatak.Engine.Proof.Slips.CoinShift
/-! # What does not read the keys of the tags on coins

The keys of the tags on coins are read in two places alone: the dealer's tags on the true coins, and a signer's test of the tag
on a coin that it takes. Every other value of a batch is the same under other keys. -/
noncomputable section
namespace Nunatak.Engine.Coin
open Classical Function Common Nunatak.Protocol
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac}

/-- A signer's inputs with other keys of the tags on coins in its two seeds. -/
def rekeyIn (I : Inputs F M) (κ κ' : Sid → Signer → CoinKeys F) : Inputs F M :=
  { I with seedD := fun s => rekey (I.seedD s) (κ s), seedC := fun s => rekey (I.seedC s) (κ' s) }
theorem inputs_rekey (A : Mat) (r : Run F M) (rq : Request) (sd : Sid) (seed : Piece → Sid → Seed F M)
    (κ : Piece → Sid → Signer → CoinKeys F) :
    Run.inputs F M A r rq sd (rekeyAll seed κ) = rekeyIn (Run.inputs F M A r rq sd seed) (κ (pieceOf r.me)) (κ 2) := rfl

section Inputs
variable (I : Inputs F M) (κ κ' : Sid → Signer → CoinKeys F) (P : Part F M) (st : RunState F M)
theorem noncePiece_rekey (seed : Sid → Seed F M) (s : Sid) (p : Plan) (j : ℕ) :
    noncePiece (fun s => rekey (seed s) (κ s)) s p j = noncePiece seed s p j := by
  unfold noncePiece; cases p.oldAt j <;> rfl
theorem padOne_rekey (s : Sid) : ((rekeyIn I κ κ').seedD s).padOne = (I.seedD s).padOne := rfl
theorem padTwo_rekey (s : Sid) : ((rekeyIn I κ κ').seedD s).padTwo = (I.seedD s).padTwo := rfl
theorem linkMac_rekey (s : Sid) : ((rekeyIn I κ κ').seedD s).linkMac = (I.seedD s).linkMac := rfl
theorem seen_rekey (z : RState F M) (c : Corruption) (rq : Request) : z.seen c rq (rekeyIn I κ κ') = z.seen c rq I := rfl
theorem gFresh_rekey : (rekeyIn I κ κ').gFresh st = I.gFresh st := rfl
theorem w1Hat_rekey : (rekeyIn I κ κ').w1Hat st = I.w1Hat st := rfl
theorem indices_rekey : (rekeyIn I κ κ').indices st = I.indices st := by
  funext s k c
  cases s
  · rfl
  · simp only [Inputs.indices, rekeyIn, noncePiece_rekey]; rfl
theorem loc_rekey : (rekeyIn I κ κ').loc P st = I.loc P st := by
  funext s k c
  unfold Inputs.loc
  rw [indices_rekey]; rfl
theorem myHalf_rekey : (rekeyIn I κ κ').myHalf P = I.myHalf P := by
  funext st o k c
  unfold Inputs.myHalf
  rw [indices_rekey, loc_rekey]; rfl
theorem dealerTables_rekey : (rekeyIn I κ κ').dealerTables P st = I.dealerTables P st := by
  unfold Inputs.dealerTables
  rw [loc_rekey]; rfl
theorem secondTables_rekey : (rekeyIn I κ κ').secondTables st = I.secondTables st := by
  funext j
  unfold Inputs.secondTables
  rw [indices_rekey]; rfl
theorem firstTables_rekey : (rekeyIn I κ κ').firstTables P st = I.firstTables P st := by
  unfold Inputs.firstTables
  rw [loc_rekey]; rfl
theorem digests_rekey : (rekeyIn I κ κ').digests P = I.digests P := by
  cases P <;> rfl
theorem firstPart_rekey : (rekeyIn I κ κ').firstPart P st = I.firstPart P st := by
  unfold Inputs.firstPart
  rw [digests_rekey, dealerTables_rekey]; rfl
theorem myLevel_rekey : (rekeyIn I κ κ').myLevel P = I.myLevel P := by
  funext st i
  unfold Inputs.myLevel
  rw [firstTables_rekey, secondTables_rekey]; rfl
theorem otherPasses_rekey : (rekeyIn I κ κ').otherPasses P st = I.otherPasses P st := by
  funext lv
  unfold Inputs.otherPasses
  rw [secondTables_rekey]; rfl
theorem nextBody_rekey : (rekeyIn I κ κ').nextBody P = I.nextBody P := by
  funext st
  unfold Inputs.nextBody
  rw [digests_rekey, myHalf_rekey, firstPart_rekey, myLevel_rekey]; rfl
theorem send_rekey : (rekeyIn I κ κ').send P = I.send P := by
  funext st
  unfold Inputs.send
  rw [nextBody_rekey]
/-- The place of the next coin that a signer takes. -/
abbrev nextPlace (st : RunState F M) : Fin 5 := ⟨(Inputs.coinsIn st).length % 5, Nat.mod_lt _ (by norm_num)⟩
/-- The tag on the coin of a body holds under the keys. -/
def TagHolds (κ : CoinKeys F) (k : Fin 5) (x : F.E × F.E) : Prop := x.2 = κ.1 * x.1 + κ.2 k
theorem accepts_rekey (b : Body F)
    (h : ∀ x ∈ b.coin, TagHolds (κ I.sid I.me) (nextPlace st) x ↔ TagHolds ((I.seedD I.sid).coinKeys I.me) (nextPlace st) x) :
    (rekeyIn I κ κ').accepts P st b = I.accepts P st b := by
  unfold Inputs.accepts
  rw [digests_rekey, firstPart_rekey, otherPasses_rekey]
  obtain ⟨first, halves, coin, level, fin⟩ := b
  cases coin with
  | none => rfl
  | some x =>
    have e := propext (h x rfl)
    obtain ⟨x, tag⟩ := x
    unfold TagHolds at e
    dsimp only [rekeyIn, rekey] at e ⊢
    rw [e]
    rfl
theorem take_rekey (b : Body F)
    (h : ∀ x ∈ b.coin, TagHolds (κ I.sid I.me) (nextPlace st) x ↔ TagHolds ((I.seedD I.sid).coinKeys I.me) (nextPlace st) x) :
    (rekeyIn I κ κ').take P st b = I.take P st b := by
  unfold Inputs.take
  rw [accepts_rekey I κ κ' P st b h, send_rekey]
end Inputs

section Dealer
variable (A : Mat) (rq : Request) (sd : Sid) (sA sB : Sid → Seed F M) (κ κ' : Sid → Signer → CoinKeys F)
theorem dealerCoord_rekey :
    dealerCoord A rq sd (fun s => rekey (sA s) (κ s)) (fun s => rekey (sB s) (κ' s)) = dealerCoord A rq sd sA sB := by
  funext side k i
  cases side
  · rfl
  · simp only [dealerCoord, noncePiece_rekey]; rfl
theorem localAtDealer_rekey :
    localAtDealer A rq sd (fun s => rekey (sA s) (κ s)) (fun s => rekey (sB s) (κ' s)) = localAtDealer A rq sd sA sB := by
  funext j side k i
  unfold localAtDealer
  rw [dealerCoord_rekey]
theorem dealtHalves_rekey :
    dealtHalves A rq sd (fun s => rekey (sA s) (κ s)) (fun s => rekey (sB s) (κ' s)) = dealtHalves A rq sd sA sB := by
  funext side k i
  unfold dealtHalves
  rw [dealerCoord_rekey]
theorem signingTags_rekey :
    signingTags A rq sd (fun s => rekey (sA s) (κ s)) (fun s => rekey (sB s) (κ' s)) = signingTags A rq sd sA sB := by
  funext K key
  simp only [signingTags, noncePiece_rekey]; rfl
theorem dealer_rekey (keyA keyB : ModPair)
    (hA : coinTags (κ sd 0) ((sB sd).coins 0) = coinTags ((sA sd).coinKeys 0) ((sB sd).coins 0))
    (hB : coinTags (κ' sd 1) ((sA sd).coins 1) = coinTags ((sB sd).coinKeys 1) ((sA sd).coins 1)) :
    dealer A rq sd (fun s => rekey (sA s) (κ s)) (fun s => rekey (sB s) (κ' s)) keyA keyB = dealer A rq sd sA sB keyA keyB := by
  unfold dealer
  rw [dealtHalves_rekey, localAtDealer_rekey, signingTags_rekey A rq sd sA sB, signingTags_rekey A rq sd sB sA]
  dsimp only [rekey]
  rw [hA, hB]
end Dealer

section Records
variable (c : Corruption) (A : Mat) (z : RState F M) (seed : Piece → Sid → Seed F M) (κ : Piece → Sid → Signer → CoinKeys F)
  (rq : Request) (sd : Sid)
theorem falseDealerAt_rekey (r : Run F M) (P : Part F M) :
    falseDealerAt c A z (rekeyAll seed κ) rq sd r P = falseDealerAt c A z seed rq sd r P := by
  unfold falseDealerAt
  simp only [inputs_rekey, dealerTables_rekey]
theorem falseSignerAt_rekey (r : Run F M) : falseSignerAt c A (rekeyAll seed κ) rq sd r = falseSignerAt c A seed rq sd r := by
  unfold falseSignerAt
  simp only [inputs_rekey, secondTables_rekey]
  have := localAtDealer_rekey A rq sd (seed 0) (seed 1) (κ 0) (κ 1)
  unfold rekeyAll
  rw [this]; rfl
theorem known_rekey : z.known c rq sd (rekeyAll seed κ) = z.known c rq sd seed := rfl
theorem records_rekey (a : Rho × Mat) (piece : Party → ModPair) (st : Protocol.State M) :
    records c a piece (rekeyAll seed κ) rq sd z st = records c a piece seed rq sd z st := by
  unfold records
  dsimp only
  split
  · rfl
  · rfl
end Records
end Nunatak.Engine.Coin
