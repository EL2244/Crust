import Nunatak.Engine.Statement.Labels
/-! # What a batch reads of its seeds

Under the roles and counts of one request, the parties read the halves of seed `A` at the slots that have a plane, the masks of
seed `B`, the pad of seed `A` for `E₁` and the pad of seed `B` for the plan's counts at the places that travel. At the
names of old nonces they read the pieces of nonces alone. So seeds that agree on these values give the same messages, tests
and records. -/
noncomputable section
namespace Nunatak.Engine.Labels
open Classical Finset Function Common Nunatak.Protocol
open Nunatak.Adder (Bit Local bit Shape Slot carryAt maskAt prodAt)

/-! ## One coordinate of the adder -/
section Adder
variable {S : Shape}
/-- Two seeds of a coordinate agree on the masks of the binary steps. -/
def MaskEq (S : Shape) (f f' : Slot S.n → Bit) : Prop := ∀ i, S.w ≤ i → i < S.b → maskAt f i = maskAt f' i
/-- Two seeds of a coordinate agree on each slot that the adder reads. -/
structure HalfEq (S : Shape) (f f' : Slot S.n → Bit) : Prop where
  carry : carryAt f = carryAt f'
  first : ∀ j, f (.first j) = f' (.first j)
  mask : MaskEq S f f'
  prod : ∀ i, S.w ≤ i → i < S.b → prodAt f i = prodAt f' i
/-- Two local values agree on all that the adder reads. -/
structure LocalEq (S : Shape) (L L' : Local S.n) : Prop where
  own : L.own = L'.own
  one : L.one = L'.one
  half : HalfEq S L.half L'.half
theorem dealt_eq {sA sA' sB sB' : Slot S.n → Bit} (hA : HalfEq S sA sA') (hB : MaskEq S sB sB') (iA iB : ℕ) :
    Engine.Adder.dealt S iA iB sA sB = Engine.Adder.dealt S iA iB sA' sB' := by
  funext l
  unfold Engine.Adder.dealt
  split_ifs with d
  · cases l with
    | carry i =>
      have := congrFun hA.carry i
      simp only [carryAt, dif_pos (And.intro (show 0 < i.val from d) i.isLt)] at this
      exact congrArg _ this
    | first j => exact congrArg _ (hA.first j)
    | mask i => exact d.elim
    | prod i =>
      have := hA.prod i d.1 d.2
      simp only [prodAt, dif_pos i.isLt] at this
      simp only [Nunatak.Adder.dealtValue, hA.mask i d.1 d.2, hB i d.1 d.2]
      exact congrArg _ this
  · rfl
theorem local₁_eq {sA sA' : Slot S.n → Bit} (hA : HalfEq S sA sA') (i : ℕ) :
    LocalEq S (Engine.Adder.local₁ i sA) (Engine.Adder.local₁ i sA') := ⟨rfl, rfl, hA⟩
theorem local₂_eq {sB sB' : Slot S.n → Bit} (hB : MaskEq S sB sB') (i : ℕ) (d : Slot S.n → Bit) :
    LocalEq S (Engine.Adder.local₂ i sB d) (Engine.Adder.local₂ i sB' d) :=
  ⟨rfl, rfl, rfl, fun _ => rfl, hB, fun _ _ _ => rfl⟩
namespace LocalEq
variable {L L' : Local S.n} (h : LocalEq S L L')
include h
theorem a : L.a = L'.a := funext fun i => by simp only [Local.a, h.own, h.half.carry]
theorem firstDigit (r : ℕ → Bit) (w : ℕ) : L.firstDigit r w = L'.firstDigit r w := by
  simp only [Local.firstDigit, h.a, h.half.first]
theorem shareAt (r e : ℕ → Bit) (p : ℕ) : shareAt S L r e p = shareAt S L' r e p := by
  induction p with
  | zero => exact h.firstDigit _ _
  | succ p ih =>
    simp only [Engine.shareAt]
    split_ifs with c c'
    · exact h.firstDigit _ _
    · simp only [Local.step, h.a, h.one, h.half.mask p (by omega) c', h.half.prod p (by omega) c']
    · simp only [Local.topCarry, h.one, ih]
theorem halfAt (r e : ℕ → Bit) (p : ℕ) : halfAt S L r e p = halfAt S L' r e p := by
  simp only [Engine.halfAt, Local.sends, h.shareAt]
  split_ifs with c c'
  · rw [h.half.mask p c.1 c.2]
  · simp only [Local.top, h.a, h.one]
  · rfl
theorem triples : Engine.Adder.firstTriples L S.w ++ Engine.Adder.stepTriples S L =
    Engine.Adder.firstTriples L' S.w ++ Engine.Adder.stepTriples S L' := by
  congr 1
  · simp only [Engine.Adder.firstTriples, h.a, h.half.first]
  · refine List.map_congr_left fun j hj => ?_
    have := List.mem_range.1 hj
    rw [h.a, h.half.mask _ (by omega) (by omega), h.half.prod _ (by omega) (by omega)]
theorem dealerRel₁ : Engine.Adder.dealerRel₁ S L = Engine.Adder.dealerRel₁ S L' := by
  have : Engine.Adder.carryRel₁ L = Engine.Adder.carryRel₁ L' := funext fun i => by
    simp only [Engine.Adder.carryRel₁, h.own, h.half.carry]
  rw [Engine.Adder.dealerRel₁, Engine.Adder.dealerRel₁, this, h.triples]
theorem dealerRel₂ : Engine.Adder.dealerRel₂ S L = Engine.Adder.dealerRel₂ S L' := by
  have : Engine.Adder.carryRel₂ L = Engine.Adder.carryRel₂ L' := funext fun i => by
    simp only [Engine.Adder.carryRel₂, h.own, h.half.carry]
  rw [Engine.Adder.dealerRel₂, Engine.Adder.dealerRel₂, this, h.triples]
theorem signerRel₁ (hS : S.w < S.b) (ε : Fin 2) : Engine.Adder.signerRel₁ S ε L = Engine.Adder.signerRel₁ S ε L' := by
  simp only [Engine.Adder.signerRel₁, Engine.Adder.firstHalves, h.a, h.half.first, h.half.mask _ le_rfl hS,
    h.half.mask (S.b - 1) (by omega) (by omega), h.half.prod (S.b - 1) (by omega) (by omega)]
  congr 2
  refine List.map_congr_left fun j hj => ?_
  have := List.mem_range.1 hj
  rw [h.half.mask (S.w + j) (by omega) (by omega), h.half.prod _ (by omega) (by omega),
    h.half.mask (S.w + j + 1) (by omega) (by omega)]
end LocalEq
theorem shape_lt (s : Side) : s.shape.w < s.shape.b := by cases s <;> decide
end Adder

/-! ## Seeds that agree -/
variable {F : Field₂} {M : EtaMac}
/-- Two seeds agree on the fields that every role reads in one way. -/
structure Plain (v v' : Seed F M) : Prop where
  nonce : v.nonce = v'.nonce
  attempt : v.attempt = v'.attempt
  eta : v.eta = v'.eta
  salt : v.salt = v'.salt
  proofDealer : v.proofDealer = v'.proofDealer
  coins : v.coins = v'.coins
  proof : v.proof = v'.proof
  coinKeys : v.coinKeys = v'.coinKeys
  linkMac : v.linkMac = v'.linkMac
  requestTag : v.requestTag = v'.requestTag
  exchangeMac : v.exchangeMac = v'.exchangeMac
  onlineMac : v.onlineMac = v'.onlineMac
  batchKey : v.batchKey = v'.batchKey
  attemptKey : v.attemptKey = v'.attemptKey
/-- The pad of the part for `E₂` at the counts of a request. -/
abbrev padFor (v : Seed F M) (rq : Request) : PartTwo F M := v.padTwo (toCount rq.plan.fresh) (toCount rq.plan.attempts.length)
/-- Two seeds agree on all that a batch of the request reads of the seed of piece `K`. -/
structure Alike (K : Piece) (rq : Request) (v v' : Seed F M) : Prop extends Plain v v' where
  halves : K = 0 → ∀ s k c, HalfEq s.shape (v.halves s k c) (v'.halves s k c)
  halvesB : K = 1 → ∀ s k c, MaskEq s.shape (v.halvesB s k c) (v'.halvesB s k c)
  padOne : K = 0 → v.padOne = v'.padOne
  padTwo : K = 1 → (padFor v rq).restrict rq = (padFor v' rq).restrict rq
theorem Alike.refl (K : Piece) (rq : Request) (v : Seed F M) : Alike K rq v v :=
  ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, fun _ _ _ _ => ⟨rfl, fun _ => rfl, fun _ _ _ => rfl,
    fun _ _ _ => rfl⟩, fun _ _ _ _ _ _ _ => rfl, fun _ => rfl, fun _ => rfl⟩
/-- Two families of seeds by name agree on all that the batch `sd` of the request reads of piece `K`. -/
structure AlikeAt (K : Piece) (rq : Request) (sd : Sid) (g g' : Sid → Seed F M) : Prop extends Alike K rq (g sd) (g' sd) where
  old : ∀ s, (g s).nonce = (g' s).nonce
theorem restrict_add (rq : Request) (x y : PartTwo F M) : (x + y).restrict rq = x.restrict rq + y.restrict rq := by
  unfold PartTwo.restrict
  ext : 1
  · ext k c l <;> simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply] <;> split_ifs <;> simp
  ext : 1
  · ext i v; simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; split_ifs <;> simp
  ext : 1
  · rfl
  ext : 1
  · rfl
  ext : 1
  · rfl
  · funext a; simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; split_ifs <;> simp
theorem restrict_sub (rq : Request) (x y : PartTwo F M) : (x - y).restrict rq = x.restrict rq - y.restrict rq := by
  rw [eq_sub_iff_add_eq, ← restrict_add, sub_add_cancel]

section Dealer
variable {rq : Request} {sd : Sid} {K : Piece} {g g' gA gA' gB gB' : Sid → Seed F M}
theorem AlikeAt.noncePiece (h : AlikeAt K rq sd g g') (p : Plan) (j : ℕ) : noncePiece g sd p j = noncePiece g' sd p j := by
  unfold Engine.noncePiece; split <;> simp only [h.old]
theorem coord_eq (hA : AlikeAt 0 rq sd gA gA') (hB : AlikeAt 1 rq sd gB gB') (A : Mat) (s : Side) (k : Fin cap) (i : Fin s.coords) :
    (dealerCoord A rq sd gA gB s k i).1 = (dealerCoord A rq sd gA' gB' s k i).1 ∧
    (dealerCoord A rq sd gA gB s k i).2.1 = (dealerCoord A rq sd gA' gB' s k i).2.1 ∧
    HalfEq s.shape (dealerCoord A rq sd gA gB s k i).2.2.1 (dealerCoord A rq sd gA' gB' s k i).2.2.1 ∧
    MaskEq s.shape (dealerCoord A rq sd gA gB s k i).2.2.2 (dealerCoord A rq sd gA' gB' s k i).2.2.2 := by
  cases s
  · exact ⟨by simp only [dealerCoord, hA.old], by simp only [dealerCoord, hB.old], hA.halves rfl _ _ _, hB.halvesB rfl _ _ _⟩
  · exact ⟨by simp only [dealerCoord, hA.noncePiece, hA.attempt, hA.eta], by simp only [dealerCoord, hB.noncePiece, hB.attempt, hB.eta],
      hA.halves rfl _ _ _, hB.halvesB rfl _ _ _⟩
theorem dealtHalves_eq (hA : AlikeAt 0 rq sd gA gA') (hB : AlikeAt 1 rq sd gB gB') (A : Mat) :
    dealtHalves A rq sd gA gB = dealtHalves A rq sd gA' gB' := by
  funext s k i
  obtain ⟨h1, h2, h3, h4⟩ := coord_eq hA hB A s k i
  simp only [dealtHalves, dealtOf, h1, h2, dealt_eq h3 h4]
theorem localAtDealer_eq (hA : AlikeAt 0 rq sd gA gA') (hB : AlikeAt 1 rq sd gB gB') (A : Mat) (j : Signer) (s : Side)
    (k : Fin cap) (i : Fin s.coords) : LocalEq s.shape (localAtDealer A rq sd gA gB j s k i) (localAtDealer A rq sd gA' gB' j s k i) := by
  obtain ⟨h1, h2, h3, h4⟩ := coord_eq hA hB A s k i
  unfold localAtDealer localOf dealtOf
  by_cases c : j = 0
  · simp only [if_pos c, h1]; exact local₁_eq h3 _
  · simp only [if_neg c, h1, h2, dealt_eq h3 h4]; exact local₂_eq h4 _ _
theorem signingTags_eq {K' : Piece} (h : AlikeAt K rq sd gA gA') (h' : AlikeAt K' rq sd gB gB') (A : Mat) (J : Piece) (key : ModPair) :
    signingTags A rq sd gA gB J key = signingTags A rq sd gA' gB' J key := by
  simp only [signingTags, h.noncePiece, h.attempt, h.eta, h'.batchKey, h'.attemptKey]
theorem dealer_eq (hA : AlikeAt 0 rq sd gA gA') (hB : AlikeAt 1 rq sd gB gB') (A : Mat) (kA kB : ModPair) :
    dealer A rq sd gA gB kA kB = dealer A rq sd gA' gB' kA kB := by
  have p : ∀ x : PartTwo F M, (x + padFor (gB sd) rq).restrict rq = (x + padFor (gB' sd) rq).restrict rq := fun x => by
    rw [restrict_add, restrict_add, hB.padTwo rfl]
  have own : ∀ j, (batchTables rq fun s k i => Engine.Adder.signerRel₁ s.shape j (localAtDealer A rq sd gA gB j s k i)) =
      batchTables rq fun s k i => Engine.Adder.signerRel₁ s.shape j (localAtDealer A rq sd gA' gB' j s k i) := fun j => by
    simp only [(localAtDealer_eq hA hB A _ _ _ _).signerRel₁ (shape_lt _)]
  simp only [dealer, (localAtDealer_eq hA hB A _ _ _ _).dealerRel₁, (localAtDealer_eq hA hB A _ _ _ _).dealerRel₂]
  rw [dealtHalves_eq hA hB, own 0, own 1, signingTags_eq hA hB, signingTags_eq hB hA, hA.padOne rfl,
    hA.proofDealer, hB.proofDealer, hB.salt, hA.coins, hB.coins, hA.proof, hB.proof, hA.coinKeys, hB.coinKeys, hA.linkMac, hB.linkMac]
  refine congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext fun _ =>
    congrArg _ (funext fun _ => ?_)))))
  rw [p]
end Dealer

/-! ## The signers -/
section Signer
theorem piece_cases (K : Piece) : K = 0 ∨ K = 1 ∨ K = 2 := by fin_cases K <;> simp
theorem signer_cases (i : Signer) : i = 0 ∨ i = 1 := by fin_cases i <;> simp
/-- The inputs of a run with other seeds. -/
def swap (I : Inputs F M) (D C : Sid → Seed F M) : Inputs F M := { I with seedD := D, seedC := C }
variable {I : Inputs F M} {D C : Sid → Seed F M}
/-- The other seeds agree with those of the run on all that it reads. -/
structure Swaps (I : Inputs F M) (D C : Sid → Seed F M) : Prop where
  own : AlikeAt (pieceOf I.me) I.rq I.sid D I.seedD
  common : AlikeAt 2 I.rq I.sid C I.seedC
theorem swap_A : (swap I D C).A = I.A := rfl
theorem swap_rq : (swap I D C).rq = I.rq := rfl
theorem swap_sid : (swap I D C).sid = I.sid := rfl
theorem swap_me : (swap I D C).me = I.me := rfl
theorem swap_seedD : (swap I D C).seedD = D := rfl
theorem swap_seedC : (swap I D C).seedC = C := rfl
theorem swap_other : (swap I D C).other = I.other := rfl
theorem swap_nonceOpenings : (swap I D C).nonceOpenings = I.nonceOpenings := rfl
theorem swap_total : (swap I D C).total = I.total := rfl
theorem swap_openedOn : (swap I D C).openedOn = I.openedOn := rfl
theorem swap_gAt : (swap I D C).gAt = I.gAt := rfl
theorem swap_gFresh : (swap I D C).gFresh = I.gFresh := rfl
theorem swap_w1Hat : (swap I D C).w1Hat = I.w1Hat := rfl
theorem swap_sentOn : (swap I D C).sentOn = I.sentOn := rfl
theorem swap_dealerCoins : (swap I D C).dealerCoins = I.dealerCoins := rfl
theorem swap_transcript : (swap I D C).transcript = I.transcript := rfl
namespace Swaps
variable (h : Swaps I D C)
include h
theorem indices : (swap I D C).indices = I.indices := by
  funext st s k c
  cases s <;> simp only [Inputs.indices, swap_A, swap_rq, swap_sid, swap_me, swap_seedD, swap_seedC, swap_gAt, h.own.old,
    h.common.old, h.own.noncePiece, h.common.noncePiece, h.own.attempt, h.common.attempt, h.own.eta]
theorem loc (P : Part F M) (st : RunState F M) (s : Side) (k : Fin cap) (c : Fin s.coords) :
    LocalEq s.shape ((swap I D C).loc P st s k c) (I.loc P st s k c) := by
  unfold Inputs.loc localOf
  rw [h.indices, swap_me, swap_seedD, swap_sid]
  by_cases e : I.me = 0
  · simp only [if_pos e]; exact local₁_eq (h.own.halves (by rw [e]; rfl) _ _ _) _
  · have e' : I.me = 1 := (signer_cases _).resolve_left e
    simp only [if_neg e]; exact local₂_eq (h.own.halvesB (by rw [e']; rfl) _ _ _) _ _
theorem myHalf : (swap I D C).myHalf = I.myHalf := by
  funext P st o k c
  simp only [Inputs.myHalf, swap_rq, swap_nonceOpenings, swap_openedOn, h.indices, (h.loc _ _ _ _ _).halfAt]
  rfl
theorem dealerTables : (swap I D C).dealerTables = I.dealerTables := by
  funext P st
  simp only [Inputs.dealerTables, swap_rq, swap_me, (h.loc _ _ _ _ _).dealerRel₁, (h.loc _ _ _ _ _).dealerRel₂]
theorem secondTables : (swap I D C).secondTables = I.secondTables := by
  funext st j
  simp only [Inputs.secondTables, swap_rq, swap_me, swap_openedOn, swap_sentOn, h.indices]
  rfl
theorem firstTables : (swap I D C).firstTables = I.firstTables := by
  funext P st
  simp only [Inputs.firstTables, swap_rq, swap_me, (h.loc _ _ _ _ _).signerRel₁ (shape_lt _)]
theorem digests : (swap I D C).digests = I.digests := by
  funext P
  cases P
  · rfl
  · simp only [Inputs.digests, swap_sid, swap_seedD]
    rw [h.own.salt]
theorem firstPart : (swap I D C).firstPart = I.firstPart := by
  funext P st
  cases P <;> simp only [Inputs.firstPart, swap_sid, swap_seedD, swap_dealerCoins, h.digests, h.dealerTables, h.own.proofDealer]
theorem myLevel : (swap I D C).myLevel = I.myLevel := by
  funext P st i
  simp only [Inputs.myLevel, swap_sid, swap_me, swap_seedD, swap_seedC, h.firstTables, h.secondTables, h.own.proof, h.common.proof]
theorem otherPasses : (swap I D C).otherPasses = I.otherPasses := by
  funext P st lv
  simp only [Inputs.otherPasses, swap_sid, swap_other, swap_seedD, swap_seedC, h.secondTables, h.own.coins, h.common.proof]
theorem accepts : (swap I D C).accepts = I.accepts := by
  funext P st b
  simp only [Inputs.accepts, swap_sid, swap_me, swap_other, swap_total, swap_transcript, swap_seedD, swap_seedC, h.digests,
    h.firstPart, h.otherPasses, h.own.coinKeys]
  rw [h.common.exchangeMac]
  rfl
theorem nextBody : (swap I D C).nextBody = I.nextBody := by
  funext P st
  unfold Inputs.nextBody
  rw [h.digests, h.firstPart, h.myHalf, h.myLevel, swap_total, swap_other, swap_transcript, swap_me, swap_seedD, swap_seedC,
    swap_sid, h.own.coins, h.common.exchangeMac]
theorem send : (swap I D C).send = I.send := by
  funext P st
  simp only [Inputs.send, h.nextBody]
theorem take : (swap I D C).take = I.take := by
  funext P st b
  simp only [Inputs.take, h.accepts, h.send]
end Swaps
end Signer

/-! ## The engine -/
section Engine
variable {rq : Request} {sd : Sid} {seed seed' : Piece → Sid → Seed F M}
/-- Two families of seeds of the three pieces agree on all that the batch `sd` of the request reads. -/
def Agree (rq : Request) (sd : Sid) (seed seed' : Piece → Sid → Seed F M) : Prop := ∀ K, AlikeAt K rq sd (seed K) (seed' K)
theorem inputs_swap (A : Mat) (r : Run F M) : Run.inputs F M A r rq sd seed =
    swap (Run.inputs F M A r rq sd seed') (seed (pieceOf r.me)) (seed 2) := rfl
namespace Agree
variable (h : Agree rq sd seed seed')
include h
theorem swaps (A : Mat) (r : Run F M) : Swaps (Run.inputs F M A r rq sd seed') (seed (pieceOf r.me)) (seed 2) := ⟨h _, h _⟩
theorem take (A : Mat) (r : Run F M) : (Run.inputs F M A r rq sd seed).take = (Run.inputs F M A r rq sd seed').take :=
  (h.swaps A r).take
theorem send (A : Mat) (r : Run F M) : (Run.inputs F M A r rq sd seed).send = (Run.inputs F M A r rq sd seed').send :=
  (h.swaps A r).send
theorem digests (A : Mat) (r : Run F M) : (Run.inputs F M A r rq sd seed).digests = (Run.inputs F M A r rq sd seed').digests :=
  (h.swaps A r).digests
theorem dealerTables (A : Mat) (r : Run F M) :
    (Run.inputs F M A r rq sd seed).dealerTables = (Run.inputs F M A r rq sd seed').dealerTables := (h.swaps A r).dealerTables
theorem secondTables (A : Mat) (r : Run F M) :
    (Run.inputs F M A r rq sd seed).secondTables = (Run.inputs F M A r rq sd seed').secondTables := (h.swaps A r).secondTables
theorem falseDealerAt (c : Corruption) (A : Mat) (z : RState F M) (r : Run F M) (P : Part F M) :
    falseDealerAt c A z seed rq sd r P = falseDealerAt c A z seed' rq sd r P := by
  simp only [Engine.falseDealerAt, h.dealerTables]
theorem falseSignerAt (c : Corruption) (A : Mat) (r : Run F M) :
    falseSignerAt c A seed rq sd r = falseSignerAt c A seed' rq sd r := by
  have e : (Run.inputs F M A r rq sd seed).other = (Run.inputs F M A r rq sd seed').other := rfl
  simp only [Engine.falseSignerAt, h.secondTables, e, (localAtDealer_eq (h 0) (h 1) A _ _ _ _).signerRel₁ (shape_lt _)]
theorem known (z : RState F M) (c : Corruption) : z.known c rq sd seed = z.known c rq sd seed' := by
  simp only [RState.known, keysOf, (h _).linkMac, (h _).salt, (h _).exchangeMac]
theorem records (c : Corruption) (a : Rho × Mat) (piece : Party → ModPair) (z : RState F M) (st : Protocol.State M) :
    records c a piece seed rq sd z st = records c a piece seed' rq sd z st := by
  have e : ∀ r, (Run.inputs F M a.2 r rq sd seed).gFresh = (Run.inputs F M a.2 r rq sd seed').gFresh := fun _ => rfl
  have e' : ∀ r, (Run.inputs F M a.2 r rq sd seed).w1Hat = (Run.inputs F M a.2 r rq sd seed').w1Hat := fun _ => rfl
  simp only [Engine.records, e, e', (h _).old, (h _).attempt, (h _).eta, (h _).batchKey, (h _).attemptKey]
end Agree
end Engine
end Nunatak.Engine.Labels
