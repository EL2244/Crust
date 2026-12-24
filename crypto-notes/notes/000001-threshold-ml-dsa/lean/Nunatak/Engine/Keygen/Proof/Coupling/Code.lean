import Nunatak.Engine.Keygen.Proof.Games
/-! # An honest party from round 2 on, with its keys named

The code of `Statement.Party` from the dealing on, written over the values of the records without their keys (`Plain`):
each call under a key names the pair and the label of the key in place of its value. A host then answers a call under a key of
the honest pair from a table of its own, and any other call from the oracles under the key's value. -/
noncomputable section
namespace Nunatak.Engine.Keygen.Couple
open Classical Finset Function Common Nunatak.Protocol

variable {G : FieldQ} {κ : Kem}

/-- The labels of the keys that a record holds. -/
inductive Lab
  | salt (q : Fin 3) | held | opening (j : Fin 6) | echo (i : Party) | hashSalt
  deriving DecidableEq, Fintype
/-- The keys of a record, by label. -/
abbrev Keys := Lab → Str32
/-- The keys of a record. -/
def keysOf (r : KRec G) : Keys
  | .salt q => r.salt q | .held => r.held | .opening j => r.opening j | .echo i => r.echo i | .hashSalt => r.hashSalt
/-- The values of a record other than keys. -/
@[ext] structure Plain (G : FieldQ) where
  (digit : Digits) (dealt : Dealt) (piece : ModPair) (rho : Rho) (proof : Fin 3 → Tape G)
/-- The values of a record other than keys. -/
def plainOf (r : KRec G) : Plain G := ⟨r.digit, r.dealt, r.piece, r.rho, r.proof⟩
/-- The values as a product. -/
def Plain.equiv : Plain G ≃ Digits × Dealt × ModPair × Rho × (Fin 3 → Tape G) where
  toFun r := (r.digit, r.dealt, r.piece, r.rho, r.proof)
  invFun x := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
instance : Fintype (Plain G) := Fintype.ofEquiv _ Plain.equiv.symm
instance : Nonempty (Plain G) := ⟨Plain.equiv.symm 0⟩

/-- The name of a key of a pair: a label of its record, or the salt of a signer's proof, which the oracle gives on a digest
of the dealing. -/
inductive KName
  | lab (l : Lab)
  | derived (q : Fin 3) (δ : Str64)
/-- The name of the salt of proof `q`. -/
def saltName (q : Fin 3) (δ : Str64) : KName := if q = 0 then .lab (.salt q) else .derived q δ

/-- The calls of the code: the chain, the draw of a salt, and calls under a named key of the pair `K_p`. -/
inductive ACall (G : FieldQ)
  | chain (s : Str64) (h : List (ChainItem G))
  | mark (p : Party) (q : Fin 3) (δ : Str64)
  | digest (p : Party) (n : KName) (x : HashIn G)
  | macRho (p : Party) (j : Fin 6) (x : Rho)
  | macT (p : Party) (j : Fin 6) (x : Vec 6 Fq)
/-- The answers. -/
abbrev ACall.Reply : ACall G → Type
  | .chain .. => Weights G × Str32 × G.E | .mark .. => Unit | .digest .. => Str64 | .macRho .. => Rho | .macT .. => Str32
/-- A program with named keys that does not stop. -/
abbrev BProg (G : FieldQ) := Prog (ACall G) ACall.Reply
/-- A program with named keys that may stop. -/
abbrev AProg (G : FieldQ) := OptionT (BProg G)
/-- One call. -/
def bask (x : ACall G) : BProg G x.Reply := call (R := ACall.Reply) x
/-- A program that does not stop, as one that may. -/
def lift {α : Type} (p : BProg G α) : AProg G α := OptionT.lift p
/-- A value that may be missing: the program stops if it is. -/
def opt {α : Type} (o : Option α) : AProg G α := OptionT.mk (pure o)
/-- Stops unless the condition holds. -/
def check (b : Prop) : AProg G Unit := if b then pure () else failure

namespace A
variable (st : PState G κ) (val : Party → Plain G) (ext : Over)

/-- The values of the pair key of piece `K`. -/
def at' (K : Piece) : Plain G := val (st.lacker K)
/-- The input holds a message from each party in `senders` and from no other party. -/
def Expects (inbox : Outbox G κ) (senders : List Party) : Prop := ∀ j, j ≠ st.me → ((inbox j).isSome ↔ j ∈ senders)
def dealtTwoAtD : Dealt := dealtTwo (at' st val 0).digit (at' st val 1).digit (at' st val 0).dealt
def dealtTwoAtE₂ : Option Dealt := match st.got 2 (st.roles 0) with
  | some (.dealt o _) => some o
  | _ => none
def dOneAtE₂ : Option ModPair := match st.got 2 (st.roles 1) with
  | some (.signer _ d _) => some d
  | _ => none
def dTwoAtE₁ : Option ModPair := match st.got 3 (st.roles 2) with
  | some (.signerFinal _ d _ _) => some d
  | _ => none
def dOneAtE₁ : ModPair := dOf (at' st val 0).dealt (at' st val 2).digit (at' st val 0).piece
def pieceCAt : Option ModPair :=
  if st.role = 1 then (dTwoAtE₁ st).map fun d₂ => pieceC (dOneAtE₁ st val) d₂ (at' st val 2).digit
  else (dOneAtE₂ st).bind fun d₁ => (dealtTwoAtE₂ st).map fun o =>
    pieceC d₁ (dOf o (at' st val 2).digit (at' st val 1).piece) (at' st val 2).digit
def piece (p : Party) : Option ModPair := if st.letter p = 2 then pieceCAt st val else some (at' st val (st.letter p)).piece
def held (K : Piece) (o : Dealt) : BProg G Str64 := bask (.digest (st.lacker K) (.lab .held) (.held o))

def saltMark (q : Fin 3) (δ : Str64) : BProg G Unit :=
  if q = 0 then pure () else bask (.mark (st.lacker (PState.secondPair q)) q δ)
def dig (q : Fin 3) (δ : Str64) (x : HashIn G) : BProg G Str64 :=
  bask (.digest (st.lacker (PState.secondPair q)) (saltName q δ) x)
def streamOf (q : Fin 3) : Tape G := (at' st val (PState.firstPair q)).proof q
def pvOf (q : Fin 3) : G.E := (at' st val (PState.secondPair q)).proof q 0
def coinsOf (g : Fin 6 → Str64) : BProg G ((ℕ → G.E) × (Fin 5 → G.E)) := do
  let a ← bask (.chain st.sid [.dg (g 0)])
  let h₁ : List (ChainItem G) := [.dg (g 0), .pre a.2.1, .dg (g 1)]
  let p₁ := (← bask (.chain st.sid h₁)).2.2
  let h₂ := h₁ ++ [.pt p₁, .dg (g 2)]
  let p₂ := (← bask (.chain st.sid h₂)).2.2
  let h₃ := h₂ ++ [.pt p₂, .dg (g 3)]
  let p₃ := (← bask (.chain st.sid h₃)).2.2
  let h₄ := h₃ ++ [.pt p₃, .dg (g 4)]
  let p₄ := (← bask (.chain st.sid h₄)).2.2
  let h₅ := h₄ ++ [.pt p₄, .dg (g 5)]
  let p₅ := (← bask (.chain st.sid h₅)).2.2
  pure (weightSeq a.1, ![p₁, p₂, p₃, p₄, p₅])
def prove (q : Fin 3) (u l₁ v l₂ : ℕ → Fq) (δ : Str64) (stmt : Dealt ⊕ ModPair) :
    BProg G (Levels G × (Fin 6 → Str64)) := do
  saltMark st q δ
  let s := st.sid
  let g₀ ← dig st q δ (.statement s q stmt)
  let a ← bask (.chain s [.dg g₀])
  let lv (pts : Fin 5 → G.E) (i : Fin 5) : Vals G :=
    cut (Check.level G.φ G.nodes (shape q) u v l₁ l₂ (weightSeq a.1) (seq (streamOf st val q)) (pvOf st val q) pts i)
  let m₁ := lv 0 0
  let g₁ ← dig st q δ (.level s q 1 m₁)
  let h₁ : List (ChainItem G) := [.dg g₀, .pre a.2.1, .dg g₁]
  let p₁ := (← bask (.chain s h₁)).2.2
  let m₂ := lv ![p₁, 0, 0, 0, 0] 1
  let g₂ ← dig st q δ (.level s q 2 m₂)
  let h₂ := h₁ ++ [.pt p₁, .dg g₂]
  let p₂ := (← bask (.chain s h₂)).2.2
  let m₃ := lv ![p₁, p₂, 0, 0, 0] 2
  let g₃ ← dig st q δ (.level s q 3 m₃)
  let h₃ := h₂ ++ [.pt p₂, .dg g₃]
  let p₃ := (← bask (.chain s h₃)).2.2
  let m₄ := lv ![p₁, p₂, p₃, 0, 0] 3
  let g₄ ← dig st q δ (.level s q 4 m₄)
  let h₄ := h₃ ++ [.pt p₃, .dg g₄]
  let p₄ := (← bask (.chain s h₄)).2.2
  let m₅ := lv ![p₁, p₂, p₃, p₄, 0] 4
  let g₅ ← dig st q δ (.level s q 5 m₅)
  pure (![m₁, m₂, m₃, m₄, m₅], ![g₀, g₁, g₂, g₃, g₄, g₅])
def final₁ (q : Fin 3) (u l₁ : ℕ → Fq) (g : Fin 6 → Str64) : BProg G (Final G) := do
  let a ← coinsOf st g
  pure (Check.pair₁ G.φ G.nodes (shape q) u l₁ a.1 (seq (streamOf st val q)) a.2, a.2 4)
def digestsOf (q : Fin 3) (δ : Str64) (stmt : Dealt ⊕ ModPair) (lv : Levels G) : BProg G (Fin 6 → Str64) := do
  saltMark st q δ
  let s := st.sid
  pure ![← dig st q δ (.statement s q stmt), ← dig st q δ (.level s q 1 (lv 0)), ← dig st q δ (.level s q 2 (lv 1)),
    ← dig st q δ (.level s q 3 (lv 2)), ← dig st q δ (.level s q 4 (lv 3)), ← dig st q δ (.level s q 5 (lv 4))]
def final₂ (q : Fin 3) (v l₂ : ℕ → Fq) (δ : Str64) (stmt : Dealt ⊕ ModPair) (lv : Levels G) : BProg G (Final G) := do
  let a ← coinsOf st (← digestsOf st q δ stmt lv)
  pure (Check.pair₂ G.φ G.nodes (shape q) v l₂ a.1 (fun i => seq (lv i)) (pvOf st val q) a.2, a.2 4)

def delta (r : Role) : AProg G Str64 :=
  if st.role = 0 ∨ st.role = r then
    (if r = 1 then lift (held st 0 (at' st val 0).dealt)
     else do lift (held st 1 (← opt (if st.role = 0 then some (dealtTwoAtD st val) else dealtTwoAtE₂ st))))
  else opt ((st.got (if r = 1 then 2 else 3) (st.roles r)).bind Body.head)
def dealerFinal₁ : AProg G (Final G) := match st.got 2 (st.roles 1) with
  | some (.digests g) => lift (final₁ st val 1 (uOf (at' st val 0).dealt) (negPiece (at' st val 0).piece) g)
  | _ => failure
def dealerFinal₂ : AProg G (Final G) := match st.got 3 (st.roles 2) with
  | some (.digestsFinal g _) => lift (final₁ st val 2 (uOf (dealtTwoAtD st val)) (negPiece (at' st val 1).piece) g)
  | _ => failure
def firstFinal₀ : AProg G (Final G) := match st.got 2 (st.roles 0) with
  | some (.digests g) => lift (final₁ st val 0 (u₀ (at' st val 0).digit) (negDealt (at' st val 0).dealt) g)
  | _ => failure
def firstFinal₂ : AProg G (Final G) := match st.got 3 (st.roles 2) with
  | some (.signerFinal δ d lv _) => lift (final₂ st val 2 (vOf (at' st val 2).digit) (negPiece d) δ (.inr d) lv)
  | _ => failure
def secondFinal₀ : AProg G (Final G) := match st.got 2 (st.roles 0) with
  | some (.dealt o lv) => lift (final₂ st val 0 (v₀ (at' st val 1).digit) (negDealt o) 0 (.inl o) lv)
  | _ => failure
def secondFinal₁ : AProg G (Final G) := match st.got 2 (st.roles 1) with
  | some (.signer δ d lv) => lift (final₂ st val 1 (vOf (at' st val 2).digit) (negPiece d) δ (.inr d) lv)
  | _ => failure

def sentDigests (r : ℕ) (j : Party) : Option (Fin 6 → Str64) := match st.got r j with
  | some (.digests g) => some g
  | some (.digestsFinal g _) => some g
  | _ => none
def madeDigests (r : ℕ) (j : Party) : AProg G (Fin 6 → Str64) := match st.got r j with
  | some (.dealt o lv) => lift (digestsOf st 0 0 (.inl o) lv)
  | some (.signer δ d lv) => lift (digestsOf st 1 δ (.inr d) lv)
  | some (.signerFinal δ d lv _) => lift (digestsOf st 2 δ (.inr d) lv)
  | _ => failure
def myDigests : Fin 3 → AProg G (Fin 6 → Str64)
  | 0 => if st.role = 1 then opt (sentDigests st 2 (st.roles 0)) else madeDigests st 2 (st.roles 0)
  | 1 => if st.role = 0 then opt (sentDigests st 2 (st.roles 1)) else madeDigests st 2 (st.roles 1)
  | 2 => if st.role = 0 then opt (sentDigests st 3 (st.roles 2)) else madeDigests st 3 (st.roles 2)
/-- The heads of a message of round `r` from role `a` to role `b`, as this party makes or expects them. -/
def heads (r : ℕ) (a b : Role) : AProg G Heads := do
  let δ ← if a = 0 then pure none else some <$> delta st val a
  let g ← match finalOf r a b with
    | some p => some <$> myDigests st p
    | none => pure none
  pure (δ, g)
def take (r : ℕ) (j : Party) (inbox : Outbox G κ) : AProg G (Body G × PState G κ) := match inbox j with
  | some (.body hd b) => do
    check (∀ lv, b.levels = some lv → LevelsFit lv.1 lv.2)
    check (hd = (← heads (st.keep r j b) val r (st.roles.symm j) st.role))
    pure (b, st.keep r j b)
  | _ => failure
def sendWith (r : ℕ) (ms : List (Party × Body G)) : AProg G (Outbox G κ) := do
  let hs ← ms.mapM fun m => do pure (m.1, Msg.body (← heads st val r st.role (st.roles.symm m.1)) m.2)
  pure fun j => (hs.find? (·.1 = j)).map (·.2)

def rhoPiece (p : Party) : Rho := match ext p with
  | some o => o.1
  | none => (val p).rho
def tPiece (A : Mat) (p : Party) : Option (Vec 6 Fq) := match ext p with
  | some o => some o.2
  | none => (piece st val p).map (tOf A)
def rhoOpening (j : Party) : BProg G Rho :=
  if st.me = j + 1 then pure (rhoPiece val ext j) else bask (.macRho (j + 1) (PState.openIdx j 0) (rhoPiece val ext j))
def tOpening (A : Mat) (j : Party) : AProg G (Vec 6 Fq ⊕ Str32) := do
  let y ← opt (tPiece st val ext A j)
  if st.me = j + 1 then pure (.inl y) else .inr <$> lift (bask (.macT (j + 1) (PState.openIdx j 1) y))
def rhoSent (j : Party) : Option Rho := match st.got (if st.roles.symm j = 0 then 6 else 5) j with
  | some (.rho x) => some x
  | some (.rhoT x _) => some x
  | _ => none
def tSent (j : Party) : Option (Vec 6 Fq ⊕ Str32) := match st.got (if st.roles.symm j = 0 then 6 else 7) j with
  | some (.t y) => some y
  | some (.rhoT _ y) => some y
  | _ => none
def rhoNow : AProg G Rho := do
  let v ← opt (rhoSent st (st.me + 1))
  let h ← opt (rhoSent st (st.me + 2))
  check (h = (← lift (bask (.macRho (st.me + 1) (PState.openIdx st.me 0) v))))
  pure (xor (xor v (rhoPiece val ext (st.me + 1))) (rhoPiece val ext (st.me + 2)))
def tNow (A : Mat) : AProg G (Vec 6 Fq) := do
  let v ← opt (tSent st (st.me + 1))
  let h ← opt (tSent st (st.me + 2))
  let v ← opt v.getLeft?
  let h ← opt h.getRight?
  check (h = (← lift (bask (.macT (st.me + 1) (PState.openIdx st.me 1) v))))
  pure (v + (← opt (tPiece st val ext A (st.me + 1))) + (← opt (tPiece st val ext A (st.me + 2))))
def echoTo (ρ : Rho) (t : Vec 6 Fq) (i j : Party) : AProg G Str64 := do
  lift (bask (.digest (third i j) (.lab (.echo i)) (.echo st.sid ρ t (← opt (piece st val (third i j))))))
def pieceHashOf (j : Party) : AProg G Str64 := do
  lift (bask (.digest j (.lab .hashSalt) (.pieceHash (← opt (piece st val j)))))
def echoSeen (j : Party) : Option (Str64 × Str64) := match st.got 8 j with
  | some (.echo e s) => some (e, s)
  | _ => none

/-- Round 2 of the dealer, once the pair keys are formed. -/
def dealer₂ : AProg G (Outbox G κ) := do
  let o₂ := dealtTwoAtD st val
  let a ← lift (prove st val 0 (u₀ (at' st val 0).digit) (negDealt (at' st val 0).dealt) (v₀ (at' st val 1).digit)
    (negDealt o₂) 0 (.inl o₂))
  sendWith st val 2 [(st.roles 1, .digests a.2), (st.roles 2, .dealt o₂ a.1)]
/-- Round 2 of the first signer, once the pair keys are formed. -/
def first₂ : AProg G (Outbox G κ) := do
  let d₁ := dOneAtE₁ st val
  let δ₁ ← lift (held st 0 (at' st val 0).dealt)
  let a ← lift (prove st val 1 (uOf (at' st val 0).dealt) (negPiece (at' st val 0).piece) (vOf (at' st val 2).digit)
    (negPiece d₁) δ₁ (.inr d₁))
  sendWith st val 2 [(st.roles 0, .digests a.2), (st.roles 2, .signer δ₁ d₁ a.1)]
def round₃ (inbox : Outbox G κ) : AProg G (Outbox G κ × PState G κ) :=
  if st.role = 0 then do
    check (Expects st inbox [st.roles 1])
    let a ← take st val 2 (st.roles 1) inbox
    let f ← dealerFinal₁ a.2 val
    pure (← sendWith a.2 val 3 [(st.roles 2, .final f)], { a.2 with stage := 4 })
  else if st.role = 1 then do
    check (Expects st inbox [st.roles 0])
    let a ← take st val 2 (st.roles 0) inbox
    let f ← firstFinal₀ a.2 val
    pure (← sendWith a.2 val 3 [(st.roles 2, .final f)], { a.2 with stage := 4 })
  else do
    check (Expects st inbox [st.roles 0, st.roles 1])
    let a ← take st val 2 (st.roles 0) inbox
    let a ← take a.2 val 2 (st.roles 1) inbox
    let f₀ ← secondFinal₀ a.2 val
    let f₁ ← secondFinal₁ a.2 val
    let o₂ ← opt (dealtTwoAtE₂ a.2)
    let d₂ := dOf o₂ (at' a.2 val 2).digit (at' a.2 val 1).piece
    let δ₂ ← lift (held a.2 1 o₂)
    let b ← lift (prove a.2 val 2 (uOf o₂) (negPiece (at' a.2 val 1).piece) (vOf (at' a.2 val 2).digit) (negPiece d₂) δ₂
      (.inr d₂))
    pure (← sendWith a.2 val 3 [(st.roles 0, .digestsFinal b.2 f₁), (st.roles 1, .signerFinal δ₂ d₂ b.1 f₀)],
      { a.2 with stage := 4 })
/-- The final in a body of the expected kind. -/
def finalIn (b : Body G) (k : Kind) : Option (Final G) := match b, k with
  | .final f, .final => some f
  | .digestsFinal _ f, .digestsFinal => some f
  | .signerFinal _ _ _ f, .signerFinal => some f
  | _, _ => none
def round₄ (inbox : Outbox G κ) : AProg G (Outbox G κ × PState G κ) :=
  if st.role = 0 then do
    check (Expects st inbox [st.roles 2])
    let a ← take st val 3 (st.roles 2) inbox
    let f ← opt (finalIn a.1 .digestsFinal)
    check (Passes (← dealerFinal₁ a.2 val) f)
    let f' ← dealerFinal₂ a.2 val
    pure (← sendWith a.2 val 4 [(st.roles 1, .final f')], { a.2 with stage := 5 })
  else if st.role = 1 then do
    check (Expects st inbox [st.roles 2])
    let a ← take st val 3 (st.roles 2) inbox
    let f ← opt (finalIn a.1 .signerFinal)
    check (Passes (← firstFinal₀ a.2 val) f)
    let f' ← firstFinal₂ a.2 val
    pure (← sendWith a.2 val 4 [(st.roles 0, .final f')], { a.2 with stage := 5 })
  else do
    check (Expects st inbox [st.roles 0, st.roles 1])
    let a ← take st val 3 (st.roles 0) inbox
    let b ← take a.2 val 3 (st.roles 1) inbox
    let fD ← opt (finalIn a.1 .final)
    let fE ← opt (finalIn b.1 .final)
    check (Passes fE (← secondFinal₀ b.2 val))
    check (Passes fD (← secondFinal₁ b.2 val))
    pure (fun _ => none, { b.2 with stage := 5 })
def openRho : AProg G (Outbox G κ × PState G κ) := do
  let ms ← st.others.mapM fun j => do pure (j, Body.rho (← lift (rhoOpening st val ext j)))
  pure (← sendWith st val 5 ms, { st with stage := 6 })
def round₅ (inbox : Outbox G κ) : AProg G (Outbox G κ × PState G κ) :=
  if st.role = 0 then do
    check (Expects st inbox [st.roles 1])
    let a ← take st val 4 (st.roles 1) inbox
    let f ← opt (finalIn a.1 .final)
    check (Passes (← dealerFinal₂ a.2 val) f)
    pure (fun _ => none, { a.2 with stage := 6 })
  else if st.role = 1 then do
    check (Expects st inbox [st.roles 0])
    let a ← take st val 4 (st.roles 0) inbox
    let f ← opt (finalIn a.1 .final)
    check (Passes f (← firstFinal₂ a.2 val))
    openRho a.2 val ext
  else do
    check (Expects st inbox [])
    openRho st val ext
def round₆ (expandA : Rho → Mat) (inbox : Outbox G κ) : AProg G (Outbox G κ × PState G κ) :=
  if st.role = 0 then do
    check (Expects st inbox [st.roles 1, st.roles 2])
    let a ← take st val 5 (st.roles 1) inbox
    let a ← take a.2 val 5 (st.roles 2) inbox
    let ρ ← rhoNow a.2 val ext
    let ms ← [st.roles 1, st.roles 2].mapM fun j => do
      pure (j, Body.rhoT (← lift (rhoOpening a.2 val ext j)) (← tOpening a.2 val ext (expandA ρ) j))
    pure (← sendWith a.2 val 6 ms, { a.2 with stage := 7 })
  else do
    check (Expects st inbox [if st.role = 1 then st.roles 2 else st.roles 1])
    let a ← take st val 5 (if st.role = 1 then st.roles 2 else st.roles 1) inbox
    pure (fun _ => none, { a.2 with stage := 7 })
def round₇ (expandA : Rho → Mat) (inbox : Outbox G κ) : AProg G (Outbox G κ × PState G κ) :=
  if st.role = 0 then do check (Expects st inbox []); pure (fun _ => none, { st with stage := 8 })
  else do
    check (Expects st inbox [st.roles 0])
    let a ← take st val 6 (st.roles 0) inbox
    let ρ ← rhoNow a.2 val ext
    let ms ← a.2.others.mapM fun j => do pure (j, Body.t (← tOpening a.2 val ext (expandA ρ) j))
    pure (← sendWith a.2 val 7 ms, { a.2 with stage := 8 })
/-- The signers other than this party. -/
def signers : List Party := [st.roles 1, st.roles 2].filter (· ≠ st.me)
def takeAll (r : ℕ) (inbox : Outbox G κ) (js : List Party) : AProg G (PState G κ) :=
  js.foldlM (fun st j => do pure (← take st val r j inbox).2) st
def round₈ (expandA : Rho → Mat) (inbox : Outbox G κ) : AProg G (Outbox G κ × PState G κ) := do
  check (Expects st inbox (signers st))
  let st ← takeAll st val 7 inbox (signers st)
  let ρ ← rhoNow st val ext
  let t ← tNow st val ext (expandA ρ)
  let ms ← st.others.mapM fun j => do pure (j, Body.echo (← echoTo st val ρ t st.me j) (← pieceHashOf st val j))
  pure (← sendWith st val 8 ms, { st with stage := 9 })
def last (expandA : Rho → Mat) (inbox : Outbox G κ) : AProg G (Outbox G κ × PState G κ) := do
  check (Expects st inbox st.others)
  let st ← takeAll st val 8 inbox st.others
  let ρ ← rhoNow st val ext
  let t ← tNow st val ext (expandA ρ)
  let a ← opt (echoSeen st (st.me + 1))
  let b ← opt (echoSeen st (st.me + 2))
  check (a.1 = (← echoTo st val ρ t (st.me + 1) st.me))
  check (b.1 = (← echoTo st val ρ t (st.me + 2) st.me))
  check (a.2 = b.2)
  let p₁ ← opt (piece st val (st.me + 1))
  let p₂ ← opt (piece st val (st.me + 2))
  pure (fun _ => none, { st with
    stage := 10, kept := some ⟨update (update 0 (st.me + 1) p₁) (st.me + 2) p₂, ((ρ, expandA ρ), t)⟩ })
/-- One step from round 3 on. -/
def step (expandA : Rho → Mat) (inbox : Outbox G κ) : AProg G (Outbox G κ × PState G κ) :=
  match st.stage with
  | 3 => round₃ st val inbox
  | 4 => round₄ st val inbox
  | 5 => round₅ st val ext inbox
  | 6 => round₆ st val ext expandA inbox
  | 7 => round₇ st val ext expandA inbox
  | 8 => round₈ st val ext expandA inbox
  | 9 => last st val ext expandA inbox
  | _ => failure
end A

end Nunatak.Engine.Keygen.Couple
