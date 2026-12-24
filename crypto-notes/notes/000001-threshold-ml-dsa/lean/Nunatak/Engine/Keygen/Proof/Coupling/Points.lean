import Nunatak.Engine.Keygen.Proof.Coupling.Code
import Nunatak.Engine.Keygen.Proof.Coupling.Tables
/-! # The games over one table

Both games of the claim, written over one lazily drawn table of *points*: the oracles' points, and for each run and name
`sid` of the honest pair its pair key, the values of its record, its keys, the salts of the signers' proofs, the answers of
calls under its keys, its records of batches and the ideal key. The keys and salts of the honest pair are marks: the table
draws them and no program reads them. -/
noncomputable section
namespace Nunatak.Engine.Keygen.Couple
open Classical Finset Function Common Nunatak.Protocol

variable {G : FieldQ} {κ : Kem} {Yb : Type}

/-- The points of the table. -/
inductive Pt (G : FieldQ) (κ : Kem)
  | pub (x : Call G κ)
  | pair (k : ℕ) (s : Str64)
  | vals (k : ℕ) (s : Str64)
  | keys (k : ℕ) (s : Str64)
  | salt (k : ℕ) (s : Str64) (q : Fin 3) (δ : Str64)
  | dig (k : ℕ) (s : Str64) (n : KName) (x : HashIn G)
  | macRho (k : ℕ) (s : Str64) (j : Fin 6) (x : Rho)
  | macT (k : ℕ) (s : Str64) (j : Fin 6) (x : Vec 6 Fq)
  | batch (k : ℕ) (s x : Str64)
  | idealBatch (k : ℕ) (x : Str64)
  | key (k : ℕ) (s : Str64)
/-- The values at the points. -/
abbrev Pt.Val (Yb : Type) : Pt G κ → Type
  | .pub x => x.Reply | .pair .. => Str32 | .vals .. => Plain G | .keys .. => Keys | .salt .. => Str32
  | .dig .. => Str64 | .macRho .. => Rho | .macT .. => Str32 | .batch .. => Yb | .idealBatch .. => Yb
  | .key .. => Rho × Pair
/-- What a program sees of them: nothing at the keys and salts. -/
abbrev Pt.Seen (Yb : Type) : Pt G κ → Type
  | .pub x => x.Reply | .pair .. => Str32 | .vals .. => Plain G | .keys .. => Unit | .salt .. => Unit
  | .dig .. => Str64 | .macRho .. => Rho | .macT .. => Str32 | .batch .. => Yb | .idealBatch .. => Yb
  | .key .. => Rho × Pair
/-- The view of a value. -/
def Pt.view : (z : Pt G κ) → z.Val Yb → z.Seen Yb
  | .pub _, v => v | .pair .., v => v | .vals .., v => v | .keys .., _ => () | .salt .., _ => ()
  | .dig .., v => v | .macRho .., v => v | .macT .., v => v | .batch .., v => v | .idealBatch .., v => v
  | .key .., v => v
/-- The law of the ideal key: a uniform seed and a key of the stock distribution. -/
def keyLaw : PMF (Rho × Pair) := (unif Rho).bind fun ρ => Stock.key.map (ρ, ·)
/-- The law of each value. -/
def Pt.law [Fintype Yb] [Nonempty Yb] : (z : Pt G κ) → PMF (z.Val Yb)
  | .pub x => x.law | .pair .. => unif _ | .vals .. => unif _ | .keys .. => unif _ | .salt .. => unif _
  | .dig .. => unif _ | .macRho .. => unif _ | .macT .. => unif _ | .batch .. => unif _ | .idealBatch .. => unif _
  | .key .. => keyLaw
/-- The table. -/
abbrev Table (G : FieldQ) (κ : Kem) (Yb : Type) := Tab (Pt.Val (G := G) (κ := κ) Yb)
/-- Programs over the table. -/
abbrev TProg (G : FieldQ) (κ : Kem) (Yb : Type) := Prog (Pt G κ) (Pt.Seen Yb)
/-- One call at a point. -/
def at' (z : Pt G κ) : TProg G κ Yb (z.Seen Yb) := call (R := Pt.Seen Yb) z
/-- The host of the table. -/
abbrev table [Fintype Yb] [Nonempty Yb] : (z : Pt G κ) → Table G κ Yb → PMF (z.Seen Yb × Table G κ Yb) :=
  seen Pt.law Pt.view

variable (F : Str32 → Name → Yb × KRec G) (c : Party) (expandA : Rho → Mat)

/-- The calls of the code in run `k` at the name `s`, where `kf p` gives the keys of a pair with the corrupt party. -/
def resolve (k : ℕ) (s : Str64) (kf : Party → Keys) : (x : ACall G) → TProg G κ Yb x.Reply
  | .chain s' h => at' (.pub (.chain s' h))
  | .mark p q δ => if p = c then at' (.salt k s q δ) else (fun _ => ()) <$> at' (.pub (.salt (kf p (.salt q)) δ))
  | .digest p n x => if p = c then at' (.dig k s n x) else match n with
    | .lab l => at' (.pub (.digest (kf p l) x))
    | .derived q δ => do at' (.pub (.digest (← at' (Yb := Yb) (.pub (.salt (kf p (.salt q)) δ))) x))
  | .macRho p j x => if p = c then at' (.macRho k s j x) else at' (.pub (.macRho (kf p (.opening j)) x))
  | .macT p j x => if p = c then at' (.macT k s j x) else at' (.pub (.macT (kf p (.opening j)) x))

/-- The record of a pair with the corrupt party, at a party. -/
def known (st : PState G κ) (p : Party) : KRec G := (F (st.keys p) (.inr st.sid)).2
/-- The values of a party's records, with `v` those of the honest pair. -/
def valsAt (st : PState G κ) (v : Plain G) : Party → Plain G := fun p => if p = c then v else plainOf (known F st p)
/-- A party's code in run `k`. -/
def runCode {α : Type} (k : ℕ) (st : PState G κ) (p : AProg G α) : TProg G κ Yb (Option α) :=
  p.run.via (resolve c k st.sid fun p => keysOf (known F st p))

/-- The value of a program on fixed answers. -/
def evalOn {Q α : Type} {R : Q → Type} (g : (x : Q) → R x) : Prog Q R α → α
  | .ret a => a
  | .draw p k => evalOn g (k p.support_nonempty.some)
  | .ask x k => evalOn g (k (g x))
/-- The answers of ML-KEM to honest party `i`, with a uniform shared secret for the honest pair. -/
def kemAns (coins : Party → Party → κ.Coins) (key : Str32) (i : Party) : (x : PCall G κ) → x.Reply
  | .oracle x => x.law.support_nonempty.some
  | .derive .. => 0
  | .seed .. => Classical.arbitrary _
  | .keypair j => (κ.keygen (coins i j)).1
  | .encaps j ek => if third i j = c then ((κ.encaps ek (coins i j)).1, key) else κ.encaps ek (coins i j)
  | .decaps j ct => if third i j = c then key else κ.decaps (κ.keygen (coins i j)).2 ct
/-- The broadcasts of round 1 as a party takes them in round 2. -/
def ctsOf (st : PState G κ) (inbox : Outbox G κ) : Party → Option (Cts κ) := fun j =>
  if j = st.me then st.heard₁ j else match inbox j with | some (.cts c) => some c | _ => none
/-- The start of round 2: the checks of the broadcasts, and the two shared secrets. -/
def start₂ (st : PState G κ) (inbox : Outbox G κ) : PProg G κ (Str32 × Str32) := do
  st.expect inbox st.others
  need (∀ j, ∃ c, ctsOf st inbox j = some c ∧ c.length = (j : ℕ))
  let ss₁ ← st.shared (ctsOf st inbox) (st.me + 1)
  let ss₂ ← st.shared (ctsOf st inbox) (st.me + 2)
  pure (ss₁, ss₂)
/-- The point of SHA3-512 that gives the run's name. -/
def shaAt (st : PState G κ) (inbox : Outbox G κ) : Call G κ :=
  .sha st.roles (fun j => (st.heard₀ j).getD default) (fun j => (ctsOf st inbox j).getD default)
/-- A party's state once it has formed the run's name and its pair keys. -/
def keyed (st : PState G κ) (inbox : Outbox G κ) (sid : Str64) (k₁ k₂ : Str32) : PState G κ :=
  { st with
    stage := 3, heard₁ := ctsOf st inbox, sid := sid
    keys := fun p => if p = third st.me (st.me + 1) then k₁ else if p = third st.me (st.me + 2) then k₂ else 0 }
/-- A pair key in run `k`. -/
def derive (k : ℕ) (p : Party) (ss : Str32) (s : Str64) : TProg G κ Yb Str32 :=
  if p = c then at' (.pair k s) else pure (F ss (.inr s)).2.pair
/-- The first read of the honest pair's record: its values and its keys, and with `early` the ideal key. -/
def readRec (early : Bool) (k : ℕ) (s : Str64) : TProg G κ Yb (Plain G) := do
  let v ← at' (Yb := Yb) (.vals k s)
  let _ ← at' (Yb := Yb) (.keys k s)
  if early then do let _ ← at' (Yb := Yb) (.key k s); pure v else pure v
/-- The code of round 2 once the pair keys are formed. -/
def deal (st : PState G κ) (val : Party → Plain G) : AProg G (Outbox G κ × PState G κ) :=
  (·, st) <$> if st.role = 0 then A.dealer₂ st val else A.first₂ st val

/-- Round 2 of honest party `i` of run `k`. -/
def step₂ (early : Bool) (k : ℕ) (r : Run G κ Yb) (i : Party) (inbox : Outbox G κ) :
    TProg G κ Yb (Option (Outbox G κ × PState G κ)) :=
  let st := r.party i
  match evalOn (kemAns c r.coins r.key i) (start₂ st inbox).run with
  | none => pure none
  | some ss => do
    let sid ← at' (Yb := Yb) (.pub (shaAt st inbox))
    let k₁ ← derive F c k (third st.me (st.me + 1)) ss.1 sid
    let k₂ ← derive F c k (third st.me (st.me + 2)) ss.2 sid
    let st' := keyed st inbox sid k₁ k₂
    if st.role = 2 then pure (some (fun _ => none, st')) else do
      let v ← readRec early k sid
      runCode F c k st' (deal st' (valsAt F c st' v))

/-- A step of honest party `i` of run `k`. -/
def pStep (early : Bool) (k : ℕ) (r : Run G κ Yb) (i : Party) (ext : Over) (inbox : Outbox G κ) :
    TProg G κ Yb (Option (Outbox G κ × PState G κ)) :=
  let st := r.party i
  if st.stage = 0 then pure (evalOn (kemAns c r.coins r.key i) st.round₀.run)
  else if st.stage = 1 then pure (evalOn (kemAns c r.coins r.key i) (st.round₁ inbox).run)
  else if st.stage = 2 then step₂ F c early k r i inbox
  else if st.stage = 3 ∧ st.role = 2 ∧ ¬ A.Expects st inbox [st.roles 0, st.roles 1] then pure none
  else do
    let v ← at' (Yb := Yb) (.vals k st.sid)
    runCode F c k st (A.step st (valsAt F c st v) ext expandA inbox)

variable [Fintype Yb] [Nonempty Yb]

/-- The host of the simulator's game over the table. -/
def simHost : (x : Call G κ ⊕ Ask G κ Yb) → List (Run G κ Yb) →
    TProg G κ Yb (Two Call.Reply Ask.Reply x × List (Run G κ Yb))
  | .inl x, s => (·, s) <$> at' (.pub x)
  | .inr (.start roles), s => do pure ((), s ++ [← Run.draw roles])
  | .inr (.deliver k i bad honest), s => match s[k]? with
    | none => pure (none, s)
    | some r =>
      if i = c ∨ (r.party i).done then pure (none, s) else do
        let o ← pStep F c expandA false k r i (fun _ => none) (inboxOf c r i bad honest)
        pure (o.map fun x => showAll c x.1, s.set k (r.after i (r.party i).stage o))
  | .inr (.share k i), s => pure (if i = c then none else (s[k]?).bind fun r => (r.party i).kept, s)
  | .inr (.batch k i p x), s => match s[k]? with
    | none => pure (none, s)
    | some r =>
      let st := r.party i
      if i = c ∨ p = i ∨ st.kept.isNone then pure (none, s)
      else if p = c then (fun v => (some v, s)) <$> at' (.batch k st.sid x)
      else pure (some (F (st.keys p) (.inl x)).1, s)
  | .inr (.link k i), s => pure ((s[k]?).bind fun r => linkOf c r i, s)

/-- The pieces that the simulator names: piece `c + 1` at party `c + 2` and piece `c + 2` at party `c + 1`. -/
def namedOf (r : Run G κ Yb) (v : Plain G) : Party → ModPair := fun p =>
  if p = c + 1 then (A.piece (r.party (c + 2)) (valsAt F c (r.party (c + 2)) v) (c + 1)).getD 0
  else if p = c + 2 then (A.piece (r.party (c + 1)) (valsAt F c (r.party (c + 1)) v) (c + 2)).getD 0 else 0
/-- The parts of `ρ` and `t` of the missing piece, from the ideal key `a`. -/
def extOf (r : Run G κ Yb) (v : Plain G) (a : Rho × Pair) : Over :=
  update (fun _ => none) c (some (xor (xor a.1 (known F (r.party (c + 2)) (c + 1)).rho) (known F (r.party (c + 1)) (c + 2)).rho,
    image (expandA a.1) a.2 - tOf (expandA a.1) (namedOf F c r v (c + 1)) - tOf (expandA a.1) (namedOf F c r v (c + 2))))
/-- The simulator's fix of run `k`. -/
def pFix (k : ℕ) (sr : SRun G κ Yb) (ir : IRun Yb) : TProg G κ Yb (SRun G κ Yb × IRun Yb) := do
  let a ← at' (Yb := Yb) (.key k (sr.run.party (c + 1)).sid)
  let v ← at' (Yb := Yb) (.vals k (sr.run.party (c + 1)).sid)
  pure ({ sr with fixed := true, ext := extOf F c expandA sr.run v a },
    { ir with
      key := some ((a.1, expandA a.1), a.2)
      named := some (namedOf F c sr.run v, fun i => (sr.run.party i).keys (third i c)) })
/-- The functionality's run once party `i` has made the step with the result `o`. -/
def keepIf (ir : IRun Yb) (i : Party) (o : Option (Outbox G κ × PState G κ)) : IRun Yb :=
  if (o.map fun x => x.2.kept.isSome) = some true then { ir with kept := update ir.kept i true } else ir

/-- The host of the ideal game over the table; with `early`, the ideal key is drawn with the honest pair's record. -/
def idealHost' (early : Bool) : (x : Call G κ ⊕ Ask G κ Yb) → List (SRun G κ Yb) × (ℕ → IRun Yb) →
    TProg G κ Yb (Two Call.Reply Ask.Reply x × (List (SRun G κ Yb) × (ℕ → IRun Yb)))
  | .inl x, s => (·, s) <$> at' (.pub x)
  | .inr (.start roles), s => do pure ((), (s.1 ++ [⟨← Run.draw roles, fun _ => none, false⟩], s.2))
  | .inr (.deliver k i bad honest), s => match s.1[k]? with
    | none => pure (none, s)
    | some sr =>
      if i = c ∨ (sr.run.party i).done then pure (none, s) else do
        let a ← if 5 ≤ (sr.run.party i).stage ∧ ¬ sr.fixed then pFix F c expandA k sr (s.2 k) else pure (sr, s.2 k)
        let o ← pStep F c expandA early k sr.run i a.1.ext (inboxOf c sr.run i bad honest)
        pure (o.map fun x => showAll c x.1,
          (s.1.set k { a.1 with run := sr.run.after i (sr.run.party i).stage o }, update s.2 k (keepIf a.2 i o)))
  | .inr (.share k i), s => pure (if i = c then none else idealShare c (s.2 k) i, s)
  | .inr (.batch k i p x), s =>
    match (s.2 k).named with
    | none => pure (none, s)
    | some (_, keys) =>
      if i = c ∨ p = i ∨ ¬ (s.2 k).kept i then pure (none, s)
      else if p = c then (fun v => (some v, s)) <$> at' (.idealBatch k x)
      else pure (some (F (keys i) (.inl x)).1, s)
  | .inr (.link k i), s => pure ((s.1[k]?).bind fun sr => linkOf c sr.run i, s)

/-! ## The events -/

/-- The names of the keys of the honest pair: run, name `sid` and the key's name. -/
abbrev HName := ℕ × Str64 × KName
/-- The mark at which a key is drawn. -/
def HName.pt : HName → Pt G κ
  | (k, s, .lab _) => .keys k s
  | (k, s, .derived q δ) => .salt k s q δ
/-- The value of a key, once drawn. -/
def HName.val : HName → Table G κ Yb → Option Str32
  | (k, s, .lab l), T => (T (.keys k s)).map (· l)
  | (k, s, .derived q δ), T => T (.salt k s q δ)
/-- The key of a call of the oracles. -/
def keyOfCall : Call G κ → Option Str32
  | .digest k _ => some k | .salt k _ => some k | .macRho k _ => some k | .macT k _ => some k | _ => none
/-- The key of a point. -/
def Pt.keyOf : Pt G κ → Option Str32
  | .pub x => keyOfCall x
  | _ => none
/-- A call of the oracles under a key of the honest pair, or two such keys that are equal. -/
def HitKey (T : Table G κ Yb) : Prop := Hit HName.val Pt.keyOf T
/-- Two inputs with one keyed hash under a key of the honest pair. -/
def Forged (T : Table G κ Yb) : Prop :=
  (∃ k s j x x' h, x ≠ x' ∧ T (.macRho k s j x) = some h ∧ T (.macRho k s j x') = some h) ∨
    ∃ k s j x x' h, x ≠ x' ∧ T (.macT k s j x) = some h ∧ T (.macT k s j x') = some h

/-- The values of a record as the table holds them. -/
def valuesIn (T : Table G κ Yb) (k : ℕ) (r : Run G κ Yb) (i : Party) : Party → Plain G :=
  valsAt F c (r.party i) ((T (.vals k (r.party i).sid)).getD (plainOf (Classical.arbitrary _)))
/-- The relations of the corrupt party's proof at the honest parties' values, as `Run.Holds`. -/
def HoldsIn (T : Table G κ Yb) (k : ℕ) (r : Run G κ Yb) : Prop :=
  let val (a : Role) (K : Piece) : Plain G := valuesIn F c T k r (r.roles a) (r.roles (lacking K))
  if c = r.roles 0 then
    match (r.party (r.roles 2)).got 2 (r.roles 0) with
    | some (.dealt o₂ _) =>
      Check.Holds (shape 0) (u₀ (val 1 0).digit) (v₀ (val 2 1).digit) (negDealt (val 1 0).dealt) (negDealt o₂)
    | _ => True
  else if c = r.roles 1 then
    match (r.party (r.roles 2)).got 2 (r.roles 1) with
    | some (.signer _ d₁ _) =>
      Check.Holds (shape 1) (uOf (val 0 0).dealt) (vOf (val 2 2).digit) (negPiece (val 0 0).piece) (negPiece d₁)
    | _ => True
  else
    match (r.party (r.roles 1)).got 3 (r.roles 2) with
    | some (.signerFinal _ d₂ _ _) =>
      Check.Holds (shape 2) (uOf (dealtTwo (val 0 0).digit (val 0 1).digit (val 0 0).dealt)) (vOf (val 1 2).digit)
        (negPiece (val 0 1).piece) (negPiece d₂)
    | _ => True
/-- A false statement passed in some run. -/
def FalseIn (s : List (Run G κ Yb)) (T : Table G κ Yb) : Prop :=
  ∃ k r, s[k]? = some r ∧ r.Passed c ∧ ¬ HoldsIn F c T k r

end Nunatak.Engine.Keygen.Couple
