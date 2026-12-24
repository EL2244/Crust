import Potluck.Spec.ThresholdStatement
import Faest.Spec.PRP
/-!
# Direct signing for unmodified FAEST v3 (`prop:unmodified` of the paper)

Key generation and the box are ideal, the corrupt parties are fixed before the key is generated, and the forger is
classical. The hash is any fixed function. `sign`, `signBits`, `verifyBits` and `wireOracles` are those of v3; of `Group`
only `C`, `n` and `t` are used. A run is one call, which shows the forger every value that the box opens.
The propositions are proved in `Potluck/Unmodified`.

The bound ends at the unforgeability of v3 with the same fixed hash, and the hash calls of these reductions are not counted.
`UnmodifiedROM.lean` has the composition in the random oracle model and bounds the probability of `getsStuck` there.
-/
namespace Faest.Unmodified
open Prog hiding pure bind
variable (C : Ctx) {G : Group} {S : Sig} {α : Type}

/-! ## The protocol and its game -/

/-- `r ‖ iv_pre` -/
abbrev Coins := BitVec (C.P.lam + 128)
/-- `pub`, `a`, and the signature if some counter works. -/
abbrev Opened := (C.Pub × Vector C.K 7) × Option (Signature C.P)

/-- v3's `sign` after `H₃` (see `IsFaest`), which also returns `pub` and `a`. -/
def signWith (k : C.Key) (pk : PK C.P) (mu : C.Mu) (t : Coins C) : Prog C.O (Opened C) := do
  let r : C.Key := t.extractLsb' 0 _
  let ivpre : BitVec 128 := t.extractLsb' C.P.lam _
  let iv ← C.hash .H4 (C.zH4 ivpre mu) 128
  let uh ← C.uhash iv
  let keys := C.expandTree iv (fun _ => false) (C.noKeys.setIfInBounds 0 r)
  let lv := C.leaves uh iv keys
  let com ← C.hashComs (lv.map (·.map (·.2)))
  let pre := C.signerPre (C.streams iv lv) (C.prg r iv (2 ^ 31 - 1) _)
  let hs ← mapList (fun (le : C.Key × Nat) => do
      let h0 ← C.h5 iv le.2 le.1
      let h1 ← C.h5 iv le.2 (le.1 ^^^ pre.u.setWidth _)
      pure (h0, h1)) (C.labels pre.Y).zipIdx
  let cmult := C.cmultOf pre.ubar (hs.map (·.1)) (hs.map (·.2))
  let vbar := C.maskShares pre.Y (C.gateRow (hs.map (·.1)))
  let V := C.liftRows pre.Y
  let ch1 ← C.hash .H21 (C.z1 mu com pre.c cmult ivpre) _
  let ut := C.voleHash ch1 (C.bitsToField pre.u) pre.ubar
  let vt := C.voleHash ch1 V vbar
  let w := C.ext pk.x k
  let d := w ^^^ pre.u
  let ch2 ← C.hash .H22 (C.z2 ch1 ut vt d) _
  let a := C.owfProve pk w V pre.ubar vbar ch2
  let found ← C.grind ch2 a.toList (2 ^ 32) 0
  pure ((⟨ivpre, lv.map (·.map (·.2)), pre.c, cmult, d, ut, vt, ch2⟩, a), found.map fun (ch3, ctr) =>
    let δ : C.Chal := ch3.setWidth _
    { c := pre.c, cmult := cmult, ut := ut, d := d
      a := Vector.ofFn fun j => a.getD (j + 1) 0
      coms := Vector.ofFn fun i => ((lv.getD i []).getD (C.idx δ i) (0, 0)).2
      nodes := Vector.ofFn fun t => ((C.revealed δ).map fun α => keys.getD α 0).getD t 0
      ch3 := ch3, ivpre := ivpre, ctr := ctr })

inductive Call (G : Group) where
  | ro (q : Query)
  /-- randomised signing by an owner who kept the key -/
  | sign (msg : Bits)
  /-- The honest members of `Q` join on their entries of `msgs`, and the corrupt ones input their entries of `shares`. -/
  | run (Q : Vector G.Party G.t) (msgs : Vector Bits G.t) (shares : Vector G.Triple G.t)

inductive Outcome (C : Ctx) where
  | refused
  | badKey (ivpre : BitVec 128) (v : C.K)
  | ok (o : Opened C)

abbrev Api (G : Group) : Sig := ⟨Call G, fun | .ro .. => G.C.Ans | .sign .. => Option Bits | .run .. => Outcome G.C⟩

/-- A forger gets the corrupt parties' shares, and outputs a message and a list of signatures. -/
abbrev Forger (G : Group) := PK G.C.P → (G.Party → Option G.Triple) → Prog (Api G) (Bits × List Bits)

structure State where
  /-- for each run, the messages of its honest members -/
  runs : List (List Bits) := []
  /-- the owner's messages -/
  signed : List Bits := []
  /-- some run found no admissible counter -/
  stuck : Bool := false

variable (corrupt : List G.Party)

def leak (share : G.Party → G.Triple) (i : G.Party) : Option G.Triple := if i ∈ corrupt then some (share i) else none

def said (Q : Vector G.Party G.t) (msgs : Vector Bits G.t) : List Bits :=
  ((List.finRange G.t).filter (Q[·] ∉ corrupt)).map (msgs[·])

/-- The digest of a run, if its members are distinct and the honest ones' messages `ms` all have this digest. -/
def agreed (pk : PK G.C.P) (Q : Vector G.Party G.t) (ms : List Bits) : Prog G.C.O (Option G.C.Mu) := do
  let mu ← G.C.digest pk (ms.headD [])
  let mus ← mapList (G.C.digest pk) ms
  pure (if Q.toList.Nodup ∧ mus.all (· = mu) then some mu else none)

def input (share : G.Party → G.Triple) (Q : Vector G.Party G.t) (shares : Vector G.Triple G.t) : G.Triple :=
  G.interpolate Q fun p => if Q[p] ∈ corrupt then shares[p] else share Q[p]

/-- The key check, and signing with the interpolated key. -/
def box (pk : PK G.C.P) (mu : G.C.Mu) (x : G.Triple) : Prog G.C.O (Outcome G.C) := do
  let ω ← GF.random
  let v := ω * (x[2] + x[1] ^ 3 + x[1] * x[0])
  if v ≠ 0 then pure (.badKey (← bits 128) v) else
  pure (.ok (← signWith G.C x[0].val pk mu (← bits _)))

def Outcome.stuck {C : Ctx} : Outcome C → Bool | .ok o => o.2.isNone | _ => false

def oracles (k : G.C.Key) (pk : PK G.C.P) (share : G.Party → G.Triple) :
    (q : Call G) → State → Prog G.C.O ((Api G).R q × State)
  | .ro q, s => do pure (← ask (S := G.C.O) q, s)
  | .sign msg, s => do pure (← G.C.signBits false k pk msg, { s with signed := msg :: s.signed })
  | .run Q msgs shares, s => do
    match ← agreed pk Q (said corrupt Q msgs) with
    | none => pure (.refused, s)
    | some mu =>
      let o ← box pk mu (input corrupt share Q shares)
      pure (o, { s with runs := said corrupt Q msgs :: s.runs, stuck := s.stuck || o.stuck })

def play (A : Forger G) : Prog G.C.O (PK G.C.P × (Bits × List Bits) × State) := do
  let (k, pk) ← G.C.keyGen
  let share ← G.deal ⟨k⟩
  pure (pk, ← (A pk (leak corrupt share)).simulate (oracles corrupt k pk share) {})

/-- `N(msg)`: the runs that every honest member joined on `msg`, and the owner's calls on it. -/
def timesSigned (s : State) (msg : Bits) : Nat := s.runs.countP (·.all (· = msg)) + s.signed.countP (· = msg)

/-- The forger wins with more than `N(msg)` distinct valid signatures. Unless `strong`, `N(msg)` must be zero. -/
def game (strong : Bool) (A : Forger G) : Prog G.C.O Bool := do
  let (pk, (msg, σs), s) ← play corrupt A
  let oks ← mapList (G.C.verifyBits pk msg) σs
  pure (oks.all id && decide σs.Nodup && decide (timesSigned s msg < σs.length) && (strong || timesSigned s msg == 0))

/-- The event of the paper's `ε_⊥`. -/
def getsStuck (A : Forger G) : Prog G.C.O Bool := do pure (← play corrupt A).2.2.stuck

/-! ## The assumptions -/

abbrev Log := List (Bits × Option Bits)

def forged (strong : Bool) (pk : PK C.P) (out : Bits × Bits) (l : Log) : Prog C.O Bool := do
  let ok ← C.verifyBits pk out.1 out.2
  pure (ok && if strong then !l.contains (out.1, some out.2) else !(l.map (·.1)).contains out.1)

/-- EUF-CMA or SUF-CMA for randomised v3 (see `IsFaest`). -/
def cmaGame (strong : Bool) (B : C.WForger) : Prog C.O Bool := do
  let (k, pk) ← C.keyGen
  let r ← (B pk).simulate (C.wireOracles false k pk) []
  forged C strong pk r.1 r.2

inductive PrfQ where
  | ro (q : Query)
  | prf (x : Bits)

abbrev PrfSig : Sig := ⟨PrfQ, fun | .ro _ => C.Ans | .prf _ => Coins C⟩

/-- `H₃(x ‖ ρ)` for a fresh secret `ρ`, or a uniform string. For one call this is the usual PRF game. -/
def world (real : Bool) : (q : PrfQ) → Prog C.O ((PrfSig C).R q)
  | .ro q => ask (S := C.O) q
  | .prf x => if real then (bits C.P.lam).bind fun ρ => C.hash .H3 (x ++ toBits ρ) _ else bits _

def advPrf (H : Query → C.Ans) (D : Prog (PrfSig C) Bool) : Rat :=
  probWith H (D.lift (world C false)) - probWith H (D.lift (world C true))

/-! ## The reductions. Each runs the forger once. -/

/-- `pub` and `a`, as the verifier computes them from a signature. -/
def recompute (pk : PK C.P) (mu : C.Mu) (σ : Signature C.P) : Prog C.O (C.Pub × Vector C.K 7) := do
  let iv ← C.hash .H4 (C.zH4 σ.ivpre mu) 128
  let δ : C.Chal := σ.ch3.setWidth _
  let uh ← C.uhash iv
  let rc ← C.reconstruct iv uh δ σ.coms σ.nodes.toList σ.c σ.cmult
  let ch1 ← C.hash .H21 (C.z1 mu rc.com σ.c σ.cmult σ.ivpre) _
  let vt := C.dTilde ch1 rc (C.delta δ) σ.ut
  let ch2 ← C.hash .H22 (C.z2 ch1 σ.ut vt σ.d) _
  pure (⟨σ.ivpre, C.openedComs δ σ.coms (C.leaves uh iv (C.openedKeys iv δ σ.nodes.toList)), σ.c, σ.cmult, σ.d, σ.ut, vt, ch2⟩,
    #v[C.owfVerify pk σ.d rc.Q rc.qbar ch2 (C.delta δ) σ.a] ++ σ.a)

def replay (pk : PK C.P) (mu : C.Mu) : Option Bits → Prog C.O (Outcome C)
  | none => pure .refused
  | some σ => do pure (.ok (← recompute C pk mu (.read C.P σ), some (.read C.P σ)))

/-- The simulator says whether it wants a signature for a run or for the owner. -/
inductive SimQ where
  | ro (q : Query)
  | sign (forRun : Bool) (msg : Bits)

abbrev SimSig : Sig := ⟨SimQ, fun | .ro _ => C.Ans | .sign .. => Option Bits⟩

def inSim (p : Prog C.O α) : Prog (SimSig C) α := p.lift (S := C.O) fun q => ask (S := SimSig C) (.ro q)
def inPrf (p : Prog C.O α) : Prog (PrfSig C) α := p.lift (S := C.O) fun q => ask (S := PrfSig C) (.ro q)

/-- `share` is a sharing of a dummy key. -/
def simulator (pk : PK G.C.P) (share : G.Party → G.Triple) : (q : Call G) → Prog (SimSig G.C) ((Api G).R q)
  | .ro q => ask (S := SimSig G.C) (.ro q)
  | .sign msg => ask (S := SimSig G.C) (.sign false msg)
  | .run Q msgs shares => do
    match ← inSim G.C (agreed pk Q (said corrupt Q msgs)) with
    | none => pure .refused
    | some mu =>
      if input corrupt share Q shares = G.interpolate Q fun p => share Q[p] then
        inSim G.C (replay G.C pk mu (← ask (S := SimSig G.C) (.sign true ((said corrupt Q msgs).headD []))))
      else inSim G.C do
        let v ← GF.random
        pure (Outcome.badKey (← bits 128) v)

def simulated (A : Forger G) (pk : PK G.C.P) : Prog (SimSig G.C) (Bits × List Bits) := do
  let share ← inSim G.C (G.deal 0)
  (A pk (leak corrupt share)).lift (simulator corrupt pk share)

def record (ro : Query → Prog S C.Ans) (sign : Bool → Bits → Prog S (Option Bits)) :
    (q : SimQ) → Log → Prog S ((SimSig C).R q × Log)
  | .ro q, l => (ro q).bind fun a => .pure (a, l)
  | .sign b msg, l => (sign b msg).bind fun σ => .pure (σ, (msg, σ) :: l)

/-- The first signature that the oracle did not return for this message. -/
def pick (out : Bits × List Bits) (l : Log) : Bits × Bits := (out.1, (out.2.find? fun σ => !l.contains (out.1, some σ)).getD [])

def reduction (A : Forger G) : G.C.WForger := fun pk => do
  let r ← (simulated corrupt A pk).simulate
    (record G.C (fun q => ask (S := G.C.WSig) (.ro q)) fun _ msg => ask (S := G.C.WSig) (.sign msg)) []
  pure (pick r.1 r.2)

def prfSign (k : C.Key) (pk : PK C.P) : Bool → Bits → Prog (PrfSig C) (Option Bits)
  | false, msg => inPrf C (C.signBits false k pk msg)
  | true, msg => do
    let mu ← inPrf C (C.digest pk msg)
    let t ← ask (S := PrfSig C) (.prf (C.skPrefix pk.x ++ toBits k ++ toBits mu))
    pure ((← inPrf C (signWith C k pk mu t)).2.map Signature.toBits)

/-- The game of `reduction`, with the coins of the runs taken from the oracle. -/
def experiment (strong : Bool) (A : Forger G) : Prog (PrfSig G.C) Bool := do
  let (k, pk) ← inPrf G.C G.C.keyGen
  let r ← (simulated corrupt A pk).simulate (record G.C (fun q => ask (S := PrfSig G.C) (.ro q)) (prfSign G.C k pk)) []
  inPrf G.C (forged G.C strong pk (pick r.1 r.2) r.2)

/-- Pass on only call number `j`. Answer the earlier ones with `H₃` and the later ones uniformly. -/
def hybrid : Prog (PrfSig C) α → (j : Nat) → Prog (PrfSig C) α
  | .pure a, _ => .pure a
  | .unif n k, j => .unif n fun i => hybrid (k i) j
  | .query (.ro q) k, j => .query (.ro q) fun r => hybrid (k r) j
  | .query (.prf x) k, 0 => .query (.prf x) fun r => inPrf C ((k r).lift (world C false))
  | .query (.prf x) k, j + 1 => (inPrf C (world C true (.prf x))).bind fun r => hybrid (k r) j

/-- Two different messages of one run. -/
def clash (s : State) : Bits × Bits :=
  ((s.runs.flatMap fun ms => ms.map (·, ms.headD [])).find? fun p => p.1 ≠ p.2).getD ([], [])

def collisionFinder (A : Forger G) : Prog G.C.O (Bits × Bits) := do
  let (pk, _, s) ← play corrupt A
  pure (G.C.z0 pk (clash s).1, G.C.z0 pk (clash s).2)

/-! ## The statements -/

def Call.isRun : Call G → Bool | .run .. => true | _ => false
def Call.isRunOrSign : Call G → Bool | .ro _ => false | _ => true
def PrfQ.isPrf : PrfQ → Bool | .prf _ => true | _ => false

/-- Quantify over parameter sets, tables, `n < 2^λ`, fewer than `t` corrupt parties, and fixed hash functions. -/
def ForAllDirect (P : (G : Group) → List G.Party → (Query → G.C.Ans) → Prop) : Prop :=
  ∀ (s : ParamSet) (T : Tables s.params) (skWithX : Bool) (n t : Nat), n < 2 ^ s.params.lam →
    let G : Group := ⟨faest s T skWithX, n, t, 0, false⟩
    G.C.TablesOK → ∀ corrupt : List G.Party, corrupt.length < t → ∀ H, P G corrupt H

/-- Existential and strong unforgeability, for at most `qs` runs, refused ones included. -/
def DirectUnforgeable : Prop := ForAllDirect fun G corrupt H => ∀ (strong : Bool) (A : Forger G) (qs : Nat),
  (∀ pk shares, (A pk shares).AtMost Call.isRun qs) →
  probWith H (game corrupt strong A) ≤ probWith H (cmaGame G.C strong (reduction corrupt A))
    + (Ctx.sumTo qs fun j => advPrf G.C H (hybrid G.C (experiment corrupt strong A) j))
    + probWith H (G.C.collisionGame (collisionFinder corrupt A)) + probWith H (getsStuck corrupt A)
    + 3 * (qs : Rat) / 2 ^ G.C.P.lam

/-- One signing query for each run or call of the owner, and one PRF query for each distinguisher. -/
def DirectResources : Prop := ∀ (G : Group) (corrupt : List G.Party) (A : Forger G),
  (∀ n, (∀ pk shares, (A pk shares).AtMost Call.isRunOrSign n) → ∀ pk, (reduction corrupt A pk).AtMost Ctx.WQ.isSign n) ∧
  ∀ strong j, (hybrid G.C (experiment corrupt strong A) j).AtMost PrfQ.isPrf 1

/-- `signWith` is v3's signer, and `cmaGame` is the game of v3's theorems. -/
def IsFaest : Prop := ∀ C : Ctx,
  (∀ k pk msg rho, C.sign k pk msg rho = do
    let mu ← C.digest pk msg
    pure (← signWith C k pk mu (← C.hash .H3 (C.zH3 pk.x k mu rho) _)).2) ∧
  ∀ B, probROM (cmaGame C false B) = C.advEUFWire false B ∧ probROM (cmaGame C true B) = C.advSUFWire false B

/-- A run of honest members on one message passes the key check, and if it finds a counter, v3's verifier accepts. -/
def DirectWorks : Prop := ForAllDirect fun G corrupt H => ∀ (Q : Vector G.Party G.t) msg shares s,
  Q.toList.Nodup → (∀ p : G.Slot, Q[p] ∉ corrupt) → probWith H (do
    let (k, pk) ← G.C.keyGen
    let share ← G.deal ⟨k⟩
    let r : Outcome G.C × State ← oracles corrupt k pk share (.run Q (.replicate _ msg) shares) s
    match r.1 with
    | .ok o => o.2.elim (pure true) fun σ => G.C.verifyBits pk msg σ.toBits
    | _ => pure false) = 1

/-- A run does not excuse a forgery on `msg` if some honest member joined it on another message: the forger still wins
whenever its signature is valid. -/
def OtherRunsDoNotCount : Prop := ForAllDirect fun G corrupt H => ∀ strong Q msgs shares msg (B : PK G.C.P → Bits),
  (∃ m ∈ said corrupt Q msgs, m ≠ msg) →
  probWith H (game corrupt strong fun pk _ => .query (.run Q msgs shares) fun _ => pure (msg, [B pk])) =
    probWith H do let (_, pk) ← G.C.keyGen; G.C.verifyBits pk msg (B pk)

/-- Nor does a call of the owner on another message. -/
def OwnerElsewhereDoesNotCount : Prop := ForAllDirect fun G corrupt H => ∀ strong m msg (B : PK G.C.P → Bits), m ≠ msg →
  probWith H (game corrupt strong fun pk _ => .query (.sign m) fun _ => pure (msg, [B pk])) =
    probWith H do let (_, pk) ← G.C.keyGen; G.C.verifyBits pk msg (B pk)

/-- A run counts once: after it, two different valid signatures win the strong game. -/
def RunCountsOnce : Prop := ForAllDirect fun G corrupt H => ∀ Q msgs shares msg (B B' : PK G.C.P → Bits), (∀ pk, B pk ≠ B' pk) →
  probWith H (game corrupt true fun pk _ => .query (.run Q msgs shares) fun _ => pure (msg, [B pk, B' pk])) =
    probWith H do let (_, pk) ← G.C.keyGen; pure ((← G.C.verifyBits pk msg (B pk)) && (← G.C.verifyBits pk msg (B' pk)))

/-- With `t` corrupt parties the forger holds the key: it wins as often as a string made from the key verifies. -/
def DirectSharp : Prop := ∀ (s : ParamSet) (T : Tables s.params) (skWithX : Bool) (n t : Nat), n < 2 ^ s.params.lam → 0 < t →
  let G : Group := ⟨faest s T skWithX, n, t, 0, false⟩
  G.C.TablesOK → ∀ v : Vector G.Party G.t, v.toList.Nodup → ∀ H strong msg (B : G.C.Key → PK G.C.P → Bits),
  probWith H (game v.toList strong fun pk sh => pure (msg, [B (G.interpolate v fun p => (sh v[p]).getD default)[0].val pk])) =
    probWith H do let (k, pk) ← G.C.keyGen; G.C.verifyBits pk msg (B k pk)

end Faest.Unmodified
