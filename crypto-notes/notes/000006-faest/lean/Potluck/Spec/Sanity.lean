import Potluck.Spec.Protocol
import Faest.Spec.Instances
/-!
# The statements are not vacuous

The scheme and the protocol produce valid signatures, the games can be won, the bound `f < t` is needed,
and the textbook games are special cases of ours. The proofs are in `Potluck/Checks`.
-/
namespace Faest.Checks
open Prog hiding pure bind

/-- For the twelve parameter sets and all CRT tables with the properties of the specification. -/
def AllSets (P : Ctx → Prop) : Prop := ∀ s T skWithX, (faest s T skWithX).TablesOK → P (faest s T skWithX)

/-- The same for every group with `1 ≤ t` and `n < 2^λ`. -/
def AllGroups (P : Group → Prop) : Prop :=
  AllSets fun C => ∀ n t f records, 1 ≤ t → n < 2 ^ C.P.lam → P ⟨C, n, t, f, records⟩

/-- Equal probabilities, with a random oracle and with every fixed hash function. -/
def Same {m : Nat} (p q : Prog (RO m) Bool) : Prop := probROM p = probROM q ∧ ∀ H, probWith H p = probWith H q

/-! ## A single signer -/

/-- Sign by finishing a fresh presignature. -/
def lateSign (C : Ctx) (k : C.Key) (pk : PK C.P) (msg : Bits) : Prog C.O (Option (Signature C.P)) := do
  let p ← C.freshPresig k pk
  C.finish p (← C.digest pk msg)

def validIfSome (C : Ctx) (pk : PK C.P) (msg : Bits) : Option (Signature C.P) → Prog C.O Bool
  | none => pure true
  | some σ => C.verifyBits' pk msg σ.toBits

/-- Every signature that is produced verifies. -/
def SignaturesVerify : Prop := AllSets fun C => ∀ msg rho,
  Same (do let (k, pk) ← C.keyGen; validIfSome C pk msg (← C.sign' k pk msg rho)) (pure true) ∧
  Same (do let (k, pk) ← C.keyGen; validIfSome C pk msg (← lateSign C k pk msg)) (pure true)

/-- With a random oracle, a signature is produced except with probability `2^-4096`. -/
def SigningSucceeds : Prop := AllSets fun C => ∀ k pk msg rho,
  probROM (do pure (← C.sign' k pk msg rho).isNone) ≤ (1 / 2) ^ 4096 ∧
  probROM (do pure (← lateSign C k pk msg).isNone) ≤ (1 / 2) ^ 4096

/-- The low byte of `vid` is 1 and the high byte is the row of Table 3.2 of the specification. -/
def VidValues : Prop := ∀ s T skWithX, (faest s T skWithX).vid = match (generalizing := false) s with
  | .f128s => 0x0101 | .f128f => 0x0201 | .f192s => 0x0301 | .f192f => 0x0401
  | .f256s => 0x0501 | .f256f => 0x0601 | .em128s => 0x0701 | .em128f => 0x0801
  | .em192s => 0x0901 | .em192f => 0x0a01 | .em256s => 0x0b01 | .em256f => 0x0c01

/-! ## The textbook games -/

/-- The signer chooses `ρ`: zero if `det`, otherwise uniform. -/
def cmaOracles (C : Ctx) (det : Bool) (k : C.Key) (pk : PK C.P) :
    (q : Ctx.WQ) → List (Bits × Option Bits) → Prog C.O (C.WSig.R q × List (Bits × Option Bits))
  | .ro q, s => do pure (← ask (S := C.O) q, s)
  | .sign msg, s => do
    let σ ← C.sign' k pk msg (← C.pickRho det)
    pure (σ.map Signature.toBits, (msg, σ.map Signature.toBits) :: s)

/-- SUF-CMA if `strong`, otherwise EUF-CMA, for FAEST′ on bit strings. -/
def cmaGame (C : Ctx) (strong det : Bool) (A : C.WForger) : Prog C.O Bool := do
  let (k, pk) ← C.keyGen
  let ((msg, σ), signed) ← (A pk).simulate (cmaOracles C det k pk) []
  let ok ← C.verifyBits' pk msg σ
  pure (ok && if strong then !signed.contains (msg, some σ) else !(signed.map (·.1)).contains msg)

def ofCmaQuery (C : Ctx) (det : Bool) : (q : Ctx.WQ) → Prog C.PreSig (C.WSig.R q)
  | .ro q => ask (S := C.PreSig) (.ro q)
  | .sign msg => do
    let σ ← ask (S := C.PreSig) (.sign msg (← C.pickRho det))
    pure (σ.map Signature.toBits)

/-- A textbook forger, as a forger that asks for no presignature. -/
def ofCma (C : Ctx) (det : Bool) (A : C.WForger) : C.PreForger := fun pk => (A pk).lift (ofCmaQuery C det)

def TextbookIsSpecialCase : Prop := ∀ (C : Ctx) strong det A,
  cmaGame C strong det A = C.preGame strong (ofCma C det A) ∧
  ∀ q qs, C.WBounded A q qs → C.PreBounded (ofCma C det A) q qs 0

/-! ## The protocol -/

/-- Compute with the hash functions, from inside the threshold game. -/
def locally (G : Group) {α : Type} (p : Prog G.C.O α) : Prog G.Api α := p.lift fun q => ask (S := G.Api) (.ro q)

def total {ι : Type} {m : Nat} (l : List ι) (f : ι → GF m) : GF m := l.foldr (fun i acc => f i + acc) 0

/-- Signer `i`'s entry in a list that the box opened. -/
def entry {G : Group} {m : Nat} (sid : G.Sid) (l : List (Vector G.K m)) (i : G.Party) : Vector G.K m :=
  l.getD (sid.signers.idxOf i) default

/-- Coordinate `j` of `tk(μ) = Σ (yᵢ + ℓᵢ ŝᵢ(μ))`, from the answers `ys` of the parties `Q`. -/
def combine1 (G : Group) (sid : G.Sid) (b : G.Blob) (mu : G.C.Mu) (Q : List G.Party) (ys : List (Option G.Word))
    (j : Nat) : G.K :=
  total (Q.zip ys) fun (i, y) => (y.getD default).getD j 0 + G.weight Q i * (G.eval (entry sid b.s i) mu).getD j 0

def padsOf {G : Group} : G.Reply → List G.K | .pads _ l => l | _ => []

/-- The revealed nodes `k_α = Σ ℓᵢ (k̂_{i,α} + pad_{i,α})`, from the answers `rs` of the parties `R`. -/
def combine2 (G : Group) (sid : G.Sid) (b : G.Blob) (ch3 : G.C.Key) (R : List G.Party) (rs : List G.Reply) :
    List G.C.Key :=
  (List.range (G.C.revealed (ch3.setWidth _)).length).map fun j => GF.val <|
    total (R.zip rs) fun (i, r) => G.weight R i * ((G.select (entry sid b.k i) ch3).getD j 0 + (padsOf r).getD j 0)

/-- A session, the quorum that answers Round 1, and the signers that answer Round 2. -/
structure Plan (G : Group) where
  sid : G.Sid
  Q : G.Quorum
  R : List G.Party

/-- The coordinator's part of the two signing rounds. -/
def online (G : Group) (pk : PK G.C.P) (p : Plan G) (b : G.Blob) (msg : Bits) :
    Prog G.Api (Option (Signature G.C.P)) := do
  let mu ← locally G (G.C.digest pk msg)
  let ys ← mapList (β := Option G.Word) (fun i => ask (S := G.Api) (.round1 p.sid i p.Q msg)) (G.members p.Q)
  let w := combine1 G p.sid b mu (G.members p.Q) ys
  let a : Vector G.K 7 := Vector.ofFn fun j => w j
  let found ← locally G (G.C.challenge b.pub.ch2 a mu)
  let rs ← mapList (β := G.Reply) (fun i => ask (S := G.Api) (.round2 p.sid i msg a (w (7 + i)))) p.R
  pure (found.map fun (ch3, ctr) => G.C.assemble b.pub a mu ch3 ctr (combine2 G p.sid b ch3 p.R rs))

/-- The honest coordinator of `fig:protocol`, without its final call of Verify. It passes zeros as the inputs of
corrupt parties. -/
def coordinator (G : Group) (pk : PK G.C.P) (p : Plan G) (msg : Bits) : Prog G.Api (Option (Signature G.C.P)) := do
  let o : G.Outcome ← ask (S := G.Api) (.presign p.sid default (.replicate _ ⟨default, default, 0, default⟩))
  match o with
  | .ok b => online G pk p b msg
  | _ => pure none

/-- `Q` is any quorum, and `R` is any `t` or more signers, inside or outside `Q`. -/
def Plan.Valid {G : Group} (p : Plan G) : Prop :=
  p.sid.wellFormed ∧ G.isQuorum p.sid p.Q ∧ p.R.Nodup ∧ G.t ≤ p.R.length ∧ ∀ i ∈ p.R, i ∈ p.sid.signers

/-- The session is new, and the parties that input key shares or answer are honest. -/
def Plan.Fresh {G : Group} (p : Plan G) (s : G.State) : Prop :=
  p.sid ∉ s.seen ∧ (∀ v ∈ s.votes, v.req.sid ≠ p.sid) ∧ ∀ i ∈ p.sid.first.toList ++ G.members p.Q ++ p.R, i ∉ s.corrupt

/-- Share the key, and let the coordinator run one session from the state `s` of the game. -/
def thresholdSign (G : Group) (s : G.State) (p : Plan G) (k : G.C.Key) (pk : PK G.C.P) (msg : Bits) :
    Prog G.C.O (Option (Signature G.C.P)) := do
  let share ← G.deal ⟨k⟩
  let keys ← vec (vec (bits _) _) _
  pure (← (coordinator G pk p msg).simulate (G.oracles k pk share keys) s).1

/-- An honest session gives exactly the distribution of a single signer with uniform coins: no test `D` on the
signature tells them apart, even one that knows the key and may query the hash functions. -/
def SameDistribution : Prop := AllGroups fun G => ∀ s (p : Plan G), p.Valid → p.Fresh s → ∀ k pk msg D,
  Same (thresholdSign G s p k pk msg >>= D) (lateSign G.C k pk msg >>= D)

/-- So the protocol produces a signature that the ordinary verifier accepts. -/
def ProtocolWorks : Prop := AllGroups fun G => ∀ (p : Plan G) msg, p.Valid →
  1 - (1 / 2) ^ 4096 ≤ probROM do
    let (k, pk) ← G.C.keyGen
    let σ ← thresholdSign G {} p k pk msg
    G.C.verifyBits' pk msg ((σ.map Signature.toBits).getD [])

def PlansExist : Prop := ∀ G : Group, G.t ≤ G.n → ∃ p : Plan G, p.Valid

/-! ## The games can be won -/

/-- A forger that finds a key by exhaustive search wins, with nothing but hash queries. -/
def GamesWinnable : Prop := ∀ strong,
  (AllSets fun C => ∃ A, C.PreBounded A (fun _ => 2 ^ 32) 0 0 ∧ 1 - (1 / 2) ^ 4096 ≤ probROM (C.preGame strong A)) ∧
  (AllGroups fun G => ∃ A, G.Bounded A ⟨fun _ => 2 ^ 32, 0, 0, 0, 0, 0⟩ ∧ 1 - (1 / 2) ^ 4096 ≤ probROM (G.game strong A))

/-- Corrupt `t` parties, interpolate the key, and sign the empty message. -/
def thief (G : Group) (victims : Vector G.Party G.t) : G.Forger := fun pk => do
  let loot ← mapList (β := Option G.Secrets) (fun i => ask (S := G.Api) (.corrupt i)) victims.toList
  let x := G.interpolate victims fun p => ((loot.getD p none).map (·.share)).getD default
  let σ ← locally G (G.C.sign' x[0].val pk [] 0)
  pure ([], [(σ.map Signature.toBits).getD []])

/-- With `t` corruptions this efficient forger wins, so the bound `f < t` cannot be relaxed. -/
def ThresholdSharp : Prop := AllGroups fun G => G.t ≤ G.f → ∀ strong victims, victims.toList.Nodup →
  1 - (1 / 2) ^ 4096 ≤ probROM (G.game strong (thief G victims))

end Faest.Checks
