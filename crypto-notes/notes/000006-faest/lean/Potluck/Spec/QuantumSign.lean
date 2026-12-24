import Potluck.Spec.QuantumStatement
/-!
# Ordinary signatures next to presignatures, against quantum forgers

Cases (b) and (c) of the paper's `thm:qrom-full`, proved in `Potluck/Quantum/SignMain.lean`. The header of
`QuantumStatement.lean` applies. The calls to the signer are classical and enter the bounds linearly.

The bounds differ from the paper's in these ways. The presignatures are treated first, so their PRP term is not
multiplied by the loss for `H₃`. The term for ordinary signatures has `200 √(q ε_leaf)` where the paper has
`12 √((q + qs + qp) ε_leaf)`. A forger that finds the key makes a forgery with it, which adds `2^32` to `q` in case (c).

The hash queries that the reductions add are classical. Lists stand for dictionaries.
-/
namespace Faest
namespace Quantum.Sign
open Prog hiding pure bind
variable (C : Ctx) {d : Nat} {α : Type}

/-- Randomised signing: the `ρ` that the forger names is replaced by a uniform one, which it does not see. -/
def drawRho : (q : C.PreQ) → Prog C.PreSig (C.PreSig.R q)
  | .sign msg _ => (bits _).bind fun ρ => ask (S := C.PreSig) (.sign msg ρ)
  | q => ask (S := C.PreSig) q

def randomised (A : C.QPreForger) : C.QPreForger := ⟨A.d, fun pk => (A.run pk).lift (drawRho C)⟩

abbrev Memo := List ((Bits × C.Key) × Option (Signature C.P))

def again : (q : C.PreQ) → Memo C → Prog C.PreSig (C.PreSig.R q × Memo C)
  | .sign msg ρ, tb =>
    match tb.lookup (msg, ρ) with
    | some σ => .pure (σ, tb)
    | none => (ask (S := C.PreSig) (.sign msg ρ)).bind fun σ => .pure (σ, ((msg, ρ), σ) :: tb)
  | q, tb => (ask (S := C.PreSig) q).bind fun r => .pure (r, tb)

/-- A repeated pair `(msg, ρ)` is answered from memory. -/
def remembered (A : C.QPreForger) : C.QPreForger :=
  ⟨A.d, fun pk => ((A.run pk).simulate (again C) (fun _ _ => none) []).bind (.pure ·.1)⟩

def viaRO (p : Prog C.O α) : Prog C.PreSig α := p.lift (S := C.O) fun q => ask (S := C.PreSig) (.ro q)

/-! ## The tests of the presignatures have the key, and sign with it -/

def signer (k : C.Key) (pk : PK C.P) : (q : C.PreQ) → C.Signed → Prog C.PreSig (C.PreSig.R q × C.Signed)
  | .sign msg ρ, s => (viaRO C (C.sign' k pk msg ρ)).bind fun σ => .pure (σ, (msg, σ) :: s)
  | q, s => (ask (S := C.PreSig) q).bind fun r => .pure (r, s)

/-- The forger together with the ordinary signer. An output that the signer has made stale is dropped. -/
def withSigner (strong : Bool) (A : C.QPreForger) (k : C.Key) : C.QPreForger :=
  ⟨A.d, fun pk => ((A.run pk).simulate (signer C k pk) (fun _ _ => none) []).bind fun r =>
    .pure (if C.isFresh strong r.2 r.1.1 r.1.2 then r.1 else ([], []))⟩

/-- As `Quantum.prpAdv`. -/
def prpAdv (strong : Bool) (A : C.QPreForger) (qp : Nat) (fresh : Bool) (j J : Nat) : QProg C.QPrpSig C.P.M (A.d + A.d) Bool :=
  (QProg.ofProg C.keyGen).bind fun (k, pk) => (QProg.ofProg (C.markedPresig J k pk)).bind fun x =>
    (test C fresh (withSigner C strong A k) qp j k pk x).lift (S := C.O) C.prpRO

/-- As `Quantum.prpSum`. It is 0 without presignatures. -/
def prpSum (strong : Bool) (A : C.QPreForger) (qp : Nat) : Rat :=
  Ctx.sumTo qp fun j => Ctx.sumTo C.nMarked fun J =>
    C.advQPRP (1 / 2 ^ 14) (prpAdv C strong A qp false j J) + C.advQPRP (1 / 2 ^ 14) (prpAdv C strong A qp true j J)

/-! ## For the other reductions, an ordinary signature is a presignature that is finished at once -/

/-- The state counts the presignatures shown and the signatures made. -/
def viaPre (pubs : List C.Pub) : (q : C.PreQ) → Nat × Nat → Prog C.PreSig (C.PreSig.R q × Nat × Nat)
  | .ro q, b => (ask (S := C.PreSig) (.ro q)).bind fun a => .pure (a, b)
  | .pre, b => .pure (pubs.getD b.1 (noPub C), b.1 + 1, b.2)
  | .fin j msg, b =>
    if j < b.1 ∧ j < pubs.length then (ask (S := C.PreSig) (.fin j msg)).bind fun r => .pure (r, b) else .pure (none, b)
  | .sign msg _, b => (ask (S := C.PreSig) .pre).bind fun _ =>
    (ask (S := C.PreSig) (.fin (pubs.length + b.2) msg)).bind fun r => .pure (Option.bind r (·.2), b.1, b.2 + 1)

/-- The forger's own `qp` presignatures are asked for at the start. -/
def withoutSign (qp : Nat) (A : C.QPreForger) : C.QPreForger :=
  ⟨A.d, fun pk => (QProg.ofProg (vec (ask (S := C.PreSig) .pre) qp)).bind fun pubs =>
    ((A.run pk).simulate (viaPre C pubs.toList) (fun _ _ => none) (0, 0)).bind (.pure ·.1)⟩

/-! ## If the forger chooses `ρ`, its queries to `H₃` are watched for the key -/

def keyIn (q : Query) : C.Key := ofBits _ (q.inp.drop (16 + if C.skWithX then C.P.nx else 0))
def hasKey (pk : PK C.P) (q : Query) : Bool := q.tag = .H3 && C.validKey pk (keyIn C q)

/-- Measure the low `n` bits of `f`. -/
def readBits (f : Fin d → C.Key) : (n : Nat) → (Bits → QProg C.PreSig C.P.M d α) → QProg C.PreSig C.P.M d α
  | 0, k => k []
  | n + 1, k => .measure (fun w => (f w).getLsbD n) fun b => readBits f n fun l => k (l ++ [b])

/-- Sign a message of more than `len` bits with the key `k`. -/
def forge (pk : PK C.P) (len : Nat) (k : C.Key) : Prog C.O (Bits × Bits) :=
  let msg := List.replicate (len + 1) false
  (C.digest pk msg).bind fun mu => (C.preSign k pk 0 0).bind fun p => (C.finish p mu).bind fun σ =>
    .pure (msg, (σ.map Signature.toBits).getD [])

def keyOfCall (pk : PK C.P) : C.PreQ → Option C.Key
  | .ro q => if hasKey C pk q then some (keyIn C q) else none
  | _ => none

def lengthOfCall : C.PreQ → Nat
  | .sign msg _ | .fin _ msg => msg.length
  | _ => 0

/-- Before each query, measure whether it holds a valid key. If so, measure the key and forge with it. If not,
such inputs have no amplitude; blanking them only helps the proof, and a circuit omits it. `len` is the length of
the longest message signed so far. -/
def watch (pk : PK C.P) : QProg C.PreSig C.P.M d (Bits × Bits) → (len : Nat) → QProg C.PreSig C.P.M d (Bits × Bits)
  | .pure a, _ => .pure a
  | .unif n k, len => .unif n fun i => watch pk (k i) len
  | .gate U h k, len => .gate U h (watch pk k len)
  | .measure b k, len => .measure b fun r => watch pk (k r) len
  | .query q k, len =>
    match keyOfCall C pk q with
    | some key => .ofProg (viaRO C (forge C pk len key))
    | none => .query q fun r => watch pk (k r) (max len (lengthOfCall C q))
  | .qquery x put h k, len => .measure (fun w => hasKey C pk (x w)) fun found =>
    if found then readBits C (fun w => keyIn C (x w)) C.P.lam fun l => .ofProg (viaRO C (forge C pk len (ofBits _ l)))
    else .qquery (fun w => if hasKey C pk (x w) then ⟨.H3, []⟩ else x w) put
      (fun y w => by simp only [h y w, and_self]) (watch pk k len)

def watched (A : C.QPreForger) : C.QPreForger := ⟨A.d, fun pk => watch C pk (A.run pk) 0⟩

/-! ## The bounds -/

/-- The commitment of the first leaf. -/
def firstLeaf (iv : BitVec 128) (uh : BitVec (3 * C.P.lam)) (r : C.Key) : C.Com :=
  (C.leafCommit uh iv 0 ((C.expandTree iv (fun _ => false) (C.noKeys.setIfInBounds 0 r)).getD (C.P.pos 0 0) 0)).2

/-- The paper's `ε_leaf`, a property of AES: two uniform roots give the same first commitment. -/
def leafClash : Rat := Prog.prob do
  let iv ← bits _
  let uh ← bits _
  pure (firstLeaf C iv uh (← bits _) == firstLeaf C iv uh (← bits _))

/-- The node `n` levels above the first leaf. -/
def above (n : Nat) : Nat := C.P.L / 2 ^ n - 1

/-- The first commitment, from the expansion `s` of the key `n` levels above its leaf. -/
def walk (iv : BitVec 128) (uh : BitVec (3 * C.P.lam)) : (n : Nat) → (s : BitVec (4 * C.P.lam)) → C.Com
  | 0, s => if C.P.em then s.setWidth _ else (C.leafHash uh (s.extractLsb' 0 _) (s.extractLsb' C.P.lam _)).setWidth _
  | n + 1, s => walk iv uh n (C.prg (s.extractLsb' (if above C n % 2 = 1 then 0 else C.P.lam) _) iv (above C n) _)

/-- Walk down from the key of the PRP oracle, and from a uniform root, and compare. This takes at most 256 blocks. -/
def leafAdv (n : Nat) : Prog PrpSig Bool := do
  let iv ← bits _
  let uh ← bits _
  let blocks ← mapList (fun tj => ask (S := PrpSig) (Ctx.ivAdd iv tj.1 tj.2)) (Ctx.prgSet (above C n) (4 * C.P.lam))
  pure (walk C iv uh n (Ctx.join _ 0 blocks) == walk C iv uh C.P.L.log2 (C.prg (← bits _) iv 0 _))

/-- `r` bounds the root of `(q + 1) ε_leaf`. -/
def Root (q : Nat) (r : Rat) : Prop := 0 ≤ r ∧ ((q : Rat) + 1) * leafClash C ≤ r ^ 2

def isSignOf (msg : Bits) : C.PreQ → Bool
  | .sign m _ => m == msg
  | _ => false

/-- At most `qrep` ordinary signatures on each message. -/
def Repeats (A : C.QPreForger) (qrep : Nat) : Prop := ∀ pk msg, (A.run pk).AtMost (isSignOf C msg) (fun _ => false) qrep

/-- At most `q3` queries to `H₃`. -/
def Seeks (A : C.QPreForger) (q3 : Nat) : Prop := ∀ pk, (A.run pk).AtMost (Ctx.PreQ.isRO .H3) (·.tag = .H3) q3

variable (strong : Bool) (B : C.QPreForger) (q q3 qrep qs n : Nat) (E r t : Rat)

/-- The term for the tree: the assumption itself, or `nh · τ · n` additive PRP advantages. -/
def treeTerms : List Rat :=
  [C.advQTree (1 / 2 ^ 10) (treeAdv C strong B n),
   3 / 2 * Ctx.sumTo C.nh fun l => Ctx.sumTo (C.P.tau * n) fun J =>
     C.advQPRP 0 (C.qPrpAdv (C.qMuAdv (treeAdv C strong B n) l) J)]

/-- About half of the paper's `ε`, without its term for presignatures. -/
noncomputable def eps : Rat :=
  23 * C.P.lam * (keyTerms C strong B n + stat C q n) + 17 / 16 * E + 200 * qs * r / 2 ^ 64

noncomputable def epsRandomised : Rat :=
  (1 + t) * eps C strong B q qs n E r + (1 + 1 / t) * (4 * q3 ^ 2 * qrep / 2 ^ C.P.lam)

noncomputable def epsChosen : Rat := ((q3 : Rat) + 1) * eps C strong B (q + 2 ^ 32) qs n E r

/-- Treating the presignatures doubles the rest of the bound. -/
def twice (qp : Nat) : Rat := if qp = 0 then 1 else 2

end Quantum.Sign
open Quantum.Sign

/-- As `ForAllQPre`, for forgers that also ask for `qs` ordinary signatures. -/
def ForAllQSign (P : (C : Ctx) → Bool → C.QPreForger → (q qs qp : Nat) → Prop) : Prop :=
  ∀ (s : ParamSet) (T : Tables s.params) (skWithX strong : Bool),
    let C := faest s T skWithX
    C.TablesOK → C.WtreeInjective → ∀ A q qs qp, C.QPreBounded A q qs qp → qp + qs ≤ 2 ^ 64 → P C strong A q qs qp

/-- Randomised signing. With `qp = 0` this is EUF-CMA or SUF-CMA. The paper takes `t = 1`. -/
def QSignRandomised : Prop := ForAllQSign fun C strong A q qs qp =>
  let R := remembered C (randomised C A)
  let B := withoutSign C qp R
  ∀ q3 qrep r t, Seeks C A q3 → Repeats C A qrep → Root C q r → 0 < t → ∀ E ∈ treeTerms C strong B (qp + qs),
    probQROM (C.qPreGame strong (randomised C A)) ≤
      twice qp * epsRandomised C strong B q q3 qrep qs (qp + qs) E r t + 9 * prpSum C strong R qp

/-- The forger chooses `ρ`, which covers deterministic signing. For each query to `H₃` the reductions built from `B`
evaluate the one-way function twice. The `2^32` is the worst case of the grinding loop in `forge`. -/
def QSignChosen : Prop := ForAllQSign fun C strong A q qs qp =>
  let R := remembered C A
  let B := withoutSign C qp (watched C R)
  ∀ q3 r, Seeks C A q3 → Root C (q + 2 ^ 32) r → ∀ E ∈ treeTerms C strong B (qp + qs),
    probQROM (C.qPreGame strong A) ≤ twice qp * epsChosen C strong B q q3 qs (qp + qs) E r + 9 * prpSum C strong R qp

/-- Oracle calls. `QPreResources` applies to both forgers `B`. The tests run the signer's grinding loops classically. -/
def QSignResources : Prop := ForAllQSign fun C strong A q qs qp =>
  C.QPreBounded (withoutSign C qp (remembered C (randomised C A))) q 0 (qp + qs) ∧
  C.QPreBounded (withoutSign C qp (watched C (remembered C A))) (q + 2 ^ 32) 0 (qp + qs) ∧
  ∀ R ∈ [remembered C (randomised C A), remembered C A], ∀ fresh j J,
    (prpAdv C strong R qp fresh j J).AtMost Ctx.QPrpQ.isPrp (fun _ => false) 32 ∧
    QCounts isPrpRO (fun t => q + 2 ^ 11 * (qp + qs + 2) + if t = .H23 then 2 ^ 32 * (qp + qs) else 0) (fun _ => q)
      (prpAdv C strong R qp fresh j J)

/-- `ε_leaf` from single-key security of AES against classical distinguishers, one for each key on the path. -/
def QLeafClash : Prop := ∀ (s : ParamSet) (T : Tables s.params) (b : Bool),
  let C := faest s T b
  C.P.L.log2 ≤ 15 ∧ (∀ n, (leafAdv C n).AtMost (fun _ => true) 8) ∧
    ∀ ε, (∀ n ≤ C.P.L.log2, C.advPRP 0 (leafAdv C n) ≤ ε) → leafClash C ≤ 17 * ε + 1 / 2 ^ C.P.lam

/-- Every forger meets `Seeks`, `Repeats` and `Root` with trivial values, and `ε_leaf ≥ 2^-λ`. See also `SignWitness`. -/
def QSignHypotheses : Prop := ForAllQSign fun C _ A q qs _ =>
  Seeks C A q ∧ Repeats C A qs ∧ Root C q (q + 1) ∧ 1 / 2 ^ C.P.lam ≤ leafClash C

/-! ## What the bounds give -/

namespace Quantum.Sign
variable (C : Ctx) (strong : Bool) (B : C.QPreForger) (n : Nat)

/-- Generic search with `p` quantum cipher calls, and `2^22` classical ones for each of `N` signatures. -/
def generic (N : Nat) (p : Rat) : Rat := (64 * p ^ 2 + 8 * (2 ^ 22 * N)) / 2 ^ C.P.lam

/-- Quantum cipher calls for each query of the forger, for the key terms together and for each other reduction. The
one-way function takes one or two calls. `pkAdv` evaluates it up to 14 times, and `watch` twice. -/
def calls (watching : Bool) : Rat × Rat :=
  if watching then (if C.P.lam = 128 then (18, 3) else (34, 5)) else (if C.P.lam = 128 then (16, 1) else (30, 1))

/-- The paper's heuristic, which is not proved, for a forger with `q` quantum cipher calls: no reduction built from `B`
beats generic search, and `ε_leaf ≤ 2^(5-λ)`. Lookups and the reversible prover are not charged. `IdealLeaf` proves the value
of `ε_leaf` for an ideal cipher. -/
def Generic (watching : Bool) (N q : Nat) : Prop :=
  keyTerms C strong B n ≤ generic C N ((calls C watching).1 * q) ∧ leafClash C ≤ 2 ^ 5 / 2 ^ C.P.lam

def GenericTree (watching : Bool) (N q : Nat) : Prop := Generic C strong B n watching N q ∧
  C.advQTree (1 / 2 ^ 10) (treeAdv C strong B n) ≤ generic C N ((calls C watching).2 * q)

def GenericPRP (watching : Bool) (N q : Nat) : Prop := Generic C strong B n watching N q ∧
  ∀ l J, C.advQPRP 0 (C.qPrpAdv (C.qMuAdv (treeAdv C strong B n) l) J) ≤ generic C N ((calls C watching).2 * q)

end Quantum.Sign

/-- The rows (∗) of `tab:qrom`, or better: up to `N` ordinary signatures and the assumption on the tree. At `N = 2^64` the bound
is at most 1/2 for randomised signing of distinct messages at `q = 2^50, 2^81, 2^113`, and for chosen `ρ` at
`q = 2^26, 2^54, 2^75`. `TightIdeal.lean` has the same figures at the value for the tree that is proved for an ideal cipher. -/
def QSignNumbers : Prop := ForAllQSign fun C strong A q qs qp => qp = 0 → ∀ N, qs ≤ N →
  ((C.P.lam, N, q) ∈ [(128, 2 ^ 64, 2 ^ 50), (192, 2 ^ 64, 2 ^ 81), (256, 2 ^ 64, 2 ^ 113)] → Repeats C A 1 →
    GenericTree C strong (withoutSign C 0 (remembered C (randomised C A))) qs false N q →
    probQROM (C.qPreGame strong (randomised C A)) ≤ 1 / 2) ∧
  ((C.P.lam, N, q) ∈ [(128, 2 ^ 32, 2 ^ 33), (128, 2 ^ 64, 2 ^ 26), (192, 2 ^ 64, 2 ^ 54), (256, 2 ^ 64, 2 ^ 75)] →
    GenericTree C strong (withoutSign C 0 (watched C (remembered C A))) qs true N q → probQROM (C.qPreGame strong A) ≤ 1 / 2)

/-- The second and last rows of `tab:qrom`, from single-key security: randomised signing with any number of repeats
and no presignatures, and chosen `ρ` with `2^e` signatures and presignatures in all (27 for the table's 28 at `λ = 192`,
`e = 64`). The tests of the presignatures sign
while the forger runs, and those cipher calls count as classical. -/
def QSignNumbersPRP : Prop := ForAllQSign fun C strong A q qs qp => ∀ e, qp + qs ≤ 2 ^ e →
  (qp = 0 → (e, q) ∈ [(20, 2 ^ (C.P.lam / 2 - 19)), (32, 2 ^ (C.P.lam / 2 - 25)), (64, 2 ^ (C.P.lam / 2 - 41))] →
    (e = 64 → C.P.lam ≠ 128) → GenericPRP C strong (withoutSign C 0 (remembered C (randomised C A))) qs false (2 ^ e) q →
    probQROM (C.qPreGame strong (randomised C A)) ≤ 1 / 2) ∧
  ((C.P.lam, e, q) ∈ [(128, 20, 2 ^ 28), (128, 32, 2 ^ 24), (192, 20, 2 ^ 49), (192, 32, 2 ^ 45), (192, 64, 2 ^ 27),
      (256, 20, 2 ^ 70), (256, 32, 2 ^ 66), (256, 64, 2 ^ 55)] →
    GenericPRP C strong (withoutSign C qp (watched C (remembered C A))) (qp + qs) true (2 ^ e) q →
    (∀ fresh, ∀ j < qp, ∀ J, C.advQPRP (1 / 2 ^ 14) (prpAdv C strong (remembered C A) qp fresh j J) ≤ generic C (2 ^ e) q) →
    probQROM (C.qPreGame strong A) ≤ 1 / 2)

end Faest
