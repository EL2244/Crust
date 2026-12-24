import Potluck.Spec.QuantumGame
import Potluck.Spec.SingleReductions
import Faest.Spec.QSUF
/-!
# The reductions against quantum forgers with presignatures

Each reduction makes all `qp` presignatures classically, and then runs the forger once. It answers each hash
query of the forger by one query of its own and a lookup; `pkAdv` does more for `H₅`. Lists stand for
dictionaries. None of them searches a key space.
The game numbers are those of `app:qrom`. `Draft`, `Token` and `sigOf` come from
`SingleReductions.lean`, and `overrideCap`, `unmask` and `gateValue` from `Faest/Spec/QReductions.lean`.
-/
namespace Faest.Quantum
open Prog hiding pure bind
open Single (Draft Token sigOf openingOf)
variable (C : Ctx) {S : Sig} {d : Nat} {α : Type}

/-! ## Running the forger on presignatures that were made in advance -/

structure Session (C : Ctx) where
  pub : C.Pub
  a : Vector C.K 7
  /-- the signature for a digest, and the points of `H₂³` to overwrite -/
  fin : C.Mu → Prog C.O (Option (Signature C.P) × Cache C.P.M)

structure Live (C : Ctx) where
  count : Nat := 0
  used : List Nat := []
  signed : C.Signed := []
  /-- the overwritten points -/
  prog : Cache C.P.M := []

/-- The oracle, overwritten by `ov`. -/
def askOver (ov : Query → Option C.Ans) (q : Query) : Prog C.O C.Ans :=
  match ov q with
  | some a => .pure a
  | none => ask (S := C.O) q

def noPub : C.Pub := ⟨0, [], .replicate _ 0, .replicate _ 0, 0, .replicate _ 0, .replicate _ 0, 0⟩

def oracles (pk : PK C.P) (ss : List (Session C)) : (q : C.PreQ) → Live C → Prog C.O (C.PreSig.R q × Live C)
  | .ro q, s => (askOver C (s.prog.lookup ·) q).bind fun a => .pure (a, s)
  | .sign _ _, s => .pure (none, s)
  | .pre, s => .pure ((ss[s.count]?.map (·.pub)).getD (noPub C), { s with count := s.count + 1 })
  | .fin j msg, s =>
    match (if j < s.count ∧ j ∉ s.used then ss[j]? else none) with
    | none => .pure (none, s)
    | some x => (C.digest pk msg).bind fun mu => (x.fin mu).bind fun r => .pure (some (x.a, r.1),
      { s with used := j :: s.used, signed := (msg, r.1) :: s.signed, prog := r.2 ++ s.prog })

def online (pk : PK C.P) (ss : List (Session C)) (B : QProg C.PreSig C.P.M d α) : QProg C.O C.P.M d (α × Live C) :=
  B.simulate (oracles C pk ss) (fun s q => s.prog.lookup q) {}

def wins (strong : Bool) (pk : PK C.P) (r : (Bits × Bits) × Live C) : Prog C.O Bool :=
  ((C.verifyBits' pk r.1.1 r.1.2).lift (S := C.O) (askOver C (r.2.prog.lookup ·))).bind fun ok =>
    .pure (ok && C.isFresh strong r.2.signed r.1.1 r.1.2)

def play (strong : Bool) (A : C.QPreForger) (pk : PK C.P) (ss : List (Session C)) : QProg C.O C.P.M A.d Bool :=
  (online C pk ss (A.run pk)).bind fun r => .ofProg (wins C strong pk r)

/-- A session whose grinding loop has its answers already. -/
def fixed (t : Token C) : Session C :=
  ⟨t.1.pub, t.1.a, fun mu => .pure (sigOf C t mu, t.2.zipIdx.map fun e =>
    (⟨.H23, C.z3' t.1.pub.ch2 t.1.a.toList mu (BitVec.ofNat 32 e.2)⟩, e.1))⟩

def tokenOf (p : C.Presig) (ans : List C.Ans) : Token C :=
  (⟨p.pub, p.a, (C.revealed (openingOf C ans)).map fun α => p.keys.getD α 0⟩, ans)

/-- A real presignature, finished with the oracle's values (Game 1) or with fresh ones (Game 2). -/
def session (fresh : Bool) (p : C.Presig) : Session C :=
  ⟨p.pub, p.a, fun mu =>
    if fresh then (C.sampleUntil (2 ^ 32)).bind fun ans => (fixed C (tokenOf C p ans)).fin mu
    else (C.finish p mu).bind fun σ => .pure (σ, [])⟩

/-! ## The distinguisher for the seed tree (Games 2 and 3) -/

/-- `preSign`, with the hidden part of the tree taken from `o`. -/
def treeDraft (k : C.Key) (pk : PK C.P) (lbl : C.Mu) (δ : C.Chal) (o : C.TreeOut) : Prog C.O (Draft C) := do
  let iv ← C.hash .H4 (C.zH4 o.ivpre lbl) 128
  let uh ← C.uhash iv
  let lv := C.leaves uh iv (C.openedKeys iv δ o.nodes)
  let com ← C.hashComs (C.openedComs δ o.coms lv)
  let R := (C.streams iv lv).zipIdx.map fun (l, i) => l.set (C.idx δ i) (o.hid.getD i 0)
  let pre := C.signerPre R o.uhi
  let hs ← mapList (fun (le : C.Key × Nat) => do
      let h0 ← C.h5 iv le.2 le.1
      let h1 ← C.h5 iv le.2 (le.1 ^^^ pre.u.setWidth _)
      pure (h0, h1)) (C.labels pre.Y).zipIdx
  let cmult := C.cmultOf pre.ubar (hs.map (·.1)) (hs.map (·.2))
  let vbar := C.maskShares pre.Y (C.gateRow (hs.map (·.1)))
  let V := C.liftRows pre.Y
  let ch1 ← C.hash .H21 (C.z1 lbl com pre.c cmult o.ivpre) _
  let ut := C.voleHash ch1 (C.bitsToField pre.u) pre.ubar
  let vt := C.voleHash ch1 V vbar
  let w := C.ext pk.x k
  let d := w ^^^ pre.u
  let ch2 ← C.hash .H22 (C.z2 ch1 ut vt d) _
  pure ⟨⟨o.ivpre, C.openedComs δ o.coms lv, pre.c, cmult, d, ut, vt, ch2⟩, C.owfProve pk w V pre.ubar vbar ch2, o.nodes⟩

def treeRO (q : Query) : Prog C.TreeSig C.Ans := ask (S := C.TreeSig) (.ro q)

def treeToken (k : C.Key) (pk : PK C.P) : Prog C.TreeSig (Token C) := do
  let ans ← C.sampleUntil (2 ^ 32)
  let lbl ← (C.label pk).lift (treeRO C)
  let o ← ask (S := C.TreeSig) (.tree lbl (openingOf C ans))
  pure (← (treeDraft C k pk lbl (openingOf C ans) o).lift (treeRO C), ans)

def treeAdv (strong : Bool) (A : C.QPreForger) (qp : Nat) : QProg C.TreeSig C.P.M A.d Bool :=
  (QProg.ofProg C.keyGen).bind fun (k, pk) => (QProg.ofProg (vec (treeToken C k pk) qp)).bind fun ts =>
    (play C strong A pk (ts.toList.map (fixed C))).lift (treeRO C)

/-! ## The simulator without the key (Games 4 to 6) -/

/-- Given `iv_pre` and the revealed keys, sample the other fields and compute the rest as the verifier does. The
record says how to compute the hash of a hidden gate label from the key that the label contains. -/
def simDraft (pk : PK C.P) (lbl : C.Mu) (δ : C.Chal) (o : BitVec 128 × List C.Key) : Prog C.O (Draft C × C.QRec) := do
  let coms ← vec (bits _) C.P.tau
  let c ← vec (bits _) (C.P.tau - 1)
  let cmult ← vec (bits _) 10
  let d ← bits C.P.ell
  let a ← vec ((bits C.P.lam).bind fun x => .pure (⟨x⟩ : C.K)) 6
  let ut ← vec ((bits C.P.lam).bind fun x => .pure (⟨x⟩ : C.K)) 4
  let tail ← vec (bits C.P.M) C.P.nmult
  let iv ← C.hash .H4 (C.zH4 o.1 lbl) 128
  let uh ← C.uhash iv
  let rc ← C.reconstruct iv uh δ coms o.2 c cmult
  let known ← mapList (fun (le : C.Key × Nat) => C.h5 iv le.2 le.1) rc.labels.zipIdx
  let ch1 ← C.hash .H21 (C.z1 lbl rc.com c cmult o.1) _
  let vt := C.dTilde ch1 rc (C.delta δ) ut
  let ch2 ← C.hash .H22 (C.z2 ch1 ut vt d) _
  let a0 := C.owfVerify pk d rc.Q rc.qbar ch2 (C.delta δ) a
  let t : C.Transcript := ⟨o.1, iv, rc.com, c, cmult, ut, vt, d, a0, a, coms, o.2, rc.labels⟩
  pure (⟨⟨o.1, C.openedComs δ coms (C.leaves uh iv (C.openedKeys iv δ o.2)), c, cmult, d, ut, vt, ch2⟩, #v[a0] ++ a, o.2⟩,
    ⟨lbl, ch1, ch2, none, ⟨iv, rc.labels.map (· ^^^ d.setWidth _)⟩, fun e k' =>
      C.gateValue cmult (C.unmask pk (C.ext pk.x k') rc (C.delta δ) ch1 ch2 t) (known.getD e 0) (tail.getD e 0) e⟩)

/-- The oracle `new` of the second-preimage game only samples, so the other reductions answer it themselves. -/
def simToken (pk : PK C.P) : Prog C.SprSig (Token C × C.QRec) := do
  let ans ← C.sampleUntil (2 ^ 32)
  let lbl ← (C.label pk).lift C.sprRO
  let o ← ask (S := C.SprSig) (.new lbl (openingOf C ans))
  let r ← (simDraft C pk lbl (openingOf C ans) o).lift C.sprRO
  pure ((r.1, ans), r.2)

/-- Run a program with its oracle overwritten by `ov`. -/
def overwrite (ov : Query → Option C.Ans) (p : QProg C.O C.P.M d α) : QProg C.O C.P.M d α :=
  (p.simulate (fun q (_ : Unit) => (askOver C ov q).bind fun a => .pure (a, ())) (fun _ => ov) ()).bind (.pure ·.1)

/-- The simulated game. `H₅` is overwritten at the hidden labels that contain a key that passes `sel`. -/
def simGame (strong : Bool) (A : C.QPreForger) (qp : Nat) (pk : PK C.P) (sel : C.Key → Bool) : QProg C.O C.P.M A.d Bool :=
  (QProg.ofProg (vec ((simToken C pk).lift C.sprAnswer) qp)).bind fun ts =>
    overwrite C (C.overrideCap sel { recs := (ts.toList.map (·.2)).reverse })
      (play C strong A pk (ts.toList.map (fixed C ·.1)))

/-- The distinguisher for the public key. It isolates one valid key with a pairwise independent hash. For each
query to `H₅` it tests at most six keys and runs the prover once, or twice as a reversible circuit. -/
def pkAdv (strong : Bool) (A : C.QPreForger) (qp : Nat) (pk : PK C.P) : QProg C.O C.P.M A.d Bool :=
  .unif C.P.lam fun s => (QProg.ofProg (bits C.P.lam)).bind fun a => (QProg.ofProg (bits C.P.lam)).bind fun b =>
    simGame C strong A qp pk fun k' => C.validKey pk k' && (((⟨a⟩ : C.K) * ⟨k'⟩ + ⟨b⟩).val.setWidth s.val == 0)

/-- Run the forger on a uniform public key and simulated presignatures, and then the classical program `f`. -/
def keyless (A : C.QPreForger) (qp : Nat) (f : PK C.P → (Bits × Bits) × Live C → Prog C.O α) :
    QProg C.SprSig C.P.M A.d α :=
  (QProg.ofProg (bits _)).bind fun x => (QProg.ofProg (bits _)).bind fun y =>
  (QProg.ofProg (vec (simToken C ⟨x, y⟩) qp)).bind fun ts =>
    ((online C ⟨x, y⟩ (ts.toList.map (fixed C ·.1)) (A.run ⟨x, y⟩)).bind fun r => .ofProg (f ⟨x, y⟩ r)).lift C.sprRO

/-- The adversary for almost-injectivity (FAEST-EM): the commitments of the leaves that the forgery opens. -/
def injAdv (strong : Bool) (A : C.QPreForger) (qp : Nat) :
    QProg C.O C.P.M A.d (BitVec 128 × C.Mu × List (Nat × C.Com)) :=
  QProg.lift C.sprAnswer <| keyless C A qp fun pk r => do
    let won ← wins C strong pk r
    let σ := Signature.read C.P r.1.2
    let (lbl, _, lv) ← Single.reopen C pk σ
    pure (σ.ivpre, lbl, if won then lv.zipIdx.flatMap fun (l, i) =>
      (l.eraseIdx (C.idx (σ.ch3.setWidth _) i)).map fun sc => (i, sc.2) else [])

/-- The adversary for second preimages: compare the tree that the forgery opens with that of each issued
signature that differs from it only in the node keys. -/
def sprAdv (A : C.QPreForger) (qp : Nat) : QProg C.SprSig C.P.M A.d (C.SprCall × (Nat × Nat) × C.Key) :=
  keyless C A qp fun pk r => do
    let σ := Signature.read C.P r.1.2
    let (lbl, iv, _) ← Single.reopen C pk σ
    let δ : C.Chal := σ.ch3.setWidth _
    let forged := C.openedKeys iv δ σ.nodes.toList
    let hits := r.2.signed.findSome? fun e => e.2.bind fun σ' =>
      if { σ' with nodes := σ.nodes } = σ then
        let nodes := σ'.nodes.toList.take (C.revealed δ).length
        let keys := C.openedKeys iv δ nodes
        (C.tweaked.find? fun n => C.secondPreimage iv δ keys n (forged.getD n.1 0)).map fun n =>
          ((⟨lbl, δ, σ.ivpre, nodes⟩ : C.SprCall), n, forged.getD n.1 0)
      else none
    pure (hits.getD (⟨lbl, δ, 0, []⟩, (0, 0), 0))

end Faest.Quantum
