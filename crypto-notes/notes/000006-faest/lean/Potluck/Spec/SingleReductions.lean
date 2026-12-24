import Potluck.Spec.PreGame
import Faest.Spec.CappedSUF
/-!
# The reductions for FAEST′ with presignatures

Each reduction runs the forger once against a simulated signer, verifies its output, and looks through
what was recorded. None of them searches a key space. As in `Faest/Spec/Reductions.lean`, from which
`logged`, `run`, `sampleUntil` and `candidates` come, lists stand for dictionaries.

The simulated signer chooses the last challenge when it makes a presignature, and programs `H₂³` when
it learns the message. It programs no other oracle.
-/
namespace Faest.Single
open Prog hiding pure bind
variable (C : Ctx) {S : Sig} {α ο τ : Type}

/-! ## The game, over any signer -/

/-- A signer keeps a value of type `τ` for each presignature. -/
inductive SignerQ (C : Ctx) (τ : Type) where
  | ro (q : Query)
  | pre
  | fin (t : τ) (mu : C.Mu)

abbrev SignerSig (τ : Type) : Sig := ⟨SignerQ C τ, fun
  | .ro _ => C.Ans
  | .pre => C.Pub × τ
  | .fin _ _ => Vector C.K 7 × Option (Signature C.P)⟩

def viaRO (p : Prog C.O α) : Prog (SignerSig C τ) α := p.lift (S := C.O) fun q => ask (S := SignerSig C τ) (.ro q)

structure Book (C : Ctx) (τ : Type) where
  /-- `none` once used -/
  presigs : List (Option τ) := []
  /-- ordinary signatures, by `(μ, ρ)` -/
  memo : List ((C.Mu × C.Key) × Option (Signature C.P)) := []
  signed : C.Signed := []
  guesses : List C.Key := []

/-- The key position of a query to `H₃`. -/
def guessOf (q : Query) : List C.Key :=
  if q.tag = .H3 then [ofBits _ (q.inp.drop (16 + if C.skWithX then C.P.nx else 0))] else []

/-- The forger's oracles. An ordinary signature is a presignature that is finished at once. -/
def serve (pk : PK C.P) : (q : C.PreQ) → Book C τ → Prog (SignerSig C τ) (C.PreSig.R q × Book C τ)
  | .ro q, b => do pure (← ask (S := SignerSig C τ) (.ro q), { b with guesses := guessOf C q ++ b.guesses })
  | .sign msg rho, b => do
    let mu ← viaRO C (C.digest pk msg)
    match b.memo.lookup (mu, rho) with
    | some σ => pure (σ, { b with signed := (msg, σ) :: b.signed })
    | none =>
      let p ← ask (S := SignerSig C τ) .pre
      let r ← ask (S := SignerSig C τ) (.fin p.2 mu)
      pure (r.2, { b with memo := ((mu, rho), r.2) :: b.memo, signed := (msg, r.2) :: b.signed })
  | .pre, b => do
    let p ← ask (S := SignerSig C τ) .pre
    pure (p.1, { b with presigs := b.presigs ++ [some p.2] })
  | .fin j msg, b =>
    match b.presigs.getD j none with
    | none => pure (none, b)
    | some t => do
      let mu ← viaRO C (C.digest pk msg)
      let r ← ask (S := SignerSig C τ) (.fin t mu)
      pure (some r, { b with presigs := b.presigs.set j none, signed := (msg, r.2) :: b.signed })

structure Outcome (C : Ctx) where
  msg : Bits
  σ : Signature C.P
  won : Bool
  signed : C.Signed
  guesses : List C.Key

def play (τ : Type) (strong : Bool) (A : C.PreForger) (pk : PK C.P) : Prog (SignerSig C τ) (Outcome C) := do
  let r ← (A pk).simulate (serve C pk) {}
  let σ := Signature.read C.P r.1.2
  let ok ← viaRO C (C.verify' pk r.1.1 σ)
  pure ⟨r.1.1, σ, ok && C.isFresh strong r.2.signed r.1.1 σ.toBits, r.2.signed, r.2.guesses⟩

/-! ## The simulated signer -/

/-- A presignature that can be opened for one challenge only. -/
structure Draft (C : Ctx) where
  pub : C.Pub
  a : Vector C.K 7
  /-- keys of the revealed nodes -/
  nodes : List C.Key

/-- A draft, with the answers that the grinding loop will get. -/
abbrev Token := Draft C × List C.Ans

/-- The oracle as the forger sees it, and the gate labels of each presignature. -/
abbrev SimSt := C.St × List C.Masks

def lastOf (ans : List C.Ans) : C.Key := (ans.getLastD 0).setWidth _
def openingOf (ans : List C.Ans) : C.Chal := if C.admissible (lastOf C ans) then (lastOf C ans).setWidth _ else 0

def sigOf (t : Token C) (mu : C.Mu) : Option (Signature C.P) :=
  if C.admissible (lastOf C t.2) then
    some (C.assemble t.1.pub t.1.a mu (lastOf C t.2) (BitVec.ofNat 32 (t.2.length - 1)) t.1.nodes)
  else none

/-- Program the grinding loop. The flag `bad` records that `chall₂ ‖ a` was already in use. -/
def program (t : Token C) (mu : C.Mu) (st : C.St) : C.St :=
  { st with
    prog := t.2.zipIdx.map (fun e =>
      ((⟨.H23, C.z3' t.1.pub.ch2 t.1.a.toList mu (BitVec.ofNat 32 e.2)⟩ : Query), e.1)) ++ st.prog
    bad := st.bad || st.defined.any fun q =>
      q.tag = .H23 && (toBits t.1.pub.ch2 ++ bitsK t.1.a.toList).isPrefixOf q.inp }

/-- `src` is the oracle of the assumption, and `draft` turns its answer into a presignature. -/
def simSigner (ro : Query → Prog S C.Ans) (src : C.Mu → C.Chal → Prog S ο)
    (draft : C.Mu → C.Chal → ο → Prog C.O (Draft C × C.Masks)) (pk : PK C.P) :
    (q : SignerQ C (Token C)) → SimSt C → Prog S ((SignerSig C (Token C)).R q × SimSt C)
  | .ro q, s => do
    let r ← C.logged ro q s.1
    pure (r.1, r.2, s.2)
  | .pre, s => do
    let ans ← C.sampleUntil (2 ^ 32)
    let lbl ← C.run ro (C.label pk) s.1
    let o ← src lbl.1 (openingOf C ans)
    let r ← C.run ro (draft lbl.1 (openingOf C ans) o) lbl.2
    pure ((r.1.1.pub, r.1.1, ans), r.2, r.1.2 :: s.2)
  | .fin t mu, s => pure ((t.1.a, sigOf C t mu), program C t mu s.1, s.2)

/-- Two presignatures share a hidden gate label. -/
def collide : List C.Masks → Bool
  | [] => false
  | m :: ms => ms.any (m.clash C) || collide ms

def gateQueries (s : SimSt C) : List Query := s.1.log.filter (·.tag = .H5)

/-! ## The distinguisher for the seed tree -/

/-- `preSign`, with the hidden part of the tree taken from `o` and fresh bits for the hashes of the hidden
gate labels. -/
def treeDraft (k : C.Key) (pk : PK C.P) (lbl : C.Mu) (δ : C.Chal) (o : C.TreeOut) :
    Prog C.O (Draft C × C.Masks) := do
  let iv ← C.hash .H4 (C.zH4 o.ivpre lbl) 128
  let uh ← C.uhash iv
  let lv := C.leaves uh iv (C.openedKeys iv δ o.nodes)
  let com ← C.hashComs (C.openedComs δ o.coms lv)
  let R := (C.streams iv lv).zipIdx.map fun (l, i) => l.set (C.idx δ i) (o.hid.getD i 0)
  let pre := C.signerPre R o.uhi
  let known := (C.labels pre.Y).zipIdx.map fun (l, e) =>
    if (C.gamma δ).getLsbD e then l ^^^ pre.u.setWidth _ else l
  let hs ← mapList (fun (le : C.Key × Nat) => do
      let h ← C.h5 iv le.2 le.1
      let ζ ← bits 10
      pure (if (C.gamma δ).getLsbD le.2 then (ζ, h) else (h, ζ))) known.zipIdx
  let cmult := C.cmultOf pre.ubar (hs.map (·.1)) (hs.map (·.2))
  let vbar := C.maskShares pre.Y (C.gateRow (hs.map (·.1)))
  let V := C.liftRows pre.Y
  let ch1 ← C.hash .H21 (C.z1 lbl com pre.c cmult o.ivpre) _
  let ut := C.voleHash ch1 (C.bitsToField pre.u) pre.ubar
  let vt := C.voleHash ch1 V vbar
  let w := C.ext pk.x k
  let d := w ^^^ pre.u
  let ch2 ← C.hash .H22 (C.z2 ch1 ut vt d) _
  pure (⟨⟨o.ivpre, C.openedComs δ o.coms lv, pre.c, cmult, d, ut, vt, ch2⟩,
    C.owfProve pk w V pre.ubar vbar ch2, o.nodes⟩, ⟨iv, known.map (· ^^^ d.setWidth _)⟩)

def treeAdv (strong : Bool) (A : C.PreForger) : Prog C.TreeSig Bool := do
  let (k, pk) ← C.keyGen
  let (o, s) ← (play C _ strong A pk).simulate (simSigner C (fun q => ask (S := C.TreeSig) (.ro q))
    (fun lbl δ => ask (S := C.TreeSig) (.tree lbl δ)) (treeDraft C k pk) pk) ({}, [])
  pure (o.won || s.1.bad || collide C s.2 || (o.guesses ++ C.candidates (gateQueries C s) s.2).contains k)

/-! ## The simulator without the key, and the other three reductions -/

/-- Given `iv_pre` and the revealed keys, sample the other fields and compute the rest as the verifier does. -/
def simDraft (pk : PK C.P) (lbl : C.Mu) (δ : C.Chal) (o : BitVec 128 × List C.Key) :
    Prog C.O (Draft C × C.Masks) := do
  let coms ← vec (bits _) C.P.tau
  let c ← vec (bits _) (C.P.tau - 1)
  let cmult ← vec (bits _) 10
  let iv ← C.hash .H4 (C.zH4 o.1 lbl) 128
  let uh ← C.uhash iv
  let rc ← C.reconstruct iv uh δ coms o.2 c cmult
  let ch1 ← C.hash .H21 (C.z1 lbl rc.com c cmult o.1) _
  let d ← bits C.P.ell
  let ut ← vec ((bits C.P.lam).bind fun x => .pure (⟨x⟩ : C.K)) 4
  let vt := C.dTilde ch1 rc (C.delta δ) ut
  let ch2 ← C.hash .H22 (C.z2 ch1 ut vt d) _
  let a ← vec ((bits C.P.lam).bind fun x => .pure (⟨x⟩ : C.K)) 6
  pure (⟨⟨o.1, C.openedComs δ coms (C.leaves uh iv (C.openedKeys iv δ o.2)), c, cmult, d, ut, vt, ch2⟩,
    #v[C.owfVerify pk d rc.Q rc.qbar ch2 (C.delta δ) a] ++ a, o.2⟩, ⟨iv, rc.labels.map (· ^^^ d.setWidth _)⟩)

/-- `lbl`, `iv` and the leaves that the verifier computes from a signature. -/
def reopen (pk : PK C.P) (σ : Signature C.P) : Prog C.O (C.Mu × BitVec 128 × List (List (C.Key × C.Com))) := do
  let lbl ← C.label pk
  let iv ← C.hash .H4 (C.zH4 σ.ivpre lbl) 128
  let uh ← C.uhash iv
  pure (lbl, iv, C.leaves uh iv (C.openedKeys iv (σ.ch3.setWidth _) σ.nodes.toList))

/-- The oracle `new` of the second-preimage game only samples `iv_pre` and the revealed keys, so the other
reductions answer it themselves (`sprAnswer`). -/
def simRun (strong : Bool) (A : C.PreForger) (pk : PK C.P) :
    Prog C.SprSig ((Outcome C × SimSt C) × C.Mu × BitVec 128 × List (List (C.Key × C.Com))) := do
  let r ← (play C _ strong A pk).simulate
    (simSigner C C.sprRO (fun lbl δ => ask (S := C.SprSig) (.new lbl δ)) (simDraft C pk) pk) ({}, [])
  pure (r, ← (reopen C pk r.1.σ).lift C.sprRO)

/-- The keys that the inverter tests: one for each query to `H₃` and at most seven for each query to `H₅`. -/
def tested (strong : Bool) (A : C.PreForger) (pk : PK C.P) : Prog C.O (List C.Key) := do
  let ((o, s), _, iv, lv) ← (simRun C strong A pk).lift C.sprAnswer
  let d : C.Key := o.σ.d.setWidth _
  let labels := C.labels (C.verifierCols (o.σ.ch3.setWidth _) o.σ.c (C.streams iv lv))
  pure (d :: o.guesses ++ C.candidatesCapped (gateQueries C s) (⟨iv, labels.map (· ^^^ d)⟩ :: s.2))

/-- The adversary for one-wayness. It simulates the random oracle itself. -/
def inverter (strong : Bool) (A : C.PreForger) (pk : PK C.P) : Prog Sig.empty C.Key :=
  ((tested C strong A pk).simulate lazyRO []).bind fun r => .pure ((r.1.find? (C.validKey pk)).getD (.allOnes _))

/-- The adversary for almost-injectivity (FAEST-EM): the commitments of the leaves that the forgery opens. -/
def injAdv (strong : Bool) (A : C.PreForger) : Prog C.O (BitVec 128 × C.Mu × List (Nat × C.Com)) := do
  let (_, pk) ← C.keyGen
  let ((o, _), lbl, _, lv) ← (simRun C strong A pk).lift C.sprAnswer
  pure (o.σ.ivpre, lbl, if o.won then lv.zipIdx.flatMap fun (l, i) =>
    (l.eraseIdx (C.idx (o.σ.ch3.setWidth _) i)).map fun sc => (i, sc.2) else [])

/-- The adversary for second preimages (strong unforgeability): compare the tree that the forgery opens with
that of each issued signature that differs from it only in the node keys. -/
def sprAdv (A : C.PreForger) : Prog C.SprSig (C.SprCall × (Nat × Nat) × C.Key) := do
  let (_, pk) ← C.keyGen
  let ((o, _), lbl, iv, _) ← simRun C true A pk
  let δ : C.Chal := o.σ.ch3.setWidth _
  let forged := C.openedKeys iv δ o.σ.nodes.toList
  let hits := o.signed.findSome? fun e => e.2.bind fun σ' =>
    if { σ' with nodes := o.σ.nodes } = o.σ then
      let nodes := σ'.nodes.toList.take (C.revealed δ).length
      let keys := C.openedKeys iv δ nodes
      (C.tweaked.find? fun n => C.secondPreimage iv δ keys n (forged.getD n.1 0)).map fun n =>
        ((⟨lbl, δ, o.σ.ivpre, nodes⟩ : C.SprCall), n, forged.getD n.1 0)
    else none
  pure (hits.getD (⟨lbl, δ, 0, []⟩, (0, 0), 0))

end Faest.Single
