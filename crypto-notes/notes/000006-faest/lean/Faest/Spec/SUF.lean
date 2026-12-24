import Faest.Spec.Bound
/-!
# Strong unforgeability

The forger also wins with a new signature on a message that was signed. One more assumption is
needed, A4: second preimages of the PRG on the revealed part of the seed tree.
-/
namespace Faest
open Prog hiding pure bind

deriving instance DecidableEq for Signature

namespace Ctx
variable (C : Ctx)

def sufGame (A : C.Forger) : Prog C.O Bool := do
  let (k, pk) ← C.keyGen
  let ((msg, σ), signed) ← (A pk).simulate (C.realOracles k pk) []
  let ok ← C.verify pk msg σ
  pure (ok && !signed.contains (msg, some σ))

def advSUF (A : C.Forger) : Rat := probROM (C.sufGame A)

/-! ## A4: second preimages on revealed subtrees -/

/-- One call of the `new` oracle. -/
structure SprCall (C : Ctx) where
  mu : C.Mu
  δ : C.Chal
  ivpre : BitVec 128
  /-- keys of the revealed nodes -/
  nodes : List C.Key
  deriving DecidableEq

inductive SprQ (C : Ctx) where
  | ro (q : Query)
  | new (mu : C.Mu) (δ : C.Chal)

abbrev SprSig : Sig := ⟨SprQ C, fun | .ro _ => C.Ans | .new _ _ => BitVec 128 × List C.Key⟩

def isSprNew : SprQ C → Bool
  | .ro _ => false
  | .new _ _ => true

def sprTag {C : Ctx} (t : Tag) : SprQ C → Bool
  | .ro q => q.tag = t
  | .new _ _ => false

/-- A fresh `iv_pre` and independent uniform keys for the revealed nodes. -/
def sprAnswer : (q : SprQ C) → Prog C.O (C.SprSig.R q)
  | .ro q => ask (S := C.O) q
  | .new _ δ => do
    let ivpre ← bits 128
    let nodes ← vec (bits C.P.lam) (C.revealed δ).length
    pure (ivpre, nodes.toList)

/-- The same, keeping the list of calls. -/
def sprOracles : (q : SprQ C) → List (SprCall C) → Prog C.O (C.SprSig.R q × List (SprCall C))
  | .ro q, s => (C.sprAnswer (.ro q)).bind fun a => .pure (a, s)
  | .new mu δ, s => (C.sprAnswer (.new mu δ)).bind fun o => .pure (o, ⟨mu, δ, o.1, o.2⟩ :: s)

/-- The nodes of the tree with the PRG tweak under which their key is expanded. -/
def tweaked : List (Nat × Nat) :=
  (List.range (C.P.L - 1)).map (fun α => (α, α)) ++
    (List.range C.P.tau).flatMap fun i =>
      (List.range (C.P.N i)).map fun j => (C.P.pos i j, i + C.P.L - 1)

/-- `k'` is a second preimage for node `n.1`, which is revealed or below a revealed node. -/
def secondPreimage (iv : BitVec 128) (δ : C.Chal) (keys : Array C.Key) (n : Nat × Nat) (k' : C.Key) :
    Bool :=
  !C.hidden δ n.1 && k' != keys.getD n.1 0 &&
    C.prg k' iv n.2 (2 * C.P.lam) == C.prg (keys.getD n.1 0) iv n.2 (2 * C.P.lam)

/-- The adversary names one of its calls, a node and a key. -/
def advSPR (B : Prog C.SprSig (SprCall C × (Nat × Nat) × C.Key)) : Rat :=
  probROM do
    let ((t, n, k'), calls) ← B.simulate C.sprOracles []
    let iv ← C.hash .H4 (C.zH4 t.ivpre t.mu) 128
    pure (calls.contains t && C.tweaked.contains n &&
      C.secondPreimage iv t.δ (C.openedKeys iv t.δ t.nodes) n k')

/-! ## The reductions -/

def recordSigs : (q : AdvQ C) → List (Bits × Option (Signature C.P)) →
    Prog C.AdvSig (C.AdvSig.R q × List (Bits × Option (Signature C.P)))
  | .ro q, s => (ask (S := C.AdvSig) (.ro q)).bind fun a => .pure (a, s)
  | .sign msg rho, s => (ask (S := C.AdvSig) (.sign msg rho)).bind fun σ => .pure (σ, (msg, σ) :: s)

/-- Run the forger; if it returns a pair that the signing oracle returned, spoil the signature
(a `chall₃` that fails the grinding check). -/
def guard (A : C.Forger) : C.Forger := fun pk => do
  let ((msg, σ), signed) ← (A pk).simulate C.recordSigs []
  pure (msg, if signed.contains (msg, some σ) then { σ with ch3 := BitVec.allOnes _ } else σ)

/-- The distinguisher for A2*: `treeAdv` without the condition that the message is new. -/
def sufTreeAdv (A : C.Forger) : Prog C.TreeSig Bool := do
  let (k, pk) ← C.keyGen
  let ro (q : Query) : Prog C.TreeSig C.Ans := ask (S := C.TreeSig) (.ro q)
  let ((_, _, ok), st) ← C.simRun ro pk (fun mu δ ch1 ch2 st =>
    (ask (S := C.TreeSig) (.tree mu δ)).bind fun o => C.run ro (C.treeBody k pk mu δ ch1 ch2 o) st)
    (C.guard A)
  pure (ok || st.bad || (C.candidates st.log (st.recs.map (·.masks))).contains k)

/-- `simBody` with `chall₁` and `chall₂` taken from the oracle. -/
def sufBody (pk : PK C.P) (mu : C.Mu) (δ : C.Chal) (ivpre : BitVec 128) (nodes : List C.Key) :
    Prog C.O (Transcript C × C.Ch1 × C.Ch2) := do
  let coms ← vec (bits _) C.P.tau
  let c ← vec (bits _) (C.P.tau - 1)
  let cmult ← vec (bits _) 10
  let d ← bits C.P.ell
  let a ← vec ((bits C.P.lam).bind fun x => .pure (⟨x⟩ : C.K)) 6
  let ut ← vec ((bits C.P.lam).bind fun x => .pure (⟨x⟩ : C.K)) 4
  let iv ← C.hash .H4 (C.zH4 ivpre mu) 128
  let uh ← C.uhash iv
  let rc ← C.reconstruct iv uh δ coms nodes c cmult
  let ch1 ← C.hash .H21 (C.z1 mu rc.com c cmult ivpre) _
  let vt := C.dTilde ch1 rc (C.delta δ) ut
  let ch2 ← C.hash .H22 (C.z2 ch1 ut vt d) _
  pure ({ ivpre := ivpre, iv := iv, com := rc.com, c := c, cmult := cmult, ut := ut, vt := vt, d := d
          a0 := C.owfVerify pk d rc.Q rc.qbar ch2 (C.delta δ) a, a := a
          coms := coms, nodes := nodes, labels := rc.labels }, ch1, ch2)

def sprRO (q : Query) : Prog C.SprSig C.Ans := ask (S := C.SprSig) (.ro q)

/-- A signing simulator that programs only `H₂³` and takes the revealed keys from `new`. -/
def sufSign (pk : PK C.P) (msg : Bits) (rho : C.Key) (st : St C) :
    Prog C.SprSig (Option (Signature C.P) × St C) := do
  let (mu, st) ← C.run C.sprRO (C.hash .H20 (C.z0 pk msg) (2 * C.P.lam)) st
  match st.recs.find? fun r => r.mu == mu && r.rho == rho with
  | some r => pure (r.sig, st)
  | none =>
    let a3 ← C.sampleUntil (2 ^ 32)
    let ch3 : C.Key := (a3.getLastD 0).setWidth _
    let found := C.admissible ch3
    let δ : C.Chal := if found then ch3.setWidth _ else 0
    let o ← ask (S := C.SprSig) (.new mu δ)
    let ((t, ch1, ch2), st) ← C.run C.sprRO (C.sufBody pk mu δ o.1 o.2) st
    let q3 := a3.zipIdx.map fun (a, ctr) =>
      ((⟨.H23, C.z3 ch2 (t.a0 :: t.a.toList) (BitVec.ofNat 32 ctr)⟩ : Query), a)
    let σ : Option (Signature C.P) := if found then some
      { c := t.c, cmult := t.cmult, ut := t.ut, d := t.d, a := t.a, coms := t.coms
        nodes := Vector.ofFn fun i => t.nodes.getD i 0
        ch3 := ch3, ivpre := t.ivpre, ctr := BitVec.ofNat 32 (a3.length - 1) } else none
    pure (σ, { st with prog := q3 ++ st.prog
                       recs := ⟨mu, rho, σ, ⟨t.iv, t.labels.map (· ^^^ t.d.setWidth _)⟩, ch1, ch2⟩ :: st.recs })

def sufOracles (pk : PK C.P) : (q : AdvQ C) → St C → Prog C.SprSig (C.AdvSig.R q × St C)
  | .ro q, st => C.logged C.sprRO q st
  | .sign msg rho, st => C.sufSign pk msg rho st

/-- Run the guarded forger, `verify` and `reopen` against these oracles. -/
def sufRun (A : C.Forger) (pk : PK C.P) : Prog C.SprSig
    ((Bits × Signature C.P × Bool) × St C × C.Mu × BitVec 128 × List (List (C.Key × C.Com))) := do
  let ((msg, σ), st) ← (C.guard A pk).simulate (C.sufOracles pk) {}
  let (ok, st) ← C.run C.sprRO (C.verify pk msg σ) st
  let o ← (C.reopen pk msg σ).lift C.sprRO
  pure ((msg, σ, ok), st, o)

/-- The adversary for A3 (as `injAdv`). -/
def sufInjAdv (A : C.Forger) : Prog C.O (BitVec 128 × C.Mu × List (Nat × C.Com)) := do
  let (_, pk) ← C.keyGen
  let ((_, σ, ok), _, mu, _, lv) ← (C.sufRun A pk).lift C.sprAnswer
  pure (σ.ivpre, mu, if ok then lv.zipIdx.flatMap fun (l, i) =>
    (l.eraseIdx (C.idx (σ.ch3.setWidth _) i)).map fun sc => (i, sc.2) else [])

/-- The adversary for A4: compare the tree opened by the forgery with that of each issued signature
that differs from it only in the node keys. -/
def sprAdv (A : C.Forger) : Prog C.SprSig (SprCall C × (Nat × Nat) × C.Key) := do
  let (_, pk) ← C.keyGen
  let ((_, σ, _), st, mu, iv, _) ← C.sufRun A pk
  let δ : C.Chal := σ.ch3.setWidth _
  let forged := C.openedKeys iv δ σ.nodes.toList
  let hits := st.recs.findSome? fun r => r.sig.bind fun σ' =>
    if r.mu = mu ∧ { σ' with nodes := σ.nodes } = σ then
      let nodes := σ'.nodes.toList.take (C.revealed δ).length
      let keys := C.openedKeys iv δ nodes
      (C.tweaked.find? fun n => C.secondPreimage iv δ keys n (forged.getD n.1 0)).map fun n =>
        ((⟨mu, δ, σ.ivpre, nodes⟩ : SprCall C), n, forged.getD n.1 0)
    else none
  pure (hits.getD (⟨mu, δ, 0, []⟩, (0, 0), 0))

/-! ## The bound -/

/-- Queries to the genuine oracle in `sufRun`. -/
def qhatS (q : Tag → Nat) (qs : Nat) : Tag → Nat
  | .H21 => q .H21 + qs + 1
  | .H22 => q .H22 + qs + 1
  | t => C.qhat q qs t

/-- Collisions of `H₂⁰`, `H₁`, `H₂¹`, `H₂²`. -/
def epsCol (h : Tag → Nat) : Rat :=
  (h .H20 : Rat) * h .H20 / 2 ^ (2 * C.P.lam) + h .H1 * h .H1 / 2 ^ (2 * C.P.lam)
  + h .H21 * h .H21 / 2 ^ (8 * C.P.lam + 64) + h .H22 * h .H22 / 2 ^ (3 * C.P.lam + 64)

end Ctx
end Faest
