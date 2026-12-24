import Faest.Spec.Games
/-!
# The reductions

Each reduction runs the forger once, answers its signing queries as below, runs `verify` on its
output, and post-processes the log. None of them searches a key space.

Lists stand for dictionaries: every scan is keyed by a query, a prefix `chall₂`, a pair `(μ, ρ)` or an
IV. Only input/output behaviour enters the advantages; running time is argued informally (see
`Statement.lean`).
-/
namespace Faest
open Prog hiding pure bind
namespace Ctx
variable (C : Ctx)

/-- For one transcript: the IV and the values `L'_e ⊕ d[0,λ)`. A hidden gate label is such a value
XOR the key. -/
structure Masks (C : Ctx) where
  iv : BitVec 128
  vals : List C.Key

/-- One simulated signature. -/
structure Rec (C : Ctx) where
  mu : C.Mu
  rho : C.Key
  sig : Option (Signature C.P)
  masks : Masks C
  ch1 : C.Ch1
  ch2 : C.Ch2

structure St (C : Ctx) where
  /-- programmed points, which override the genuine oracle -/
  prog : Cache C.P.M := []
  /-- queries sent to the genuine oracle -/
  log : List Query := []
  recs : List (Rec C) := []
  signed : List Bits := []
  /-- programming hit a defined point, or two transcripts share a hidden point -/
  bad : Bool := false

/-- Everything a signing query produces before the challenges are programmed. -/
structure Transcript (C : Ctx) where
  ivpre : BitVec 128
  iv : BitVec 128
  com : C.Mu
  c : Vector (BitVec C.P.ell) (C.P.tau - 1)
  cmult : Vector (BitVec C.P.nmult) 10
  ut : Vector C.K 4
  vt : Vector C.K 4
  d : BitVec C.P.ell
  a0 : C.K
  a : Vector C.K 6
  coms : Vector C.Com C.P.tau
  nodes : List C.Key
  labels : List C.Key

variable {S : Sig} (ro : Query → Prog S C.Ans)

/-- The random oracle as the forger sees it. -/
def logged (q : Query) (st : St C) : Prog S (C.Ans × St C) :=
  match st.prog.lookup q with
  | some a => .pure (a, st)
  | none => (ro q).bind fun a => .pure (a, { st with log := q :: st.log })

/-- Run an oracle program against `logged`. -/
def run {α : Type} (p : Prog C.O α) (st : St C) : Prog S (α × St C) :=
  p.simulate (S := C.O) (C.logged ro) st

/-- Answers for the grinding loop, up to the first admissible one. -/
def sampleUntil : Nat → Prog S (List C.Ans)
  | 0 => .pure []
  | fuel + 1 => (bits C.P.M).bind fun a =>
    if C.admissible (a.setWidth _) then .pure [a]
    else (sampleUntil fuel).bind fun l => .pure (a :: l)

def St.defined (st : St C) : List Query := st.log ++ st.prog.map (·.1)

def Masks.clash (m m' : Masks C) : Bool :=
  m.iv == m'.iv && (m.vals.zip m'.vals).any fun v => v.1 == v.2

/-- Answer a signing query: choose the challenges first, obtain a transcript for them from `body`,
and program the oracle. -/
def simSign (pk : PK C.P)
    (body : C.Mu → C.Chal → C.Ch1 → C.Ch2 → St C → Prog S (Transcript C × St C))
    (msg : Bits) (rho : C.Key) (st : St C) : Prog S (Option (Signature C.P) × St C) := do
  let (mu, st) ← C.run ro (C.hash .H20 (C.z0 pk msg) (2 * C.P.lam)) st
  let st := { st with signed := msg :: st.signed }
  match st.recs.find? fun r => r.mu == mu && r.rho == rho with
  | some r => pure (r.sig, st)
  | none =>
    let a1 ← bits C.P.M
    let a2 ← bits C.P.M
    let a3 ← C.sampleUntil (2 ^ 32)
    let ch1 : C.Ch1 := a1.setWidth _
    let ch2 : C.Ch2 := a2.setWidth _
    let ch3 : C.Key := (a3.getLastD 0).setWidth _
    let found := C.admissible ch3
    let δ : C.Chal := if found then ch3.setWidth _ else 0
    let (t, st) ← body mu δ ch1 ch2 st
    let q1 : Query := ⟨.H21, C.z1 mu t.com t.c t.cmult t.ivpre⟩
    let q2 : Query := ⟨.H22, C.z2 ch1 t.ut t.vt t.d⟩
    let q3 := a3.zipIdx.map fun (a, ctr) =>
      ((⟨.H23, C.z3 ch2 (t.a0 :: t.a.toList) (BitVec.ofNat 32 ctr)⟩ : Query), a)
    let masks : Masks C := ⟨t.iv, t.labels.map (· ^^^ t.d.setWidth _)⟩
    let bad := st.defined.contains q1 || st.defined.contains q2
      || st.defined.any (fun q => q.tag = .H23 && (toBits ch2).isPrefixOf q.inp)
      || st.recs.any (fun r => masks.clash C r.masks)
    let σ : Option (Signature C.P) := if found then some
      { c := t.c, cmult := t.cmult, ut := t.ut, d := t.d, a := t.a, coms := t.coms
        nodes := Vector.ofFn fun i => t.nodes.getD i 0
        ch3 := ch3, ivpre := t.ivpre, ctr := BitVec.ofNat 32 (a3.length - 1) } else none
    pure (σ, { st with prog := (q1, a1) :: (q2, a2) :: q3 ++ st.prog
                       recs := ⟨mu, rho, σ, masks, ch1, ch2⟩ :: st.recs
                       bad := st.bad || bad })

def simOracles (pk : PK C.P)
    (body : C.Mu → C.Chal → C.Ch1 → C.Ch2 → St C → Prog S (Transcript C × St C)) :
    (q : AdvQ C) → St C → Prog S (C.AdvSig.R q × St C)
  | .ro q, st => C.logged ro q st
  | .sign msg rho, st => C.simSign ro pk body msg rho st

/-- Run the forger and then `verify`, against the simulated oracles. -/
def simRun (pk : PK C.P)
    (body : C.Mu → C.Chal → C.Ch1 → C.Ch2 → St C → Prog S (Transcript C × St C))
    (A : C.Forger) : Prog S ((Bits × Signature C.P × Bool) × St C) := do
  let ((msg, σ), st) ← (A pk).simulate (C.simOracles ro pk body) {}
  let (ok, st) ← C.run ro (C.verify pk msg σ) st
  pure ((msg, σ, ok), st)

/-- Candidate keys: the key position of each `H₃` query, and each `H₅` label XOR the matching mask. -/
def candidates (log : List Query) (ms : List (Masks C)) : List C.Key :=
  log.flatMap fun q =>
    match q.tag with
    | .H3 => [ofBits _ (q.inp.drop (if C.skWithX then C.P.nx else 0))]
    | .H5 =>
      let iv := ofBits 128 q.inp
      let e := (ofBits 32 (q.inp.drop 128)).toNat
      (ms.filter (·.iv == iv)).map fun m => ofBits _ (q.inp.drop 160) ^^^ m.vals.getD e 0
    | _ => []

/-! ## The simulator without the key -/

def simBody (pk : PK C.P) (mu : C.Mu) (δ : C.Chal) (ch1 : C.Ch1) (ch2 : C.Ch2) :
    Prog C.O (Transcript C) := do
  let ivpre ← bits 128
  let nodes ← vec (bits C.P.lam) (C.revealed δ).length
  let coms ← vec (bits _) C.P.tau
  let c ← vec (bits _) (C.P.tau - 1)
  let cmult ← vec (bits _) 10
  let d ← bits C.P.ell
  let a ← vec ((bits C.P.lam).bind fun x => .pure (⟨x⟩ : C.K)) 6
  let ut ← vec ((bits C.P.lam).bind fun x => .pure (⟨x⟩ : C.K)) 4
  let iv ← C.hash .H4 (C.zH4 ivpre mu) 128
  let uh ← C.uhash iv
  let rc ← C.reconstruct iv uh δ coms nodes.toList c cmult
  pure { ivpre := ivpre, iv := iv, com := rc.com, c := c, cmult := cmult, ut := ut
         vt := C.dTilde ch1 rc (C.delta δ) ut, d := d
         a0 := C.owfVerify pk d rc.Q rc.qbar ch2 (C.delta δ) a, a := a
         coms := coms, nodes := nodes.toList, labels := rc.labels }

/-- The simulated game, over a genuine random oracle. -/
def simGame (A : C.Forger) (pk : PK C.P) : Prog C.O ((Bits × Signature C.P × Bool) × St C) :=
  C.simRun (ask (S := C.O)) pk
    (fun mu δ ch1 ch2 => C.run (ask (S := C.O)) (C.simBody pk mu δ ch1 ch2)) A

/-- `μ`, `iv` and the leaves that the verifier computes from a signature. -/
def reopen (pk : PK C.P) (msg : Bits) (σ : Signature C.P) :
    Prog C.O (C.Mu × BitVec 128 × List (List (C.Key × C.Com))) := do
  let mu ← C.hash .H20 (C.z0 pk msg) (2 * C.P.lam)
  let iv ← C.hash .H4 (C.zH4 σ.ivpre mu) 128
  let uh ← C.uhash iv
  pure (mu, iv, C.leaves uh iv (C.openedKeys iv (σ.ch3.setWidth _) σ.nodes.toList))

/-- The adversary for A3: it outputs the commitments of the leaves that an accepted forgery opens. -/
def injAdv (A : C.Forger) : Prog C.O (BitVec 128 × C.Mu × List (Nat × C.Com)) := do
  let (_, pk) ← C.keyGen
  let ((msg, σ, ok), _) ← C.simGame A pk
  let (mu, _, lv) ← C.reopen pk msg σ
  pure (σ.ivpre, mu, if ok then lv.zipIdx.flatMap fun (l, i) =>
    (l.eraseIdx (C.idx (σ.ch3.setWidth _) i)).map fun sc => (i, sc.2) else [])

/-! ## The distinguisher for A2* -/

/-- The signer's computation, with the hidden part of the tree taken from `o` and the hashes of the
hidden gate labels replaced by fresh bits. -/
def treeBody (k : C.Key) (pk : PK C.P) (mu : C.Mu) (δ : C.Chal) (ch1 : C.Ch1) (ch2 : C.Ch2)
    (o : TreeOut C) : Prog C.O (Transcript C) := do
  let iv ← C.hash .H4 (C.zH4 o.ivpre mu) 128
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
  let vbar := C.maskShares pre.Y (C.gateRow (hs.map (·.1)))
  let V := C.liftRows pre.Y
  let w := C.ext pk.x k
  let a := C.owfProve pk w V pre.ubar vbar ch2
  pure { ivpre := o.ivpre, iv := iv, com := com, c := pre.c
         cmult := C.cmultOf pre.ubar (hs.map (·.1)) (hs.map (·.2))
         ut := C.voleHash ch1 (C.bitsToField pre.u) pre.ubar, vt := C.voleHash ch1 V vbar
         d := w ^^^ pre.u, a0 := a[0], a := Vector.ofFn fun j => a.getD (j + 1) 0
         coms := o.coms, nodes := o.nodes, labels := known }

def treeAdv (A : C.Forger) : Prog C.TreeSig Bool := do
  let (k, pk) ← C.keyGen
  let ro (q : Query) : Prog C.TreeSig C.Ans := ask (S := C.TreeSig) (.ro q)
  let ((msg, _, ok), st) ← C.simRun ro pk (fun mu δ ch1 ch2 st =>
    (ask (S := C.TreeSig) (.tree mu δ)).bind fun o => C.run ro (C.treeBody k pk mu δ ch1 ch2 o) st) A
  pure ((ok && !st.signed.contains msg) || st.bad
    || (C.candidates st.log (st.recs.map (·.masks))).contains k)

end Ctx
end Faest
