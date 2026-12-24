import Faest.Spec.QGames
import Faest.Spec.QPRP
import Faest.Spec.Capped
/-!
# The reductions against quantum forgers

Each reduction runs the forger once, simulates signing and verification classically, and answers every
oracle query of the forger, classical or in superposition, by one query to its own oracle and a lookup
(`override`). None of them searches a key space. Only the reduction to A1 evaluates the one-way function
on candidate keys: at most six for each query to `H₅` (also those of the simulator and the verifier) and
one for each query to `H₃`, and it runs `gateValue` once; a reversible circuit does this twice on every
such query. The reductions to A2*, A2 and PRP security choose the signing key themselves and compare with it.
-/
namespace Faest
open Prog hiding pure bind
namespace Ctx
variable (C : Ctx)

/-- The answers at the hidden gate labels: gate index, then the key that the label contains. -/
abbrev Gate := Nat → C.Key → C.Ans

structure QRec (C : Ctx) where
  mu : C.Mu
  ch1 : C.Ch1
  ch2 : C.Ch2
  sig : Option Bits
  masks : Masks C
  gate : C.Gate

structure QSt (C : Ctx) where
  /-- programmed points of `H₂¹, H₂², H₂³` -/
  prog : Cache C.P.M := []
  recs : List (QRec C) := []

/-- What the final test of a game sees of the signatures: `μ`, `chall₁`, `chall₂` and the output. -/
abbrev View := List (C.Mu × C.Ch1 × C.Ch2 × Option Bits)

def QSt.view {C : Ctx} (st : QSt C) : C.View := st.recs.map fun r => (r.mu, r.ch1, r.ch2, r.sig)

/-- Programmed points, and the hidden gate labels for the keys that pass `sel`. -/
def override (sel : C.Key → Bool) (st : QSt C) (q : Query) : Option C.Ans :=
  (st.prog.lookup q).or <|
    let iv := ofBits 128 q.inp
    let e := (ofBits 32 (q.inp.drop 128)).toNat
    let X : C.Key := ofBits _ (q.inp.drop 160)
    if q.tag = .H5 ∧ e < C.P.nmult ∧ q.inp = C.h5Input iv e X then
      st.recs.findSome? fun r =>
        let k' := X ^^^ r.masks.vals.getD e 0
        if r.masks.iv = iv ∧ sel k' then some (r.gate e k') else none
    else none

/-- The same, looking only at the six newest signatures with the IV of the query. -/
def overrideCap (sel : C.Key → Bool) (st : QSt C) (q : Query) : Option C.Ans :=
  C.override sel { st with recs := (st.recs.filter (·.masks.iv == ofBits 128 q.inp)).take 6 } q

variable {S : Sig} (ro : Query → Prog S C.Ans) (ov : QSt C → Query → Option C.Ans)

/-- Run an oracle program against the overridden oracle. -/
def qrun {α : Type} (st : QSt C) (p : Prog C.O α) : Prog S α :=
  p.lift (S := C.O) fun q => match ov st q with
    | some a => .pure a
    | none => ro q

/-- What a signer does once its challenges are chosen. -/
abbrev QBody (S : Sig) := C.Mu → C.Chal → C.Ch1 → C.Ch2 → Prog S (Prog C.O (Transcript C × C.Gate))

/-- Choose the challenges first, obtain a transcript for them, and program the oracle. -/
def qSign (pk : PK C.P) (body : C.QBody S) (msg : Bits) (st : QSt C) :
    Prog S (Option Bits × QSt C) := do
  let mu ← C.qrun ro ov st (C.hash .H20 (C.z0 pk msg) (2 * C.P.lam))
  let a1 ← bits C.P.M
  let a2 ← bits C.P.M
  let a3 ← C.sampleUntil (2 ^ 32)
  let ch1 : C.Ch1 := a1.setWidth _
  let ch2 : C.Ch2 := a2.setWidth _
  let ch3 : C.Key := (a3.getLastD 0).setWidth _
  let found := C.admissible ch3
  let δ : C.Chal := if found then ch3.setWidth _ else 0
  let p ← body mu δ ch1 ch2
  let (t, gate) ← C.qrun ro ov st p
  let q1 : Query := ⟨.H21, C.z1 mu t.com t.c t.cmult t.ivpre⟩
  let q2 : Query := ⟨.H22, C.z2 ch1 t.ut t.vt t.d⟩
  let q3 := a3.zipIdx.map fun (a, ctr) =>
    ((⟨.H23, C.z3 ch2 (t.a0 :: t.a.toList) (BitVec.ofNat 32 ctr)⟩ : Query), a)
  let σ : Signature C.P :=
    { c := t.c, cmult := t.cmult, ut := t.ut, d := t.d, a := t.a, coms := t.coms
      nodes := Vector.ofFn fun i => t.nodes.getD i 0
      ch3 := ch3, ivpre := t.ivpre, ctr := BitVec.ofNat 32 (a3.length - 1) }
  let out := if found then some σ.toBits else none
  pure (out,
    { prog := (q1, a1) :: (q2, a2) :: q3 ++ st.prog
      recs := ⟨mu, ch1, ch2, out, ⟨t.iv, t.labels.map (· ^^^ t.d.setWidth _)⟩, gate⟩ :: st.recs })

def qSimOracles (pk : PK C.P) (body : C.QBody S) :
    (q : WQ) → QSt C → Prog S (C.WSig.R q × QSt C)
  | .ro q, st => (C.qrun ro ov st (ask (S := C.O) q)).bind fun a => .pure (a, st)
  | .sign msg, st => C.qSign ro ov pk body msg st

/-- `μ`, `chall₁` and `chall₂` as the verifier computes them. -/
def chals (pk : PK C.P) (msg : Bits) (σ : Signature C.P) : Prog C.O (C.Mu × C.Ch1 × C.Ch2) := do
  let mu ← C.hash .H20 (C.z0 pk msg) (2 * C.P.lam)
  let iv ← C.hash .H4 (C.zH4 σ.ivpre mu) 128
  let δ : C.Chal := σ.ch3.setWidth _
  let uh ← C.uhash iv
  let rc ← C.reconstruct iv uh δ σ.coms σ.nodes.toList σ.c σ.cmult
  let ch1 ← C.hash .H21 (C.z1 mu rc.com σ.c σ.cmult σ.ivpre) _
  let ch2 ← C.hash .H22 (C.z2 ch1 σ.ut (C.dTilde ch1 rc (C.delta δ) σ.ut) σ.d) _
  pure (mu, ch1, ch2)

/-- Run an adversary against the simulated oracles, then the final program `fin`. -/
def qSimRun {d : Nat} {α β : Type} (pk : PK C.P) (body : C.QBody S) (B : QProg C.WSig C.P.M d α)
    (fin : α → C.View → Prog C.O β) : QProg S C.P.M d β :=
  (B.simulate (C.qSimOracles ro ov pk body) ov {}).bind fun (a, st) =>
    .ofProg (C.qrun ro ov st (fin a st.view))

/-- An accepted signature whose `μ`, `chall₁` and `chall₂` differ from those of all issued ones. -/
def finEuf (pk : PK C.P) (r : Bits × Bits) (v : C.View) : Prog C.O Bool := do
  let ok ← C.verifyBits pk r.1 r.2
  let (mu, ch1, ch2) ← C.chals pk r.1 (Signature.read C.P r.2)
  pure (ok && v.all fun x => x.1 != mu && x.2.1 != ch1 && x.2.2.1 != ch2)

/-- The adversary's own output bit. -/
def finBit (_ : PK C.P) (b : Bool) (_ : C.View) : Prog C.O Bool := .pure b

/-- Adversaries that may test whether a string is the key, and final tests. -/
abbrev QFam (d : Nat) (α : Type) := (C.Key → Bool) → PK C.P → QProg C.WSig C.P.M d α
abbrev Final (α : Type) := PK C.P → α → C.View → Prog C.O Bool

/-! ## The distinguisher for A2* -/

/-- The signer's computation, with the hidden part of the tree taken from `o`. -/
def qTreeBody (k : C.Key) (pk : PK C.P) (mu : C.Mu) (δ : C.Chal) (ch1 : C.Ch1) (ch2 : C.Ch2)
    (o : TreeOut C) : Prog C.O (Transcript C × C.Gate) := do
  let iv ← C.hash .H4 (C.zH4 o.ivpre mu) 128
  let uh ← C.uhash iv
  let lv := C.leaves uh iv (C.openedKeys iv δ o.nodes)
  let com ← C.hashComs (C.openedComs δ o.coms lv)
  let R := (C.streams iv lv).zipIdx.map fun (l, i) => l.set (C.idx δ i) (o.hid.getD i 0)
  let pre := C.signerPre R o.uhi
  let hs ← mapList (fun (le : C.Key × Nat) => do
      let h0 ← C.h5 iv le.2 le.1
      let h1 ← C.h5 iv le.2 (le.1 ^^^ pre.u.setWidth _)
      pure (h0, h1)) (C.labels pre.Y).zipIdx
  let vbar := C.maskShares pre.Y (C.gateRow (hs.map (·.1)))
  let V := C.liftRows pre.Y
  let w := C.ext pk.x k
  let a := C.owfProve pk w V pre.ubar vbar ch2
  pure ({ ivpre := o.ivpre, iv := iv, com := com, c := pre.c
          cmult := C.cmultOf pre.ubar (hs.map (·.1)) (hs.map (·.2))
          ut := C.voleHash ch1 (C.bitsToField pre.u) pre.ubar, vt := C.voleHash ch1 V vbar
          d := w ^^^ pre.u, a0 := a[0], a := Vector.ofFn fun j => a.getD (j + 1) 0
          coms := o.coms, nodes := o.nodes
          labels := (C.labels pre.Y).zipIdx.map fun (l, e) =>
            if (C.gamma δ).getLsbD e then l ^^^ pre.u.setWidth _ else l },
        fun _ _ => 0)

def qTreeAdv {d : Nat} {α : Type} (F : C.QFam d α) (fin : C.Final α) : QProg C.TreeSig C.P.M d Bool :=
  (QProg.ofProg C.keyGen).bind fun (k, pk) =>
    C.qSimRun (fun q => ask (S := C.TreeSig) (.ro q)) (C.override fun _ => false) pk
      (fun mu δ ch1 ch2 => (ask (S := C.TreeSig) (.tree mu δ)).bind fun o =>
        .pure (C.qTreeBody k pk mu δ ch1 ch2 o)) (F (· == k) pk) (fin pk)

/-! ## The simulator without the key -/

/-- The masks `ū` that make the witness `w` produce the transcript `t` (back substitution). -/
def unmask (pk : PK C.P) (w : BitVec C.P.ell) (rc : Recon C) (Δ : C.K) (ch1 : C.Ch1) (ch2 : C.Ch2)
    (t : Transcript C) : Vector C.K 10 :=
  let U := C.bitsToField (w ^^^ t.d)
  let A := C.owfProve pk w (Vector.ofFn fun i => rc.Q[i] + Δ * U[i]) (.replicate _ 0) (.replicate _ 0) ch2
  let u5 := t.a[5] + A[6]
  let u4 := t.a[4] + A[5] + rc.qbar[5] + Δ * u5
  let u3 := t.a[3] + A[4] + rc.qbar[4] + Δ * u4
  let u2 := t.a[2] + A[3] + rc.qbar[3] + Δ * u3
  let u1 := t.a[1] + A[2] + rc.qbar[2] + Δ * u2
  let u0 := t.a[0] + A[1] + rc.qbar[1] + Δ * u1
  let h := C.voleHash ch1 U #v[u0, u1, u2, u3, u4, u5, 0, 0, 0, 0]
  #v[u0, u1, u2, u3, u4, u5, t.ut[0] + h[0], t.ut[1] + h[1], t.ut[2] + h[2], t.ut[3] + h[3]]

/-- The answer at a hidden label: ten bits fixed by `c_mult`, and the other bits from `tail`. -/
def gateValue (cmult : Vector (BitVec C.P.nmult) 10) (ubar : Vector C.K 10) (known : BitVec 10)
    (tail : C.Ans) (e : Nat) : C.Ans :=
  bvOfFn _ fun m =>
    if m < 10 then (cmult.getD m 0).getLsbD e ^^ known.getLsbD m ^^ dot (C.T.F.getD e 0) (ubar.getD m 0).val
    else tail.getLsbD m

def qSimBody (pk : PK C.P) (mu : C.Mu) (δ : C.Chal) (ch1 : C.Ch1) (ch2 : C.Ch2) :
    Prog C.O (Transcript C × C.Gate) := do
  let ivpre ← bits 128
  let nodes ← vec (bits C.P.lam) (C.revealed δ).length
  let coms ← vec (bits _) C.P.tau
  let c ← vec (bits _) (C.P.tau - 1)
  let cmult ← vec (bits _) 10
  let d ← bits C.P.ell
  let a ← vec ((bits C.P.lam).bind fun x => .pure (⟨x⟩ : C.K)) 6
  let ut ← vec ((bits C.P.lam).bind fun x => .pure (⟨x⟩ : C.K)) 4
  let tail ← vec (bits C.P.M) C.P.nmult
  let iv ← C.hash .H4 (C.zH4 ivpre mu) 128
  let uh ← C.uhash iv
  let rc ← C.reconstruct iv uh δ coms nodes.toList c cmult
  let known ← mapList (fun (le : C.Key × Nat) => C.h5 iv le.2 le.1) rc.labels.zipIdx
  let t : Transcript C :=
    { ivpre := ivpre, iv := iv, com := rc.com, c := c, cmult := cmult, ut := ut
      vt := C.dTilde ch1 rc (C.delta δ) ut, d := d
      a0 := C.owfVerify pk d rc.Q rc.qbar ch2 (C.delta δ) a, a := a
      coms := coms, nodes := nodes.toList, labels := rc.labels }
  pure (t, fun e k' => C.gateValue cmult (C.unmask pk (C.ext pk.x k') rc (C.delta δ) ch1 ch2 t)
    (known.getD e 0) (tail.getD e 0) e)

def qSimGame {d : Nat} {α β : Type} (ov : QSt C → Query → Option C.Ans) (pk : PK C.P)
    (B : QProg C.WSig C.P.M d α) (fin : α → C.View → Prog C.O β) : QProg C.O C.P.M d β :=
  C.qSimRun (ask (S := C.O)) ov pk (fun mu δ ch1 ch2 => .pure (C.qSimBody pk mu δ ch1 ch2)) B fin

/-- The distinguisher for A1. It isolates one valid key with a pairwise independent hash: a key is
selected if it is valid and the low `s` bits of `a·k' + b` are zero. -/
def qPrgAdv {d : Nat} {α : Type} (F : C.QFam d α) (fin : C.Final α) (pk : PK C.P) :
    QProg C.O C.P.M d Bool :=
  .unif C.P.lam fun s => (QProg.ofProg (bits C.P.lam)).bind fun a => (QProg.ofProg (bits C.P.lam)).bind fun b =>
    let sel (k' : C.Key) : Bool := C.validKey pk k' &&
      (((⟨a⟩ : C.K) * ⟨k'⟩ + ⟨b⟩).val.setWidth s.val == 0)
    C.qSimGame (C.overrideCap sel) pk (F sel pk) (fin pk)

/-- The adversary for A3, on a uniform public key. -/
def qInjAdv {d : Nat} (F : C.QFam d (Bits × Bits)) (fin : C.Final (Bits × Bits)) :
    QProg C.O C.P.M d (BitVec 128 × C.Mu × List (Nat × C.Com)) :=
  (QProg.ofProg (bits _)).bind fun x => (QProg.ofProg (bits _)).bind fun y =>
    C.qSimGame (C.override fun _ => false) ⟨x, y⟩ (F (fun _ => false) ⟨x, y⟩) fun r v => do
      let ok ← fin ⟨x, y⟩ r v
      let σ := Signature.read C.P r.2
      let (mu, _, lv) ← C.reopen ⟨x, y⟩ r.1 σ
      pure (σ.ivpre, mu, if ok then lv.zipIdx.flatMap fun (l, i) =>
        (l.eraseIdx (C.idx (σ.ch3.setWidth _) i)).map fun sc => (i, sc.2) else [])

/-! ## Wrappers around the forger -/

/-- Draw `ρ` from `rho`, and answer a repeated pair of message and `ρ` from memory. -/
def memoOracles (rho : Prog C.WSig C.Key) : (q : WQ) → List ((Bits × C.Key) × Option Bits) →
    Prog C.WSig (C.WSig.R q × List ((Bits × C.Key) × Option Bits))
  | .ro q, s => (ask (S := C.WSig) (.ro q)).bind fun a => .pure (a, s)
  | .sign msg, s => rho.bind fun ρ => match s.lookup (msg, ρ) with
    | some σ => .pure (σ, s)
    | none => (ask (S := C.WSig) (.sign msg)).bind fun σ => .pure (σ, ((msg, ρ), σ) :: s)

def memo {d : Nat} {α : Type} (rho : Prog C.WSig C.Key) (B : QProg C.WSig C.P.M d α) :
    QProg C.WSig C.P.M d α :=
  (B.simulate (C.memoOracles rho) (fun _ _ => none) []).bind fun r => .pure r.1

/-- A query to `H₃` whose key position passes `sel`. -/
def hitsKey (sel : C.Key → Bool) (q : Query) : Bool :=
  q.tag = .H3 && sel (ofBits _ (q.inp.drop (if C.skWithX then C.P.nx else 0)))

/-- Before each query, measure whether it hits the key, and stop with `none` if it does. -/
def punct {d : Nat} {α : Type} (sel : C.Key → Bool) :
    QProg C.WSig C.P.M d α → QProg C.WSig C.P.M d (Option α)
  | .pure a => .pure (some a)
  | .unif n k => .unif n fun i => punct sel (k i)
  | .query (.ro q) k => if C.hitsKey sel q then .pure none else .query (.ro q) fun r => punct sel (k r)
  | .query (.sign m) k => .query (.sign m) fun r => punct sel (k r)
  | .gate U h k => .gate U h (punct sel k)
  | .measure b k => .measure b fun r => punct sel (k r)
  | .qquery x put h k => .measure (fun w => C.hitsKey sel (x w)) fun hit =>
      if hit then .pure none else .qquery x put h (punct sel k)

/-- Stop before query number `i` to `H₃` and measure whether it hits the key. The oracles that a
superposition query touches are taken as known from the program text. -/
def pick {d : Nat} {α : Type} (sel : C.Key → Bool) :
    QProg C.WSig C.P.M d α → Nat → QProg C.WSig C.P.M d Bool
  | .pure _, _ => .pure false
  | .unif n k, i => .unif n fun j => pick sel (k j) i
  | .query (.ro q) k, i =>
    if q.tag = .H3 then (if i = 0 then .pure (C.hitsKey sel q) else .query (.ro q) fun r => pick sel (k r) (i - 1))
    else .query (.ro q) fun r => pick sel (k r) i
  | .query (.sign m) k, i => .query (.sign m) fun r => pick sel (k r) i
  | .gate U h k, i => .gate U h (pick sel k i)
  | .measure b k, i => .measure b fun r => pick sel (k r) i
  | .qquery x put h k, i =>
    if (List.finRange d).any fun w => (x w).tag = .H3 then
      (if i = 0 then .measure (fun w => C.hitsKey sel (x w)) .pure else .qquery x put h (pick sel k (i - 1)))
    else .qquery x put h (pick sel k i)

/-- The forger for randomised signing, and the program that looks for the key in its queries. -/
def famRand (A : C.QForger) : C.QFam A.d (Bits × Bits) := fun _ pk => C.memo (bits _) (A.run pk)
def famPick (A : C.QForger) (q3 : Nat) : C.QFam A.d Bool := fun sel pk =>
  .unif (q3 - 1) fun i => C.pick sel (C.memo (bits _) (A.run pk)) i
/-- The same for a fixed `ρ`. -/
def famFixed (A : C.QForger) : C.QFam A.d (Bits × Bits) := fun _ pk => C.memo (.pure 0) (A.run pk)
def famPunct (A : C.QForger) : C.QFam A.d (Bits × Bits) := fun sel pk =>
  (C.punct sel (C.memo (.pure 0) (A.run pk))).bind fun r => .pure (r.getD ([], []))
def famFind (A : C.QForger) : C.QFam A.d Bool := fun sel pk =>
  (C.punct sel (C.memo (.pure 0) (A.run pk))).bind fun r => .pure r.isNone

/-! ## The bound

`rt` is any upper bound on the square root. -/

def IsRoot (rt : Rat → Rat) : Prop := ∀ x, 0 ≤ x → 0 < rt x ∧ x ≤ rt x * rt x

variable (rt : Rat → Rat) (q : Tag → Nat) (qs : Nat)

/-- Some IV has more than `λ` preimages `iv_pre` under one `μ`. -/
def qEpsK : Rat := 2 ^ (2 * C.P.lam + 128) / (fact (C.P.lam + 1) : Rat)

/-- A collision of `H₂⁰`, `H₂¹` or `H₂²` in the real game. -/
def qEpsColl : Rat :=
  let n0 := q .H20 + qs + 2
  let n1 := q .H21 + qs + 2
  let n2 := q .H22 + qs + 2
  let n : Rat := (n0 + n1 + n2 : Nat)
  (n0 * rt (5 * n / 2 ^ (2 * C.P.lam)) + n1 * rt (5 * n / 2 ^ (8 * C.P.lam + 64))
    + n2 * rt (5 * n / 2 ^ (3 * C.P.lam + 64)) + rt (n / 2 ^ C.P.M)) ^ 2

/-- Soundness of the proof system for a public key without a valid key. -/
def qEpsFS : Rat :=
  let l := C.P.lam
  let n1 := q .H1 + (C.P.tau + 1) * (qs + 2)
  let n21 := q .H21 + 2
  let n22 := q .H22 + 2
  let n23 := q .H23 + 1
  let n : Rat := (n1 + n21 + n22 + n23 : Nat)
  (n1 * rt (5 * (3 * n / 2 ^ (2 * l)))
    + n21 * rt (5 * ((1 + ((C.P.ell + 6 : Nat) : Rat) ^ 5 / 2 ^ 64) * 2 ^ (3 * C.P.nD) / 2 ^ (4 * l)
        + 2 * n / 2 ^ (8 * l + 64)))
    + n22 * rt (5 * ((1 + 1 / 2 ^ 38) / 2 ^ l + 2 * n / 2 ^ (3 * l + 64)))
    + n23 * rt (5 * (7 / 2 ^ l)) + rt (n / 2 ^ C.P.M)) ^ 2

/-- Ambiguous leaf commitments in FAEST (not FAEST-EM). -/
def qEpsAmb : Rat :=
  let p : Rat := C.P.tau / 2 ^ (C.P.lam + 1)
  C.qEpsK + qs * C.P.lam * p
    + ((q .H0 + 2 : Nat) * rt (5 * p) + rt ((q .H0 + qs + 2 : Nat) / 2 ^ C.P.M)) ^ 2

/-- Programming the challenges. -/
def qR2 (g : Rat) : Rat :=
  2 * qs * (rt ((q .H21 + 2 * qs : Nat) * g / 2 ^ 128)
    + rt ((q .H22 + 2 * qs : Nat) / 2 ^ (8 * C.P.lam + 64))
    + rt ((q .H23 + 2 ^ 33 * qs : Nat) / 2 ^ (3 * C.P.lam + 64)))

/-- Programming the hidden gate labels. -/
def qR5 : Rat :=
  2 * qs * rt (C.P.lam * (q .H5 + 4 * C.P.nmult * qs : Nat) / 2 ^ (128 + C.P.lam))

/-- Number of keys over number of images. -/
def qRho : Rat := 3 * 2 ^ (C.P.lam - 2) / 2 ^ C.P.ny

/-- The form of the assumption on the seed tree: A2*, multi-user AES (A2), or single-key PRP. -/
inductive TreeMode where
  | tree | mu | prp

/-- A bound on `B` with the real tree, given the bound `w` with the ideal tree. -/
def treeStep {d : Nat} (mode : TreeMode) (η : Rat) (B : QProg C.TreeSig C.P.M d Bool) (w : Rat) : Rat :=
  match mode with
  | .tree => C.advQTree η B + (1 + η) * w
  | .mu => (1 + η) ^ C.nh * (w + sumTo C.nh fun h => C.advQMU η (C.qMuAdv B h))
  | .prp => ((1 + η) ^ (C.P.tau * qs) * C.renyi qs) ^ C.nh * (w + sumTo C.nh fun h =>
      sumTo (C.P.tau * qs) fun J => C.advQPRP η (C.qPrpAdv (C.qMuAdv B h) J))

/-- The bound on the game with an ideal tree, from the advantage `prg` and the bound `ε` for public
keys without a valid key. -/
def qIdeal (η prg ε : Rat) : Rat :=
  let w5 := C.epsMult qs + 16 * (C.P.lam + 1) / 3 * ((1 + η) * ε + prg) / (1 - (1 + η) * C.qRho)
  C.qEpsK + qs / 2 ^ C.P.lam + (rt w5 + C.qR5 rt q qs) ^ 2

/-- A bound on the root of the probability that `fin` accepts when signing uses fresh `(r, iv_pre)`. -/
def qOmega {d : Nat} {α : Type} (mode : TreeMode) (η g : Rat) (F : C.QFam d α) (fin : C.Final α)
    (ε : Rat) : Rat :=
  rt (C.treeStep qs mode η (C.qTreeAdv F fin) (C.qIdeal rt q qs η (C.advQPrg η (C.qPrgAdv F fin)) ε))
    + C.qR2 rt q qs g

/-- The same for the event that a forger of the family wins. -/
noncomputable def qOmegaEuf {d : Nat} (mode : TreeMode) (η g : Rat) (F : C.QFam d (Bits × Bits)) : Rat :=
  C.qOmega rt q qs mode η g F C.finEuf (C.qEpsFS rt q qs +
    if C.P.em then C.advQInj (C.qInjAdv F C.finEuf) else C.qEpsAmb rt q qs)

end Ctx
end Faest
