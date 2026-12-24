import Faest.Proof.Events
import Faest.Proof.ProbSim
import Faest.Proof.AvgReg
/-! Definitions for the hop from the real game to the tree game (`real_le_tree`). -/
namespace Faest
open Prog hiding pure bind
namespace Ctx
variable (C : Ctx)

/-- What the signer has computed before `chall₁`. -/
structure PhA (C : Ctx) where
  ivpre : BitVec 128
  iv : BitVec 128
  keys : Array C.Key
  lv : List (List (C.Key × C.Com))
  com : C.Mu
  pre : Pre C
  hs : List (BitVec 10 × BitVec 10)

/-- The real gate hashes. -/
def gatesReal (iv : BitVec 128) (off : C.Key) (L : List (C.Key × Nat)) :
    Prog C.O (List (BitVec 10 × BitVec 10)) :=
  mapList (fun (le : C.Key × Nat) => (C.h5 iv le.2 le.1).bind fun h0 =>
    (C.h5 iv le.2 (le.1 ^^^ off)).bind fun h1 => .pure (h0, h1)) L

/-- The gate hashes of `treeBody`. -/
def gatesTree (iv : BitVec 128) (γ : Nat → Bool) (L : List (C.Key × Nat)) :
    Prog C.O (List (BitVec 10 × BitVec 10)) :=
  mapList (fun (le : C.Key × Nat) => (C.h5 iv le.2 le.1).bind fun h =>
    (bits 10).bind fun ζ => .pure (if γ le.2 then (ζ, h) else (h, ζ))) L

def phaseA (k : C.Key) (pk : PK C.P) (mu : C.Mu) (rho : C.Key) : Prog C.O (PhA C) :=
  (C.hash .H3 (C.zH3 pk.x k mu rho) (C.P.lam + 128)).bind fun t =>
  (C.hash .H4 (C.zH4 (t.extractLsb' C.P.lam 128) mu) 128).bind fun iv =>
  (C.uhash iv).bind fun uh =>
  let keys := C.expandTree iv (fun _ => false) (C.noKeys.setIfInBounds 0 (t.extractLsb' 0 _))
  let lv := C.leaves uh iv keys
  (C.hashComs (lv.map (·.map (·.2)))).bind fun com =>
  let pre := C.signerPre (C.streams iv lv) (C.prg (t.extractLsb' 0 _) iv (2 ^ 31 - 1) _)
  (C.gatesReal iv (pre.u.setWidth _) (C.labels pre.Y).zipIdx).bind fun hs =>
  .pure ⟨t.extractLsb' C.P.lam 128, iv, keys, lv, com, pre, hs⟩

/-- The transcript that the real signer's values determine, for given challenges. -/
def trOf (k : C.Key) (pk : PK C.P) (D : PhA C) (δ : C.Chal) (ch1 : C.Ch1) (ch2 : C.Ch2) : Transcript C :=
  let vbar := C.maskShares D.pre.Y (C.gateRow (D.hs.map (·.1)))
  let V := C.liftRows D.pre.Y
  let w := C.ext pk.x k
  let a := C.owfProve pk w V D.pre.ubar vbar ch2
  { ivpre := D.ivpre, iv := D.iv, com := D.com, c := D.pre.c
    cmult := C.cmultOf D.pre.ubar (D.hs.map (·.1)) (D.hs.map (·.2))
    ut := C.voleHash ch1 (C.bitsToField D.pre.u) D.pre.ubar, vt := C.voleHash ch1 V vbar
    d := w ^^^ D.pre.u, a0 := a[0], a := Vector.ofFn fun j => a.getD (j + 1) 0
    coms := Vector.ofFn fun i => ((D.lv.getD i []).getD (C.idx δ i) (0, 0)).2
    nodes := (C.revealed δ).map fun α => D.keys.getD α 0
    labels := (C.labels D.pre.Y).zipIdx.map fun (l, e) =>
      if (C.gamma δ).getLsbD e then l ^^^ D.pre.u.setWidth _ else l }

def g1SigOf (t : Transcript C) (ch3 : C.Key) (ctr : BitVec 32) : Signature C.P :=
  { c := t.c, cmult := t.cmult, ut := t.ut, d := t.d, a := t.a, coms := t.coms
    nodes := Vector.ofFn fun i => t.nodes.getD i 0
    ch3 := ch3, ivpre := t.ivpre, ctr := ctr }

def q1Of (mu : C.Mu) (t : Transcript C) : Query := ⟨.H21, C.z1 mu t.com t.c t.cmult t.ivpre⟩
def q2Of (ch1 : C.Ch1) (t : Transcript C) : Query := ⟨.H22, C.z2 ch1 t.ut t.vt t.d⟩
def q3Of (ch2 : C.Ch2) (t : Transcript C) (a3 : List C.Ans) : Cache C.P.M :=
  a3.zipIdx.map fun (a, ctr) =>
    ((⟨.H23, C.z3 ch2 (t.a0 :: t.a.toList) (BitVec.ofNat 32 ctr)⟩ : Query), a)

/-- The rest of the real signer. -/
def tail (k : C.Key) (pk : PK C.P) (mu : C.Mu) (D : PhA C) : Prog C.O (Option (Signature C.P)) :=
  (C.hash .H21 (C.q1Of mu (C.trOf k pk D 0 0 0)).inp _).bind fun ch1 =>
  (C.hash .H22 (C.q2Of ch1 (C.trOf k pk D 0 ch1 0)).inp _).bind fun ch2 =>
  (C.grind ch2 (C.owfProve pk (C.ext pk.x k) (C.liftRows D.pre.Y) D.pre.ubar
      (C.maskShares D.pre.Y (C.gateRow (D.hs.map (·.1)))) ch2).toList (2 ^ 32) 0).bind fun r =>
  match r with
  | none => .pure none
  | some (ch3, ctr) => .pure (some (C.g1SigOf (C.trOf k pk D (ch3.setWidth _) ch1 ch2) ch3 ctr))

def signPost (k : C.Key) (pk : PK C.P) (mu : C.Mu) (rho : C.Key) : Prog C.O (Option (Signature C.P)) :=
  (C.phaseA k pk mu rho).bind (C.tail k pk mu)

/-- The last answer of the grinding loop, and the challenge that the simulator opens. -/
def lastCh (a3 : List C.Ans) : C.Key := (a3.getLastD 0).setWidth _
def chalOf (a3 : List C.Ans) : C.Chal :=
  if C.admissible (C.lastCh a3) then (C.lastCh a3).setWidth _ else 0
def outOf (t : Transcript C) (a3 : List C.Ans) : Option (Signature C.P) :=
  if C.admissible (C.lastCh a3) then
    some (C.g1SigOf t (C.lastCh a3) (BitVec.ofNat 32 (a3.length - 1))) else none

/-- The end of `simSign`. -/
def g1Finish (mu : C.Mu) (rho : C.Key) (a1 a2 : C.Ans) (a3 : List C.Ans) (t : Transcript C) (st : St C) :
    Option (Signature C.P) × St C :=
  let ch1 : C.Ch1 := a1.setWidth _
  let ch2 : C.Ch2 := a2.setWidth _
  let masks : Masks C := ⟨t.iv, t.labels.map (· ^^^ t.d.setWidth _)⟩
  let bad := st.defined.contains (C.q1Of mu t) || st.defined.contains (C.q2Of ch1 t)
    || st.defined.any (fun q => q.tag = .H23 && (toBits ch2).isPrefixOf q.inp)
    || st.recs.any (fun r => masks.clash C r.masks)
  (C.outOf t a3, { st with prog := (C.q1Of mu t, a1) :: (C.q2Of ch1 t, a2) :: C.q3Of ch2 t a3 ++ st.prog
                           recs := ⟨mu, rho, C.outOf t a3, masks, ch1, ch2⟩ :: st.recs
                           bad := st.bad || bad })

/-- The body of a signing query in the real tree world. -/
def body1 (k : C.Key) (pk : PK C.P) (mu : C.Mu) (δ : C.Chal) (ch1 : C.Ch1) (ch2 : C.Ch2) (st : St C) :
    Prog C.O (Transcript C × St C) :=
  (C.treeReal (.tree mu δ)).bind fun o => C.run (ask (S := C.O)) (C.treeBody k pk mu δ ch1 ch2 o) st

/-- A fresh signing query in the real tree world. -/
def fresh1 (k : C.Key) (pk : PK C.P) (mu : C.Mu) (rho : C.Key) (st : St C) :
    Prog C.O (Option (Signature C.P) × St C) :=
  (bits C.P.M).bind fun a1 => (bits C.P.M).bind fun a2 => (C.sampleUntil (2 ^ 32)).bind fun a3 =>
  (C.body1 k pk mu (C.chalOf a3) (a1.setWidth _) (a2.setWidth _) st).bind fun r =>
  .pure (C.g1Finish mu rho a1 a2 a3 r.1 r.2)

/-- Points that only the real signer has read. -/
def Hid (k : C.Key) (pk : PK C.P) (recs : List (Rec C)) (q : Query) : Prop :=
  ∃ r ∈ recs, q = ⟨.H3, C.zH3 pk.x k r.mu r.rho⟩ ∨
    ∃ e, e < C.P.nmult ∧ q = ⟨.H5, C.h5Input r.masks.iv e (r.masks.vals.getD e 0 ^^^ k)⟩

/-- The hidden gate points of one transcript. -/
def HidT (k : C.Key) (t : Transcript C) (q : Query) : Prop :=
  ∃ e, e < C.P.nmult ∧ q = ⟨.H5, C.h5Input t.iv e ((t.labels.getD e 0 ^^^ t.d.setWidth _) ^^^ k)⟩

/-- The real cache `cR` agrees with the simulated oracle outside `Hd`. -/
structure RelC (Hd : Query → Prop) (cR : Cache C.P.M) (st : St C) (g : Cache C.P.M) : Prop where
  view : ∀ q, ¬ Hd q → cR.lookup q = (st.prog.lookup q).or (g.lookup q)
  hdTag : ∀ q, Hd q → q.tag = .H3 ∨ q.tag = .H5
  progTag : ∀ q a, st.prog.lookup q = some a → q.tag = .H21 ∨ q.tag = .H22 ∨ q.tag = .H23
  logged : ∀ q a, g.lookup q = some a → q.tag = .H0 ∨ q.tag = .H4 ∨ q ∈ st.log

/-- Only the log has changed, and it has grown. -/
def Frame (st st' : St C) : Prop :=
  st'.prog = st.prog ∧ st'.recs = st.recs ∧ st'.signed = st.signed ∧ st'.bad = st.bad ∧
    ∀ q ∈ st.log, q ∈ st'.log

/-- The absorbing event. -/
def G1Bad (k : C.Key) (st : St C) : Prop :=
  st.bad = true ∨ k ∈ C.candidates st.log (st.recs.map (·.masks))

/-- One of the points to be programmed is already defined. -/
def Def (mu : C.Mu) (ch1 : C.Ch1) (ch2 : C.Ch2) (t : Transcript C) (c : Cache C.P.M) : Prop :=
  c.lookup (C.q1Of mu t) ≠ none ∨ c.lookup (C.q2Of ch1 t) ≠ none ∨
    ∃ q, q.tag = .H23 ∧ (toBits ch2).isPrefixOf q.inp = true ∧ c.lookup q ≠ none

end Ctx
end Faest
