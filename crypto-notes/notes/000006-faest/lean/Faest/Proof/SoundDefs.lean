import Faest.Proof.Events
import Faest.Proof.ProbFun
import Faest.Proof.ProbSim
import Faest.Proof.Encode
import Faest.Proof.VoleCols
import Faest.Proof.QSSim
/-! Definitions for the soundness proof (`thm:snd` and `thm:tight` in the paper). -/
namespace Faest

/-- Some entry of the cache was bad when it was added. -/
def BadIn {m : Nat} (bad : Query → BitVec m → Cache m → Prop) : Cache m → Prop
  | [] => False
  | e :: c => bad e.1 e.2 c ∨ BadIn bad c

/-- No two points of oracle `t` have the same `n`-bit answer. -/
def NoColl {m : Nat} (t : Tag) (n : Nat) (c : Cache m) : Prop :=
  ∀ e ∈ c, ∀ e' ∈ c, e.1.tag = t → e'.1.tag = t → e.2.setWidth n = e'.2.setWidth n → e.1 = e'.1

/-- The new answer repeats an earlier answer of oracle `t`. -/
def HitAns {m : Nat} (t : Tag) (n : Nat) (a : BitVec m) (c : Cache m) : Prop :=
  ∃ e ∈ c, e.1.tag = t ∧ e.2.setWidth n = a.setWidth n

/-- The new answer is the first component of an earlier query to oracle `t`. -/
def HitPre {m : Nat} (t : Tag) (n : Nat) (a : BitVec m) (c : Cache m) : Prop :=
  ∃ e ∈ c, e.1.tag = t ∧ (toBits (a.setWidth n)).isPrefixOf e.1.inp = true

namespace Ctx
variable (C : Ctx)

/-! ### Completions of `H₀, H₄` and of `H₅` -/
abbrev D04 := BitVec 128 ⊕ (BitVec 128 × C.Mu)
abbrev D5 := BitVec 128 × BitVec 32 × C.Key
def enc04 : C.D04 → Query
  | .inl iv => ⟨.H0, toBits iv⟩
  | .inr p => ⟨.H4, C.zH4 p.1 p.2⟩
def enc5 (p : C.D5) : Query := ⟨.H5, toBits p.1 ++ toBits p.2.1 ++ toBits p.2.2⟩
abbrev F04 := C.D04 → C.Ans
abbrev F5 := C.D5 → C.Ans

def ivOf (G : C.F04) (ivpre : BitVec 128) (mu : C.Mu) : BitVec 128 := (G (.inr (ivpre, mu))).setWidth 128
def uhOf (G : C.F04) (iv : BitVec 128) : BitVec (3 * C.P.lam) :=
  if C.P.em then 0 else (G (.inl iv)).setWidth _
def h5val (H : C.F5) (iv : BitVec 128) (e : Nat) (l : C.Key) : BitVec 10 :=
  (H (iv, BitVec.ofNat 32 e, l)).setWidth 10

/-! ### Commitment trees -/
def ShapeC (T : List (List C.Com)) : Prop :=
  T.length = C.P.tau ∧ ∀ i, i < C.P.tau → (T.getD i []).length = C.P.N i
def IsTree (c : Cache C.P.M) (com : C.Mu) (T : List (List C.Com)) : Prop :=
  C.ShapeC T ∧ evalIn c (C.hashComs T) = some com
def HasTree (c : Cache C.P.M) (com : C.Mu) : Prop := ∃ T, C.IsTree c com T

/-- A parsed query to `H₂¹`. -/
structure Z1 (C : Ctx) where
  mu : C.Mu
  com : C.Mu
  c : Vector (BitVec C.P.ell) (C.P.tau - 1)
  cmult : Vector (BitVec C.P.nmult) 10
  ivpre : BitVec 128
def Z1.bits {C : Ctx} (z : Z1 C) : Bits := C.z1 z.mu z.com z.c z.cmult z.ivpre

/-- A seed that opens the leaf commitment `com`, if there is one. -/
noncomputable def seedOf (uh : BitVec (3 * C.P.lam)) (iv : BitVec 128) (i : Nat) (com : C.Com) : C.Key :=
  open Classical in
  if h : ∃ r, (C.leafCommit uh iv i r).2 = com then (C.leafCommit uh iv i (Classical.choose h)).1 else 0

/-- What the first message fixes, apart from `H₅`. -/
structure Fam (C : Ctx) where
  iv : BitVec 128
  com : C.Mu
  c : Vector (BitVec C.P.ell) (C.P.tau - 1)
  cmult : Vector (BitVec C.P.nmult) 10
  R : List (List C.Stream)

noncomputable def famOf (G : C.F04) (z : Z1 C) (T : List (List C.Com)) : Fam C :=
  let iv := C.ivOf G z.ivpre z.mu
  ⟨iv, z.com, z.c, z.cmult, (List.range C.P.tau).map fun i => (List.range (C.P.N i)).map fun j =>
    C.stream iv i (C.seedOf (C.uhOf G iv) iv i ((T.getD i []).getD j 0))⟩

variable {C}
def Fam.Y (F : Fam C) (δ : C.Chal) : C.Cols := C.verifierCols δ F.c F.R
def Fam.lab (F : Fam C) (δ : C.Chal) (e : Nat) : C.Key := (C.labels (F.Y δ)).getD e 0
/-- The verifier's reconstruction for challenge `δ`. -/
def Fam.resp (F : Fam C) (H : C.F5) (δ : C.Chal) : Recon C :=
  ⟨F.com, C.liftRows (F.Y δ),
    C.verifierMasks δ F.cmult (F.Y δ) ((C.labels (F.Y δ)).zipIdx.map fun le => C.h5val H F.iv le.2 le.1),
    C.labels (F.Y δ)⟩
/-- The offset `u'_i` of block `i`. -/
def Fam.o (F : Fam C) (i : Nat) : C.Key := (C.off F.R F.c i).setWidth _
variable (C)

/-! ### The three rounds, for a family `ρ` of responses -/
/-- Vanishes iff the points `(Δ^a, x^a)` are collinear. -/
def zvec {n : Nat} (Δ0 Δ1 Δ2 : C.K) (x0 x1 x2 : Vector C.K n) : Vector C.K n :=
  Vector.ofFn fun i => (Δ1 + Δ0) * (x2[i] + x0[i]) + (Δ2 + Δ0) * (x1[i] + x0[i])
def zQ (ρ : C.Chal → Recon C) (δ0 δ1 δ2 : C.Chal) : Vector C.K C.P.ell :=
  C.zvec (C.delta δ0) (C.delta δ1) (C.delta δ2) (ρ δ0).Q (ρ δ1).Q (ρ δ2).Q
def zM (ρ : C.Chal → Recon C) (δ0 δ1 δ2 : C.Chal) : Vector C.K 10 :=
  C.zvec (C.delta δ0) (C.delta δ1) (C.delta δ2) (ρ δ0).qbar (ρ δ1).qbar (ρ δ2).qbar

def Good1 (ρ : C.Chal → Recon C) (ch1 : C.Ch1) : Prop :=
  ∀ δ0 δ1 δ2, (∀ j (h : j < 4), (C.voleHash ch1 (C.zQ ρ δ0 δ1 δ2) (C.zM ρ δ0 δ1 δ2))[j] = 0) →
    (∀ i (h : i < C.P.ell), (C.zQ ρ δ0 δ1 δ2)[i] = 0) ∧ ∀ i (h : i < 10), (C.zM ρ δ0 δ1 δ2)[i] = 0

/-- The second message of the prover. -/
structure Msg2 (C : Ctx) where
  ch1 : C.Ch1
  ut : Vector C.K 4
  D : Vector C.K 4
  d : BitVec C.P.ell
def Msg2.bits {C : Ctx} (y : Msg2 C) : Bits := C.z2 y.ch1 y.ut y.D y.d

def InA (ρ : C.Chal → Recon C) (y : Msg2 C) (δ : C.Chal) : Prop :=
  C.dTilde y.ch1 (ρ δ) (C.delta δ) y.ut = y.D

structure Line (C : Ctx) where
  V : Vector C.K C.P.ell
  U : Vector C.K C.P.ell
  vb : Vector C.K 10
  ub : Vector C.K 10

def OnLine (ρ : C.Chal → Recon C) (y : Msg2 C) (l : Line C) : Prop :=
  ∀ δ, C.InA ρ y δ → (ρ δ).Q = C.vline l.V (C.delta δ) l.U ∧ (ρ δ).qbar = C.vline l.vb (C.delta δ) l.ub

/-- `w* = u* + d` -/
def wStar (y : Msg2 C) (l : Line C) : Vector C.K C.P.ell :=
  Vector.ofFn fun i => l.U[i] + GF.ofBool (y.d.getLsbD i)

abbrev Top := PK C.P → Vector C.K C.P.ell → Vector C.K C.P.ell → List C.K

def Good2 (top : C.Top) (pk : PK C.P) (ρ : C.Chal → Recon C) (y : Msg2 C) (ch2 : C.Ch2) : Prop :=
  ∀ δ0 δ1 l, δ0 ≠ δ1 → C.InA ρ y δ0 → C.InA ρ y δ1 → C.OnLine ρ y l →
    C.zkHash ch2 (top pk l.V (C.wStar y l)) 0 = 0 → ∀ t ∈ top pk l.V (C.wStar y l), t = 0

/-- The third message of the prover. -/
structure Msg3 (C : Ctx) where
  ch2 : C.Ch2
  a0 : C.K
  a : Vector C.K 6
  ctr : BitVec 32
def Msg3.bits {C : Ctx} (x : Msg3 C) : Bits := C.z3 x.ch2 (x.a0 :: x.a.toList) x.ctr

def Acc (pk : PK C.P) (ρ : C.Chal → Recon C) (y : Msg2 C) (x : Msg3 C) (δ : C.Chal) : Prop :=
  C.InA ρ y δ ∧ C.owfVerify pk y.d (ρ δ).Q (ρ δ).qbar x.ch2 (C.delta δ) x.a = x.a0

/-- No candidate key for challenge `δ` is valid. -/
def InU (pk : PK C.P) (c : Cache C.P.M) (F : Fam C) (d : BitVec C.P.ell) (δ : C.Chal) : Prop :=
  C.validKey pk (d.setWidth _) = false ∧
  ∀ e X a, e < C.P.nmult → (⟨.H5, C.h5Input F.iv e X⟩, a) ∈ c →
    C.validKey pk (X ^^^ (F.lab δ e ^^^ d.setWidth _)) = false

/-- `δ` and `δ'` agree on the blocks whose offset is not `o`. -/
def Equiv (F : Fam C) (o : C.Key) (δ δ' : C.Chal) : Prop :=
  ∀ i, i < C.P.tau → F.o i ≠ o → C.idx δ i = C.idx δ' i

/-- `δ` is counted in `Z` for the offset `o`. -/
def InZ (pk : PK C.P) (c : Cache C.P.M) (F : Fam C) (d : BitVec C.P.ell) (o : C.Key) (δ : C.Chal) : Prop :=
  C.validKey pk (o ^^^ d.setWidth _) = true ∧ C.InU pk c F d δ ∧
    ∃ δ', δ' ≠ δ ∧ C.InU pk c F d δ' ∧ C.Equiv F o δ δ'

/-! ### Bad answers -/
def Guard (c : Cache C.P.M) : Prop :=
  NoColl .H1 (2 * C.P.lam) c ∧ NoColl .H21 (8 * C.P.lam + 64) c ∧ NoColl .H22 (3 * C.P.lam + 64) c

/-- `ch1` is the answer to `z`, and `T` is a tree for its commitment. -/
def Link1 (c : Cache C.P.M) (ch1 : C.Ch1) (z : Z1 C) (T : List (List C.Com)) : Prop :=
  (∃ a1, (⟨.H21, z.bits⟩, a1) ∈ c ∧ a1.setWidth _ = ch1) ∧ C.IsTree c z.com T
def Link2 (c : Cache C.P.M) (ch2 : C.Ch2) (y : Msg2 C) : Prop :=
  ∃ a2, (⟨.H22, y.bits⟩, a2) ∈ c ∧ a2.setWidth _ = ch2

def Late (q : Query) (a : C.Ans) (c : Cache C.P.M) : Prop :=
  NoColl .H1 (2 * C.P.lam) c ∧ ∃ z : Z1 C, (∃ a1, (⟨.H21, z.bits⟩, a1) ∈ c) ∧
    ¬ C.HasTree c z.com ∧ C.HasTree ((q, a) :: c) z.com

def Bad1 (G : C.F04) (H : C.F5) (inp : Bits) (a : C.Ans) (c : Cache C.P.M) : Prop :=
  NoColl .H1 (2 * C.P.lam) c ∧ ∃ z T, inp = z.bits ∧ C.IsTree c z.com T ∧
    ¬ C.Good1 ((C.famOf G z T).resp H) (a.setWidth _)

def Bad2 (top : C.Top) (pk : PK C.P) (G : C.F04) (H : C.F5) (inp : Bits) (a : C.Ans)
    (c : Cache C.P.M) : Prop :=
  C.Guard c ∧ ∃ y z T, inp = y.bits ∧ C.Link1 c y.ch1 z T ∧
    ¬ C.Good2 top pk ((C.famOf G z T).resp H) y (a.setWidth _)

def Bad3 (top : C.Top) (pk : PK C.P) (G : C.F04) (H : C.F5) (inp : Bits) (a : C.Ans)
    (c : Cache C.P.M) : Prop :=
  C.Guard c ∧ ∃ x y z T, inp = x.bits ∧ C.Link2 c x.ch2 y ∧ C.Link1 c y.ch1 z T ∧
    C.Good1 ((C.famOf G z T).resp H) y.ch1 ∧ C.Good2 top pk ((C.famOf G z T).resp H) y x.ch2 ∧
    C.grindOk (a.setWidth _) = true ∧
    C.InU pk c (C.famOf G z T) y.d ((a.setWidth C.P.lam).setWidth _) ∧
    C.Acc pk ((C.famOf G z T).resp H) y x ((a.setWidth C.P.lam).setWidth _)

def bad (top : C.Top) (pk : PK C.P) (G : C.F04) (H : C.F5) (q : Query) (a : C.Ans)
    (c : Cache C.P.M) : Prop :=
  match q.tag with
  | .H1 => HitAns .H1 (2 * C.P.lam) a c ∨ C.Late q a c
  | .H21 => HitAns .H21 (8 * C.P.lam + 64) a c ∨ HitPre .H22 (8 * C.P.lam + 64) a c ∨ C.Bad1 G H q.inp a c
  | .H22 => HitAns .H22 (3 * C.P.lam + 64) a c ∨ HitPre .H23 (3 * C.P.lam + 64) a c
      ∨ C.Bad2 top pk G H q.inp a c
  | .H23 => C.Bad3 top pk G H q.inp a c
  | _ => False

def epsV : Rat := (1 + ((C.P.ell + 6 : Nat) : Rat) ^ 5 / 2 ^ 64) / 2 ^ (4 * C.P.lam)
def epsZK : Rat := (1 + 1 / 2 ^ 38) / 2 ^ C.P.lam

end Ctx
end Faest
