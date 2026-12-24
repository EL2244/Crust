import Model.Lighter.Part
import Model.Reject.Assemble1
/-! Objects of the bound on the grid. -/
set_option linter.unusedSectionVars false
namespace Lighter.As
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm Rej Rej.Asm Classical
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo prodTo expPow vecE sumVec sumSub Rej.EA
set_option exponentiation.threshold 500

noncomputable def e0 : ℝ := 1 / 2 ^ 420
def vis (d : Nat) (b : Pat) : Nat → Bool := fun i => (b (i / d)).isSome
def selI (d : Nat) (ν : Bool → Nat → Int) (b : Pat) : Nat → Int := fun i => match b (i / d) with | some j => ν j i | none => 0
/-- The number of accepted attempts. -/
def cnt (b : Pat) : Nat := sumTo 32 fun a => if (b a).isSome then 1 else 0
def InV (v : Vs) : Prop := ∀ a, a < 32 → In2 (v a)

section
variable (p : Part) (L : Rat) (ν : Bool → Nat → Int) (b : Pat) (N : Nat)
noncomputable def sub (y : Nat → ℝ) : Nat → ℝ := fun i => y i - p.dh L (selI p.d ν b) i
noncomputable def inI (k : Nat → Int) : ℝ := iv (∀ i, i < p.n → (k i - p.dI N (selI p.d ν b i)).natAbs ≤ (p.gr L).K N)
noncomputable abbrev E1p : ((Nat → ℝ) → ℝ) → ℝ := (p.gr L).E p.n N
noncomputable abbrev EAp : ((Nat → Int) → ℝ) → ℝ := Rej.EA ((p.gr L).h N) ((p.gr L).K N) p.n
noncomputable abbrev ptp (k : Nat → Int) : Nat → ℝ := Rej.pt ((p.gr L).h N) k
noncomputable def Kc1 (a : Nat) (u y : Nat → ℝ) : ℝ :=
  prodTo p.d fun t => cosh (u (p.d * a + t) * y (p.d * a + t)) * exp (-(u (p.d * a + t) * u (p.d * a + t) / 2))
variable {p L} {κ τ : Bool → Rat} {f r z Bt : Rat} {s : Nat → Rat} (P : p.Poly L κ τ f r z Bt s)
def gd (l : Bool) (y : Nat → ℝ) : Prop := good0 (E1p p L N) (vis p.d b) P.J (fun j => P.F j N) (P.t l) y
noncomputable def Xl (l : Bool) (y : Nat → ℝ) : ℝ := Xs (E1p p L N) (vis p.d b) P.J (fun j => P.F j N) (P.t l) y
noncomputable def Fr (y : Nat → ℝ) : ℝ := sumTo (P.J - P.J0) fun j => P.F (P.J0 + j) N y
/-- What holds for one part on the grid number N. -/
structure PartAt (l m : Bool → ℝ) (ro : ℝ) : Prop where
  pcs : ∀ lv, Pcs (E1p p L N) (vis p.d b) P.J (fun j => P.F j N) (P.q lv) (P.t lv) (P.T lv) (ofRat (κ lv)) (ofRat (τ lv))
  bad : ∀ lv, EAp p L N (fun k => inI p L ν b N k * (1 - iv (gd b N P lv (sub p L ν b (ptp p L N k))))) ≤ l lv * ofRat (τ lv) + m lv
  xs : ∀ lv, EAp p L N (fun k => inI p L ν b N k * Xl b N P lv (sub p L ν b (ptp p L N k)))
    ≤ ofRat (κ lv) * ((l lv + 1) * ofRat (τ lv) + m lv)
  rsh : EAp p L N (fun k => inI p L ν b N k * iv (gd b N P false (sub p L ν b (ptp p L N k))) *
    (Ga (E1p p L N) (vis p.d b) (Fr N P) (sub p L ν b (ptp p L N k)) * Ga (E1p p L N) (vis p.d b) (Fr N P) (sub p L ν b (ptp p L N k))))
    ≤ (ro + e0) * (ro + e0)
  r0 : E1p p L N (fun y => Fr N P y * Fr N P y) ≤ (ro + e0) * (ro + e0)
  f0 : E1p p L N (fun y => P.F0 y * P.F0 y) ≤ (ofRat f + e0) * (ofRat f + e0) ∧ ab (E1p p L N P.F0) ≤ e0
  sh : E1p p L N (fun y => (P.F0 (sub p L ν b y) - P.F0 y) * (P.F0 (sub p L ν b y) - P.F0 y))
      ≤ (ofRat (s (cnt b)) + e0) * (ofRat (s (cnt b)) + e0) ∧
    ab (E1p p L N fun y => P.F0 (sub p L ν b y) - P.F0 y) ≤ ofRat z + e0 * e0
end

section
variable (R : Row) (N : Nat)
def n1 (ν : Sh) : Bool → Nat → Int := fun j => (ν j).1
def n2 (ν : Sh) : Bool → Nat → Int := fun j => (ν j).2
noncomputable def EE (F : XR → ℝ) : ℝ := R.EA N fun k => F (R.pt N k)
def mg (b : Pat) (y y' : XR) : XR := (merge (vis R.p1.d b) y.1 y'.1, merge (vis R.p2.d b) y.2 y'.2)
noncomputable def sub2 (ν : Sh) (b : Pat) (y : XR) : XR := (sub R.p1 R.L (n1 ν) b y.1, sub R.p2 R.L (n2 ν) b y.2)
noncomputable def in2 (ν : Sh) (b : Pat) (k : XI) : ℝ := inI R.p1 R.L (n1 ν) b N k.1 * inI R.p2 R.L (n2 ν) b N k.2
noncomputable def ER2 (b : Pat) (G : XR → ℝ) (y : XR) : ℝ := EE R N fun y' => G (mg R b y y')
noncomputable def Ga2 (b : Pat) (G : XR → ℝ) (y : XR) : ℝ := sqrt (ER2 R N b (fun z => G z * G z) y)
noncomputable def FF (y : XR) : ℝ := R.p1.LL R.L N y.1 * R.p2.LL R.L N y.2 - 1
/-- G reads the coordinates of attempt a alone. -/
def Loc (a : Nat) (G : XR → ℝ) : Prop := ∀ y y' : XR, (∀ t, t < R.p1.d → y.1 (R.p1.d * a + t) = y'.1 (R.p1.d * a + t)) →
  (∀ t, t < R.p2.d → y.2 (R.p2.d * a + t) = y'.2 (R.p2.d * a + t)) → G y = G y'
noncomputable def Xb (a : Nat) (u : XR) (x : XI) : ℝ := exp (-R.ipb a (R.xh x) u - R.ip0 a u u / 2)
noncomputable def Kc (a : Nat) (u y : XR) : ℝ := Kc1 R.p1 a u.1 y.1 * Kc1 R.p2 a u.2 y.2
/-- Accepted attempts have the weight s, rejected ones a sum of T exponentials. -/
noncomputable def LH (b : Pat) (s : Nat → ℝ) (T : Nat) (α : Nat → Nat → ℝ) (B : Nat → XR) (y : XR) : ℝ :=
  R.Ex fun x => prodTo 32 fun a => if (b a).isSome then s a * R.Kb N a y (R.xh x) else sumTo T fun t => α a t * Xb R a (B t) x
noncomputable def om (b : Pat) (s : Nat → ℝ) (T : Nat) (α : Nat → Nat → ℝ) (B : Nat → XR) (a : Nat) (y : XR) : ℝ :=
  if (b a).isSome then s a else sumTo T fun t => α a t * Kc R a (B t) y
noncomputable def Lw (ν : Sh) (p : Nat → ℝ) (w : XI → ℝ) (A : Acc) (r : Nat → Nat × Nat → XI → ℝ) (v : Vs) (b : Pat) (y : XR) : ℝ :=
  R.Ex fun x => w x * prodTo 32 fun a => match b a with
    | some j => A a j (v a) x / wt p (v a) (some j) * R.Kb N a y (R.ctr (ν j) x)
    | none => r a (v a) x / wt p (v a) none
noncomputable def rej (A : Acc) : Nat → Nat × Nat → XI → ℝ := fun a v x => 1 - A a false v x - A a true v x
noncomputable def Aup (ν : Sh) (p : Nat → ℝ) (ε : ℝ) (A' : Acc) : Acc := fun a j v x =>
  A' a j v x + plus (p (sd j v) * exp (R.tht (ν j) a x) * (1 - ε) - A' a j v x)
noncomputable def Lup (ν : Sh) (p : Nat → ℝ) (ε : ℝ) (A' : Acc) (v : Vs) (b : Pat) (y : XR) : ℝ :=
  Lw R N ν p (fun _ => 1) (Aup R ν p ε A') (rej A') v b y
noncomputable def okAll (ok : Nat → XI → Prop) (x : XI) : ℝ := iv (∀ a, a < 32 → ok a x)
/-- The upper density and the density of the simulator, near their ideal forms. -/
def NearAt (C : Num) (ν : Sh) (p : Nat → ℝ) (A' : Acc) (v : Vs) (b : Pat) : Prop := ∀ y,
  ab (Lup R N ν p (ofRat C.eps) A' v b y - (1 + ER2 R N b (FF R N) (sub2 R ν b y)))
    ≤ ofRat (C.X0 (cnt b)) + e0 + Ga2 R N b (FF R N) (sub2 R ν b y) * (ofRat (C.om (cnt b)) + ofRat C.X1 + e0) ∧
  ab (R.L0 N b y - (1 + ER2 R N b (FF R N) y)) ≤ e0
variable {R} {C : Num} (P1 : R.Poly1 C) (P2 : R.Poly2 C)
/-- The indicator of the good set of the level l, at the point and at the shifted point. -/
noncomputable def gg (ν : Sh) (b : Pat) (l : Bool) (k : XI) : ℝ :=
  iv ((gd b N P1 l (sub2 R ν b (R.pt N k)).1 ∧ gd b N P2 l (sub2 R ν b (R.pt N k)).2) ∧ gd b N P1 l (R.pt N k).1 ∧ gd b N P2 l (R.pt N k).2)
def Parts (ν : Sh) (b : Pat) : Prop :=
  PartAt (n1 ν) b N P1 (fun l => ofRat (C.l false l)) (fun l => ofRat (C.m false l)) (ofRat (C.ro false)) ∧
  PartAt (n2 ν) b N P2 (fun l => ofRat (C.l true l)) (fun l => ofRat (C.m true l)) (ofRat (C.ro true))
end
end Lighter.As
