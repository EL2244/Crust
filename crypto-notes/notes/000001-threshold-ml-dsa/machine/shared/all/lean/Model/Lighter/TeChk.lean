import Model.Lighter.TeDef
import Model.Reject.NumL
import Model.Smooth.ThetaNum
/-! The checker of the side of the test: definitions only. -/
namespace Lighter.Te
open Sig Sig.Exp Sm Rej
/-- Bounds on 2^s exp y, for −2^k ≤ y < 2^k. -/
def eN (s k : Nat) (y : Rat) : Nat := if 0 ≤ y then posHi (2 ^ s) k y.num.natAbs y.den else negHi (2 ^ s) k y.num.natAbs y.den
def eP (y : Rat) : Rat := (eN 500 100 y : Nat) / (2 ^ 500 : Nat)
def eL (y : Rat) : Rat := (negLo (2 ^ 500) 100 y.num.natAbs y.den : Nat) / (2 ^ 500 : Nat)
def In (y : Rat) : Prop := -16000 ≤ y ∧ y ≤ 16000
instance (y : Rat) : Decidable (In y) := by unfold In; infer_instance
def quadQ (σ : Rat) (x i : Nat) (u w z : Rat) : Rat :=
  σ * ((i : Rat) * i * u + ((x - i : Nat) : Rat) * (x - i : Nat) * w + (i : Rat) * (x - i : Nat) * (z - u - w)) / 2 - ((i : Rat) * u + ((x - i : Nat) : Rat) * w) / 2
def wts (l : List Nat) (x : Nat) : List Nat :=
  (List.range (x + 1)).map fun i => fact x / (fact i * fact (x - i)) * l.getD i 0 * l.getD (x - i) 0
noncomputable def wsum (f : Nat → Nat) (l : List Nat) : Nat → Nat :=
  List.rec (fun _ => 0) (fun a _ ih i => Nat.add (Nat.mul a (f i)) (ih (Nat.succ i))) l
noncomputable def vsum (W : List Nat) (σ : Rat) (x : Nat) (u w z : Rat) : Nat := wsum (fun i => eN 80 32 (quadQ σ x i u w z)) W 0
/-- Slopes for the norm of a kernel. -/
structure Sl where
  (m1 m2 sl ex : Rat)
structure Cert where
  (Ku Kl γ B2 Bp2 D B12 c1 c2 : Rat)
  (b b' x1 k1 k2 k3 x2 kk n n' M1 M2 M3 : Nat)
  (th tz : List Nat)
  (s1 s2 sk : Sl)
def kap : Rat := 1 + 1 / 2 ^ 30
/-- The six vertices. -/
noncomputable def VOk (l : List Nat) (x : Nat) (σ B D Z : Rat) (M : Nat) : Bool :=
  let W := Num.normL (wts l x)
  Nat.ble (vsum W σ x 0 0 Z) M && Nat.ble (vsum W σ x D 0 Z) M && Nat.ble (vsum W σ x 0 D Z) M &&
  Nat.ble (vsum W σ x B (B - D) Z) M && Nat.ble (vsum W σ x (B - D) B Z) M && Nat.ble (vsum W σ x B B Z) M
section
variable (R : Row) (T : Cert)
def Sl.Fit (s : Sl) (x : Nat) : Prop :=
  let U1 := x * x * T.c1; let U2 := x * x * T.c2
  (0 ≤ s.m1 ∧ 0 ≤ s.m2 ∧ 0 ≤ s.ex) ∧ 0 ≤ s.sl ∧ s.sl ≤ 2 ∧ s.ex ≤ 100 ∧ s.m2 * (1 + R.p2.al) ≤ s.sl ∧ (s.m1 * (1 + R.p1.al) - s.sl) * (x * x * T.B12) ≤ s.ex ∧
  (In (U1 - s.m1 * U1) ∧ In (-U1 - s.m1 * U1) ∧ eP (U1 - s.m1 * U1) + eP (-U1 - s.m1 * U1) ≤ 2) ∧
  In (U2 - s.m2 * U2) ∧ In (-U2 - s.m2 * U2) ∧ eP (U2 - s.m2 * U2) + eP (-U2 - s.m2 * U2) ≤ 2
instance (s : Sl) (x : Nat) : Decidable (s.Fit R T x) := by unfold Sl.Fit; infer_instance
/-- Factors and exponents of the terms. -/
def aB (x : Nat) : Rat := 2 * (Cx x * ((1 + 1 / 2 ^ 49) * R.c0) ^ x) * kap
def yB (x : Nat) : Rat := (-(x * R.wlo) : Int) / R.Lp
def y1 (k : Nat) : Rat := (-(3 * 𝐒) + k * (3 * 𝐒 - R.wlo) : Int) / R.Lp
def y2 (k : Nat) : Rat := (-(R.nhi * 𝐠) + k * (R.wlo - (R.nhi - 1) * 𝐠) : Int) / R.Lp
def y3 (k : Nat) : Rat := (-((R.nhi + 1) * 𝐠 + 2 * 𝐒) - k * (R.whi - (R.nhi + 2) * 𝐠 - 2 * 𝐒) : Int) / R.Lp
def qP (sk ek : Rat) (k : Nat) : Rat := ((1 + sk) * k * k - k) * T.B2 / 2 + ek / 2
def qM (sk ek : Rat) (k : Nat) : Rat := ((1 + sk) * k * k + k) * T.B2 / 2 + ek / 2
def SumOk (x k1 k2 k3 M : Nat) (ex sk ek B : Rat) : Prop :=
  In (yB R x + ex / 2) ∧ In (y1 R k1 + qP T sk ek k1) ∧ In (y2 R k2 + qM T sk ek k2) ∧ In (y3 R k3 + qP T sk ek k3) ∧
  aB R x * eP (yB R x + ex / 2) * (M / (2 ^ 160 : Nat)) + 2 * kap * (T.Kl * Cx k1 * eP (y1 R k1 + qP T sk ek k1)
    + T.Kl * eP (y2 R k2 + qM T sk ek k2) + T.Ku * eP (y3 R k3 + qP T sk ek k3)) ≤ B
instance (x k1 k2 k3 M : Nat) (ex sk ek B : Rat) : Decidable (SumOk R T x k1 k2 k3 M ex sk ek B) := by unfold SumOk; infer_instance
def z1 : Rat := (T.n * (R.whi - 𝐩) : Int) / R.Lp + qM T T.γ 0 T.n
def z2 : Rat := (T.n' * ((R.F.length * 𝐠 + 2 * 𝐒 : Nat) - 𝐩 - R.wlo) : Int) / R.Lp + qP T T.γ 0 T.n'
def Fit (C : Num) (p0 u : Rat) : Prop :=
  (R.NormsFit T.B2 T.Bp2 T.D T.B12 T.c1 T.c2 T.b T.b' ∧ 0 ≤ T.D ∧ T.D ≤ T.B2 ∧ T.B2 ≤ 1 / 100 ∧ 0 ≤ T.Bp2 ∧ T.Bp2 ≤ 1 / 50 ∧ 0 ≤ T.γ ∧ T.γ ≤ 1 ∧ 0 ≤ T.Kl ∧ 0 ≤ T.Ku) ∧
  (2 ≤ T.x1 ∧ T.x1 ≤ 500 ∧ 2 ≤ T.x2 ∧ T.x2 ≤ 500 ∧ 2 ≤ T.k1 ∧ T.k1 ≤ 500 ∧ T.k2 ≤ 500 ∧ 1 ≤ T.k3 ∧ T.k3 ≤ 500 ∧ 2 ≤ T.kk ∧ T.kk ≤ 500 ∧
    T.n ≤ 500 ∧ 1 ≤ T.n' ∧ T.n' ≤ 500) ∧
  (T.s1.Fit R T 1 ∧ T.s2.Fit R T T.x2 ∧ T.sk.Fit R T T.kk) ∧
  (SumOk R T T.x1 T.k1 T.k2 T.k3 T.M1 0 T.γ 0 u ∧ SumOk R T T.x2 T.kk T.kk T.kk T.M2 0 0 0 (C.d0 * (1 - C.pmax)) ∧
    SumOk R T T.x2 T.kk T.kk T.kk T.M3 T.s2.ex T.sk.sl T.sk.ex (C.d1 * (1 - C.pmax))) ∧
  (0 ≤ u ∧ (1 + u) ^ 32 ≤ 1 + C.epsW ∧ In (z1 R T) ∧ In (z2 R T) ∧ 2 * kap * (eP (z1 R T) + eP (z2 R T)) ≤ C.dW) ∧
  ((1 + R.p1.al) * T.B12 ≤ C.Bt false ∧ (1 + R.p2.al) * T.B2 ≤ C.Bt true ∧ eP (T.s1.sl * T.B2 + T.s1.ex) ≤ 1 + C.xt) ∧
  (0 < p0 ∧ 2 * p0 ≤ C.pmax ∧ C.pmax < 1 ∧ C.plo ≤ 2 * p0 * (1 - 67500000 / R.Lp) ∧ 0 ≤ C.eps ∧ C.eps ≤ 1 ∧
    p0 * (1 + 1 / 2 ^ 64) * (1 - C.eps) ≤ T.Kl * eL ((R.wlo : Rat) / R.Lp) ∧
    T.Ku * eP (-((R.wlo : Rat) / R.Lp) + T.B2 / (2 * 16291530649)) ≤ p0 * (1 + C.eps))
instance (C : Num) (p0 u : Rat) : Decidable (Fit R T C p0 u) := by unfold Fit; infer_instance
noncomputable def V1 : Bool := VOk T.th T.x1 (1 + T.γ) T.B2 T.D T.Bp2 T.M1
noncomputable def V2 : Bool := VOk T.tz T.x2 1 T.B2 T.D T.Bp2 T.M2
noncomputable def V3 : Bool := VOk T.tz T.x2 (1 + T.s2.sl) T.B2 T.D T.Bp2 T.M3
end
end Lighter.Te
