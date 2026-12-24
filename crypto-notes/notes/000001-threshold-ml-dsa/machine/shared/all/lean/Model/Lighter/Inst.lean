import Model.Lighter.Model
import Model.Lighter.Sim
/-! The shifts and the laws of the test for a key and pairs of challenges, and the plain facts on a row. -/
namespace Lighter
open Lean.Grind Skel Sig Sm E2E
open Sig.Real (ofRat)
namespace Row
variable (R : Row) (s : Nat → Int) (c : Nat → NP Int × NP Int)
def ch (c : NP Int × NP Int) (j : Bool) : NP Int := if j then c.2 else c.1
def nu : Sh := fun j =>
  (fun i => if i < R.p1.n then R.p1.G * shift s (ch (c (i / R.d1)) j) (i % R.d1) else 0,
   fun i => if i < R.p2.n then R.p2.G * shift s (ch (c (i / R.d2)) j) (R.d1 + i % R.d2) else 0)
def tj (a : Nat) (j : Bool) (x : XI) : Int := R.expo s (R.nonce x a) (ch (c a) j)
/-- The bit of the test without wrap: t + e lies between the least and the largest admitted value. -/
def top (v : Nat) : Int := ((List.range 122).map fun m : Nat => if R.Admits v (m * 𝐠 : Nat) then (v - (m * 𝐠 : Nat)) % 𝐩 else 0).foldr max 0
def bit' (t : Int) (e : Option Nat) (v : Nat) : Bool := e.any fun e => decide (R.wlo + R.off v ≤ t + e ∧ t + e ≤ R.top v)
noncomputable def acc : Acc := fun a j v x =>
  ofRat (R.noiseLaw.Pr fun e => pick (R.bit (R.tj s c a false x) e.1 v.1) (R.bit (R.tj s c a true x) e.2 v.2) == some j)
noncomputable def acc' : Acc := fun a j v x =>
  ofRat (R.noiseLaw.Pr fun e => pick (R.bit' (R.tj s c a false x) e.1 v.1) (R.bit' (R.tj s c a true x) e.2 v.2) == some j)
def okT (a : Nat) (x : XI) : Prop := ∀ j, R.whi - 𝐩 ≤ R.tj s c a j x ∧ R.tj s c a j x + (R.F.length * 𝐠 + 2 * 𝐒 : Nat) ≤ 𝐩 + R.wlo
noncomputable def pv (p0 : Rat) (v : Nat) : ℝ := ofRat (R.pq p0 v)
structure Ok : Prop where
  p1 : R.p1.Ok R.L
  p2 : R.p2.Ok R.L
  dims : R.p1.m = R.l ∧ R.p2.m = R.k ∧ 1 ≤ R.eta ∧ R.eta ≤ 4 ∧ R.tau ≤ 60
  window : 0 < R.wlo ∧ R.wlo + 2 * 𝐠 ≤ R.whi ∧ R.whi ≤ 𝐩
  tables : R.F.Pairwise (· > ·) ∧ R.A.Pairwise (· < ·) ∧ R.A.length = 15 ∧ 2 ≤ R.F.length ∧ R.F.length ≤ 50 ∧ (∀ u ∈ R.F ++ R.A, 0 < u ∧ u < 𝐔)
/-- The premises of the bound for one block. -/
def Input (s : Nat → Int) (c : Nat → NP Int × NP Int) : Prop :=
  R.Short s ∧ R.KeyTest s ∧ ∀ a, a < 32 → R.Good (c a) ∨ c a = (0, 0)
def Tested (C : Num) (p0 : Rat) : Prop :=
  ∀ s c, R.Input s c → Nonempty (R.Test C (R.nu s c) (R.pv p0) (R.acc s c) (R.acc' s c) (R.okT s c))
end Row
end Lighter
