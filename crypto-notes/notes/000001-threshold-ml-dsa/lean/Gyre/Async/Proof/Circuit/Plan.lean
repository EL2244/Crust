import Gyre.Async.Proof.Arith.Base1
import Gyre.Async.Proof.Arith.Plan
import Gyre.Async.Statement.Circuit.Signing
open Gyre.Async.Arith Common Common.Coin

noncomputable section
namespace Gyre.Async.Circuit
open Classical Finset
open scoped ENNReal

variable {α : Type} {n : ℕ}

def distH (H : Bytes → Out) (p : Coin.P α) : PMF α := Coin.law p fun x => some (H x)
def probH (H : Bytes → Out) (p : Coin.P Bool) : ℝ≥0∞ := distH H p true
abbrev Last := Forgery → List Bytes → List Forgery → Coin.P Bool
def Within (v : Fin n → Fq) (lo hi : ℤ) : Prop := ∀ i, ∃ a : ℤ, lo ≤ a ∧ a ≤ hi ∧ v i = a
def muOf (H : Bytes → Out) (rho : Seed) (t : Vec 6 Fq) (m : Bytes) : Bytes :=
  take 64 (H (take 64 (H (pkEncode rho t)) ++ m))
def ctOf (H : Bytes → Out) (mu : Bytes) (w1 : Vec 6 (ZMod 16)) : Bytes := take 48 (H (mu ++ w1Encode w1))

def draws : Coin.P (Vec 5 Fq × Vec 6 Fq × Vec 5 Fq × Vec 6 (ZMod 16)) := do
  let lam ← Arith.box 5 (-288) 575; let lam' ← Arith.box 6 (-9) 17; let xi ← Coin.unif (Vec 5 Fq); let u ← Coin.unif (Vec 6 (ZMod 16))
  pure (lam, lam', xi, u)
def xOf (A : Arith.Mat) (xi : Vec 5 Fq) (U : Vec 6 Fq) (u : Vec 6 (ZMod 16)) : Vec 6 Fq :=
  16 • (A.app (yOf xi) - U + const 261880) + fun k => ((u k).val : Fq)
def w1Of (d x : Vec 6 Fq) (u : Vec 6 (ZMod 16)) : Vec 6 (ZMod 16) := fun k => u k - lift (d k) (x k)
def hidden (A : Arith.Mat) (d : Vec 6 Fq) : Coin.P (Ready Fq) := do
  let (lam, lam', xi, u) ← draws
  let x := xOf A xi (A.app lam - lam') u
  pure ⟨xi, lam, x, digits d (w1Of d x u) + 1, d⟩
def chained (d : Vec 6 Fq) (b : ℕ → Vec 6 Fq) : ℕ → Vec 6 Fq
  | 0 => fun c => if th (d c) % 2 = 0 then 1 else b 8 c
  | j + 1 =>
    let test (f : ℕ → ℕ → Prop) := two (fun c => f (th (d c) / 2 ^ (2 * j + 1) % 4)) (b (2 * j + 10)) (b (2 * j + 9))
      (b (2 * j + 10) * b (2 * j + 9))
    test (· < ·) + test (· = ·) * chained d b j
def rounded (d u r4 : Vec 6 Fq) (ub b : ℕ → Vec 6 Fq) : Vec 6 Fq :=
  let p (i : ℕ) := ub i + b i - 2 • (ub i * b i)
  let g := digit d b (fun j => b (2 * j + 10) * b (2 * j + 9)) (· < ·)
  let e := digit d b (fun j => b (2 * j + 10) * b (2 * j + 9)) (· = ·)
  let wrap0 := g 0 + e 0 * fun c => if th (d c) % 2 = 0 then 1 else b 8 c
  let wrap2 := g 2 + e 2 * (g 1 + e 1 * wrap0)
  let wrap4 := g 4 + e 4 * g 3 + e 4 * e 3 * wrap2
  let wrap6 := g 6 + e 6 * g 5 + e 6 * e 5 * wrap4
  let s3 := b 3 - ub 3 + (1 - p 3) * (b 2 - ub 2 + (1 - p 2) * (b 1 - ub 1 + (1 - p 1) * (b 0 - ub 0)))
  u - r4 + wrap6 + 8 • (s3 * s3 + s3) + 16 • ((1 - s3 * s3) * (1 - wrap6))
def Carry : Prop := ∀ (d R : Vec 6 Fq) (u : Vec 6 (ZMod 16)),
  rounded d (fun c => ((u c).val : Fq)) (fun c => (((R c).val % 16 : ℕ) : Fq))
    (fun i c => ((u c).val / 2 ^ i % 2 : ℕ)) (fun i c => ((R c).val / 2 ^ i % 2 : ℕ)) = digits d (w1Of d (d + R) u) + 1
def PrepareDist : Prop := ∀ A : Arith.Mat, Eqv (whole Coin.call (prepare A))
  (whole Coin.call (prepare A) >>= fun r => r.2.elim (pure (r.1, none)) fun rd => (fun h => (r.1, some h)) <$> hidden A rd.d)
def viewOf (A : Arith.Mat) (t : Vec 6 Fq) (s1 : Vec 5 Fq) (d U : Vec 6 Fq) (xi : Vec 5 Fq) (u : Vec 6 (ZMod 16))
    (c : Fin 256 → Fq) : View :=
  (w1Of d (xOf A xi U u) u, xi + 8 • Arith.scale c s1, xOf A xi U u - 16 • Arith.scale c (t - A.app s1))
def sigOf (A : Arith.Mat) (t : Vec 6 Fq) (m ct : Bytes) (c : Fin 256 → Fq) (v : View) (lam : Vec 5 Fq) : Forgery :=
  let z : Vec 5 Fq := fun i => ((v.2.1 i).val / 8 : ℕ) - 523776 - lam i
  ⟨m, ct, z, fun k => highBits ((A.app z - Arith.scale c fun i => (Arith.high (t i) * 2 ^ 13 : Fq)) k) ≠ v.1 k⟩
def late (A : Arith.Mat) (t : Vec 6 Fq) (s1 : Vec 5 Fq) : Finisher Bytes fun _ => Out := fun _ r m mu => do
  let (lam, lam', xi, u) ← draws
  let (ct, c) ← challenge mu (w1Of r.d (xOf A xi (A.app lam - lam') u) u)
  let v := viewOf A t s1 r.d (A.app lam - lam') xi u c
  pure (if accepts t c v then (shown r.d v (some lam), [sigOf A t m ct c v lam], false) else (shown r.d v none, [], false))
def realFin (A : Arith.Mat) (t : Vec 6 Fq) (s1 : Vec 5 Fq) : Finisher Bytes fun _ => Out := fun _ r m mu => do
  let c := finish A t s1 r mu
  pure (c, ← gives A t r.d m mu c, false)
def HopAhead : Prop := ∀ H 𝒜 rho A t s1 opened (last : Last),
  probH H (play id 𝒜 rho A t opened (realFin A t s1) >>= fun r => last r.1 r.2.msgs r.2.made) =
  probH H (play id 𝒜 rho A t opened (late A t s1) >>= fun r => last r.1 r.2.msgs r.2.made)

def lowOf (xi : Vec 5 Fq) : Vec 5 (Fin 8) := fun i => Fin.ofNat 8 (xi i).val

end Gyre.Async.Circuit
