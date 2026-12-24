import Refine.GlazeSamples.Statement.Extension
import Refine.GlazeSamples.Statement.Limbs
import Refine.GlazeSamples.Statement.Signed
import Glaze.Samples.Statement
/-! # The constraints and the check of degree 4 (section 7 of specs/glaze-lasting-samples.md)

k gives an element of K for each place, and a term of degree d takes the factor D^(4 - d). -/
noncomputable section
namespace Refine.GlazeSamples.Score
open Finset Classical
open Glaze (F)
open GlazeJoined (low high)

section
variable {A : Type} [CommRing A] [Algebra F A] (s : Input) (O : List ℤ × List ℤ) (G z : List ℤ) (k : ℕ → A) (D : A)
/-- A residue as an element. -/
def inK (x : F) : A := algebraMap F A x
/-- The coefficient on the product of the bits of u of the function of five bits with the values T. -/
def onBits (T : ℕ → ℤ) (u : ℕ) : ℤ := ∑ t ∈ range 32 with t &&& u = t, (-1) ^ ((List.range 5).countP (u ^^^ t).testBit) * T t
/-- Two bits from place b on, with their product at place p, as u names them. One bit, as bit i of u names it. -/
def two (b p u : ℕ) : A := [D, k b, k (b + 1), k p].getD (u % 4) 0
def one (b i u : ℕ) : A := if u.testBit i then k b else D
/-- The polynomials in the bits of j, of degree 4, and in the bits of j', of degree 3. -/
def onJ (T : ℕ → ℤ) : A := ∑ u ∈ range 32, onBits (fun j => T ((j + s.shifts.1) % 32)) u * (two k D 385 467 u * one k D 387 2 u * one k D 388 3 u * one k D 389 4 u)
def onJ' (T : ℕ → ℤ) : A := ∑ u ∈ range 32, onBits (fun j => T (31 + (j + s.shifts.2) % 32)) u * (two k D 390 468 u * two k D 392 469 (u / 4) * one k D 394 4 u)
/-- The value of range r with no free bit, of degree 1. -/
def value (r : ℕ) : A := let x := (ranges s.row.slack)[r]?.getD ⟨[], 0, 0⟩
  x.least * D + ∑ i ∈ range x.weights.length, x.weights[i]! * k (first s.row.slack r + i)
def fit (r : ℕ) (t : A) : A := t * (t - (((ranges s.row.slack)[r]?.getD ⟨[], 0, 0⟩).free : A) * D ^ 2)
/-- Coefficient i of the self-adjoint element, coefficient t of kappa c, and entry t of M a. -/
def adjoint (i : ℕ) : A := if i < 128 then k (257 + i) else if i = 128 then 0 else -k (257 + (256 - i))
def kc (t : ℕ) : A := ∑ i ∈ range 256, adjoint k i * ((if i ≤ t then s.c[t - i]! else -s.c[256 + t - i]! : ℤ) : A)
def turned (M : List ℤ) (t : ℕ) : A := ∑ i ∈ range 257, M[257 * t + i]! * k i
def squares (a n : ℕ) : A := ∑ i ∈ range n, k (a + i) ^ 2
/-- All constraints in the order of their weights. -/
def constraints : List A :=
  let v := value s k D; let r := k 470; let beta := k 471; let top := k 466; let pad := v 4 + v 5 + beta
  let ends (e : List ℕ) (j : ℕ) : ℤ := if j = 31 then 0 else e[j]!
  let cut (M : List ℤ) := ∑ t ∈ range 256, kc s k t * turned k M t + pad * turned k M 256
  (List.range' 472 (count s.row.slack - 472)).map (fun p => k p * (k p - D) * (k p - 2 * D) * (k p - 3 * D)) ++
  (List.range' 385 10 ++ [471]).map (fun p => k p * (k p - D) * D ^ 2) ++ [(k 459 ^ 2 - D ^ 2) * D ^ 2] ++
  [(467, 385), (468, 390), (469, 392)].map (fun (p, b) => (k p * D - k b * k (b + 1)) * D ^ 2) ++
  [top * D ^ 3 - onJ s k D fun j => if j = 31 then 1 else 0,
   (r - v 2) * D ^ 3 - onJ s k D (ends low) - top * onJ' s k D (low[·]!),
   onJ s k D (ends high) + top * onJ' s k D (high[·]!) - (r + v 3) * D ^ 3 - k 465 ^ 2 * D ^ 2,
   (squares k 0 257 + squares k 460 2 + (v 0 - 4101 ^ 2 * D) * D) * D ^ 2,
   fit s D 1 ((((s.row.b ^ 2 / s.row.tau : ℤ) : A) * D - v 1) * D - (2 * squares k 257 128 - k 257 ^ 2) - squares k 462 3),
   (∑ t ∈ range 256, kc s k t ^ 2 + pad ^ 2 + (2 * v 4 + beta - (s.row.b : A) ^ 2 * D) * D) * D ^ 2,
   (cut O.1 - (2 ^ 16 * v 6 + v 7) * D) * D ^ 2,
   (cut O.2 - (2 ^ 20 * v 8 + v 9 - 16 * v 7) * D) * D ^ 2,
   fit s D 10 (r * (s.row.m0 * (v 6 + v 8) + s.row.m1 * r) + ((inK s.score - s.row.C) * D - k 395 - v 10) * D)] ++
  List.ofFn (fun i : Fin 4 => (k (396 + i) + inK (s.lambda i) * k 395 - inK (s.link i) * D) * D ^ 3) ++
  (List.range 59).map fun j => (k (400 + j) * D + k 459 * ∑ i ∈ range 391, G[391 * j + i]! * k (if i < 385 then i else i + 75) - z[j]! * D ^ 2) * D ^ 2
/-- F(K, D). -/
def weighed (chi : List A) : A := (List.zipWith (· * ·) chi (constraints s O G z k D)).sum
end

variable (s : Input) (O : List ℤ × List ℤ) (G z : List ℤ) (chi : List Kq)
/-- The key or tag of mask i, from those of its five coefficients. -/
def maskKey (M : ℕ → Kq) (i : ℕ) : Kq := ∑ c ∈ range 5, AdjoinRoot.root _ ^ c * M (5 * i + c)
/-- U_0 to U_3, on tags M, values w, and tags M' and values mu of three masks. The coefficients F_e are those of the polynomial of degree 3 that meets
F(M + X w, X) at 0, 1, -1 and 2. -/
def proven (M : ℕ → Kq) (w : ℕ → F) (M' mu : ℕ → Kq) : List Kq :=
  let y (x : F) := weighed s O G z (fun p => M p + inK (x * w p)) (inK x) chi
  let even := (2 : F)⁻¹ • (y 1 + y (-1)) - y 0; let odd := (2 : F)⁻¹ • (y 1 - y (-1)); let third := (6 : F)⁻¹ • (y 2 - y 0 - 4 * even - 2 * odd)
  [y 0 + M' 0, odd - third + M' 1 + mu 0, even + M' 2 + mu 1, third + mu 2]
/-- U_0 as the verifier solves it, on keys K, the digit D, keys K' of the masks and U_1 to U_3. -/
def solved (K : ℕ → Kq) (D : Kq) (K' U : ℕ → Kq) : Kq := weighed s O G z K D chi + ∑ i ∈ range 3, (K' i * D ^ i - U i * D ^ (i + 1))
/-- **A true witness passes.** If the values meet all constraints and each key is tag plus digit times value, the verifier solves the prover's U_0. -/
def Solves : Prop := ∀ s O G z chi M (w : ℕ → F) M' mu D, (∀ x ∈ constraints s O G z w 1, x = 0) → let U := proven s O G z chi M w M' mu
  solved s O G z chi (fun p => M p + D * inK (w p)) D (fun i => M' i + D * mu i) (U[· + 1]!) = U[0]!
/-- **False values are solved at few joined digits.** K is the field of the model. There is one weight for each constraint, and zeros miss one. If the weighted sum on the values is not
zero, then each choice of U_0 to U_3 is solved at four elements D of K at most. Lists of 20 digits can join to one D. How often a sum is zero on false values is no claim. -/
def Few : Prop := Kq = Glaze.Samples.K ∧ IsField Kq ∧ (∀ s O G z (k : ℕ → Kq) D, s.row.Taken → (constraints s O G z k D).length = count s.row.slack - 385) ∧
  (∀ s O G z, ∃ c ∈ constraints s O G z (fun _ => (0 : F)) 1, c ≠ 0) ∧
  ∀ s O G z chi (w : ℕ → F) (M M' mu U : ℕ → Kq) u, weighed s O G z (inK <| w ·) (1 : Kq) chi ≠ 0 → ∀ S : Finset Kq,
    (∀ D ∈ S, solved s O G z chi (fun p => M p + D * inK (w p)) D (fun i => M' i + D * mu i) U = u) → S.card ≤ 4
/-- **The witness meets all constraints**, with each mask y, each sign e and z = y + e G x. -/
def Witnessed : Prop := ∀ (s : Input) O G kappa (x : GlazeLasting.Merged.Leaf) r w v (y : List ℤ) (e : ℤ), s.row.Taken → s.shifts.1 < 32 → s.shifts.2 < 32 →
  kappa.length = 128 → x.a.length = 257 → y.length = 59 → e = 1 ∨ e = -1 → witness s O kappa x r = some (w, v) →
  ∀ c ∈ constraints s O G ((List.range 59).map fun j => y[j]! + e * (times G v)[j]!) ((w.take 400 ++ GlazeJoined.residues (y ++ [e]) ++ w.drop 460)[·]!) (1 : F), c = 0
/-- **The vector of the test is no longer than 7,651.** -/
def Bounded : Prop := ∀ (s : Input) O kappa x r w v, s.row.Taken → witness s O kappa x r = some (w, v) → Glaze.sq v ≤ 7651 ^ 2

end Refine.GlazeSamples.Score
