import Faest.Spec.Bound
import Faest.Spec.Tables.All
/-! # The arithmetic, the constraints and the tables, as propositions. They are proved in `Faest/Components.lean`. -/
namespace Faest

/-! ## Arithmetic -/

/-- `clmul` is the product in F₂[x]: coefficient `k` is `∑ aᵢ bₖ₋ᵢ` over `i ≤ k`. -/
def PolyProduct : Prop := ∀ a b k,
  (clmul a b).testBit k ↔ (List.range (k + 1)).countP (fun i => a.testBit i && b.testBit (k - i)) % 2 = 1

/-- `pmod a m` is the one `r` of degree below that of `m` with `a = q m + r`. -/
def PolyRemainder : Prop := ∀ a m r, m ≠ 0 →
  (pmod a m = r ↔ r < 2 ^ m.log2 ∧ ∃ q, a = clmul q m ^^^ r)

/-- The modulus has degree `n`, and the product in `GF n` is the product of polynomials modulo it. -/
def FieldProduct : Prop := ∀ n, (modulus n).log2 = n ∧ ∀ a b c : GF n,
  a * b = c ↔ ∃ q, clmul a.val.toNat b.val.toNat = clmul q (modulus n) ^^^ c.val.toNat

/-- The seven moduli give fields of characteristic 2. -/
def Fields : Prop := ∀ n ∈ [8, 128, 192, 256, 384, 576, 768],
  (∀ a b c : GF n, a + b + c = a + (b + c) ∧ a + b = b + a ∧ a + 0 = a ∧ a + a = 0 ∧
    a * b * c = a * (b * c) ∧ a * b = b * a ∧ a * 1 = a ∧ a * (b + c) = a * b + a * c) ∧
  (0 : GF n) ≠ 1 ∧ ∀ a : GF n, a ≠ 0 → ∃ b, a * b = 1

open Standards.Fips197 (Combination KEYEXPANSION CIPHER) in
/-- With four columns, the key schedule and the cipher of Rijndael are those of FIPS 197. -/
def RijndaelIsAES : Prop := ∀ (Nk Nr : Nat) [Combination Nk Nr],
  (∀ key : Vector Standards.Byte (4 * Nk),
    keyExpansion Nk 4 Nr (key.toList.map GF.mk) = (KEYEXPANSION Nk key).flatten.toList.map GF.mk) ∧
  ∀ (w : Standards.Fips197.Schedule Nr) (x : Standards.Fips197.Block),
    encrypt 4 Nr (w.flatten.toList.map GF.mk) (x.toList.map GF.mk) = (CIPHER x Nr w).toList.map GF.mk

/-! ## Constraints (`thm:cs` of the paper) -/

/-- The values `G_c(Z, Δ)`, as the verifier computes them. The paper's `f_c(w)` is `G_c(w, 1)`. -/
def Ctx.consAt (C : Ctx) (pk : PK C.P) (Z : Vector C.K C.P.ell) (Δ : C.K) : List C.K :=
  (C.cons (verifierAlg Δ) pk (Z.map (·, 1))).map (·.1)

/-- A vector over the field satisfies all constraints exactly when it is the extension of a valid key,
and the extension starts with the key. -/
def ConstraintsExact : Prop :=
  ∀ (s : ParamSet) (T : Tables s.params) (skWithX : Bool),
    let C := faest s T skWithX
    (∀ pk w, (∀ f ∈ C.consAt pk w 1, f = 0) ↔ ∃ k, C.validKey pk k ∧ w = C.bitsToField (C.ext pk.x k)) ∧
    ∀ x k, (C.ext x k).setWidth C.P.lam = k

/-- The number of constraints. -/
def ParamSet.constraints : ParamSet → Nat
  | .f128s | .f128f => 1121 | .f192s | .f192f => 1985 | .f256s | .f256f => 2537
  | .em128s | .em128f => 721 | .em192s | .em192f => 1297 | .em256s | .em256f => 2017

/-- The constraints are homogeneous of degree 7. The signer computes the coefficients of `X⁰, …, X⁶` in
`G_c(V + w X, X)`, and the coefficient of `X⁷` is `G_c(w, 1)`. -/
def ConstraintsDegree : Prop :=
  ∀ (s : ParamSet) (T : Tables s.params) (skWithX : Bool),
    let C := faest s T skWithX
    ∀ pk, (∀ Z (A : Alg C.K Z) w, (C.cons A pk w).length = s.constraints) ∧
      (∀ Z Δ a, C.consAt pk (Z.map (a * ·)) (a * Δ) = (C.consAt pk Z Δ).map (a ^ 7 * ·)) ∧
      ∀ V w Δ, C.consAt pk (.zipWith (· + · * Δ) V w) Δ =
        List.zipWith (fun p f => (List.range 7).foldl (fun acc j => acc + p.getD j 0 * Δ ^ j) (f * Δ ^ 7))
          (C.cons (signerAlg _) pk (.zipWith ([·, ·]) V w)) (C.consAt pk w 1)

/-! ## Tables -/

/-- The tables regenerated from App. B meet the hypothesis of the theorems. -/
def RegenTablesOK : Prop := ∀ (s : ParamSet) (skWithX : Bool), (faest s s.regenTables skWithX).TablesOK

end Faest
