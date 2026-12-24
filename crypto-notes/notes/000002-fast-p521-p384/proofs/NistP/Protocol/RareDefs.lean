import NistP.Protocol.UndecidedDefs
import NistP.Protocol.Forking

/-!
# Honest inputs seldom need the complete sum (definitions)

The models of `NistP.Protocol.VartimeApi` take their complete sum as an argument. An input does not need it if the
model gives the right answer whatever function `slow` stands there. Keys and nonces are uniform among the non-zero scalars,
digests are uniform strings of `l` bytes, and all are independent.
-/
namespace NistP.Vartime
open Curve Shell Api
variable {C : Curve}

/-- A scalar as `L` bytes. -/
def num (k : C.S) : Bytes := beBytes C.bytes k.val

/-- The point of a non-zero scalar. -/
noncomputable def pub (d : (C.S)ˣ) : C.Point := (d : C.S) • C.G

/-- A digest of `l` bytes, a key and a nonce. -/
abbrev Signing (C : Curve) (l : ℕ) := Fin (256 ^ l) × (C.S)ˣ × (C.S)ˣ

/-- What is signed. -/
def Signing.e {l : ℕ} (x : Signing C l) : Bytes := digestToE C.toParams (beBytes l x.1)

/-- `ecdsa_sign` writes `rs`. -/
def Signing.Gives {l : ℕ} (x : Signing C l) (rs : Bytes) : Prop :=
  Api.ecdsaSign C.toParams (num x.2.1.1) (num x.2.2.1) x.e = (.ok, rs)

/-- The signer takes `-k` for `k`, which is to send `n - s` for `s`, if the y-coordinate of `k G` is odd. -/
noncomputable def Signing.even {l : ℕ} (x : Signing C l) : Signing C l :=
  if (C.encodeC (pub x.2.2)).head? = some 2 then x else (x.1, x.2.1, -x.2.2)

/-- `mul2` on uniform scalars and a uniform point, and `ecdsaVerify` on an honest signature, need the complete
sum with probability at most `ε`. -/
def RareTwo (f : C.S → C.S → C.Point → Fast C) (l : ℕ) (ε : ℝ) : Prop :=
  pr (fun x : C.S × C.S × (C.S)ˣ => ∃ slow,
    mul2With (withFallback f slow) (num x.1) (num x.2.1) (C.encodeXY (pub x.2.2)) ≠
      Api.mul2 C.toParams (num x.1) (num x.2.1) (C.encodeXY (pub x.2.2))) ≤ ε ∧
  ∀ sh : Shell C, pr (fun x : Signing C l => ∃ rs slow, x.Gives rs ∧
    sh.ecdsaVerifyWith (withFallback f slow) rs (C.encodeXY (pub x.2.1)) x.e ≠ .ok) ≤ ε

variable (g : ℤ → ℤ → ℤ → ℤ → Bool → C.Point → C.Point → Fast C)
  (su : Hint → C.S → C.S → C.Point → C.Point → Setup C)

/-- The same with a prepared point. -/
def RarePrepared (l : ℕ) (ε : ℝ) : Prop :=
  pr (fun x : C.S × C.S × (C.S)ˣ => ∃ slow,
    mul2Prepared slow (halfBits C.toParams) g (num x.1) (num x.2.1) (prepare C.toParams (C.encodeXY (pub x.2.2))) ≠
      Api.mul2 C.toParams (num x.1) (num x.2.1) (C.encodeXY (pub x.2.2))) ≤ ε ∧
  ∀ sh : Shell C, pr (fun x : Signing C l => ∃ rs slow, x.Gives rs ∧
    ecdsaVerifyPrepared slow (halfBits C.toParams) g sh rs (prepare C.toParams (C.encodeXY (pub x.2.1))) x.e ≠ .ok) ≤ ε

/-- For any challenge, fixed beforehand, whose proposal for the short pair is right and fits, `schnorrCheck` (or with the key
given as a point) needs the complete sum on an honest signature with probability at most `ε`. -/
def RareSchnorr (fits : Hint → Prop) (ε : ℝ) : Prop :=
  ∀ (hint : C.S → Hint) (e : Bytes), (hint (C.scalar e)).Good (C.scalar e) → fits (hint (C.scalar e)) →
    pr (fun x : (C.S)ˣ × (C.S)ˣ => ∃ slow, schnorrCheck slow (halfBits C.toParams) g (fun s e => su (hint e) s e)
      (some (pub x.1)) (num (x.2.1 + C.scalar e * x.1.1)) e (C.encodeC (pub x.2)) ≠ .ok) ≤ ε

/-- For a signer who makes the y-coordinate even, the chance is at most `ε` that the proposal for the short pair is right and
fits and `ecdsaVerifyEven` still needs the complete sum. -/
def RareEven (fits : Hint → Prop) (l : ℕ) (ε : ℝ) : Prop :=
  ∀ (sh : Shell C) (hint : C.S → Hint), pr (fun x : Signing C l => ∃ rs slow, x.even.Gives rs ∧
    (let c := -(C.scalar (rs.take C.bytes) * (C.scalar (rs.drop C.bytes))⁻¹)
     (hint c).Good c ∧ fits (hint c)) ∧
    sh.ecdsaVerifyWith (guessEven slow (halfBits C.toParams) g (fun s e => su (hint e) s e) (rs.take C.bytes)) rs
      (C.encodeXY (pub x.2.1)) x.e ≠ .ok) ≤ ε

/-- The four together: `ε` with a prepared point and for `schnorrCheck`, `ε'` for `ecdsaVerifyEven`, where proposals fit
and are in lowest terms with a number from `2^w` on; `ε''` for `schnorrCheck` where they only fit. -/
def RareFour (fits : Hint → Prop) (w l : ℕ) (ε ε' ε'' : ℝ) : Prop :=
  RarePrepared g l ε ∧ RareSchnorr g su (fun x => fits x ∧ x.Lowest w) ε ∧
    RareEven g su (fun x => fits x ∧ x.Lowest w) l ε' ∧ RareSchnorr g su fits ε''

end NistP.Vartime
