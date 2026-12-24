import Rep3.Spec.Circuit
import Faest.Spec.Instances
import Potluck.Spec.Protocol
/-!
# The coefficients of the constraint polynomials, in three layers of products in `K`

The linear steps are those of `Faest/Spec/Constraints.lean`, and the products of polynomials are those of the implementation. There are
no masks. A product of degree `d` is interpolated from `d + 1` values. The implementation uses `d` values and packs eight leading
coefficients into one product. So this circuit has 6,403 or 6,643 products where `tab:circuit` has about 5,200 or 5,300.
-/
namespace Faest.Rep3
namespace Constraint
variable {n : Nat} {α : Type}

def sideBySide : List (Build α) → Build (List α)
  | [] => pure []
  | b :: bs => do let x ← b; let xs ← sideBySide bs; pure (x :: xs)

def joined (l : List (Build (List α))) : Build (List α) := do pure (← sideBySide l).flatten

/-! ## Polynomials, with the constant term first -/

def point (i : Nat) : GF n := ⟨.ofNat n i⟩

def valueAt (p : List (GF n)) (i : Nat) : GF n := p.foldr (fun a acc => a + point i * acc) 0

def vanishing : Nat → List (GF n)
  | 0 => [1]
  | k + 1 => mulCoeffs [point k, 1] (vanishing k)

/-- The polynomial with `k` coefficients that has the values `v` at the first `k` points. -/
def interpolate (v : Nat → GF n) : (k : Nat) → List (GF n)
  | 0 => []
  | k + 1 =>
    let p := interpolate v k
    addCoeffs p ((vanishing k).map ((v k + valueAt p k) * (valueAt (vanishing k) k).inverse * ·))

abbrev Poly (n : Nat) := Sec (List (GF n))

/-- A product of degree `d`, in round `t`. -/
def times (t d : Nat) (p q : Poly n) : Build (Poly n) := do
  let v ← Build.each (fun _ _ => 0) (fun i => mulField t (fun s => valueAt (p s) i) fun s => valueAt (q s) i) (List.range (d + 1))
  pure fun s => interpolate (v · s) (d + 1)

/-- The signer's operations, on secrets. All are linear but `mul`, for which the circuit uses `times`. -/
def onSecrets (n : Nat) : Alg (GF n) (Poly n) where
  add p q s := (signerAlg n).add (p s) (q s)
  mul p q s := (signerAlg n).mul (p s) (q s)
  smul c p s := (signerAlg n).smul c (p s)
  const c _ := (signerAlg n).const c
  addc p c s := (signerAlg n).addc (p s) c
  lift p f s := (signerAlg n).lift (p s) f

/-! ## The constraints, in the rounds `t` to `t + 2` -/
variable (z : ZK n (Poly n)) (p : OWF) (t : Nat)
local infixl:65 " +ᶻ " => z.A.add

/-- `ZK.inverseSBoxEval` -/
def backwards (x : Byte (Poly n)) : Build (Poly n) := do
  let c := z.conjugates (z.inverseAffine x)
  let c23 ← times t 2 c.b2 c.b3
  let c45 ← times t 2 c.b4 c.b5
  let c67 ← times t 2 c.b6 c.b7
  let c13 ← times (t + 1) 3 c.b1 c23
  let c47 ← times (t + 1) 4 c45 c67
  times (t + 2) 7 c13 c47

/-- The product of four conjugates, and a weighted sum of the products that leave one out. -/
def half (a b c d : Poly n) (ζa ζb ζc ζd : Nat) : Build (Poly n × Poly n) := do
  let ζ (χ : Nat) := z.A.smul (z.lift8 (byte χ))
  let ab ← times t 2 a b
  let cd ← times t 2 c d
  let all ← times (t + 1) 4 ab cd
  let left ← times (t + 1) 3 (ζ ζa b +ᶻ ζ ζb a) cd
  let right ← times (t + 1) 3 (ζ ζc d +ᶻ ζ ζd c) ab
  pure (all, left +ᶻ right)

/-- `ZK.sBoxEval` -/
def forwards (x : Byte (Poly n)) : Build (Poly n) := do
  let c := z.conjugates x
  let lo ← half z t c.b0 c.b1 c.b2 c.b3 0x05 0x09 0xf9 0x25
  let hi ← half z t c.b4 c.b5 c.b6 c.b7 0xf4 0x01 0xb5 0x8f
  let left ← times (t + 2) 7 lo.2 hi.1
  let right ← times (t + 2) 7 hi.2 lo.1
  pure (z.A.addc (left +ᶻ right) (z.lift8 (byte 0x63)))

/-- `ZK.encCstrnts` -/
def encryption (inp out w k : List (Byte (Poly n))) : Build (List (Poly n)) := joined <| tab (p.R / 2) fun r => do
  let st ← sideBySide ((z.encState p inp out w k r).map (forwards z t))
  let b ← sideBySide ((z.inverseShiftRows p.Nst (z.encMid p out w k r)).map (backwards z t))
  pure (List.zipWith z.A.add b
    (z.addRoundKeyBytes (z.mixColumnsBytes p.Nst (shiftRows z.z1 p.Nst st)) (roundKey p.Nst k (2 * r + 1))))

/-- `ZK.keyExpCstrnts`, for `λ = 128` -/
def keySchedule (w : List (Byte (Poly n))) : Build (List (Poly n)) :=
  let k := z.keyExpFwd p w
  let wbar := z.keyExpBkwd p (w.drop (p.lam / 8)) k
  joined <| tab (p.Ske / 4) fun j => joined <| tab 4 fun r => do
    let kb := (rotWord (word k (p.Nk - 1 + p.step * j))).getD r z.z8
    let wb := wbar.getD (4 * j + r) z.z8
    let left ← times t 2 (z.squareAndCombine kb) (z.byteCombine wb)
    let right ← times t 2 (z.byteCombine kb) (z.squareAndCombine wb)
    pure [left +ᶻ z.byteCombine kb, right +ᶻ z.byteCombine wb]

/-- `ZK.owfConstraints`, for `λ = 128` -/
def oneWay (w : List (Byte (Poly n))) (x y : List B8) : Build (List (Poly n)) := do
  let space ← times t 2 (w.getD 0 z.z8).b0 (w.getD 0 z.z8).b1
  let states := (w.drop (p.lke / 8)).take (p.lenc / 8)
  if p.em then
    let inp := w.take (p.lam / 8)
    let enc ← encryption z p t inp (z.addBits inp (y.map z.cbyte)) states ((p.expand x).map z.cbyte)
    pure (z.A.lift space 5 :: enc)
  else
    let keys ← keySchedule z p t (w.take (p.lke / 8))
    let enc ← encryption z p t (x.map z.cbyte) (roundKey 4 (y.map z.cbyte) 0) states (z.keyExpFwd p (w.take (p.lke / 8)))
    pure (z.A.lift space 5 :: keys.map (z.A.lift · 5) ++ enc)

/-- `ZK.allConstraints`. For a bit `w`, `(v + w X)(v + (1 + w) X) = v² + v X` is linear. -/
def all {m : Nat} (w : Sec (BitVec m)) (V : Sec (Vector (GF n) m)) (x y : List B8) : Build (List (Poly n)) := do
  let rest ← oneWay z p t (z.groupBytes (Vector.ofFn fun (i : Fin m) s => [(V s)[i], .ofBool ((w s).getLsbD i)])) x y
  let isBit (i : Fin m) : Poly n := fun s => [0, 0, 0, 0, 0, (V s)[i] ^ 2, (V s)[i], 0]
  pure ((List.finRange m).map isBit ++ rest)

end Constraint

/-- Entry `j` lists the coefficient of `X^j` in each constraint. -/
def constraintCircuit (s : ParamSet) (T : Tables s.params) (sk : Bool) (t : Nat) (pk : PK (faest s T sk).P)
    (w : Sec (BitVec (faest s T sk).P.ell)) (V : Sec (Vector (faest s T sk).K (faest s T sk).P.ell)) :
    Build (Nat → Sec (List (faest s T sk).K)) := do
  let l ← Constraint.all (mkZK (Constraint.onSecrets _)) s.owf t w V (bytesOf pk.x) (bytesOf pk.y)
  pure fun j st => l.map fun q => (q st).getD j 0

end Faest.Rep3
