import Rep3.Spec.Circuit
/-!
# Inversion in the AES field, in four rounds and in one (`app:mpc-listing`)

The paper does not print the products of the tower, nor those that prepare the powers of a mask. These follow the implementation, up
to the choice of bases. The propositions are proved in `Rep3/Circuit/SboxAlgebra.lean`.
-/
namespace Faest.Rep3.Sbox
open Tower

/-- An element of `F₁₆` times a byte: two products in `F₁₆`. -/
def scale (t : Nat) (c x : Sec B8) : Build (Sec B8) := do
  let a ← mulBytes t .F16 c fun s => lo (x s)
  let b ← mulBytes t .F16 c fun s => hi (x s)
  pure fun s => a s + b s * Y

/-- An element of `F₄` times one of `F₁₆`: two products in `F₄`. -/
def scale' (t : Nat) (c x : Sec B8) : Build (Sec B8) := do
  let a ← mulBytes t .F4 c fun s => lo' (x s)
  let b ← mulBytes t .F4 c fun s => hi' (x s)
  pure fun s => a s + b s * w

/-- `x¹⁷`: one product in `F₁₆`. -/
def norm (t : Nat) (x : Sec B8) : Build (Sec B8) :=
  mulBytes t .F16 (fun s => lo (x s)) (fun s => hi (x s)) fun s => lo (x s) ^ 2 + g * w * hi (x s) ^ 2

/-- `x⁵` for `x` in `F₁₆`: one product in `F₄`. -/
def norm' (t : Nat) (x : Sec B8) : Build (Sec B8) :=
  mulBytes t .F4 (fun s => lo' (x s)) (fun s => hi' (x s)) fun s => lo' (x s) ^ 2 + g * hi' (x s) ^ 2

/-- `x²⁵⁴` in the rounds `t` to `t + 3`. -/
def direct (t : Nat) (x : Sec B8) : Build (Sec B8) := do
  let N ← norm t fun s => x s ^ 16
  let n ← norm' (t + 1) fun s => N s ^ 4
  let inverseOfN ← scale' (t + 2) (fun s => n s ^ 2) fun s => N s ^ 4
  scale (t + 3) inverseOfN fun s => x s ^ 16

/-! ## An S-box in one round -/

/-- A basis over `F₄`, and the coordinates of a byte in it. -/
def basis : Fin 4 → B8 | 0 => 1 | 1 => w | 2 => Y | 3 => w * Y
def coord (x : B8) : Fin 4 → B8 | 0 => lo' (lo x) | 1 => hi' (lo x) | 2 => lo' (hi x) | 3 => hi' (hi x)
def sum (f : Fin 4 → B8) : B8 := f 0 + f 1 + f 2 + f 3

def pairs : List (Fin 4 × Fin 4) := [(0, 1), (0, 2), (1, 2), (1, 3), (3, 0), (3, 2)]

/-- For `n = 4` or `16`, `r · rⁿ` as a quadratic form in the coordinates of `r`, given their products `cross`. -/
def form (n : Nat) (r : B8) (cross : Fin 4 × Fin 4 → B8) : B8 :=
  pairs.foldr (fun p acc => cross p * (basis p.1 * basis p.2 ^ n + basis p.2 * basis p.1 ^ n) + acc)
    (sum fun i => coord r i ^ 2 * (basis i * basis i ^ n))

structure Powers where
  (r r5 r17 r21 r85 : Sec B8)

/-- The powers of a mask, by ordinary products in the rounds `t` and `t + 1`. -/
def prepare (t : Nat) (r : Sec B8) : Build Powers := do
  let cross ← Build.each (fun _ _ => 0) (fun p => mulBytes t .F4 (fun s => coord (r s) p.1) fun s => coord (r s) p.2) pairs
  let r17 : Sec B8 := fun s => form 16 (r s) (cross · s)
  let r21 ← scale (t + 1) r17 fun s => r s ^ 4
  let r85 ← norm' (t + 1) r17
  pure ⟨r, fun s => form 4 (r s) (cross · s), r17, r21, r85⟩

/-- `x²¹ = x x⁴ x¹⁶` for `x = m + r`, multiplied out. -/
def Powers.x21 (p : Powers) (m : B8) : Sec B8 := fun s =>
  m ^ 21 + m ^ 20 * p.r s + m ^ 17 * p.r s ^ 4 + m ^ 5 * p.r s ^ 16 + m ^ 16 * p.r5 s + m ^ 4 * p.r17 s + m * p.r5 s ^ 4 + p.r21 s

/-- `x⁸⁵ = x²¹ m⁶⁴ + x²¹ r⁶⁴`, likewise. -/
def Powers.x85 (p : Powers) (m : B8) : Sec B8 := fun s => m ^ 64 * p.x21 m s +
  (m ^ 21 * p.r s ^ 64 + m ^ 20 * p.r5 s ^ 64 + m ^ 17 * p.r17 s ^ 4 + m ^ 5 * p.r5 s ^ 16 + m ^ 16 * p.r21 s ^ 64 +
    m ^ 4 * p.r21 s ^ 16 + m * p.r21 s ^ 4 + p.r85 s)

/-- `x²⁵⁴ = ((x⁸⁵)² x²¹)⁴`, prepared from round `t₀` on, by four masked products in `F₄` in round `t`. -/
def oneRound (t₀ t : Nat) (x : Held B8) : Build (Held B8) := do
  let p ← prepare t₀ x.r
  let z ← Build.each (fun _ => x) (fun i =>
    maskedBytes t 0 .F4 (fun s => p.x85 (x.m s) s ^ 2) (fun s => coord (p.x21 (x.m s) s) i) fun _ => 0) [0, 1, 2, 3]
  pure ⟨fun s => (sum fun i => (z i).m s * basis i) ^ 4, fun s => (sum fun i => (z i).r s * basis i) ^ 4⟩

/-! ## The printed costs -/

/-- The round and the field of each product, and whether it is masked. -/
def shape (N : Netlist) : List (Nat × Subfield × Bool) := N.map fun g => (g.2.round, g.2.field, g.2.masked)

/-- Four rounds, with `4 + 2 + 4 + 8 = 18` bits. -/
def DirectCost : Prop := ∀ t x stage i, let N := ((direct t x).run stage i).2
  shape N = [(t, .F16, false), (t + 1, .F4, false), (t + 2, .F4, false), (t + 2, .F4, false), (t + 3, .F16, false), (t + 3, .F16, false)] ∧
  N.bits = 18

/-- One round after the preparation, and 38 bits in all. -/
def OneRoundCost : Prop := ∀ t₀ t x stage i, let N := ((oneRound t₀ t x).run stage i).2
  shape N = .replicate 6 (t₀, .F4, false) ++ [(t₀ + 1, .F16, false), (t₀ + 1, .F16, false), (t₀ + 1, .F4, false)] ++
    .replicate 4 (t, .F4, true) ∧
  N.bits = 38

end Faest.Rep3.Sbox
