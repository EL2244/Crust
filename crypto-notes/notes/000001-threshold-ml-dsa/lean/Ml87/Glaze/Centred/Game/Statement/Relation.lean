import Ml87.Glaze.Centred.Game.Statement.Pool
-- A copy of `Glaze.Centred.Game.Statement.Relation` at the constants of ML-DSA-87.
/-! # Glaze: the relation as constraints modulo `P`

Table 8 of proofs/glaze.md, laid out as in code/glaze/proof/src/relation.rs. The witness is a matrix of 146 rows of 16 entries. Its places
are numbered row by row. A *rule* holds in each column of a row. A *law* is a polynomial of degree at most two in the entries, whose
products join two entries of one column, and it must vanish. -/
noncomputable section
namespace Glaze.Game
open Finset MvPolynomial Classical JointTest

/-- `P` is prime, by Lucas's test with the base 7. -/
instance primeFact : Fact prime.Prime := ⟨by
  show Nat.Prime 16476570255361
  refine lucas_primality 16476570255361 7 (by reduce_mod_char) fun r hr hd => ?_
  have e : 16476570255361 - 1 = 2 ^ 17 * 3 * 5 * 8380417 := by norm_num
  rw [e, hr.dvd_mul, hr.dvd_mul, hr.dvd_mul] at hd
  obtain ((h | h) | h) | h := hd
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).1 (hr.dvd_of_dvd_pow h); reduce_mod_char; decide
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).1 h; reduce_mod_char; decide
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_five).1 h; reduce_mod_char; decide
  · obtain rfl := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 8380417)).1 h; reduce_mod_char; decide⟩

/-! ## Places -/
/-- Row and column. -/
abbrev Spot := Fin 146 × Fin 16
def spot (n : ℕ) : Spot := (Fin.ofNat _ (n / 16), Fin.ofNat _ n)
def Spot.number (c : Spot) : ℕ := 16 * c.1 + c.2
/-- The 1,035 places of a leaf: digit `k` of `a_t` at `272 k + t`, then the two indices, `E` and `μ` from 1088 on. -/
def IsLeaf (c : Spot) : Prop := c.number < 1088 ∧ c.number % 272 < 257 ∨ 1088 ≤ c.number ∧ c.number < 1095
/-- The rows of `κ` (from place 1104 on) and of its digits (from 1232 on). -/
def IsKey (c : Spot) : Prop := 69 ≤ c.1.val ∧ c.1.val < 102
/-- The 671 places chosen after the toss: digits from 1632, `J`, `J'` and `h'` from 1696, 1728 and 1760, `k` from 1792 with the radius at
2049, and `f` from 2064 with `n₁` at 2321. -/
def IsLater (c : Spot) : Prop :=
  1632 ≤ c.number ∧ c.number < 1691 ∨ 1696 ≤ c.number ∧ c.number < 2050 ∨ 2064 ≤ c.number ∧ c.number < 2322
abbrev Opened := {c // IsLeaf c} → Score
abbrev Later := {c // IsLater c} → Score
/-- The public matrix that a proof adds to the committed one. -/
def offset (x : Opened) (y : Later) (c : Spot) : Score := if h : IsLeaf c then x ⟨c, h⟩ else if h : IsLater c then y ⟨c, h⟩ else 0

/-! ## Rules and laws -/
/-- The rule of row `r` on the values `p` of all rows: a balanced digit in base 9, a bit, or `h'` is zero off `J'`. -/
def rule {S : Type} [CommRing S] (r : Fin 146) (p : Fin 146 → S) : S :=
  if r.val < 68 ∨ 77 ≤ r.val ∧ r.val < 106 then p r * (p r ^ 2 - 1) * (p r ^ 2 - 4) * (p r ^ 2 - 9) * (p r ^ 2 - 16)
  else if 106 ≤ r.val ∧ r.val < 110 then p r * (p r - 1) else if r.val = 110 ∨ r.val = 111 then p r * (1 - p (r - 2)) else 0
abbrev Form := MvPolynomial Spot Score
def entry (n : ℕ) : Form := X (spot n)
/-- `m` digits from place `n` on, and the largest value `H_m` that they reach. -/
def digits (n m : ℕ) : Form := ∑ k ∈ range m, 9 ^ k * entry (n + k)
def reach (m : ℕ) : ℕ := (9 ^ m - 1) / 2
/-- The 659 laws. -/
inductive Law
  | kappa (t : Fin 128) | norm | one (second : Bool) | index (second : Bool) | split | ends (upper : Bool) | product (t : Fin 256) | pad
  | room (upper : Bool) | rotate (t : Fin 257) | cut | quotient | score | link (j : Fin 4)
  deriving DecidableEq, Fintype
def Law.form (ρ : Row) (s : Shown) : Law → Form :=
  let (_, _, c, O, δ, δ', lam, o, ℓ, _) := s
  let a (t : ℕ) : Form := ∑ k ∈ range 4, 9 ^ k * entry (272 * k + t)
  let J (second : Bool) (t : ℕ) := entry ((if second then 1728 else 1696) + t)
  let bound (e : ℕ → ℤ) : Form := ∑ t ∈ range 31, e t * J false t + ∑ u ∈ range 32, e (31 + u) * entry (1760 + u)
  let κ (t : Fin 256) : Form := if t.val < 128 then entry (1104 + t) else if t.val = 128 then 0 else -entry (1104 + (256 - t))
  let length : Form := ∑ t ∈ range 257, entry (1792 + t) ^ 2
  fun
  | kappa t => entry (1104 + t) - if t = 0 then digits 1232 5 else digits (1234 + 3 * t) 3
  | norm => ∑ t ∈ range 257, a t ^ 2 + digits 1632 8 + reach 8 - 4101 ^ 2
  | one b => ∑ t ∈ range 32, J b t - 1
  | index b => ∑ t ∈ range 32, ((t : ZMod 32) - if b then δ' else δ).val * J b t - entry (if b then 1089 else 1088)
  | split => ∑ u ∈ range 32, entry (1760 + u) - J false 31
  | ends false => entry 2049 - bound lowEnd - digits 1640 4 - reach 4
  | ends true => bound highEnd - entry 2049 - digits 1644 4 - reach 4
  | product t => entry (1792 + t) - polyMul κ (fun k => c k) t
  | pad => entry 2048 - digits 1648 6 - reach 6
  | room false => ρ.b ^ 2 - length - digits 1654 6 - reach 6
  | room true => 2 * entry 2048 - (ρ.b ^ 2 - length) - digits 1660 6 - reach 6
  | rotate t => entry (2064 + t) - ∑ i : Fin 257, O t i * a i
  | cut => ∑ t ∈ range 257, entry (1792 + t) * entry (2064 + t) - 9 ^ 6 * entry 2321 - digits 1674 6
  | quotient => entry 2321 - digits 1666 8
  | score => (C o : Form) - entry 1090 + ρ.half + ρ.m₀ * entry 2049 * entry 2321 - digits 1680 10 - 99514690 * entry 1690
  | link j => entry (1091 + j) + C (lam j) * entry 1090 - C (ℓ j)
/-- The witness `w` meets all rules and laws. -/
def Solves (ρ : Row) (s : Shown) (w : Spot → Score) : Prop :=
  (∀ r c, rule r (fun r' => w (r', c)) = 0) ∧ ∀ l : Law, eval w (l.form ρ s) = 0

/-! ## Values and entries -/
/-- Digit `k` of `x` among `m` balanced digits. -/
def digit (m k : ℕ) (x : ℤ) : ℤ := (x + reach m) / 9 ^ k % 9 - 4
/-- The entries of a leaf. -/
def Leaf.entries (x : Leaf) : Opened := fun c => let n := c.1.number
  if n < 1088 then digit 4 (n / 272) (x.1.a (Fin.ofNat _ (n % 272))) else if n = 1088 then x.1.j.val else if n = 1089 then x.1.j'.val
  else if n = 1090 then x.2.1 else x.2.2 (Fin.ofNat _ (n - 1091))
/-- The entries in the rows of the key. -/
def keyEntry (κ : Fin 128 → ℤ) (c : Spot) : Score := let n := c.number
  if n < 1232 then κ (Fin.ofNat _ (n - 1104)) else if n < 1237 then digit 5 (n - 1232) (κ 0)
  else if n < 1618 then digit 3 ((n - 1237) % 3) (κ (Fin.ofNat _ ((n - 1234) / 3))) else 0
/-- The leaf that a matrix holds. -/
def leafOf (w : Spot → Score) : Leaf :=
  (⟨fun t => (w (spot (1104 + t))).valMinAbs, fun t => (∑ k ∈ range 4, 9 ^ k * w (spot (272 * k + t))).valMinAbs,
    (w (spot 1088)).val, (w (spot 1089)).val⟩, w (spot 1090), fun j => w (spot (1091 + j)))
/-- The witness with the leaf `x` and the later entries `y`. -/
def Leaf.witness (x : Leaf) (y : Later) (c : Spot) : Score := if IsKey c then keyEntry x.1.κ c else offset x.entries y c
/-- The rounded matrix stretches no vector by more than 16,712, which is `1.02 · 2¹⁴` rounded up. -/
def Tame (O : Fin 257 → Fin 257 → ℤ) : Prop := ∀ a : Fin 257 → ℤ, ∑ i, (∑ t, O i t * a t) ^ 2 ≤ 16712 ^ 2 * ∑ t, a t ^ 2

/-- **The constraints lift to the integers.** For a tame matrix and a challenge with coefficients in `{-1, 0, 1}`, a matrix that meets all
constraints holds a leaf that meets the relation, at the radius that the matrix holds. A leaf that meets the relation has later
entries that meet all constraints. -/
def Lifts : Prop := ∀ (Γ : Setting) (s : FullClaim Γ), Γ.row s.size ∈ rows → Tame s.w.rounded → (∀ k, |s.c k| ≤ 1) →
  (∀ w, Solves (Γ.row s.size) s.shown w → (leafOf w).Proves s (w (spot 2049)).val) ∧
  ∀ (x : Leaf) (r : ℤ), x.Proves s r → ∃ y : Later, Solves (Γ.row s.size) s.shown (x.witness y) ∧ x.witness y (spot 2049) = r

end Glaze.Game
