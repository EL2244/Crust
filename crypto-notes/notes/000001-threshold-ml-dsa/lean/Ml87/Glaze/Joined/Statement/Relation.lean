import Ml87.Glaze.Centred.Game.Statement.Extract
import Ml87.Glaze.Joined.Statement.Trials
-- A copy of `Glaze.Joined.Statement.Relation` at the constants of ML-DSA-87.
/-! # The joined form: the relation as constraints modulo `P`

Table 1 of proofs/glaze-joined.md, laid out as in Table 4 and the list of constraints of specs/glaze-joined.md. The witness of a block is a matrix of 49 rows of 17 entries, and that of a key block has 76 rows.
Places are numbered row by row. A *law* is a polynomial of degree at most two in the entries, whose products join two entries of one column, and it must vanish. At the place of a bit a block holds a mask `u`,
the prover sends a bit `d`, and the laws read `d + (1 - 2 d) u`. -/
noncomputable section
namespace Glaze.Game.Joined
open Finset MvPolynomial Classical JointTest Matrix

/-! ## Ranges -/
/-- The weight of bit `i` in the range `[0, R]`. -/
def bitWeight (R : ℤ) (i : ℕ) : ℤ := (R + 2 ^ i) / 2 ^ (i + 1)
/-- What is left of `x` before bit `i`, and this bit: it is one if its weight is positive and fits. -/
def remains (R x : ℤ) : ℕ → ℤ | 0 => x | i + 1 => remains R x i - if 0 < bitWeight R i ∧ bitWeight R i ≤ remains R x i then bitWeight R i else 0
def bitOf (R x : ℤ) (i : ℕ) : Bool := 0 < bitWeight R i ∧ bitWeight R i ≤ remains R x i
/-- **Lemma A1.** For a bound of at most `n` bits, the weighted sums of `n` bits are the integers of `[0, R]`, and the rule finds the bits. -/
def Ranges : Prop := ∀ (n : ℕ) (R x : ℤ), 0 ≤ R → R < 2 ^ n →
  ((∃ β : ℕ → Bool, x = ∑ i ∈ range n, bitWeight R i * (β i).toNat) ↔ 0 ≤ x ∧ x ≤ R) ∧ (0 ≤ x → x ≤ R → x = ∑ i ∈ range n, bitWeight R i * (bitOf R x i).toNat) ∧ ∀ i ≥ n, bitWeight R i = 0

/-! ## Places -/
/-- A block of attempts, or the key block. -/
inductive Kind | block | key
  deriving DecidableEq
abbrev Kind.rows : Kind → ℕ | block => 49 | key => 76
instance (κ : Kind) : NeZero κ.rows := ⟨by cases κ <;> decide⟩
/-- Row and column. -/
abbrev Spot (κ : Kind) := Fin κ.rows × Fin 17
def spot {κ : Kind} (n : ℕ) : Spot κ := (Fin.ofNat _ (n / 17), Fin.ofNat _ n)
def Spot.number {κ : Kind} (c : Spot κ) : ℕ := 17 * c.1 + c.2
/-- The 267 places of a leaf: `a` from 272 on, the indices at 271 and 134, four `E` from 264 on and `μ` from 529 on. -/
def IsLeaf (c : Spot .block) : Prop := c.number = 134 ∨ 264 ≤ c.number ∧ c.number < 268 ∨ 271 ≤ c.number ∧ c.number < 533
/-- The 133 places of the later entries: `ς` at 132, the radius at 133, `φ̂` from 136 on, and `f'`, `n₁` and top from 268 on. -/
def IsLater (c : Spot .block) : Prop := c.number = 132 ∨ c.number = 133 ∨ 136 ≤ c.number ∧ c.number < 264 ∨ 268 ≤ c.number ∧ c.number < 271
abbrev Opened := {c // IsLeaf c} → Score
abbrev Later := {c // IsLater c} → Score
/-- What a proof on a block sends before the combinations, with its statement and the matrix of the test. The masks of `y` lie at 533 to 602 and those of the bits at 603 to 817. -/
structure Spoken where
  (shown : Shown) (leaf : Opened) (salt : B32) (y : Fin 70 → Score) (G : Wide) (z : Fin 70 → ℤ) (later : Later) (bits : Fin 215 → Bool)
abbrev Kind.Says : Kind → Type | block => Spoken | key => KeyClaim
/-- The public matrix that a proof adds to the committed one. It is zero at held places, bits and spare places. -/
def offset : {κ : Kind} → κ.Says → Spot κ → Score
  | .block, s, c => if h : IsLeaf c then s.leaf ⟨c, h⟩ else if h : IsLater c then s.later ⟨c, h⟩ else
      if 533 ≤ c.number ∧ c.number < 603 then s.y (Fin.ofNat _ (c.number - 533)) else 0
  | .key, _, _ => 0

/-! ## Laws -/
abbrev Form (κ : Kind) := MvPolynomial (Spot κ) Score
def entry {κ : Kind} (n : ℕ) : Form κ := X (spot n)
/-- The value in `[0, R]` of `n` bits from bit `first` on. -/
def ranged {κ : Kind} (bit : ℕ → Form κ) (first n : ℕ) (R : ℤ) : Form κ := ∑ i ∈ range n, bitWeight R i * bit (first + i)
/-- The value of a polynomial of degree below 256 at `x`. -/
def valueAt {S : Type} [CommRing S] [Algebra Score S] (f : Fin 256 → S) (x : Score) : S := ∑ t, x ^ t.val • f t
/-- The 434 laws of a block, in the order of the specification. -/
inductive Law
  | bit (i : Fin 215) | norm | one | top | index | index' | ends (upper : Bool) | pad | root | dual (j : Fin 128) | last | cut | quotient | score
  | link (j : Fin 4) | tie (j : Fin 4) | test (j : Fin 70)
  deriving DecidableEq, Fintype
def Law.form (L : Line) (t : Spoken) : Law → Form .block :=
  let s := t.shown; let c (k : Fin 256) : Score := s.pick.2 k
  let β (i : ℕ) : Form .block := let d : Form .block := (t.bits (Fin.ofNat _ i)).toNat; d + (1 - 2 * d) * entry (603 + i)
  let H (i : ℕ) := β (17 + i); let whole (first n : ℕ) := ranged β first n (2 ^ n - 1)
  let a (i : Fin 257) : Form .block := entry (272 + i); let f (i : Fin 257) : Form .block := ∑ l, s.O i l * a l
  let bound (e : ℕ → ℤ) : Form .block := ∑ i ∈ range 63, e i * H i
  let back (i : ZMod 32) (δ : ZMod 32) : Form .block := (i - δ).val
  fun
  | bit i => entry (603 + i) ^ 2 - entry (603 + i)
  | norm => ∑ i, a i ^ 2 + whole 0 17 - 4101 ^ 2
  | one => ∑ i ∈ range 63, H i - 1
  | top => entry 270 - ∑ u ∈ range 32, H (31 + u)
  | index => ∑ i ∈ range 31, back i s.shifts.1 * H i + back 31 s.shifts.1 * entry 270 - entry 271
  | index' => ∑ u ∈ range 32, back u s.shifts.2 * H (31 + u) - entry 134 * entry 270
  | ends false => entry 133 - bound lowEnd - whole 80 13
  | ends true => bound highEnd - entry 133 - whole 93 13
  | pad => ∑ j : Fin 128, (valueAt c (zeta j) * valueAt c (zeta j)⁻¹ / 128) • entry j ^ 2 + entry 132 ^ 2 + whole 106 17 - (L.b : Form .block) ^ 2
  | root => 2 * entry 132 - whole 106 17 - whole 123 17
  | dual j => entry (136 + j) - (256 : Score)⁻¹ •
      (valueAt c (zeta j) • valueAt (fun k => f k.castSucc) (zeta j)⁻¹ + valueAt c (zeta j)⁻¹ • valueAt (fun k => f k.castSucc) (zeta j))
  | last => entry 268 - f (Fin.last _)
  | cut => ∑ j ∈ range 128, entry j * entry (136 + j) + entry 132 * entry 268 - 2 ^ 20 * entry 269 - whole 162 20 + 2 ^ 19
  | quotient => entry 269 - ranged β 140 22 (2 * L.N₁) + (L.N₁ : Form .block)
  | score => C s.o - entry (264 + s.n % 4) - (L.C : Form .block) + (L.m₀ : Form .block) * entry 133 * entry 269 + (L.m₁ : Form .block) * entry 133 ^ 2 -
      ranged β 182 33 (2 * L.slack) + (L.slack : Form .block)
  | link j => entry (529 + j) + ∑ p, s.lam p j • entry (264 + p) - C (s.link j)
  | tie j => entry (128 + j) + ∑ i, s.Υ j i • entry i - C (s.t j)
  | test j => entry (533 + j) + ∑ i, t.G j i * a i - (t.z j : Form .block)
/-- The bound on coefficient `t` of `κ`, the first place of its bits, and their count. -/
def reach (t : Fin 128) : ℤ × ℕ × ℕ := if t = 0 then (29524, 4, 16) else (364, 10 + 10 * t, 10)
/-- Coefficient `t` of `κ`, from the bits of a key block. -/
def kappaForm (t : Fin 128) : Form .key := ranged entry (reach t).2.1 (reach t).2.2 (2 * (reach t).1) - ((reach t).1 : Form .key)
/-- The 1,290 laws of a key block. It holds `ν` at 0 to 3 and its bits at 4 to 1,289, with no mask. -/
def keyForm (s : KeyClaim) : Fin 1286 ⊕ Fin 4 → Form .key
  | .inl i => entry (4 + i) ^ 2 - entry (4 + i)
  | .inr j => entry j + ∑ i, ∑ t, (s.Υ j i * if t = 0 then 1 else zeta i ^ t.val + (zeta i)⁻¹ ^ t.val) • kappaForm t - C (s.t j)
abbrev Kind.Law : Kind → Type | block => Joined.Law | key => Fin 1286 ⊕ Fin 4
instance (κ : Kind) : Fintype κ.Law := by cases κ <;> exact inferInstance
def laws (Γ : Setting) : {κ : Kind} → κ.Says → κ.Law → Form κ
  | .block, t => Law.form (Γ.line t.shown.row) t
  | .key, s => keyForm s
/-- The matrix `w` meets all laws. -/
def Solves (Γ : Setting) {κ : Kind} (s : κ.Says) (w : Spot κ → Score) : Prop := ∀ l, eval w (laws Γ s l) = 0

/-! ## Values and entries -/
/-- The direction in a matrix, and the leaf that the matrix holds if this direction is short. -/
def direction (w : Spot .block → Score) (t : Fin 257) : Score := w (spot (272 + t))
def leafOf (w : Spot .block → Score) : Option Leaf := (anyOf (ShortAt (direction w))).map fun d =>
    ⟨⟨0, numerators (direction w) d, d, (w (spot 271)).val, (w (spot 134)).val⟩, fun p => w (spot (264 + p)), fun j => w (spot (529 + j))⟩
/-- The entries of a leaf with a whole direction. -/
def Leaf.entries (x : Leaf) : Opened := fun c => let n := c.1.number
  if n = 134 then x.entry.j'.val else if n < 268 then x.E (Fin.ofNat _ (n - 264)) else if n = 271 then x.entry.j.val
  else if n < 529 then x.entry.a (Fin.ofNat _ (n - 272)) else x.μ (Fin.ofNat _ (n - 529))
/-- The matrix holds `κ̂` and `ν` at the held places of a block. -/
def Carries (hat : Fin 128 → Score) (ν : Four) (w : Spot .block → Score) : Prop := (∀ j : Fin 128, w (spot j) = hat j) ∧ ∀ j : Fin 4, w (spot (128 + j)) = ν j
/-- The matrix is a witness for the leaf `x` of the sheet `y` at the radius `r`, with the bits themselves at their places and before the test: it meets the laws with no sent bit and with `y`, `G` and `z` zero. -/
def Witnesses (Γ : Setting) (y : Sheet) (x : Leaf) (s : Shown) (r : ℤ) (w : Spot .block → Score) : Prop :=
  Carries y.hat y.ν w ∧ (∀ c : {c // IsLeaf c}, w c = x.entries c) ∧ w (spot 133) = r ∧ Solves Γ (κ := .block) ⟨s, 0, 0, 0, 0, 0, 0, fun _ => false⟩ w
/-- The values that a key block holds, and its entries at the places below 1,290. -/
def keyOf (w : Spot .key → Score) : (Fin 128 → ℤ) × Four := (fun t => (eval w (kappaForm t)).valMinAbs, fun j => w (spot j))
def keyEntry (x : (Fin 128 → ℤ) × Four) (n : ℕ) : Score :=
  if n < 4 then x.2 (Fin.ofNat _ n) else let t : Fin 128 := if n < 20 then 0 else Fin.ofNat _ (n / 10 - 1)
    (bitOf (2 * (reach t).1) (x.1 t + (reach t).1) (n - (reach t).2.1)).toNat
/-- The rounded matrix stretches no vector by more than 8,450, which is above `2¹³ (1 + 2⁻¹⁶) + 257`. -/
def Tame (O : Fin 257 → Fin 257 → ℤ) : Prop := ∀ a : Fin 257 → ℤ, ∑ i, (∑ t, O i t * a t) ^ 2 ≤ 8450 ^ 2 * ∑ t, a t ^ 2
/-- Each rounded matrix that a toss can give is tame. -/
def Tamed (R : Rotation) : Prop := ∀ w ∈ (turning R).support, Tame w.rounded

/-- **Lemma A2 (a), and its converse.** Take a tame matrix and a challenge with coefficients in `{-1, 0, 1}`. A matrix that meets all laws and holds a short direction meets the relation of the board, at the radius that
it holds. A leaf with a whole direction that meets this relation, on a sheet whose `κ̂` comes from a `κ` in range, has a witness. -/
def Lifts : Prop := ∀ (Γ : Setting) (s : FullClaim Γ) (y : Sheet), Γ.line s.row ∈ lines → Tame s.w.1.rounded → (∀ k, |s.pick.2 k| ≤ 1) →
  (∀ (t : Spoken) w x, t.shown = s.shown → Solves Γ (κ := .block) t w → Carries y.hat y.ν w → leafOf w = some x → y.leaf s.n = some x → y.Proves x s (w (spot 133)).val) ∧
  ∀ x r κ, y.Proves x s r → x.entry.d = 1 → Short κ → hat κ = y.hat → ∃ w, Witnesses Γ y x s.shown r w
/-- **The same for a key block.** -/
def KeyLifts : Prop := ∀ (Γ : Setting) (s : KeyClaim), (∀ w, Solves Γ (κ := .key) s w → s.Holds (keyOf w)) ∧
  ∀ x w, s.Holds x → (∀ n < 1290, w (spot n) = keyEntry x n) → Solves Γ (κ := .key) s w

end Glaze.Game.Joined
