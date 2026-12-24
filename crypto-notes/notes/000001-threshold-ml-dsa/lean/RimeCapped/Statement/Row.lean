import Common.Hardness
/-! # Rows, places, the shift and the ledger

A row fixes all parameters for the life of a key. A *place* is one of the 1,536 coefficients of w, and a *row of places* is one
of its six polynomials. The tests of a party (filter, admission, key check) are fields of a row. They may be any predicates that
meet the premises of Statement/Constants, as the integer tests of the specification are meant to. -/
noncomputable section
namespace RimeCapped
open Classical Finset Function MeasureTheory Real Common
open scoped ENNReal

abbrev Challenge := Fin 256 → ℤ
abbrev Place := Fin (6 * 256)
/-- A real vector with both parts. -/
abbrev Centre := Vec 5 ℝ × Vec 6 ℝ
/-- A set of m places in each row of places. -/
abbrev Places (m : ℕ) := {I : Finset Place // ∀ r : Fin 6, #{p ∈ I | p.divNat = r} = m}

/-- The values of section 1 of proofs/rime-capped.md. nK is the number of keys of the order. NA and NA' bound the normaliser of the coarse grid
for a signer and for the simulator, pool1 and pool2 are the budgets Π of the ledger, and B is the sum of ϑ_b B_b. A piece is kept as the
integer vector 2^10 x, and check is the key check on such a vector and on nc samples, of which some may have run out of bytes. -/
structure Row where
  (T m J K ns Qa Q nc Z : ℕ) (L L' L'' nK : ℕ+)
  (V1 VA VB NA NA' NB : ℝ) (offset : Fin J → Vec 5 ℤ) (score gain : ZMod L → ℕ) (S0 : ℕ)
  (stock : Bool) (σ1 σ2 υ1 υ2 M η P pool1 pool2 χ ϑ1 ϑ2 B Ω0 : ℝ) (level : ℕ → ℝ) (count : ℕ → ℕ)
  (passes : Challenge → Prop) (admits : Places m → Challenge → Prop)
  (check : Pair → (Fin nc → Option (Places m × Challenge)) → Prop)

/-- The squared length. -/
def energy {n : ℕ} (v : Fin n → ℝ) : ℝ := ∑ i, v i ^ 2
/-- The product by c stretches no polynomial by more than √P. This says that |c(ζ)|² ≤ P at each root ζ of X^256 + 1. -/
def Peak (P : ℝ) (c : Challenge) : Prop := ∀ v : Vec 1 ℝ, energy (scale c v) ≤ P * energy v
/-- The piece x, its integer part s (the key part) and its fraction φ, from the integer vector 2^10 x. -/
def real (x : Pair) : Centre := (fun i => x.1 i / 1024, fun i => x.2 i / 1024)
def whole (x : Pair) : Pair := (fun i => x.1 i / 1024, fun i => x.2 i / 1024)
def cast (y : Pair) : Centre := (fun i => y.1 i, fun i => y.2 i)
def fraction (x : Pair) : Centre := real x - cast (whole x)
/-- The vector (a c x₁, b c x₂). -/
def turn (a b : ℝ) (c : Challenge) (x : Centre) : Centre := (a • scale c x.1, b • scale c x.2)

namespace Row
variable (ρ : Row)
/-! ## Indices, offsets and places -/
/-- The steps of the coarse and of the fine grid. -/
def dA : ℕ := 523776 / ρ.L
def dB : ℕ := ρ.dA / ρ.L'
abbrev Index := Vec 6 (ZMod (16 * ρ.L))
abbrev Low := Vec 6 (ZMod ρ.L)
abbrev Top := Vec 6 (ZMod 16)
/-- One value modulo L'' for each place of a set, in the order of the places. -/
abbrev Fine := Fin (6 * ρ.m) → ZMod ρ.L''
abbrev Keys := Vec 6 (Fin ρ.nK)
abbrev Samples := Fin ρ.nc → Option (Places ρ.m × Challenge)
variable {ρ}
/-- The index of a point of the coarse grid, the point of an index, and an index modulo L. -/
def index (g : Vec 6 Fq) : ρ.Index := fun p => ((g p).val / ρ.dA : ℕ)
def point (k : ρ.Index) : Vec 6 Fq := fun p => (ρ.dA * (k p).val : ℕ)
def low (k : ρ.Index) : ρ.Low := fun p => ((k p).val : ℕ)
/-- The pad p + L p'. -/
def pad (x : ρ.Low) (x' : Top) : ρ.Index := fun p => ((x p).val + ρ.L * (x' p).val : ℕ)
/-- The image o of an offset, read in [0, q). -/
def moved (A : Mat) (e : Fin ρ.J) (p : Place) : ℕ := (A.app (modq (ρ.offset e)) p).val
/-- Places, with (C4), where x is the sum less all pads, modulo L. A place is taken if fewer than m places of its row rank above
it, so a tie at the edge of a set drops the attempt. -/
def places (A : Mat) (x : ρ.Low) (keys : ρ.Keys) (e : Fin ρ.J) : Option (Places ρ.m) :=
  let b (p : Place) : ZMod ρ.L := x p + ((moved A e p + ρ.dA / 2) / ρ.dA : ℕ)
  let rank (p : Place) : ℤ := ρ.nK * ρ.gain (b p) - (keys p).val
  let I : Finset Place := {p | #{p' : Place | p'.divNat = p.divNat ∧ rank p < rank p'} < ρ.m}
  if h : ∑ p, ρ.score (b p) ≤ ρ.S0 ∧ ∀ r : Fin 6, #{p ∈ I | p.divNat = r} = ρ.m then some ⟨I, h.2⟩ else none
/-- The number of a place in its set. -/
def number (I : Places ρ.m) (p : Place) : ℕ := #{p' ∈ I.1 | p' < p}
/-- A refinement r = n' - n in steps of the fine grid, as it travels. -/
def steps (I : Places ρ.m) (r : Vec 6 ℤ) : ρ.Fine := fun i =>
  ∑ p ∈ I.1 with number I p = i, (((r p + ρ.dB / 2) / ρ.dB : ℤ) : ZMod ρ.L'')
/-- The high bits w₁ of step 5, from the sum k of indices and the sum r of refinements. -/
def highs (A : Mat) (e : Fin ρ.J) (I : Places ρ.m) (k : ρ.Index) (r : ρ.Fine) : Vec 6 (ZMod 16) := fun p =>
  let x : ℤ := ∑ i with p ∈ I.1 ∧ number I p = i.val, (((r i + (ρ.L'' / 2 : ℕ)).val : ℤ) - (ρ.L'' / 2 : ℕ))
  ((((ρ.dA * (k p).val + ρ.dB * x + moved A e p) % (q - 1) + 261888 - 1) / 523776 : ℤ) : ZMod 16)

/-! ## The shift and the test -/
/-- The diagonal of Σ(I) on the second part. On the first part it is V₁. -/
def var (I : Places ρ.m) (p : Place) : ℝ := if p ∈ I.1 then ρ.VB else ρ.VA
/-- The inner product u ⬝ Σ(I)⁻¹ v. -/
def inner (I : Places ρ.m) (u v : Centre) : ℝ := ∑ i, u.1 i * v.1 i / ρ.V1 + ∑ p, u.2 p * v.2 p / var I p
/-- The tested shift v, its length ν, and the logarithm θ of φ(y + v) / (M φ(y)) at the covariance Σ(I). -/
def shift (c : Challenge) (x : Centre) : Centre := turn (1 - ρ.υ1) (1 - ρ.υ2) c x
def nu (I : Places ρ.m) (c : Challenge) (x : Centre) : ℝ := √(inner I (ρ.shift c x) (ρ.shift c x))
def theta (I : Places ρ.m) (c : Challenge) (x : Centre) (y : Pair) : ℝ :=
  -inner I (cast y) (ρ.shift c x) - nu I c x ^ 2 / 2 - log ρ.M
/-- The sum of ϑ_b ‖x_b‖² less its bound. The test of norms asks that it is not positive. -/
def excess (x : Centre) : ℝ := ρ.ϑ1 * energy x.1 + ρ.ϑ2 * energy x.2 - ρ.B
/-- Ω(I, c) ≤ Ω₀, for the mean over a real Gaussian piece of the row's widths. -/
def Admissible (I : Places ρ.m) (c : Challenge) : Prop :=
  ∫⁻ x, .ofReal (exp (ρ.χ * nu I c x ^ 2 - ρ.excess x)) ∂(normal 5 ρ.σ1).prod (normal 6 ρ.σ2) ≤ .ofReal (exp ρ.Ω0)
end Row

/-! ## The counts and the ledger

These are the true counts of one party on one key, over all its processes. A step passes here whenever the premise on counts of
the proof still holds after it. A party's own books (on disk or by a clock, with upper bounds in integers) refuse more, on public data
alone, and an adversary can refuse for them. A restart erases states and closes their slots, as Expire does. -/
/-- The attempts that passed Open, the responses, the number of slots so far, the open slots, and the pairs that were answered. -/
structure Books (ρ : Row) where (att res next : ℕ) (slots : Finset ℕ) (charged : List (Places ρ.m × Challenge))
namespace Books
variable {ρ : Row} (b : Books ρ)
def empty : Books ρ := ⟨0, 0, 0, ∅, []⟩
/-- The reserve of a slot in each part. It is 0 in a part with υ = 0. -/
def reserve1 (ρ : Row) : ℝ := ρ.υ1 ^ 2 * ρ.P / (ρ.η * ρ.V1)
def reserve2 (ρ : Row) : ℝ := ρ.υ2 ^ 2 * ρ.P / (ρ.η * ρ.VB)
/-- The ledger holds with n more open slots: in each direction v, the charges and the reserves stay within the budget. -/
def Holds (n : ℕ) : Prop :=
  (∀ v : Vec 5 ℝ, (b.charged.map fun x => ρ.υ1 ^ 2 * energy (scale x.2 v) / ρ.V1).sum + (#b.slots + n) * reserve1 ρ * energy v ≤
    ρ.pool1 * energy v) ∧
  ∀ v : Vec 6 ℝ, (b.charged.map fun x => ρ.υ2 ^ 2 * ∑ p, scale x.2 v p ^ 2 / Row.var x.1 p).sum +
    (#b.slots + n) * reserve2 ρ * energy v ≤ ρ.pool2 * energy v
/-- Opens n slots, counts n attempts, closes slots, and answers on a slot. -/
def opened (n : ℕ) : Books ρ := { b with next := b.next + n, slots := b.slots ∪ Ico b.next (b.next + n) }
def drawn (n : ℕ) : Books ρ := { b with att := b.att + n }
def closed (s : Finset ℕ) : Books ρ := { b with slots := b.slots \ s }
def answered (ℓ : ℕ) (I : Places ρ.m) (c : Challenge) : Books ρ :=
  { b with res := b.res + 1, slots := b.slots.erase ℓ, charged := (I, c) :: b.charged }
/-- The tests for one more slot, for one more attempt on the slot ℓ, and for a response on it. -/
def MayOpen : Prop := b.next < ρ.Qa ∧ b.Holds 1
def MayDraw (ℓ : ℕ) : Prop := b.att < ρ.Qa ∧ ℓ ∈ b.slots
def MayAnswer (ℓ : ℕ) : Prop := b.res < ρ.Q ∧ ℓ ∈ b.slots
end Books
end RimeCapped
