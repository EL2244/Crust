import Ml87.Pingo.Statement.Base.Family
import Ml87.Glaze.Common.Tools.GaussTheta
-- A copy of parts of `Pingo.Statement.Stock` and `Ramp` and of `Ramp.Statement.Cover`, in the shape of ML-DSA-87.
/-! # Three dealers: stock pieces, a ramp and a covering -/
noncomputable section
namespace Pingo
open Classical Finset Function Real
open Common Coin JointTest
open scoped ENNReal

/-! ## Stock pieces -/
/-- A dealer of stock pieces: the groups that hold them, and the rule that gives `κ` for a rest. -/
structure Pieces (N : ℕ) where
  (ι : Type) [finite : Fintype ι] (holders : ι → Finset (Fin N)) (shape : (Fin 15 → Fin 256 → ℝ) → Fin 128 → ℤ)
attribute [instance] Pieces.finite
namespace Pieces
variable {N : ℕ} (K : Pieces N)
/-- Coefficient `k` of polynomial `p` of a pair. -/
def coeff (s : Pair) (p : Fin 15) (k : Fin 256) : ℤ :=
  if h : p.val < 7 then s.1 ⟨256 * p + k, by omega⟩ else s.2 ⟨256 * (p - 7) + k, by omega⟩
/-- The part of `i` in `A`: each piece that it holds, over the number of its holders in `A`. -/
def part (s : K.ι → Pair) (i : Fin N) (A : Finset (Fin N)) : Part :=
  let x : Fin 15 → Fin 256 → ℝ := fun p k => ∑ u with i ∈ K.holders u, coeff (s u) p k / #(A ∩ K.holders u)
  ⟨fun c => ∑ u with i ∈ K.holders u, ((s u).1 c : Fq) * (#(A ∩ K.holders u) : Fq)⁻¹, x, K.shape x⟩
/-- One deal, with no further public values. -/
def deal : PMF ((Unit × (Fin N → Finset (Fin N) → Part)) × Pair) :=
  (fun s => (((), K.part s), ∑ u, s u)) <$> indep fun _ : K.ι => Stock.key
end Pieces
/-- What the proof hands out if the parts of each team sum to the key: the parts of the corrupt parties. -/
def ownParts (Γ : Family) (C : Finset (Party Γ)) : Handed Γ where
  Open := Party Γ → Finset (Party Γ) → Part
  seen d i := if i ∈ C then d.2 i else fun _ => ⟨0, 0, 0⟩
  part o := o
  rests o A := -∑ i ∈ A.1 ∩ C, (o i A.1).pair
/-- The distinguisher for MLWE: it draws all pieces but `x`, adds their image to the sample, and runs `D` on the parts of `C`. -/
def planting {N : ℕ} (K : Pieces N) (C : Finset (Fin N)) (x : K.ι)
    (D : (Fin N → Finset (Fin N) → Part) → World.rom.Distinguisher (Vec 8 Fq)) : World.rom.Distinguisher (Vec 8 Fq) := fun a t => do
  let s ← sample ((update · x 0) <$> indep fun _ : K.ι => Stock.key)
  D (fun i => if i ∈ C then K.part s i else fun _ => ⟨0, 0, 0⟩) a (t + image a.2 (∑ u, s u))

/-! ## A ramp -/
/-- The numbers of a key on a ramp: the size of the groups, the variances of a piece and of a noise in the two parts, and the
weights `β` in units of `2⁻²⁰`. -/
structure Ramp where (s : ℕ) (piece noise : ℕ × ℕ) (beta : List ℕ)
/-- A rule that gives `κ` for a rest. -/
abbrev Shape := (Fin 15 → Fin 256 → ℝ) → Fin 128 → ℤ
/-- A vector, written into the place of a rest, and read back. -/
def Part.holding (x : Pair) : Part := ⟨0, fun p k => Pieces.coeff x p k, 0⟩
def Part.held (x : Part) : Pair := (fun i => ⌊x.pair.1 i⌋, fun i => ⌊x.pair.2 i⌋)
namespace Ramp
variable (K : Ramp) (ρ : Row)
/-- `g`, the number of holders of a piece. -/
def holders : ℕ := ρ.N - ρ.active + 1
/-- `L`, the least common multiple of the numbers of holders that a piece can have in an active set. -/
def scale : ℕ := (Icc 1 (min (holders ρ) ρ.active)).lcm id
/-- The integer part and the fraction of a vector on the grid. -/
def int (x : Pair) : Pair := (fun i => x.1 i / 1024, fun i => x.2 i / 1024)
def frac (x : Pair) : Pair := (fun i => x.1 i % 1024, fun i => x.2 i % 1024)
/-- The pieces and the estimates. -/
structure Draw where (piece : Sets ρ.N (ρ.active - 1) → Pair) (est : Sets ρ.N K.s → Pair)
/-- A Gaussian pair with the variances `x`. -/
def wide (x : ℕ × ℕ) : PMF Pair := gauss₂ √x.1 √x.2
def draw : PMF (K.Draw ρ) := do
  let s ← indep fun _ => wide K.piece
  pure ⟨s, ← indep fun G => (∑ V with Disjoint V.1 G.1, s V + ·) <$> wide K.noise⟩
variable {K ρ} (shape : Shape) (d : K.Draw ρ)
def Draw.total : Pair := ∑ V, d.piece V
/-- The part of `i` in `A`. The share splits each held piece among its holders in `A`, and the rest subtracts the weighted estimates,
rounded to the grid of the share as the specification rounds them. -/
def Draw.part (i : Fin ρ.N) (A : Finset (Fin ρ.N)) : Part :=
  let cut := ∑ G with i ∈ G.1, K.beta.getD (#(G.1 ∩ A) - 1) 0 • d.est G
  let x : Fin 15 → Fin 256 → ℝ := fun p k => (∑ V with i ∉ V.1, (Pieces.coeff (d.piece V) p k : ℝ) / #(A \ V.1) -
    ((scale ρ * Pieces.coeff cut p k + 2 ^ 19) / 2 ^ 20 : ℤ) / scale ρ) / 1024
  ⟨fun c => ∑ V with i ∉ V.1, ((d.piece V).1 c : Fq) * (1024 * #(A \ V.1) : Fq)⁻¹, x, shape x⟩
/-- The store of `i`: its part at each set with `i`, and at a set without `i` the piece of this set or the estimate of its complement. -/
def Draw.store (i : Fin ρ.N) (W : Finset (Fin ρ.N)) : Part :=
  if i ∈ W then d.part shape i W else if h : #W = ρ.active - 1 then .holding (d.piece ⟨W, h⟩)
  else if h : #Wᶜ = K.s then .holding (d.est ⟨Wᶜ, h⟩) else .holding 0
variable (K ρ) in
/-- One deal: the fraction, the stores and the key. -/
def deal : PMF ((Pair × (Fin ρ.N → Finset (Fin ρ.N) → Part)) × Pair) :=
  (fun d => ((frac d.total, d.store shape), int d.total)) <$> K.draw ρ
variable (K) (U : Finset (Fin ρ.N))
/-- The pieces that a party of `U` holds, all estimates and the fraction, read from the stores. -/
def seen (d : Pair × (Fin ρ.N → Finset (Fin ρ.N) → Part)) : K.Draw ρ × Pair :=
  (⟨fun V => if h : ∃ i ∈ U, i ∉ V.1 then (d.2 h.choose V.1).held else 0,
    fun G => if h : ∃ i, i ∈ G.1 then (d.2 h.choose G.1ᶜ).held else 0⟩, d.1)
/-- `ϱ²`, for `H` hidden pieces of variance `v` and `M` groups with noises of variance `w`, where `c` groups hold each piece. -/
def spread (H M c : ℕ) (v w : ℝ) : ℝ := (1 / (H * v) + c ^ 2 / (M * w))⁻¹
/-- The centre `m(y)` is this number times the sum of the bare estimates. -/
def gain (H M c : ℕ) (v w : ℝ) : ℝ := spread H M c v w * c / (M * w)
variable (ρ) in
/-- A function of these numbers on a row, in both parts. The hidden pieces and the groups are those of the `N - f` parties outside `U`. -/
def onRow (F : ℕ → ℕ → ℕ → ℝ → ℝ → ℝ) : ℝ × ℝ :=
  let G := F ((ρ.N - ρ.f).choose (holders ρ)) ((ρ.N - ρ.f).choose K.s) ((holders ρ).choose K.s)
  (G K.piece.1 K.noise.1, G K.piece.2 K.noise.2)
variable (ρ) in
/-- The premises on the numbers: the groups are smaller than the holder sets, and the least variance `v₀` of a piece given all else is at least 32. -/
structure Keeps : Prop where
  size : 0 < K.s ∧ K.s < holders ρ
  pos : 0 < K.piece.1 ∧ 0 < K.piece.2 ∧ 0 < K.noise.1 ∧ 0 < K.noise.2
  least : let x := K.onRow ρ fun _ _ c v w => 1 / v + c / w; x.1 ≤ 1 / 32 ∧ x.2 ≤ 1 / 32
end Ramp
open Ramp
/-- **The hidden sum given all estimates** (Lemma 2 of proofs/pingo-keys.md), for one coefficient and any family in which each piece lies in `c` groups and
all groups hold equally many pieces. The pair of the bare estimates and the sum of the pieces lies within the factor
`exp(3 H ϑ(v₀/2))`, in both orders, of the bare estimates with a discrete Gaussian of variance `ϱ²` and centre `m(y)`. -/
def HiddenSum : Prop := ∀ (ι κ : Type) [Fintype ι] [Fintype κ] [Nonempty ι] (holds : κ → ι → Prop) (c r : ℕ) (v w : ℝ),
  (∀ V, #{G | holds G V} = c) → (∀ G, #{V | holds G V} = r) → 0 < v → 0 < w →
  let H := Fintype.card ι; let M := Fintype.card κ; let ϑ := Gauss.delta √((1 / v + c / w)⁻¹ / 2)
  let joint : PMF ((κ → ℤ) × ℤ) := do
    let p ← indep fun _ : ι => gauss √v
    pure (← indep fun G => (∑ V with holds G V, p V + ·) <$> gauss √w, ∑ V, p V)
  let model : PMF ((κ → ℤ) × ℤ) := do
    let y := (← joint).1
    pure (y, ← gauss √(spread H M c v w) (gain H M c v w * ∑ G, y G))
  ϑ ≤ 1 / 10 → RatioLe (.ofReal (exp (3 * H * ϑ))) joint model ∧ RatioLe (.ofReal (exp (3 * H * ϑ))) model joint

/-! ## A covering -/
namespace Ramp
/-- The listed sets, a permutation for each coefficient, and the rule for `κ`. -/
structure Cover (N : ℕ) where
  (ι : Type) [finite : Fintype ι] (listed : ι → Finset (Fin N)) (turn : Fin (15 * 256) → Equiv.Perm (Fin N)) (shape : Shape)
attribute [instance] Cover.finite
namespace Cover
variable {N : ℕ} (K : Cover N)
/-- The parties that lack the value of the listed set `u` at the coefficient `c`. -/
def lack (u : K.ι) (c : Fin (15 * 256)) : Finset (Fin N) := (K.listed u).map (K.turn c).toEmbedding
/-- All values. -/
abbrev Values := K.ι → Vec 15 ℤ
def draw : PMF K.Values := indep fun _ => each _ fun _ => interval (-2) 4
/-- The store of `i`. At a set with `i` it holds the part, in which each held value is split among its holders in the set. At a set
without `i` it holds the piece of this set. -/
def store (s : K.Values) (i : Fin N) (W : Finset (Fin N)) : Part :=
  let x : Fin 15 → Fin 256 → ℝ := fun p k => let c := finProdFinEquiv (p, k); ∑ u with i ∉ K.lack u c, s u c / #(W \ K.lack u c)
  if i ∈ W then ⟨(parts fun c => ∑ u with i ∉ K.lack u c, (s u c : Fq) * (#(W \ K.lack u c) : Fq)⁻¹).1, x, K.shape x⟩
  else .holding (parts fun c => ∑ u with K.lack u c = W, s u c)
/-- One deal, with no further public values. -/
def deal : PMF ((Unit × (Fin N → Finset (Fin N) → Part)) × Pair) := (fun s => (((), K.store s), parts (∑ u, s u))) <$> K.draw
/-- The distinguisher for MLWE. At each coefficient `c` it draws all values but that of `x c`, it adds their image to the sample, and it
runs `D` on the stores of `C`. -/
def planting (C : Finset (Fin N)) (x : Fin (15 * 256) → K.ι)
    (D : (Fin N → Finset (Fin N) → Part) → World.rom.Distinguisher (Vec 8 Fq)) : World.rom.Distinguisher (Vec 8 Fq) := fun a t => do
  let s ← sample ((fun s u c => if u = x c then 0 else s u c) <$> K.draw)
  D (fun i => if i ∈ C then K.store s i else fun _ => ⟨0, 0, 0⟩) a (t + image a.2 (parts (∑ u, s u)))
end Cover
end Ramp
end Pingo
