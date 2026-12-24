import CorrelatedParts.Statement.Rows
import CorrelatedParts.Statement.Embed
import RoomLocal.Tables.Statement.Rows
/-! # The two tests, the costs of Game 9 of `proofs/all-live.md`, and the rows

A part is an integer pair on the scale `D = 2¹⁰`, the covariance `Σ` of a nonce has the diagonal `(32 V, V)`, and `B = bnd / 10⁴`. The filter at 1,250, `wt`, the shift `c x`, the reserve `V₀`, the error `2⁻¹¹⁰`, its factor `e_s` and
the bound `Ξ` are those of the all-live signer. The pad of four draws, its deviation `ς` and the rounded normal variable are those of `RoomLocal`, whose `PadNear` ties the two.

`Costs` joins the masked-sum theorem with the two tests, for a good matrix, exact nonces, rounded normal pads, uniform coins, independent signers and one common challenge. `Tables` says that each stored table meets its premises
at each count of honest parties, within the figures printed in each row of `Statement/Rows`. `Lost` is arithmetic on the factors and powers in
`Row.carried`, follows from `Tables` and bounds
no forger. In `Λ_s` and `Lost` the samplers' figures `2^(-92.43)`, `2^(-118.1)` and `2^(-105.1)`,
which are those of Appendix C of `proofs/rime.md`, the counts and the sampled 1.03 are constants that no claim here derives.

`KeyOnly` joins the redraw of Game 3 and Game 11 with ML-DSA-65's SelfTargetMSIS, for a forger that sees no session and no parcel. There the hash of FIPS 204 is a random oracle with classical calls, `A` is uniform
and apart from its seed, with no ExpandA and no cap, and MLWE with continuous errors at the widths 7.34 and 1.503 is an assumption of its own. -/
noncomputable section
namespace CorrelatedParts
open Classical Common Finset Real
open scoped ENNReal
open AllLive (Filter shift wt V₀ εs es Xi sharpL sharpLD)
open MomentMatching (Rule Env XiData XiOK D0 fF)
open RoomLocal (ς rounded)
open Rime (B Challenge times conj le)
open Rime.Lemmas.Sampler (ladder)
open JointTest (accepting solving)
open Pingo.Ramp (frac int)

namespace Row
variable (r : Row)
/-- The numbers of a session, as a row of the all-live signer. It gives `B`, `γ = 1 - V₀/V`, the table as a rule `W` and its pass rate `p`. -/
def live : AllLive.Row := ⟨.stock, r.T, r.N, r.V, r.bnd, r.bits, r.hid, r.K, r.m, [], 0, r.tab⟩
/-- The counts `f = T - 1` and `h = N - f`, and the variances as real numbers. -/
def f : ℕ := r.T - 1
def h : ℕ := r.N - r.f
def common : ℝ × ℝ := (r.κ.1, r.κ.2)
def own : ℝ × ℝ := (r.v.1, r.v.2)
/-- Check: the range of a coefficient, and the key check at `D = 2¹⁰`. -/
def Check (x : Pair) : Prop :=
  let a (d : Fin 256) : ℤ := ∑ l, times (part x.1 l) (conj (part x.1 l)) d + 32 * ∑ l, times (part x.2 l) (conj (part x.2 l)) d
  let room : ℤ := 32 * r.bnd ^ 2 * (r.V - V₀) * (2 ^ 10) ^ 2 - 49 * 10 ^ 8 * a 0
  ((∀ j, -2 ^ 15 ≤ x.1 j ∧ x.1 j < 2 ^ 15) ∧ ∀ j, -2 ^ 15 ≤ x.2 j ∧ x.2 j < 2 ^ 15) ∧
  0 ≤ room ∧ 4 * 1250 * 10 ^ 16 * ∑ d : Fin 256 with 1 ≤ d.val ∧ d.val ≤ 127, a d ^ 2 ≤ room ^ 2
/-- Accept, for the nonce `y`, the shift `s = c x`, the pad and a coin of 64 bits. -/
def accept (y s : Pair) (pad : ℤ) (coin : B 8) : Bool :=
  let Z : ℤ := 32 * r.V
  let left := pad * |pad| * r.m ^ 2 * Z * (r.bnd ^ 2 * (2 ^ 10) ^ 2 * Z - 10 ^ 8 * wt s s)
  let gap (j : ℕ) : ℤ := ((j : ℤ) - 10 * r.m) * r.bnd * 2 ^ 10 * Z - r.m * 10 ^ 4 * wt y s
  let cell := card {j ∈ range (20 * r.m + 1) | (2 ^ 31 + 2 ^ 59 + 2 ^ 87 + 2 ^ 115) * (gap j * |gap j|) ≤ left}
  decide (le coin / 2 < r.tab.getD cell 0)
/-- `⟨a, b⟩_Σ`. -/
def inner (a b : Pair) : ℝ := ∑ j, (a.1 j * b.1 j : ℝ) / (32 * r.V) + ∑ j, (a.2 j * b.2 j : ℝ) / r.V
/-- The score of the nonce `y` on the shift `s / D`, with the value `ξ` of a pad of deviation 1. -/
def score (y s : Pair) (ξ : ℝ) : ℝ := (r.inner y s / 2 ^ 10 + √(r.live.B ^ 2 - r.inner s s / (2 ^ 10) ^ 2) * ξ) / r.live.B
/-- The exact distribution of a nonce. -/
def nonce : PMF Pair := gauss₂ √(32 * r.V) √r.V
/-- What the claims on the tests ask of the numbers. -/
def Sized : Prop := V₀ < r.V ∧ 0 < r.bnd ∧ 0 < r.m
end Row

/-- `A` is good: over the nonzero vectors `ξ` of the dual of the kernel of `[A | I]`, the weights `exp(-2 π² ξᵀ Σ' ξ)` sum to at most `2⁻¹¹⁰`, where `Σ'` has the diagonal
`(16 V₀, V₀/2)`. -/
def Good (A : Mat) : Prop :=
  ∑' ξ : {ξ : Vec 5 ℝ × Vec 6 ℝ // ξ ≠ 0 ∧ ∀ z : Pair, Common.image A z = 0 → ∃ n : ℤ, ∑ j, z.1 j * ξ.1 j + ∑ j, z.2 j * ξ.2 j = n},
    ENNReal.ofReal (exp (-2 * π ^ 2 * (16 * V₀ * ∑ j, ξ.1.1 j ^ 2 + V₀ / 2 * ∑ j, ξ.1.2 j ^ 2))) ≤ 1 / 2 ^ 110
/-- **The tests.** A uniform matrix is good but for `2⁻²¹⁹`. A part that passes Check has `‖c x / D‖²_Σ ≤ γ B²` under each challenge that passes the filter. On a uniform coin and a shift with
`‖s / D‖_Σ ≤ B`, Accept returns 1 with the chance `W` at the score that the pad completes, and rounding the pad moves the score by at most `2⁻⁵⁷`. -/
def Tests : Prop := (unif Mat).toOuterMeasure {A | ¬ Good A} ≤ 1 / 2 ^ 219 ∧ ∀ r : Row, r.Sized →
  (∀ x o, r.Check x → Filter (sampleInBall o) → let s := shift (sampleInBall o) x
    r.inner s s / (2 ^ 10) ^ 2 ≤ r.live.γ * r.live.B ^ 2) ∧
  (∀ y s (pad : ℤ), r.inner s s / (2 ^ 10) ^ 2 ≤ r.live.B ^ 2 → (unif _).map (r.accept y s pad) true = .ofReal (r.live.W (r.score y s (pad / ς)))) ∧
  ∀ y s (ξ : ℝ), |r.score y s (round (ς * ξ) / ς) - r.score y s ξ| ≤ 1 / 2 ^ 57
/-- The first part of `y + c x 2⁻¹⁰` modulo `q`: a response without its masks. -/
def bare (c : Challenge) (y x : Pair) : Vec 5 Fq := modq y.1 + scale c fun j => modq x.1 j * (2 ^ 10 : Fq)⁻¹
/-- **Responses.** If parts sum to `D s + o`, their bare responses sum to the first part of `Z + c o 2⁻¹⁰` for `Z = ∑ y + c s`. Over the honest parties `o` is known to the games.
Over all parties `o` is the fraction `φ`, whose term the coordinator subtracts. -/
def Responses : Prop := ∀ (g : ℕ) (c : Challenge) (y x : Fin g → Pair) (s o : Pair), ∑ i, x i = (2 ^ 10 : ℕ) • s + o →
  ∑ i, bare c (y i) (x i) = modq (∑ i, y i + shift c s).1 + bare c 0 o

/-! ## Game 9 -/
/-- What the masked sum of `g` responses asks of the table at the order `α`, for scores known within `2⁻⁵⁷`. -/
structure Figures (r : Row) (g : ℕ) (α : ℝ) where
  (ψ : Rule) (E : Env ψ.ψ (1 / 2 ^ 57)) (X : XiData)
  rule : ψ.ψ = r.live.W
  rate : 0 < r.live.p ∧ r.live.p < 1
  band : D0 r.live.B ψ E ≤ 0.4
  main : sharpL r.live.γ g r.live.B ψ + sharpLD r.live.γ g r.live.B ψ E / 2 ≤ 1
  tails : XiOK g r.live.B ψ E X
/-- The bound `Ξ(g)`, and the cost `f_F` of an accept bit. -/
def Figures.release {r g α} (F : Figures r g α) : ℝ≥0∞ := Xi r.live.γ g εs α r.live.B F.ψ F.E F.X
def Figures.bit {r g α} (F : Figures r g α) : ℝ := fF α (1 / r.live.p) (D0 r.live.B F.ψ F.E) εs
section
variable (r : Row) (A : Mat) (c : Challenge)
/-- A nonce given its image `w`, with its accept bit on the part `x`. -/
def tested (x : Pair) (w : Vec 6 Fq) : PMF (Pair × Bool) := do
  let y ← given r.nonce (Common.image A · = w); let pad ← rounded; let coin ← unif (B 8)
  pure (y, r.accept y (shift c x) pad coin)
/-- `Z = ∑ ȳᵢ + c s`, given the images and that all `g` honest parties accept. -/
def released {g : ℕ} (x : Fin g → Pair) (w : Fin g → Vec 6 Fq) (s : Pair) : PMF Pair :=
  (each g fun i => given (tested r A c (x i) (w i)) (·.2 = true)).map fun y => ∑ i, (y i).1 + shift c s
/-- The Gaussian of covariance `g Σ` around `-c o / D` on the coset of `u`. -/
def target (g : ℕ) (o : Pair) (u : Vec 6 Fq) : PMF Pair :=
  given (Ladder.gaussAt √(g * (32 * r.V)) √(g * r.V) (fun j => -(shift c o).1 j / 2 ^ 10, fun j => -(shift c o).2 j / 2 ^ 10)) (Common.image A · = u)
end
/-- **An accept bit and a release**, for each list of parts that pass Check, whatever distribution they came from. The Rényi sum of a bit against a coin of bias `p` is at most `1 + f_F`. If the parts of
`g ≥ 2` honest parties sum to `D s + o`, for any vector `o`, that of `Z` against the target, which reads `o` and the image of `s`, is at most `1 + Ξ(g)`. `Splits` gives the `o` that the games know. `Ξ(g)` may be infinite, and
only `Tables` bounds it. -/
def Costs : Prop := ∀ (r : Row) (g : ℕ) (α : ℝ) (F : Figures r g α) A o, r.Sized → 2 ≤ α → Good A → Filter (sampleInBall o) → let c := sampleInBall o
  (∀ x w, r.Check x → renyi α ((tested r A c x w).map (·.2)) (MomentMatching.coin (.ofReal r.live.p)) ≤ 1 + .ofReal F.bit) ∧
  ∀ (x : Fin g → Pair) w s o', 2 ≤ g → (∀ i, r.Check (x i)) → ∑ i, x i = (2 ^ 10 : ℕ) • s + o' →
    renyi α (released r A c x w s) (target r A c g o' (∑ i, w i + scale c (Common.image A s))) ≤ 1 + F.release

/-! ## The rows -/
/-- The widths of the key at the eight rows. -/
def widths : ℝ × ℝ := (7.34, 1.503)
namespace Row
variable (r : Row)
/-- `Q_a` and `Λ_s` at `Q_s = 2⁶⁴`. -/
def qa : ℝ := 2 ^ 64 * r.K
def Λs : ℝ := r.N * r.qa * (2820 * 2 ^ (-92.43 : ℝ) + 2 * 2 ^ (-118.1 : ℝ) + 1 / 2 ^ 118) + (r.N + 1) * (2816 * 2 ^ (-92.43 : ℝ) + 2 ^ (-118.1 : ℝ)) +
  2 * 2 ^ 64 * r.N ^ 2 * 1280 * 2 ^ (-105.1 : ℝ)
/-- Factors and powers in the shape of Theorem 1 of `proofs/all-live.md`, with those of `Embeds`, on the sum `x` of the two advantages, for `g` honest parties
and values `ξ` of `Ξ` and `φ` of `f_F`, with 1.03 for `π⁻¹`. -/
def carried (g : ℕ) (ξ φ x : ℝ) : ℝ := let Λ := 2 * 2 ^ 64 * ξ + g * r.qa * φ
  1.03 * exp r.Λs * (exp (Λ / r.α) * (es ^ ((r.N + 2) * r.qa) * ((1 + 1 / 2 ^ 14) * exp (Λemb r.N r.h r.common r.own) * x)) ^ (1 - 1 / r.α : ℝ)) ^ (1 - 1 / 2 ^ 14 : ℝ)
end Row
/-- **The premises on numbers**, at each row: the counts, the ranges of the sampler with its bits, the key at the widths 7.34 and 1.503, `w ≥ 3,409`, `Λ_emb < 2⁻¹⁰¹` and `Λ_s ≤ 0.04`.
The sum under 5,440 says that the sampler's fair bits fit its string, as in `AllLive.Row.Ok`. No claim of this file reads hid. The variances are those of
the shortest split (`Shortest`), rounded up, and a part has the printed share of the variance `1/h` of independent parts. Each table has one entry
of at most `2⁶³` for each cell.
-/
def RowsFit : Prop := rows.length = 8 ∧ ∀ r ∈ rows, let fair (a : ℕ) := (ladder a 1).sum
  r.Sized ∧ r.h + r.f = r.N ∧ r.N < 2 * r.K + 3 ∧ r.bits ∈ [10, 11] ∧ r.K ≤ 2 ^ 16 ∧ 2 ≤ r.α ∧
  (∀ a ∈ [(32 * r.V, r.V), r.κ, r.v, (2 ^ 31, 1)], 1 ≤ a.1 ∧ 1 ≤ a.2 ∧ a.1 ≤ 496 * 4 ^ 12 ∧ a.2 ≤ 496 * 4 ^ 12 ∧ 2289 + 20 * fair a.1 + 24 * fair a.2 ≤ 5440) ∧
  Keeps r.h r.f r.common r.own widths ∧ 3409 ≤ least₂ r.N r.common r.own ∧ Λemb r.N r.h r.common r.own < 1 / 2 ^ 101 ∧ r.Λs ≤ 0.04 ∧
  (∀ a ∈ [(r.κ.1, r.v.1, widths.1), (r.κ.2, r.v.2, widths.2)], (a.1 : ℤ) = ⌈2 ^ 20 * a.2.2 ^ 2 * bestCommon r.h r.f⌉ ∧
    (a.2.1 : ℤ) = ⌈2 ^ 20 * a.2.2 ^ 2 * (bestPart r.h r.f - bestCommon r.h r.f)⌉) ∧ |r.h * bestPart r.h r.f - r.share / 100| ≤ 0.005 ∧
  r.tab.length = 20 * r.m + 2 ∧ ∀ x ∈ r.tab, x ≤ 2 ^ 63
/-- **The tables.** The slope is the printed one, and for each count of honest parties from `h` to `N` the table meets the premises at the printed order, with `Ξ` at most the upper end of the value
printed for `h` and `f_F ≤ 2⁻⁹⁰`. -/
def Tables : Prop := ∀ r ∈ rows, |(log (1 / r.live.p) - r.live.B ^ 2 / 2) / r.live.B - r.slope / 100| ≤ 0.0051 ∧
  ∀ g ∈ Icc r.h r.N, ∃ F : Figures r g r.α, F.release ≤ .ofReal (2 ^ (-(r.xi : ℝ) / 10 + 0.05)) ∧ F.bit ≤ 1 / 2 ^ 90
/-- **Bits lost.** At each count of honest parties, values that bound `Ξ` and `f_F` give at most the printed loss, at an advantage of `2⁻¹²⁸`. The additive terms `ε` are left out, and 1.03 is sampled.
The printed column counts 0.08 for `Λ_s`, so the claim has room and does not check the column from below. -/
def Lost : Prop := ∀ r ∈ rows, ∀ g ∈ Icc r.h r.N, ∃ (F : Figures r g r.α) (ξ φ : ℝ), 0 ≤ ξ ∧ 0 ≤ φ ∧ F.release ≤ .ofReal ξ ∧ F.bit ≤ φ ∧
  r.carried g ξ φ (1 / 2 ^ 128) ≤ 2 ^ (r.lost / 100 : ℝ) / 2 ^ 128

/-! ## A forger that sees the key and the parts of the corrupt parties -/
section
variable (r : Row) (H : Finset (Fin r.N)) (F : (Fin r.N → Pair) × Pair → Common.KeyOnly.Public → P (Bytes × Sig))
/-- A draw is kept if each part passes Check, and `π` is the chance of that. -/
def Row.Kept (x : Fin r.N → Pair) : Prop := ∀ i, r.Check (x i)
def Row.π : ℝ := ((deal r.N r.common r.own).toOuterMeasure {x | r.Kept x}).toReal
/-- The chance that `F` forges under the key of Deal, on exact draws. It gets the parts outside `H`, the whole fraction and all of `t`. It loses if 32 draws fail. -/
def forges : ℝ := Pr do
  let a ← sample (unif (Rho × Mat)); let d ← sample (first (deal r.N r.common r.own) r.Kept 32)
  d.elim (pure False) fun x => accepting F (outside H x, frac (∑ i, x i)) a (Common.image a.2 (int (∑ i, x i)))
/-- The game that draws a seed, shifts by the sum of the known parts and runs `F`. -/
def forger : Reader r.N Bytes fun _ => Out :=
  ⟨(Rho × Mat) × (Fin r.N → Pair), fun A y => (fun s => (((s, A), y), ∑ i, y i)) <$> sample (unif Rho), fun z φ t => accepting F (z.2, φ) z.1 t⟩
end
/-- **Key-only forgery**, at each row and each set `H` of `h` parties that is fixed ahead. The solver of SelfTargetMSIS draws the known values from one draw of its own, and `JointTest.EndsPublished` counts its calls.
No claim bounds `π` from below. The second bound needs no `π` and loses five bits. It counts a failed deal as no win, so under a key that was dealt the factor stays `1/π`. -/
def KeyOnly : Prop := ∀ r ∈ rows, ∀ (H : Finset (Fin r.N)) F, #H = r.h →
  let bound := (1 + 1 / 2 ^ 14) * exp (1 / 2 ^ 101) *
    (Pingo.mlweC (errors widths) (Pingo.Ramp.reading World.rom.env (planted H r.common r.own widths) (forger r F).reduce) +
      World.rom.stmsis65 (solving ((deal r.N r.common r.own).map fun x => (outside H x, frac (∑ i, x i))) F))
  r.π * forges r H F ≤ bound ∧ forges r H F ≤ 32 * bound
/-- **The ten rows of `RoomLocal` on correlated parts**, which serve a verifier that is not that of FIPS 204. Their variances `κ = v₁` and `v = v₂` serve both parts. The six at the width 2.7 meet the premises
of `Embeds` with errors of that deviation. The four at the width 6 meet those of `Lifts` and keep this width, at which the loss of the lift is bounded. -/
def RoomRows : Prop := ((RoomLocal.rows.filter (·.kind = 2)).map (·.width) = List.replicate 6 .narrow ++ List.replicate 4 .wide) ∧ ∀ r ∈ RoomLocal.rows, r.kind = 2 →
  let h := r.N - r.f; let κ : ℝ × ℝ := (r.v₁, r.v₁); let v : ℝ × ℝ := (r.v₂, r.v₂); let ρ := √(2.7 ^ 2 + 1 / 2 ^ 18); let ϱ := √(spread h r.f κ.1 v.1) / 2 ^ 10
  h + r.f = r.N ∧ 2 ≤ h ∧ Positive κ v ∧ ϑ (least₂ r.N κ v) ≤ 1 / 10 ∧ Λemb r.N h κ v < 1 / 2 ^ 101 ∧
    (r.width = .narrow ∧ Keeps h r.f κ v (ρ, ρ) ∨ r.width = .wide ∧ 6 ≤ ϱ ∧ ϱ ≤ 100)
end CorrelatedParts
