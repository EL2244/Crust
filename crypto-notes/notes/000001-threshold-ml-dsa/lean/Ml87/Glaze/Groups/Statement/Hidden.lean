import Ml87.Glaze.Centred.Game.Statement.Continuous
import Ml87.Glaze.Groups.Statement.Line
/-! # Glaze on small groups: what stays hidden, and the end of the reduction

Lemmas H1, H2 and H3 of proofs/glaze-groups.md, with Lemmas 2 and 3 of proofs/glaze-group-keys.md (G2 and G3), and the figures on the key in section 5. `U` is a set of `T - 1` parties, `seen U d` holds all known values,
and `d.hidden U` is `s*`.

**The problem.** MLWE with continuous errors is that of `Centred/Game/Statement/Continuous`: it tells `A x + e` from `u + e` modulo `q` for uniform integer vectors `x` and `u`, so both sides show the fractions of the errors.
Here the deviations are the widths of the class, 0.7 and 0.45 or 1 and 0.663. It is an assumption of its own, and not the instance of ML-DSA-87.

**Beside proofs/glaze-group-keys.md.** The proof of Lemma G3 splits a sample into its integer part and its fraction, rounds from the fraction and adds the
integer part back. The reduction here rounds from the sample itself, which gives the same values.
**Limits.** All draws are exact, also those that Lemmas G2 and G3 leave free, so these claims serve a dealer and not key generation. Also, the reduction reads and draws real numbers exactly, and its work is not counted. It rounds `3840` values for each of up to 1,758 inner copies. -/
noncomputable section
namespace Glaze.Game.Joined
open Common hiding Vec
open Common.KeyOnly Common.Gauss JointTest MeasureTheory ProbabilityTheory Function Classical Real
open Finset hiding image
variable {ρ : Row} (U : PieceSet ρ)

namespace Groups
/-- The inner copies. -/
abbrev Inner := {x : Copy ρ // Disjoint x.set U.1}
/-- The variance `1/∑ V_k⁻¹` on a part of width `w`, with each `V_k` less `e` squared steps. It is `σ*²` at `e = 0` and `σ'²` at `e = 4`. -/
def pooled (w : ℚ) (e : ℝ) : ℝ := (∑ x : Inner U, 1024 / (ρ.steps #x.1.set w - e))⁻¹
/-- The centre of a coefficient of `s*`, from the offsets `o` in steps. -/
def centre (w : ℚ) (o : Copy ρ → ℤ) : ℝ := -pooled U w 0 * ∑ x : Inner U, (32 * o x.1 / ρ.steps #x.1.set w : ℝ)
/-- `ι`, for `ϑ = 2 ∑ exp(-8 π² x²)`, and `Λ_emb`. -/
def iota : ℝ := log ((1 + delta 2) / (1 - delta 2))
def loss (ρ : Row) : ℝ := 256 * 15 * (ρ.inner + 2 * ρ.m) * iota
/-- All masses lie within the factor `e^(±x)`. -/
def Near (x : ℝ) (p p' : PMF ℤ) : Prop := RatioLe (.ofReal (exp x)) p p' ∧ RatioLe (.ofReal (exp x)) p' p

/-! ## The reduction -/
/-- One coefficient. Add a normal value of variance `σ'² - w²` to the sample `b`, draw normal values of the variances `V'_k`, take their weighted mean away, and round each sum to the grid at four squared steps. -/
def rounded (w : ℚ) (b : ℝ) : PMF (Inner U → ℤ) :=
  let V (x : Inner U) : ℝ := (ρ.steps #x.1.set w - 4) / 1024
  mix ((gaussianReal 0 (pooled U w 4 - w ^ 2).toNNReal).prod (Measure.pi fun x => gaussianReal 0 (V x).toNNReal)) fun y =>
    indep fun x => gauss 2 (32 * (b + y.1 + y.2 x - pooled U w 4 * ∑ l, y.2 l / V l))
/-- All coefficients. This is the one reading of the real samples. -/
def reading (b : RealPair) : PMF (Inner U → Pair) := do
  let a ← each _ fun k => rounded U ρ.width.1 (b.1 k); let c ← each _ fun k => rounded U ρ.width.2 (b.2 k)
  pure fun x => (fun k => a k x, fun k => c k x)
/-- From the rounded copies `n`: uniform residues `r`, an integer vector `s` of variance `8 m` around `∑ (n_i - r_i)/m`, and the known values. Those that read no inner copy come from a deal of its own. -/
def opened (n : Inner U → Pair) : PMF (Deal ρ × Pair) := do
  let box := interval (-16 * ρ.m) (32 * ρ.m - 1)
  let r ← indep fun _ : Party ρ => indep₂ (fun _ => box) fun _ => box
  let n' (x : Copy ρ) : Pair := if h : Disjoint x.set U.1 then n ⟨x, h⟩ else 0
  let s ← around (√(8 * ρ.m), √(8 * ρ.m)) √(8 * ρ.m) ((32 * ρ.m : ℝ)⁻¹ • real (∑ i with i ∉ U.1, (n' (.own i) - r i)))
  let d := seen U (← deal ρ)
  pure (⟨fun x => if Disjoint x.set U.1 then n' x - 32 • s else d.copy x, fun i => if i ∈ U.1 then d.noise i else r i - n' (.own i) + 32 • s, d.point⟩, s)
/-- A game gets the known values, the matrix and a vector. -/
abbrev Played (ρ : Row) := Deal ρ → World.rom.Distinguisher (Common.Vec 8 Fq)
/-- **The reduction.** It gives up if `A₀` is singular, and else plants `A = -A₁ A₀⁻¹`. In the image of `s` the secret of the instance cancels. -/
def embed (G : Played ρ) (a : Square × Mat) (n : Inner U → Pair) : P Prop :=
  if Injective a.1.app then do let o ← sample (opened U n); G o.1 (← sample (Common.unif Rho), cancelling a) (image (cancelling a) o.2) else pure False
/-- `Adv_cont` of the reduction, at the variances `ρ₁²` and `ρ₂²`. -/
def advantage (G : Played ρ) : ℝ := |continuousMlwe (ρ.width.1, ρ.width.2) (reading U) (embed U G)|
/-- The law of a deal: a deal that can occur. -/
def Dealt (d : Deal ρ) : Prop := d ∈ (deal ρ).support

/-! ## The claims -/
/-- **Windows.** On a class, a window has `min(z, h)` members of its set, two windows of one set differ, each member lies in `κ_z` of them, and there are `n_in` inner copies. -/
def Windows : Prop := ∀ ρ : Row, ρ.Class → (∀ x : Copy ρ, #x.window = min #x.set ρ.h) ∧ (∀ x y : Copy ρ, x.set = y.set → x.window = y.window → x = y) ∧
  (∀ Z : Finset (Party ρ), #Z ≤ ρ.m → ∀ i ∈ Z, #{x : Copy ρ | x.set = Z ∧ i ∈ x.window} = ρ.fold #Z) ∧ ∀ U : PieceSet ρ, Fintype.card (Inner U) = ρ.inner
/-- **Section 5, on the key.** Each line has a class, and (1) holds at its size. The scale is at most 2,520, the first width at least 0.7, a copy has over 1,800 squared steps, there are 18 to 1,758
inner copies, weights on sets of over three parties are multiples of `2²⁴`, and `Λ_emb` is under `2⁻⁸⁹`. -/
def Classes : Prop := ∀ L ∈ lines, L.Class ∧ L.Balanced L.T' ∧ L.T ≤ L.T' ∧ L.T' ≤ min L.N (2 * L.T - 1) ∧ L.D ≤ 2520 ∧ 0.7 ≤ L.width.1 ∧
  (∀ z ∈ Icc 1 L.m, 1800 < L.steps z L.width.2 ∧ L.steps z L.width.2 ≤ L.steps z L.width.1) ∧ 18 ≤ L.inner ∧ L.inner ≤ 1758 ∧
  (∀ z ∈ Ioc (min L.h 3) L.m, 2 ^ 24 ∣ L.weight L.T' z 1 ∧ ∀ j ∈ Icc 2 z, L.weight L.T' z j = 0) ∧ loss L.toRow ≤ 2⁻¹ ^ 89
/-- **Table 3, the budgets**, to the nearest digit. -/
def Budgets : Prop := ∀ x ∈ [(140, 99861, 99923), (141, 99934, 99941), (142, 99933, 99938), (143, 99930, 99934), (144, 99934, 99941), (145, 99933, 99938), (146, 99930, 99938),
  (147, 99931, 99940), (148, 99861, 99913), (149, 99932, 99934)], ∃ L ∈ lines, L.number = x.1 ∧ round (10 ^ 5 * L.spent L.width.1 4) = x.2.1 ∧ round (10 ^ 5 * L.spent L.width.2 4) = x.2.2
/-- **Lemma G2 (b) and (c), with `p'` for `q` (Lemma H1).** Let (1) hold at the size of `S`, and let `t` members of `S` lie outside `U`. The rest of each is `s*/t` plus a known vector, their scaled shares sum to `D s*₁`
plus a known vector, and the key is `s*` plus a known vector. What a party of `U` holds is known. The scaled shares of all of `S` sum to `D s₁`, and `D` is prime to `p'`. -/
def Splits : Prop := ∀ ρ : Row, ρ.Class → ∀ (U : PieceSet ρ) (S : Finset (Party ρ)) (d : Deal ρ), ρ.T ≤ #S → let o := seen U d
  (ρ.Balanced #S → ∀ i ∈ S \ U.1, (d.heldBy i).rest S i = (ρ.D / #(S \ U.1)) • d.hidden U + (o.heldBy i).rest S i) ∧
  ∑ i ∈ S \ U.1, modp (d.share S i).1 = ρ.D • modp (d.hidden U).1 + ∑ i ∈ S \ U.1, modp (o.share S i).1 ∧
  d.secret = d.hidden U + o.secret ∧ (∀ i ∈ U.1, o.heldBy i = d.heldBy i) ∧
  (Dealt d → ∑ i ∈ S, modp ((d.heldBy i).share S i).1 = ρ.D • modp d.secret.1) ∧ ρ.D.Coprime 1048573
/-- **Lemma G2 (a).** Given the known values, the coefficients of `s*` are independent, and each lies within `e^(±(m - 1) ι)` of the discrete Gaussian of variance `σ*² ≥ ρ²` around a known centre. -/
def Hides : Prop := ∀ ρ : Row, ρ.Class → ∀ U : PieceSet ρ, (∀ w ∈ [ρ.width.1, ρ.width.2], (w : ℝ) ^ 2 ≤ pooled U w 4 ∧ pooled U w 4 ≤ pooled U w 0) ∧
  ∃ (p₁ : Deal ρ → Fin (7 * 256) → PMF ℤ) (p₂ : Deal ρ → Fin (8 * 256) → PMF ℤ),
    (deal ρ).map (fun d => (seen U d, d.hidden U)) = (do let o ← (deal ρ).map (seen U); pure (o, ← indep₂ (p₁ o) (p₂ o))) ∧ ∀ o,
      (∀ k, Near ((ρ.m - 1) * iota) (p₁ o k) (gauss √(pooled U ρ.width.1 0) (centre U ρ.width.1 fun x => (o.copy x).1 k))) ∧
      ∀ k, Near ((ρ.m - 1) * iota) (p₂ o k) (gauss √(pooled U ρ.width.2 0) (centre U ρ.width.2 fun x => (o.copy x).2 k))
/-- **Lemma H2.** No mass of a discrete Gaussian of deviation 0.7 or more passes 0.570. A guess of `t₁` from the matrix and the known values is right with chance at most `2⁻⁵⁶⁸` for exact draws, and at most `2⁻⁵⁶⁷`
for a deal whose divergence of order `2¹⁴` is at most `2⁻⁵⁰`. This counts all draws of a deal, where the `2^-71.5` of proofs/glaze-groups.md counts the inner copies and `m` noises alone. The premise is for samplers on uniform words: a deal from 64 bytes under a fixed hash misses it (`Witness/Seeded`), and the guess calls no oracle. -/
def Guess : Prop := (∀ σ ≥ 0.7, ∀ u x, gauss σ u x ≤ .ofReal 0.570) ∧ ∀ ρ ∈ keys, ∀ (U : PieceSet ρ) (g : Mat → Deal ρ → Common.Vec 8 (Fin 1024)),
  let right (δ : PMF (Deal ρ)) := mean (Common.unif Mat) fun A => δ.toOuterMeasure {d | high (image A d.secret) = g A (seen U d)}
  right (deal ρ) ≤ 2⁻¹ ^ 568 ∧ ∀ δ, renyi 16384 δ (deal ρ) ≤ .ofReal (exp (16383 * 2 ^ (-50 : ℝ))) → right δ ≤ 2⁻¹ ^ 567
/-- **Lemma H3.** A game on the known values and `t* = A s*₁ + s*₂` wins with chance at most `(1 + 2⁻¹⁴) e^Λ` times the sum of `Adv_cont` and its chance on a uniform vector. The mixtures have the masses
of `Mixes`, and the reduction makes the calls of the game. -/
def Embeds : Prop := ∀ ρ : Row, ρ.Class → ∀ (U : PieceSet ρ) (G : Played ρ),
  Pr (do let a ← sample (Common.unif (Rho × Mat)); let d ← sample (deal ρ); G (seen U d) a (image a.2 (d.hidden U))) ≤ (1 + 2⁻¹ ^ 14) * exp (loss ρ) *
    (advantage U G + Pr (do let a ← sample (Common.unif (Rho × Mat)); let d ← sample (deal ρ); G (seen U d) a (← sample (Common.unif _)))) ∧
  (∀ n, Measurable (reading U · n)) ∧ ∀ m, (∀ o a t, Law.Calls (fun _ => true) (G o a t) m) → ∀ a n, Law.Calls (fun _ => true) (embed U G a n) m
end Groups

/-- The advantages at the end, for the key-only forger `B`: MLWE with continuous errors at the widths of the class, and SelfTargetMSIS of ML-DSA-87, whose solver draws the known values itself. -/
def hardness (B : Deal ρ → Public → P (Bytes × Sig)) : ℝ := (1 + 2⁻¹ ^ 14) * exp (Groups.loss ρ) *
  (Groups.advantage U (fun o a t => accepting B o a (t + image a.2 o.secret)) + World.rom.stmsis87 (solving ((deal ρ).map (seen U)) B))
/-- **The end.** Key-only forgery beside all known values is at most these advantages. -/
def Ends : Prop := ∀ ρ ∈ keys, ∀ (U : PieceSet ρ) B, keyOnly (shownDeal U) B ≤ hardness U B

end Glaze.Game.Joined
