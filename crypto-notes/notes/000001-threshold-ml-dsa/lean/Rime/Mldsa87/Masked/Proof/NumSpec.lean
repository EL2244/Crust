import Rime.Mldsa87.Masked.Proof.Box.ManySpec
import Rime.Mldsa87.Masked.Proof.Figures.Spec
import Rime.Mldsa87.Model.FewerAttempts
/-! # The masked form at ML-DSA-87: the figures of the box of attempts as numbers

The numbers hold for at most 2^64 sessions under a key, a cap of 480 tries for an attempt, and two Rényi orders for
each row. Numbers bounds the figures, and Plain states the bound on the box of attempts with these numbers. passRate
stays a term. A row with fewer attempts takes the numbers of its listed row. No control tests the numbers. -/
open Common Rime.Mldsa87.MaskedForm.Constants
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Num
open Finset Shared.Games Rime.Mldsa87.MaskedForm.Core
/-- The two orders: 1,024 and 4,096 for stock pieces, and 64 and 128 for Gaussian pieces. -/
def order (ρ : Row) (high : Bool) : ℕ := if ρ.dist = .uniform then (if high then 4096 else 1024) else if high then 128 else 64
/-- The entry of a pair for the order. -/
def pick (high : Bool) (x : ℕ × ℕ) : ℕ := if high then x.2 else x.1
/-- For each number of corrupt parties from 0 on, 100 times a bound on lam at the two orders, and 1,000 times a bound on M
/ (M - 1). -/
structure Entry where (lam : List (ℕ × ℕ)) (flip : ℕ)
/-- The entries, in the order of rows. -/
def table : List Entry := [
  ⟨[(2811, 10036), (1653, 5900)], 6687⟩,
  ⟨[(4413, 15481), (4413, 15481)], 5905⟩,
  ⟨[(4564, 15806), (4564, 15806)], 5436⟩,
  ⟨[(4515, 15532), (4515, 15532)], 5078⟩,
  ⟨[(4732, 16158), (4732, 16158)], 4798⟩,
  ⟨[(4776, 16190), (4776, 16190)], 4547⟩,
  ⟨[(2998, 10110), (2998, 10110)], 4336⟩,
  ⟨[(2773, 9736), (2247, 7887), (1365, 4792)], 5649⟩,
  ⟨[(4694, 16023), (4694, 16023), (3995, 13635)], 4616⟩,
  ⟨[(3235, 10780), (3235, 10780), (3235, 10780)], 3986⟩,
  ⟨[(3302, 10808), (3302, 10808), (3302, 10808)], 3515⟩,
  ⟨[(3340, 10740), (3340, 10740), (3340, 10740)], 3167⟩,
  ⟨[(3505, 11084), (3575, 11305), (3575, 11305)], 2889⟩,
  ⟨[(2861, 9916), (2676, 9277), (2226, 7716), (1389, 4813)], 5038⟩,
  ⟨[(3222, 10704), (3261, 10834), (3261, 10834), (2932, 9742)], 3865⟩,
  ⟨[(3216, 10340), (3528, 11347), (3528, 11347), (3528, 11347)], 3160⟩,
  ⟨[(3020, 9418), (3614, 11271), (3847, 11997), (3847, 11997)], 2678⟩,
  ⟨[(2731, 8275), (3593, 10886), (4201, 12727), (4201, 12727)], 2327⟩,
  ⟨[(2892, 9929), (2954, 10143), (2827, 9705), (2405, 8256), (1535, 5269)], 4620⟩,
  ⟨[(2815, 9148), (3210, 10432), (3432, 11154), (3432, 11154), (3262, 10602)], 3350⟩,
  ⟨[(2293, 7178), (2956, 9253), (3569, 11173), (3834, 12004), (3834, 12004)], 2638⟩,
  ⟨[(1675, 5004), (2503, 7476), (3506, 10473), (4363, 13034), (4363, 13034)], 2153⟩,
  ⟨[(2619, 8905), (2843, 9669), (2963, 10078), (2896, 9850), (2516, 8555), (1639, 5573)], 4301⟩,
  ⟨[(2109, 6757), (2639, 8456), (3171, 10159), (3571, 11442), (3576, 11458), (3576, 11458)], 2993⟩,
  ⟨[(1156, 3510), (1726, 5241), (2472, 7508), (3322, 10088), (3966, 12045), (3966, 12045)], 2264⟩,
  ⟨[(2206, 7445), (2510, 8470), (2777, 9373), (2951, 9958), (2940, 9921), (2602, 8782), (1728, 5831)], 4049⟩,
  ⟨[(1330, 4178), (1809, 5681), (2391, 7509), (3035, 9531), (3610, 11337), (3819, 11994), (3819, 11994)], 2706⟩,
  ⟨[(1805, 6058), (2134, 7165), (2473, 8303), (2785, 9351), (3012, 10112), (3054, 10255), (2752, 9238), (1860, 6244)], 3844⟩,
  ⟨[(34819, 160396), (24506, 112884)], 3453⟩,
  ⟨[(35340, 160865), (35340, 160865)], 3154⟩,
  ⟨[(35286, 159099), (35286, 159099)], 2925⟩,
  ⟨[(36321, 162554), (36321, 162554)], 2754⟩,
  ⟨[(35691, 161221), (35811, 161755), (26938, 121672)], 2982⟩,
  ⟨[(33432, 148151), (36761, 162900), (36761, 162892)], 2543⟩,
  ⟨[(30548, 133483), (37003, 161685), (37003, 161685)], 2224⟩,
  ⟨[(28685, 128113), (34186, 152669), (36240, 161830), (28790, 128558)], 2697⟩,
  ⟨[(21186, 92370), (29373, 128063), (36182, 157744), (36182, 157739)], 2180⟩,
  ⟨[(19520, 86426), (26057, 115355), (32612, 144363), (36280, 160591), (30271, 133991)], 2496⟩,
  ⟨[(15475, 71287), (10892, 50171)], 3453⟩,
  ⟨[(17670, 80433), (17670, 80433)], 3154⟩,
  ⟨[(16039, 72318), (16039, 72318)], 2925⟩,
  ⟨[(15134, 67731), (15134, 67731)], 2754⟩,
  ⟨[(13880, 62697), (13927, 62905), (10476, 47317)], 2982⟩,
  ⟨[(13373, 59261), (14705, 65160), (14705, 65157)], 2543⟩,
  ⟨[(12220, 53393), (14801, 64674), (14801, 64674)], 2224⟩,
  ⟨[(11323, 50571), (13495, 60264), (14305, 63881), (11365, 50747)], 2697⟩,
  ⟨[(7806, 34031), (10822, 47181), (13331, 58117), (13331, 58115)], 2180⟩,
  ⟨[(7264, 32159), (9696, 42923), (12135, 53717), (13500, 59755), (11264, 49857)], 2496⟩]
/-- Three factors over the attempts of the frame are at most 1 + 2^-19, 1 + 2^-35 and 1 + 2^-34. The third is for m honest
signers. -/
def Near1 (F : Core.Frame) (φ : Figures) (m : ℕ) : Prop :=
  loopFactor F φ ^ F.na ≤ 1 + 1 / 2 ^ 19 ∧ φ.e ^ (2 * F.na) ≤ 1 + 1 / 2 ^ 35 ∧ φ.e ^ (m * F.na) ≤ 1 + 1 / 2 ^ 34
/-- The bound on the ideal box, from the advantage x in MLWE and the bound U at the end of the chain. -/
def ending (flip : ℕ) (x U : ℝ) (weak : Bool) : ℝ := (1 + 1 / 2 ^ 19) *
  (x + 1 / 2 ^ 249 + if weak then U else (1 + 1 / 2 ^ 35) * (flip / 1000 * ((1 + 1 / 2 ^ 19) * U) + 1 / 2 ^ 437))
/-- The bound on the box of attempts, where P is the rate at which a piece is kept, k / 94,000 bounds lamS (the term of
the samplers of nonces and of the hidden piece), Λ / 100 bounds lam, a is the order, X bounds the game after the step
to ideal rejection and m counts attempts. -/
def plain (P : ℝ) (k Λ a : ℕ) (X : ℝ) (v : Gains) (m : ℕ) : ℝ := let ε := ec * cell
  1 / P * (1 / 2 ^ 249 + Real.exp (k / 94000) * ((√(Real.exp (Λ / 100 / a) * X ^ (1 - 1 / a : ℝ) + v.freshE 1 (8 * m + 8) m ε)
    + v.freshX 1 (8 * m + 8) m ε) ^ 2) ^ (1 - 1 / 16384 : ℝ))
/-- The gain freshX is not negative at the values that the bound reads. -/
def Fresh (v : Gains) (m : ℕ) : Prop := 0 ≤ v.freshX 1 (8 * m + 8) m (ec * cell)

/-- Each listed row, with its own K or fewer attempts, beside its entry. -/
def entries : List (Row × Entry) := (rows.zip table).flatMap fun x => x.1.fewer.map (·, x.2)
/-- A claim at each row of the list, each world with at most 2^64 sessions under a key and fewer than T corrupt parties,
and both orders. -/
def Each (l : List (Row × Entry)) (P : ∀ (ρ : Row) (_ : World ρ.n) (_ : Figures) (_top : ℝ) (_a _Λ _flip : ℕ), Prop) : Prop :=
  table.length = rows.length ∧ ∀ x ∈ l, x.2.lam.length = x.1.t ∧ ∀ (W : World x.1.n) high, W.qS ≤ 2 ^ 64 →
    ∀ y ∈ x.2.lam[#W.C]?, P x.1 W (Numbers.figMasked x.1 (order x.1 high))
      (fR (ofRow x.1) (order x.1 high) (ofRow x.1).bmax) (order x.1 high) (pick high y) x.2.flip
/-- The figures lam, lamS and M / (M - 1) and the factors of Near1 are at most their numbers. -/
def Numbers : Prop := Each entries fun ρ W φ top _ Λ flip => let F := Many.frame ρ W 480
  Many.lam ρ W φ (ec - 1) top ≤ Λ / 100 ∧
  Many.lamS ρ W φ ≤ (Many.most ρ W * ρ.K + 1 : ℕ) / 94000 ∧ F.least / (F.least - 1) ≤ flip / 1000 ∧ Near1 F φ (Many.most ρ W)
/-- Under Fresh, the bound on the box of attempts is at most its form with numbers. -/
def Plain : Prop := Each entries fun ρ W φ top a Λ flip => let F := Many.frame ρ W 480
  ∀ (C' : PieceSet (Masked.setting ρ W)) v B weak, Fresh v F.na → let D := (Many.toIdeal C').run B
  Many.bound C' φ (ec - 1) top 480 v B weak ≤ plain (passRate (Masked.setting ρ W)) (Many.most ρ W * ρ.K + 1) Λ a
    ((1 + 1 / 2 ^ 34) * ending flip (mlweAt ρ.dist.exact ((Core.toKey F (.claim weak)).run D)) (unsetBound F φ v D) weak) v F.na
/-- The claims together. -/
def Claims : Prop := Numbers ∧ Plain
end Rime.Mldsa87.MaskedForm.Num
