import Nunatak.Band.Proof.SignerSeen
import Nunatak.Band.Proof.Squares
import Nunatak.Band.Proof.Mean.Defs
import Nunatak.Band.Proof.Mean.Signer
import Nunatak.Band.Proof.Mean.Caps
import Nunatak.Band.Statement.Online
import Common.Regularity.Proof.Mean
/-! # The bound on a signer's opened attempts

Against a test of the view that is zero on stopped views, the density less one of the ideal run is the Fourier sum without
the frequency 0 over the classes of the refined view. Frequencies in few slots take the bound by moduli, and each range of
larger slot counts the bound by squares with its weights; the rates of the run give the envelopes. -/
noncomputable section
set_option maxRecDepth 100000
set_option linter.constructorNameAsVariable false
namespace Nunatak.Band
open Classical Finset Function Common Common.Regularity Common.Regularity.Windows
open Nunatak.Protocol (Signer pieceOf ModPair complete)
open scoped BigOperators

/-- The weights on the three types of a coefficient of the nonce and of the commitment. -/
def aw (w : Env.Weights) : Fin 3 → ℝ := ![1 - w.th, w.th * (1 - w.th3), w.th * w.th3]
def a'w (w : Env.Weights) : Fin 3 → ℝ := ![1 - w.th', w.th' * (1 - w.th3'), w.th' * w.th3']

/-- A Fourier sum over a disjoint union is the sum of the Fourier sums. -/
theorem waveOn_union (A : Mat) {F G : Finset (Vec 6 Fq)} (h : Disjoint F G) (Y : Vec 5 (Finset Fq))
    (W : Vec 6 (Finset Fq)) (b : Vec 6 Fq) : waveOn A (F ∪ G) Y W b = waveOn A F Y W b + waveOn A G Y W b := by
  unfold waveOn; rw [sum_union h]

theorem waveOn_biUnion {ι : Type} (A : Mat) (S : Finset ι) (F : ι → Finset (Vec 6 Fq))
    (h : (S : Set ι).PairwiseDisjoint F) (Y : Vec 5 (Finset Fq)) (W : Vec 6 (Finset Fq)) (b : Vec 6 Fq) :
    waveOn A (S.biUnion F) Y W b = ∑ j ∈ S, waveOn A (F j) Y W b := by
  unfold waveOn; rw [sum_biUnion h]

/-- The gap over a union is at most the sum of the gaps. -/
theorem gap_union_le {Ω Z T : Type} [Fintype Ω] (r : Run Ω Z T) (A : Mat) (F : Finset (Vec 6 Fq)) {ι : Type}
    (S : Finset ι) (G : ι → Finset (Vec 6 Fq)) (hd : Disjoint F (S.biUnion G)) (hp : (S : Set ι).PairwiseDisjoint G)
    (D : Ω → ℝ) : r.gap A (F ∪ S.biUnion G) D ≤ r.gap A F D + ∑ j ∈ S, r.gap A (G j) D := by
  unfold Run.gap
  simp only [waveOn_union A hd, waveOn_biUnion A S G hp, add_mul, sum_mul, expect_add_distrib]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [expect_sum_comm]
  exact norm_sum_le _ _

/-- The nonzero frequencies split into the range of moduli and the ranges of squares. -/
theorem open_split : (univ.erase (0 : Vec 6 Fq)) = freqs 1 68 ∪ univ.biUnion fun j => freqs (Mean.openLo j) (Mean.openHi j) := by
  ext v
  simp only [mem_erase, mem_univ, and_true, mem_union, mem_biUnion, true_and, freqs, mem_filter]
  constructor
  · intro hv
    have h1 : 1 ≤ #(slots v) := (Slots.slots_nonempty hv).card_pos
    have h2 : #(slots v) ≤ 256 := (card_le_univ _).trans (le_of_eq (Fintype.card_fin 256))
    rcases Mean.open_cover _ (mem_Icc.2 ⟨h1, h2⟩) with ⟨h, -⟩ | ⟨h, ⟨j, hj⟩, -⟩
    · exact Or.inl ⟨hv, h1, h⟩
    · exact Or.inr ⟨j, hv, hj⟩
  · rintro (⟨hv, -⟩ | ⟨j, hv, -⟩) <;> exact hv

theorem open_disjoint : Disjoint (freqs 1 68) (univ.biUnion fun j => freqs (Mean.openLo j) (Mean.openHi j)) := by
  rw [disjoint_biUnion_right]
  intro j _
  rw [disjoint_left]
  intro v h1 h2
  simp only [freqs, mem_filter] at h1 h2
  have hs : #(slots v) ∈ Icc 1 256 := mem_Icc.2 ⟨h1.2.1, (card_le_univ _).trans (le_of_eq (Fintype.card_fin 256))⟩
  rcases Mean.open_cover _ hs with ⟨-, h⟩ | ⟨h, -⟩
  · exact h j h2.2
  · omega

theorem open_pairwise : ((univ : Finset (Fin 7)) : Set (Fin 7)).PairwiseDisjoint
    fun j => freqs (Mean.openLo j) (Mean.openHi j) := by
  intro j _ k _ hjk
  simp only [Function.onFun]
  rw [disjoint_left]
  intro v h1 h2
  simp only [freqs, mem_filter, mem_erase] at h1 h2
  have hs : #(slots v) ∈ Icc 1 256 := mem_Icc.2 ⟨(Slots.slots_nonempty h1.1.1).card_pos,
    (card_le_univ _).trans (le_of_eq (Fintype.card_fin 256))⟩
  rcases Mean.open_cover _ hs with ⟨-, h⟩ | ⟨-, -, h⟩
  · exact h j h1.2
  · exact hjk (h j k h1.2 h2.2)


/-- The hypothesis of the bound by squares on the count of patterns. -/
def CapHyp {Ω Z T : Type} [Fintype Ω] (r : Run Ω Z T) (D : Ω → ℝ) (a a' : T → ℝ) (C : ℝ) : Prop :=
  ∀ z, (𝔼 ω ∈ univ.filter (r.z · = z), if D ω = 0 then 0 else 1 / ((∏ i, a ((r.pattern ω).1 i)) * ∏ k, a' ((r.pattern ω).2 k))) ≤ C

theorem aw_pos {w : Env.Weights} (hw : w.Ok) (τ : Fin 3) : 0 < aw w τ ∧ 0 < a'w w τ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, -⟩ := hw
  fin_cases τ <;> simp only [aw, a'w] <;> norm_num <;> constructor <;> nlinarith

section Open
variable (H : Bytes → Out) (mu : Bytes) (A : Mat) (s : Pair) (n : Named) (hJ : n.J ≠ 2) (hs : Gyre.Online.Short s)
include hJ hs

/-- **The bound on a signer's opened attempts**, from the rates of the run. -/
theorem openBound
    (R1 : ∀ f : Vec 6 Fq, 𝔼 ω, (∏ k, ‖meanChar ((openRun H mu A s n).W ω k) (-f k)‖) *
      ∏ i, ‖meanChar ((openRun H mu A s n).Y ω i) (adj A f i)‖ ≤ (∏ k, Env.modR (f k)) * ∏ i, Env.modZ (adj A f i))
    (R2 : ∀ w : Env.Weights, w.Ok → ∀ f : Vec 6 Fq, 𝔼 ω, (∏ k, ∑ τ, a'w w τ *
      ‖meanChar ((openRun H mu A s n).shapeW ((openRun H mu A s n).z ω) k τ) (-f k)‖ ^ 2) *
      ∏ i, ∑ τ, aw w τ * ‖meanChar ((openRun H mu A s n).shapeY ((openRun H mu A s n).z ω) i τ) (adj A f i)‖ ^ 2 ≤
        (∏ k, Env.sqR w (f k)) * ∏ i, Env.sqZ w (adj A f i))
    (R3 : ∀ w : Env.Weights, w.Ok → ∀ D : Draw n × Offsets → ℝ, (∀ ω, 190 < members (sBand H mu A s n ω) → D ω = 0) →
      CapHyp (openRun H mu A s n) D (aw w) (a'w w) (Env.capC w))
    (D : Seen → ℝ) (hD1 : ∀ x, |D x| ≤ 1) (hD0 : ∀ x, x.fine = none → D x = 0) :
    |𝔼 ω : Draw n × Offsets, (relDensity A (drawY n ω.1) (drawW A n ω.1) - 1) *
      D (flatSeen H mu A (image A s) n (sView H mu A s n ω) ω.2)| ≤ Mean.etaOpen A := by
  set D' : Draw n × Offsets → ℝ := fun ω => D (flatSeen H mu A (image A s) n (sView H mu A s n ω) ω.2) with hD'
  have hD'1 : ∀ ω, |D' ω| ≤ 1 := fun ω => hD1 _
  have hD'0 : ∀ ω, 190 < members (sBand H mu A s n ω) → D' ω = 0 := fun ω h => by
    refine hD0 _ ?_
    rw [flatSeen_eq hJ]
    simp only [if_neg (not_le.2 h)]
  have hY : ∀ ω i, ((openRun H mu A s n).Y ω i).Nonempty := fun ω i => by
    rw [openY_eq]
    exact ⟨_, natCast_mem_span (hidZ_lt H mu A s n ω i)⟩
  have hW : ∀ ω k, ((openRun H mu A s n).W ω k).Nonempty := fun ω k => by
    rw [openW_eq]
    exact ⟨_, natCast_mem_span (hidR_lt H mu A s n ω k)⟩
  have wave := class_wave (openClassed hJ hs) A hY hW D' fun ω ω' h => by
    simp only [hD']; rw [seen_congr hJ h]
  have hgap : |𝔼 ω : Draw n × Offsets, (relDensity A (drawY n ω.1) (drawW A n ω.1) - 1) * D' ω| =
      (openRun H mu A s n).gap A (univ.erase 0) D' := by
    unfold Run.gap
    rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_expect]
    simp only [Fintype.expect_eq_sum_div_card]
    push_cast
    rw [wave]
    rfl
  rw [hD'] at hgap
  rw [hgap, open_split]
  refine (gap_union_le _ A _ _ _ open_disjoint open_pairwise D').trans ?_
  unfold Mean.etaOpen
  refine add_le_add ?_ (sum_le_sum fun j _ => ?_)
  · refine (moduli _ _ _ (openRun H mu A s n) A (freqs 1 68) D' hD'1).trans ?_
    unfold Windows.part
    exact sum_le_sum fun f _ => R1 f
  · have hw := Mean.openW_ok j
    refine (squares _ _ _ (openRun H mu A s n) A _ D' (aw (Mean.openW j)) (a'w (Mean.openW j))
      (Env.capC (Mean.openW j)) (openFlat H mu A s n hJ hs) hD'1 (aw_pos hw)
      (R3 _ hw D' hD'0)).trans ?_
    refine Real.sqrt_le_sqrt ?_
    have hC : 0 ≤ Env.capC (Mean.openW j) := by
      refine le_trans (expect_nonneg fun ω _ => ?_) (R3 _ hw D' hD'0 ((openRun H mu A s n).z (Classical.arbitrary _)))
      split_ifs
      · exact le_rfl
      · have h1 := fun τ => (aw_pos hw τ).1
        have h2 := fun τ => (aw_pos hw τ).2
        exact (one_div_pos.2 (mul_pos (prod_pos fun i _ => h1 _) (prod_pos fun k _ => h2 _))).le
    refine mul_le_mul_of_nonneg_left ?_ hC
    rw [expect_sum_comm]
    unfold Windows.part
    exact sum_le_sum fun f _ => R2 _ hw f

end Open

/-- The rates of the run of a signer's opened attempts, for every hash, key, named values and message. -/
def OpenRates : Prop := ∀ (H : Bytes → Out) (mu : Bytes) (A : Mat) (s : Pair) (n : Named), n.J ≠ 2 →
    Gyre.Online.Short s →
  (∀ f : Vec 6 Fq, 𝔼 ω, (∏ k, ‖meanChar ((openRun H mu A s n).W ω k) (-f k)‖) *
      ∏ i, ‖meanChar ((openRun H mu A s n).Y ω i) (adj A f i)‖ ≤ (∏ k, Env.modR (f k)) * ∏ i, Env.modZ (adj A f i)) ∧
  (∀ w : Env.Weights, w.Ok → ∀ f : Vec 6 Fq, 𝔼 ω, (∏ k, ∑ τ, a'w w τ *
      ‖meanChar ((openRun H mu A s n).shapeW ((openRun H mu A s n).z ω) k τ) (-f k)‖ ^ 2) *
      ∏ i, ∑ τ, aw w τ * ‖meanChar ((openRun H mu A s n).shapeY ((openRun H mu A s n).z ω) i τ) (adj A f i)‖ ^ 2 ≤
        (∏ k, Env.sqR w (f k)) * ∏ i, Env.sqZ w (adj A f i)) ∧
  (∀ w : Env.Weights, w.Ok → ∀ D : Draw n × Offsets → ℝ, (∀ ω, 190 < members (sBand H mu A s n ω) → D ω = 0) →
      CapHyp (openRun H mu A s n) D (aw w) (a'w w) (Env.capC w))

/-- The bound on a signer's stopped attempts, for every hash, key, named values and message. -/
def StopBound : Prop := ∀ (H : Bytes → Out) (mu : Bytes) (A : Mat) (s : Pair) (n : Named), n.J ≠ 2 →
    Gyre.Online.Short s → ∀ D : Seen → ℝ, (∀ x, |D x| ≤ 1) → (∀ x, x.fine ≠ none → D x = 0) →
  |𝔼 ω : Draw n × Offsets, (relDensity A (drawY n ω.1) (drawW A n ω.1) - 1) *
      D (flatSeen H mu A (image A s) n (sView H mu A s n ω) ω.2)| ≤ 2 * Mean.etaStop A + 2 * Env.tailS Mean.tailLa

/-- The bound on a signer's distance for a matrix. -/
def etaSigner (A : Mat) : ℝ := Mean.etaOpen A + 2 * Mean.etaStop A + 2 * Env.tailS Mean.tailLa

theorem etaSigner_nonneg (A : Mat) : 0 ≤ etaSigner A := by
  have h1 := Nunatak.Band.Mean.meanOpen.1 A
  have h2 := Nunatak.Band.Mean.meanStop.1 A
  have h3 : 0 ≤ Env.tailS Mean.tailLa := by
    unfold Env.tailS Mean.tailLa
    have : (0 : ℝ) ≤ Env.crossR := by unfold Env.crossR; positivity
    positivity
  unfold etaSigner
  linarith

/-- **A signer's distance for one matrix**, from the rates and the stopped bound. -/
theorem gapAt_le (hO : OpenRates) (hS : StopBound) (A : Mat) (H : Bytes → Out) (s : Pair) (hs : Gyre.Online.Short s)
    (n : Named) (hJ : n.J ≠ 2) (mu : Bytes) : gapAt A H s n mu ≤ etaSigner A := by
  obtain ⟨R1, R2, R3⟩ := hO H mu A s n hJ hs
  refine ciSup_le fun E => ?_
  rw [surplus_signer H mu A s n hJ E]
  let D1 : Seen → ℝ := fun x => if x.fine ≠ none then (ind (x ∈ E)).toReal else 0
  let D2 : Seen → ℝ := fun x => if x.fine ≠ none then 0 else (ind (x ∈ E)).toReal
  have hind : ∀ x, (ind (x ∈ E)).toReal ≤ 1 := fun x => by unfold ind; split_ifs <;> simp
  have hind0 : ∀ x, 0 ≤ (ind (x ∈ E)).toReal := fun x => ENNReal.toReal_nonneg
  have split : ∀ x, (ind (x ∈ E)).toReal = D1 x + D2 x := fun x => by
    simp only [D1, D2]; split_ifs <;> ring
  have hD1a : ∀ x, |D1 x| ≤ 1 := fun x => by
    simp only [D1]; split_ifs
    · rw [abs_of_nonneg (hind0 x)]; exact hind x
    · simp
  have hD2a : ∀ x, |D2 x| ≤ 1 := fun x => by
    simp only [D2]; split_ifs
    · simp
    · rw [abs_of_nonneg (hind0 x)]; exact hind x
  have o := openBound H mu A s n hJ hs R1 R2 R3 D1 hD1a fun x hx => by simp only [D1, hx, ne_eq, not_true, if_false]
  have t := hS H mu A s n hJ hs D2 hD2a fun x hx => by simp only [D2, if_pos hx]
  have e : 𝔼 ω : Draw n × Offsets, (relDensity A (drawY n ω.1) (drawW A n ω.1) - 1) *
      (ind (flatSeen H mu A (image A s) n (idealView H mu A s n ω.1) ω.2 ∈ E)).toReal =
      (𝔼 ω : Draw n × Offsets, (relDensity A (drawY n ω.1) (drawW A n ω.1) - 1) *
        D1 (flatSeen H mu A (image A s) n (sView H mu A s n ω) ω.2)) +
      𝔼 ω : Draw n × Offsets, (relDensity A (drawY n ω.1) (drawW A n ω.1) - 1) *
        D2 (flatSeen H mu A (image A s) n (sView H mu A s n ω) ω.2) := by
    rw [← expect_add_distrib]
    refine expect_congr rfl fun ω _ => ?_
    rw [show idealView H mu A s n ω.1 = sView H mu A s n ω from rfl, split, mul_add]
  rw [e]
  refine (abs_add_le _ _).trans ?_
  unfold etaSigner
  linarith

/-- **A signer's view**, from the rates of the opened run and the bound on stopped attempts. -/
theorem smallSigner_of (hO : OpenRates) (hS : StopBound) : SmallSigner := by
  have h1 : ∀ A, signerGap A ≤ etaSigner A := fun A =>
    Real.iSup_le (fun p => gapAt_le hO hS A p.1 p.2.1.1 p.2.1.2 p.2.2.1.1 p.2.2.1.2 p.2.2.2) (etaSigner_nonneg A)
  refine (expect_le_expect fun A _ => h1 A).trans ?_
  unfold etaSigner
  rw [expect_add_distrib, expect_add_distrib, ← mul_expect, Fintype.expect_const]
  have a := Nunatak.Band.Mean.meanOpen.2
  have b := Nunatak.Band.Mean.meanStop.2
  have c := Nunatak.Band.Mean.tailSmall.2
  have : (1 : ℝ) / 2 ^ 210 * 5 ≤ 1 / 2 ^ 200 := by norm_num
  nlinarith

end Nunatak.Band
