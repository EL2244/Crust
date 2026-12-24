import Nunatak.Band.Proof.SignerOpen
import Nunatak.Band.Proof.SignerRatesDir
import Nunatak.Band.Proof.SignerRatesCount
/-! # The rates of a signer's opened run

The lengths read only the sent value of the hidden part, which is uniform over the ideal run, and its coefficients are
independent; so the mean of a product of their functions is the product of their means (the bound by squares). The types
read the band, which on each coefficient reads that coefficient of `ψ` or `ψ'` shifted by what the rest fixes; so given the
rest, each coefficient joins the band for at most the counted values (the bound by moduli, and the cap). -/
noncomputable section
set_option maxRecDepth 100000
namespace Nunatak.Band
open Classical Finset Function Common Common.Regularity Common.Regularity.Windows
open Nunatak.Protocol (Signer pieceOf ModPair complete)
open scoped BigOperators

theorem expect_pi_prod {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] (g : ι → α → ℝ) :
    𝔼 y : ι → α, ∏ i, g i (y i) = ∏ i, 𝔼 a, g i a := by
  simp only [Fintype.expect_eq_sum_div_card, Fintype.card_fun, ← Fintype.prod_sum, prod_div_distrib, Nat.cast_pow,
    prod_const, card_univ]

theorem expect_pair_prod (g : Fin (5 * 256) → Fq → ℝ) (g' : Fin (6 * 256) → Fq → ℝ) :
    𝔼 v : ModPair, (∏ i, g i (v.1 i)) * ∏ k, g' k (v.2 k) = (∏ i, 𝔼 a, g i a) * ∏ k, 𝔼 a, g' k a := by
  rw [← univ_product_univ, expect_product, ← expect_pi_prod g, ← expect_pi_prod g', expect_mul_expect]

theorem expect_coord {ι M : Type} [Fintype ι] [DecidableEq ι] [Fintype M] [Nonempty M] (j : ι) (F : M → ℝ) :
    𝔼 ζ : ι → M, F (ζ j) = 𝔼 x, F x := by
  have e : ∀ ζ : ι → M, F (ζ j) = ∏ i, (if i = j then F else fun _ => (1 : ℝ)) (ζ i) := by
    intro ζ
    rw [Finset.prod_eq_single j (fun b _ hb => by simp [hb]) (fun h => absurd (mem_univ j) h), if_pos rfl]
  simp only [e, expect_pi_prod]
  rw [Finset.prod_eq_single j (fun b _ hb => by simp [hb]) (fun h => absurd (mem_univ j) h), if_pos rfl]

theorem expect_shift_coord {ι M : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup M] [Fintype M] (j : ι) (a : M)
    (F : M → ℝ) : 𝔼 ζ : ι → M, F (a + ζ j) = 𝔼 ζ : ι → M, F (ζ j) := by
  simp only [Fintype.expect_eq_sum_div_card, sum_shift_coord j a F]

section Rates
variable (H : Bytes → Out) (mu : Bytes) (A : Mat) (s : Pair) (n : Named) (hJ : n.J ≠ 2) (hs : Gyre.Online.Short s)
include hJ hs

/-- The sent value of the hidden part is uniform over the ideal run. -/
theorem expect_sent (G : ModPair → ℝ) : 𝔼 ω : Draw n × Offsets, G (sSent H mu A s n ω (jS n)) = 𝔼 x : ModPair, G x := by
  rw [expect_prod]
  have e : ∀ p : Draw n, 𝔼 ζ : Offsets, G (sSent H mu A s n (p, ζ) (jS n)) = 𝔼 x : ModPair, G x := fun p => by
    simp only [sSent_jS H mu A s n hJ hs]
    rw [expect_shift_coord (jS n) _ G, expect_coord (jS n) G]
  simp only [e, Fintype.expect_const]

/-- **The bound by squares reads only the lengths.** -/
theorem openR2 (w : Env.Weights) (hw : w.Ok) (f : Vec 6 Fq) :
    𝔼 ω, (∏ k, ∑ τ, a'w w τ * ‖meanChar ((openRun H mu A s n).shapeW ((openRun H mu A s n).z ω) k τ) (-f k)‖ ^ 2) *
      ∏ i, ∑ τ, aw w τ * ‖meanChar ((openRun H mu A s n).shapeY ((openRun H mu A s n).z ω) i τ) (adj A f i)‖ ^ 2 ≤
        (∏ k, Env.sqR w (f k)) * ∏ i, Env.sqZ w (adj A f i) := by
  let G : ModPair → ℝ := fun x => (∏ k, ∑ τ, a'w w τ * ‖meanChar (shapeOf (lR0 (x.2 k), lR1 (x.2 k)) τ) (-f k)‖ ^ 2) *
    ∏ i, ∑ τ, aw w τ * ‖meanChar (shapeOf (lZ0 (x.1 i), lZ1 (x.1 i)) τ) (adj A f i)‖ ^ 2
  have e1 : ∀ ω : Draw n × Offsets, (∏ k, ∑ τ, a'w w τ *
      ‖meanChar ((openRun H mu A s n).shapeW ((openRun H mu A s n).z ω) k τ) (-f k)‖ ^ 2) *
      ∏ i, ∑ τ, aw w τ * ‖meanChar ((openRun H mu A s n).shapeY ((openRun H mu A s n).z ω) i τ) (adj A f i)‖ ^ 2 =
      G (sSent H mu A s n ω (jS n)) := fun ω => rfl
  simp only [e1]
  rw [expect_sent H mu A s n hJ hs G]
  have eG : ∀ x : ModPair, G x = (∏ i, (fun i a => ∑ τ, aw w τ *
      ‖meanChar (shapeOf (lZ0 a, lZ1 a) τ) (adj A f i)‖ ^ 2) i (x.1 i)) *
      ∏ k, (fun k a => ∑ τ, a'w w τ * ‖meanChar (shapeOf (lR0 a, lR1 a) τ) (-f k)‖ ^ 2) k (x.2 k) := fun x => by
    simp only [G]; ring
  simp only [eG]
  have key := expect_pair_prod (fun i a => ∑ τ, aw w τ * ‖meanChar (shapeOf (lZ0 a, lZ1 a) τ) (adj A f i)‖ ^ 2)
    (fun k a => ∑ τ, a'w w τ * ‖meanChar (shapeOf (lR0 a, lR1 a) τ) (-f k)‖ ^ 2)
  rw [key, mul_comm]
  have nn : ∀ (a0 : Fin 3 → ℝ), (∀ τ, 0 ≤ a0 τ) → ∀ (S : Fq → ℕ × ℕ) (x : Fq),
      0 ≤ 𝔼 a, ∑ τ, a0 τ * ‖meanChar (shapeOf (S a) τ) x‖ ^ 2 := fun a0 h S x =>
    expect_nonneg fun a _ => sum_nonneg fun τ _ => mul_nonneg (h τ) (sq_nonneg _)
  have hp := fun τ => (aw_pos hw τ)
  refine mul_le_mul (prod_le_prod₀ (fun k _ => nn _ (fun τ => (hp τ).2.le) _ _) fun k _ => ?_)
    (prod_le_prod₀ (fun i _ => nn _ (fun τ => (hp τ).1.le) _ _) fun i _ => mean_sqZ w hw _)
    (prod_nonneg fun i _ => nn _ (fun τ => (hp τ).1.le) _ _) (prod_nonneg fun k _ => ?_)
  · rw [← sqR_neg]; exact mean_sqR w hw _
  · have := (nn _ (fun τ => (hp τ).2.le) (fun a => (lR0 a, lR1 a)) (-f k)).trans (mean_sqR w hw (-f k))
    rw [sqR_neg] at this
    exact this


/-! ## Coordinates: the high bits, the other signer's offset, the sent value, and `(ψ, ψ')` -/

end Rates

/-- The other signer. -/
def oS (n : Named) : Signer := if jS n = 0 then 1 else 0

theorem signer_two (n : Named) (j : Signer) : j = jS n ∨ j = oS n := by
  unfold oS
  rcases jS_cases n with h | h <;> rw [h] <;> fin_cases j <;> simp

/-- The coordinates of a point of the ideal run. -/
abbrev Coord := (Vec 6 (ZMod 16) × ModPair × ModPair) × (Vec 5 Fq × Vec 6 Fq)

section Kappa
variable (H : Bytes → Out) (mu : Bytes) (A : Mat) (s : Pair) (n : Named) (hJ : n.J ≠ 2) (hs : Gyre.Online.Short s)

def kappa (ω : Draw n × Offsets) : Coord :=
  (((sView H mu A s n ω).1, ω.2 (oS n), sSent H mu A s n ω (jS n)), ((sView H mu A s n ω).2.2, (sView H mu A s n ω).2.1))

include hJ hs in
theorem kappa_bij : Bijective (kappa H mu A s n) := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun ω ω' h => ?_, ?_⟩
  · simp only [kappa, Prod.mk.injEq] at h
    obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := h
    have hv : sView H mu A s n ω = sView H mu A s n ω' := Prod.ext h1 (Prod.ext h5 h4)
    have hp : ω.1 = ω'.1 := (idealView_bij H mu A s n).1 hv
    have hj : ω.2 (jS n) = ω'.2 (jS n) := by
      have := h3
      rw [sSent_jS H mu A s n hJ hs, sSent_jS H mu A s n hJ hs, hp] at this
      exact add_left_cancel this
    refine Prod.ext hp (funext fun j => ?_)
    rcases signer_two n j with e | e <;> rw [e]
    · exact hj
    · exact h2
  · have hD : Fintype.card (Draw n) = Fintype.card View := Fintype.card_of_bijective (idealView_bij H mu A s n)
    simp only [Fintype.card_prod, hD, Fintype.card_fun, Fintype.card_fin, ZMod.card]
    ring


/-- The challenge, the other signer's sent value, and the sent values, read from the coordinates. -/
def chalA (a : Vec 6 (ZMod 16) × ModPair × ModPair) : Fin 256 → ℤ := Gyre.Online.cOf H mu a.1
def sentA (a : Vec 6 (ZMod 16) × ModPair × ModPair) (j : Signer) : ModPair :=
  if j = jS n then a.2.2 else
    part A n.g (pieceOf (oS n)) (n.X (pieceOf (oS n))) (n.u (pieceOf (oS n))) (chalA H mu a) (n.key (pieceOf (oS n))) + a.2.1

include hJ hs in
theorem sSent_kappa (ω : Draw n × Offsets) (j : Signer) :
    sSent H mu A s n ω j = sentA H mu A n (kappa H mu A s n ω).1 j := by
  unfold sentA
  rcases signer_two n j with e | e
  · rw [if_pos e, e]; rfl
  · have hne : j ≠ jS n := by
      rw [e]; unfold oS; rcases jS_cases n with h | h <;> rw [h] <;> decide
    rw [if_neg hne]
    have hp : pieceOf j ≠ n.J := by
      intro h; apply hne
      have := pieceOf_jS n hJ
      exact Fin.castSucc_injective _ (h.trans this.symm)
    show sParts H mu A s n ω (pieceOf j) + ω.2 j = _
    rw [sParts_known ω _ hp, e]
    rfl

/-- The shift from a coefficient of `ψ` to the start of the test's base there, and of `ψ'`. -/
def cZA (a : Vec 6 (ZMod 16) × ModPair × ModPair) (i : Fin (5 * 256)) : Fq :=
  -(sentA H mu A n a 0).1 i - (sentA H mu A n a 1).1 i
def cRA (a : Vec 6 (ZMod 16) × ModPair × ModPair) (k : Fin (6 * 256)) : Fq :=
  -(sentA H mu A n a 0).2 k - (sentA H mu A n a 1).2 k

include hJ hs in
theorem base_kappa (ω : Draw n × Offsets) :
    (sShared H mu A s n ω).base = ((sView H mu A s n ω).2.2 + fun i => cZA H mu A n (kappa H mu A s n ω).1 i,
      (sView H mu A s n ω).2.1 + fun k => cRA H mu A n (kappa H mu A s n ω).1 k) := by
  have h : (sShared H mu A s n ω).base + sSent H mu A s n ω 0 + sSent H mu A s n ω 1 =
      ((sView H mu A s n ω).2.2, (sView H mu A s n ω).2.1) :=
    (base_add_sent (image A s) (sChal H mu A s n ω) (sParts H mu A s n ω) ω.2 (sView H mu A s n ω).1
      (ditherInt (n.u 2))).trans (sum_parts n A _ _)
  have e : (sShared H mu A s n ω).base = ((sView H mu A s n ω).2.2, (sView H mu A s n ω).2.1) -
      sSent H mu A s n ω 0 - sSent H mu A s n ω 1 := by
    rw [← h]; abel
  rw [e, sSent_kappa H mu A s n hJ hs, sSent_kappa H mu A s n hJ hs]
  refine Prod.ext (funext fun i => ?_) (funext fun k => ?_)
  · simp only [Prod.fst_sub, Pi.sub_apply, Pi.add_apply, cZA]; ring
  · simp only [Prod.snd_sub, Pi.sub_apply, Pi.add_apply, cRA]; ring


/-- The arcs of a coefficient at a value of `ψ` or `ψ'`, given the coordinates. -/
def arcZA (a : Vec 6 (ZMod 16) × ModPair × ModPair) (i : Fin (5 * 256)) (y : Fq) : ℤ × ℤ :=
  arc (y + cZA H mu A n a i) (cellAt 18 ((topOf (sentA H mu A n a 0)).1 i)) (cellAt 18 ((topOf (sentA H mu A n a 1)).1 i))
def arcRA (a : Vec 6 (ZMod 16) × ModPair × ModPair) (k : Fin (6 * 256)) (y : Fq) : ℤ × ℤ :=
  arc (y + cRA H mu A n a k) (cellAt 17 ((topOf (sentA H mu A n a 0)).2 k)) (cellAt 17 ((topOf (sentA H mu A n a 1)).2 k))
/-- The shared values that the hint test reads. -/
def pA (a : Vec 6 (ZMod 16) × ModPair × ModPair) : Shared :=
  ⟨a.1, scale (chalA H mu a) (low (image A s)), 0, ditherInt (n.u 2)⟩
/-- Membership in the band, given the coordinates. -/
def BandZ (a : Vec 6 (ZMod 16) × ModPair × ModPair) (i : Fin (5 * 256)) (y : Fq) : Prop :=
  ¬ InsideZ (arcZA H mu A n a i y)
def BandR (a : Vec 6 (ZMod 16) × ModPair × ModPair) (k : Fin (6 * 256)) (y : Fq) : Prop :=
  ¬ InsideR (arcRA H mu A n a k y) ∨
    (MayHint (pA H mu A s n a) k (arcRA H mu A n a k y) ∧ ¬ MustHint (pA H mu A s n a) k (arcRA H mu A n a k y))
/-- The fit of the fine cell, given the coordinates. -/
def FitZA (a : Vec 6 (ZMod 16) × ModPair × ModPair) (i : Fin (5 * 256)) (y : Fq) : Prop :=
  liftW (aZ n i) (y + (((fineStart (a.2.2.1 i).val : ℕ) : Fq) - a.2.2.1 i - 8 * scale (chalA H mu a) (modq s.1) i)) +
    ((fineLen (a.2.2.1 i).val : ℤ) - 1) < aZ n i + q
def FitRA (a : Vec 6 (ZMod 16) × ModPair × ModPair) (k : Fin (6 * 256)) (y : Fq) : Prop :=
  liftW (aR A n k) (y + (((fineStart (a.2.2.2 k).val : ℕ) : Fq) - a.2.2.2 k + 16 * scale (chalA H mu a) (modq s.2) k)) +
    ((fineLen (a.2.2.2 k).val : ℤ) - 1) < aR A n k + q

include hJ hs in
theorem band_kappa (ω : Draw n × Offsets) :
    (∀ i, i ∈ (sBand H mu A s n ω).1 ↔ BandZ H mu A n (kappa H mu A s n ω).1 i ((kappa H mu A s n ω).2.1 i)) ∧
    ∀ k, k ∈ (sBand H mu A s n ω).2 ↔ BandR H mu A s n (kappa H mu A s n ω).1 k ((kappa H mu A s n ω).2.2 k) := by
  have hb := base_kappa H mu A s n hJ hs ω
  have ht : ∀ j, topsOf (sSent H mu A s n ω) j = topOf (sentA H mu A n (kappa H mu A s n ω).1 j) := fun j => by
    simp only [topsOf, sSent_kappa H mu A s n hJ hs]
  refine ⟨fun i => ?_, fun k => ?_⟩
  · simp only [sBand, bandAt, bandOf, mem_filter, mem_univ, true_and, coarseZ, ht, hb, BandZ, arcZA]
    rfl
  · simp only [sBand, bandAt, bandOf, mem_filter, mem_univ, true_and, coarseR, ht, hb, BandR, arcRA]
    rfl

include hJ hs in
theorem fits_kappa (ω : Draw n × Offsets) :
    (∀ i, FitsZ H mu A s n ω i ↔ FitZA H mu s n (kappa H mu A s n ω).1 i ((kappa H mu A s n ω).2.1 i)) ∧
    ∀ k, FitsR H mu A s n ω k ↔ FitRA H mu A s n (kappa H mu A s n ω).1 k ((kappa H mu A s n ω).2.2 k) := by
  have hv : ∀ i, vZ H mu A s n ω i = ((kappa H mu A s n ω).1.2.2.1 i).val := fun i => rfl
  have hv' : ∀ k, vR H mu A s n ω k = ((kappa H mu A s n ω).1.2.2.2 k).val := fun k => rfl
  refine ⟨fun i => ?_, fun k => ?_⟩
  · unfold FitsZ FitZA nZ
    rw [hv]
    have e : ((fineStart ((kappa H mu A s n ω).1.2.2.1 i).val : ℕ) : Fq) - tZ H mu A s n ω i -
        8 * scale (sChal H mu A s n ω) (modq s.1) i = (kappa H mu A s n ω).2.1 i +
        (((fineStart ((kappa H mu A s n ω).1.2.2.1 i).val : ℕ) : Fq) - (kappa H mu A s n ω).1.2.2.1 i -
          8 * scale (chalA H mu (kappa H mu A s n ω).1) (modq s.1) i) := by
      simp only [tZ, kappa, chalA, sChal]; ring
    rw [e]
  · unfold FitsR FitRA nR
    rw [hv']
    have e : ((fineStart ((kappa H mu A s n ω).1.2.2.2 k).val : ℕ) : Fq) - tR H mu A s n ω k +
        16 * scale (sChal H mu A s n ω) (modq s.2) k = (kappa H mu A s n ω).2.2 k +
        (((fineStart ((kappa H mu A s n ω).1.2.2.2 k).val : ℕ) : Fq) - (kappa H mu A s n ω).1.2.2.2 k +
          16 * scale (chalA H mu (kappa H mu A s n ω).1) (modq s.2) k) := by
      simp only [tR, kappa, chalA, sChal]; ring
    rw [e]


omit hJ hs in
theorem cellAt_len (w x : ℕ) : (cellAt w x).2 ≤ 2 ^ w := by unfold cellAt; exact min_le_left _ _

omit hJ hs in
theorem countBandZ (a : Vec 6 (ZMod 16) × ModPair × ModPair) (i : Fin (5 * 256)) :
    #(univ.filter fun y => BandZ H mu A n a i y) ≤ 527553 :=
  countZ _ _ _ (cellAt_len 18 _) (cellAt_len 18 _) _ fun y h => h

omit hJ hs in
theorem countBandR (a : Vec 6 (ZMod 16) × ModPair × ModPair) (k : Fin (6 * 256)) :
    #(univ.filter fun y => BandR H mu A s n a k y) ≤ 530881 := by
  have hU : 0 ≤ (pA H mu A s n a).uC k ∧ (pA H mu A s n a).uC k ≤ 15 := by
    simp only [pA, ditherInt]
    have := (n.u 2 k).isLt
    constructor <;> omega
  exact countR _ k hU _ _ _ (cellAt_len 17 _) (cellAt_len 17 _) _ fun y h => h

omit hJ hs in
theorem countFitZ (a : Vec 6 (ZMod 16) × ModPair × ModPair) (i : Fin (5 * 256)) :
    #(univ.filter fun y => ¬ FitZA H mu s n a i y) ≤ 63 := by
  refine countFine _ _ _ ?_ _ fun y h => h
  have : fineLen (a.2.2.1 i).val ≤ 64 := min_le_left _ _
  omega

omit hJ hs in
theorem countFitR (a : Vec 6 (ZMod 16) × ModPair × ModPair) (k : Fin (6 * 256)) :
    #(univ.filter fun y => ¬ FitRA H mu A s n a k y) ≤ 63 := by
  refine countFine _ _ _ ?_ _ fun y h => h
  have : fineLen (a.2.2.2 k).val ≤ 64 := min_le_left _ _
  omega

end Kappa

theorem q_pos' : (0 : ℝ) < q := by norm_num [q]

theorem ite_aux (b c d N Q : ℝ) (hb : b ≤ N) (hd : d ≤ 1) (hbc : b + c = Q) : b + c * d ≤ d * Q - N * d + N := by
  nlinarith [mul_nonneg (sub_nonneg.2 hb) (sub_nonneg.2 hd)]

/-- The mean of a function that is one on at most N values and d elsewhere. -/
theorem expect_ite_le (B : Fq → Prop) [DecidablePred B] (d : ℝ) (hd1 : d ≤ 1) (N : ℕ)
    (hB : #(univ.filter B) ≤ N) : 𝔼 y : Fq, (if B y then (1 : ℝ) else d) ≤ (1 - N / q) * d + N / q := by
  rw [Fintype.expect_eq_sum_div_card, ZMod.card, sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one]
  have hc := card_filter_add_card_filter_not (s := (univ : Finset Fq)) B
  rw [card_univ, ZMod.card] at hc
  have hB' : (#(univ.filter B) : ℝ) ≤ N := by exact_mod_cast hB
  have hc' : (#(univ.filter B) : ℝ) + #(univ.filter fun y => ¬ B y) = q := by exact_mod_cast hc
  have hq := q_pos'
  generalize (q : ℝ) = Q at *
  have e : ((1 - N / Q) * d + N / Q) * Q = d * Q - N * d + N := by field_simp
  rw [div_le_iff₀ hq, e]
  exact ite_aux _ _ _ _ _ hB' hd1 hc'


section R1
variable (H : Bytes → Out) (mu : Bytes) (A : Mat) (s : Pair) (n : Named) (hJ : n.J ≠ 2) (hs : Gyre.Online.Short s)

/-- The bound on the modulus of a coefficient at a value, given the coordinates. -/
def gZ (a : Vec 6 (ZMod 16) × ModPair × ModPair) (i : Fin (5 * 256)) (y x : Fq) : ℝ :=
  if BandZ H mu A n a i y then 1 else dir (lZ0 (a.2.2.1 i)) x
def gR (a : Vec 6 (ZMod 16) × ModPair × ModPair) (k : Fin (6 * 256)) (y x : Fq) : ℝ :=
  if BandR H mu A s n a k y then 1 else dir (lR0 (a.2.2.2 k)) x

include hJ hs

theorem normY_le (ω : Draw n × Offsets) (i : Fin (5 * 256)) (x : Fq) :
    ‖meanChar ((openRun H mu A s n).Y ω i) x‖ ≤ gZ H mu A n (kappa H mu A s n ω).1 i ((kappa H mu A s n ω).2.1 i) x := by
  rw [openY_eq]
  unfold gZ
  have hb := (band_kappa H mu A s n hJ hs ω).1 i
  split_ifs with h
  · exact norm_meanChar_le _ _
  · have hn : i ∉ (sBand H mu A s n ω).1 := fun h' => h (hb.1 h')
    obtain ⟨t, e⟩ := (hidZ_of H mu A s n ω i).1 hn
    have hv : vZ H mu A s n ω i = ((kappa H mu A s n ω).1.2.2.1 i).val := rfl
    have hbase : baseZ H mu A s n ω i = 2 ^ 18 * (vZ H mu A s n ω i / 2 ^ 18) + vZ H mu A s n ω i % 8 := by
      unfold baseZ; rw [e]; omega
    have hl : lenZ (typeZ H mu A s n ω i) (baseZ H mu A s n ω i) = lZ0 ((kappa H mu A s n ω).1.2.2.1 i) := by
      rw [t, hbase, hv, lZ0, lenZ, if_pos rfl]
    simp only []
    rw [hl, norm_meanChar_span (lZ0_le _)]

theorem normW_le (ω : Draw n × Offsets) (k : Fin (6 * 256)) (x : Fq) :
    ‖meanChar ((openRun H mu A s n).W ω k) x‖ ≤
      gR H mu A s n (kappa H mu A s n ω).1 k ((kappa H mu A s n ω).2.2 k) x := by
  rw [openW_eq]
  unfold gR
  have hb := (band_kappa H mu A s n hJ hs ω).2 k
  split_ifs with h
  · exact norm_meanChar_le _ _
  · have hn : k ∉ (sBand H mu A s n ω).2 := fun h' => h (hb.1 h')
    obtain ⟨t, e⟩ := (hidR_of H mu A s n ω k).1 hn
    have hv : vR H mu A s n ω k = ((kappa H mu A s n ω).1.2.2.2 k).val := rfl
    have hbase : baseR H mu A s n ω k = 2 ^ 17 * (vR H mu A s n ω k / 2 ^ 17) + vR H mu A s n ω k % 16 := by
      unfold baseR; rw [e]; omega
    have hl : lenR (typeR H mu A s n ω k) (baseR H mu A s n ω k) = lR0 ((kappa H mu A s n ω).1.2.2.2 k) := by
      rw [t, hbase, hv, lR0, lenR, if_pos rfl]
    simp only []
    rw [hl, norm_meanChar_span (lR0_le _)]


omit hJ hs in
theorem mean_gZ (a : Vec 6 (ZMod 16) × ModPair × ModPair) (i : Fin (5 * 256)) (x : Fq) :
    𝔼 y, gZ H mu A n a i y x ≤ (1 - Env.chiZ) * dir (lZ0 (a.2.2.1 i)) x + Env.chiZ := by
  have h := expect_ite_le (fun y => BandZ H mu A n a i y) (dir (lZ0 (a.2.2.1 i)) x) (dir_le_one _ _) 527553
    (countBandZ H mu A n a i)
  have e : ((527553 : ℕ) : ℝ) / q = Env.chiZ := by unfold Env.chiZ; norm_num
  rw [e] at h
  exact h

omit hJ hs in
theorem mean_gR (a : Vec 6 (ZMod 16) × ModPair × ModPair) (k : Fin (6 * 256)) (x : Fq) :
    𝔼 y, gR H mu A s n a k y x ≤ (1 - Env.chiR) * dir (lR0 (a.2.2.2 k)) x + Env.chiR := by
  have h := expect_ite_le (fun y => BandR H mu A s n a k y) (dir (lR0 (a.2.2.2 k)) x) (dir_le_one _ _) 530881
    (countBandR H mu A s n a k)
  have e : ((530881 : ℕ) : ℝ) / q = Env.chiR := by unfold Env.chiR; norm_num
  rw [e] at h
  exact h

omit hJ hs in
theorem gZ_nonneg (a : Vec 6 (ZMod 16) × ModPair × ModPair) (i : Fin (5 * 256)) (y x : Fq) : 0 ≤ gZ H mu A n a i y x := by
  unfold gZ; split_ifs; exacts [zero_le_one, dir_nonneg _ _]
omit hJ hs in
theorem gR_nonneg (a : Vec 6 (ZMod 16) × ModPair × ModPair) (k : Fin (6 * 256)) (y x : Fq) :
    0 ≤ gR H mu A s n a k y x := by
  unfold gR; split_ifs; exacts [zero_le_one, dir_nonneg _ _]

omit hJ hs in
theorem chi_le_one' : 0 ≤ 1 - Env.chiZ ∧ 0 ≤ 1 - Env.chiR ∧ 0 ≤ Env.chiZ ∧ 0 ≤ Env.chiR := by
  refine ⟨sub_nonneg.2 chiZ_le_one, sub_nonneg.2 chiR_le_one, ?_, ?_⟩ <;>
    · first | unfold Env.chiZ | unfold Env.chiR
      positivity

/-- **The bound by moduli.** -/
theorem openR1 (f : Vec 6 Fq) :
    𝔼 ω, (∏ k, ‖meanChar ((openRun H mu A s n).W ω k) (-f k)‖) *
      ∏ i, ‖meanChar ((openRun H mu A s n).Y ω i) (adj A f i)‖ ≤ (∏ k, Env.modR (f k)) * ∏ i, Env.modZ (adj A f i) := by
  obtain ⟨c1, c2, c3, c4⟩ := chi_le_one'
  calc _ ≤ 𝔼 ω, (∏ k, gR H mu A s n (kappa H mu A s n ω).1 k ((kappa H mu A s n ω).2.2 k) (-f k)) *
          ∏ i, gZ H mu A n (kappa H mu A s n ω).1 i ((kappa H mu A s n ω).2.1 i) (adj A f i) := by
        refine expect_le_expect fun ω _ => mul_le_mul (prod_le_prod₀ (fun k _ => norm_nonneg _)
          fun k _ => normW_le H mu A s n hJ hs ω k _) (prod_le_prod₀ (fun i _ => norm_nonneg _)
          fun i _ => normY_le H mu A s n hJ hs ω i _) (prod_nonneg fun i _ => norm_nonneg _)
          (prod_nonneg fun k _ => gR_nonneg _ _ _ _ _ _ _ _ _)
    _ = 𝔼 t : Coord, (∏ k, gR H mu A s n t.1 k (t.2.2 k) (-f k)) * ∏ i, gZ H mu A n t.1 i (t.2.1 i) (adj A f i) :=
        Fintype.expect_bijective _ (kappa_bij H mu A s n hJ hs) _ _ fun ω => rfl
    _ = 𝔼 a : Vec 6 (ZMod 16) × ModPair × ModPair, (∏ i, 𝔼 y, gZ H mu A n a i y (adj A f i)) *
          ∏ k, 𝔼 y, gR H mu A s n a k y (-f k) := by
        rw [expect_prod]
        refine expect_congr rfl fun a _ => ?_
        have key := expect_pair_prod (fun i y => gZ H mu A n a i y (adj A f i)) (fun k y => gR H mu A s n a k y (-f k))
        rw [← key]
        exact expect_congr rfl fun yy _ => mul_comm _ _
    _ ≤ 𝔼 a : Vec 6 (ZMod 16) × ModPair × ModPair, (∏ i, ((1 - Env.chiZ) * dir (lZ0 (a.2.2.1 i)) (adj A f i) + Env.chiZ)) *
          ∏ k, ((1 - Env.chiR) * dir (lR0 (a.2.2.2 k)) (-f k) + Env.chiR) := by
        refine expect_le_expect fun a _ => mul_le_mul (prod_le_prod₀ (fun i _ => expect_nonneg fun y _ => gZ_nonneg _ _ _ _ _ _ _ _)
          fun i _ => mean_gZ _ _ _ _ _ _ _) (prod_le_prod₀ (fun k _ => expect_nonneg fun y _ => gR_nonneg _ _ _ _ _ _ _ _ _)
          fun k _ => mean_gR _ _ _ _ _ _ _ _) (prod_nonneg fun k _ => expect_nonneg fun y _ => gR_nonneg _ _ _ _ _ _ _ _ _)
          (prod_nonneg fun i _ => add_nonneg (mul_nonneg c1 (dir_nonneg _ _)) c3)
    _ = 𝔼 v : ModPair, (∏ i, ((1 - Env.chiZ) * dir (lZ0 (v.1 i)) (adj A f i) + Env.chiZ)) *
          ∏ k, ((1 - Env.chiR) * dir (lR0 (v.2 k)) (-f k) + Env.chiR) := by
        rw [expect_prod]
        simp only []
        rw [Fintype.expect_const, expect_prod]
        dsimp only
        rw [Fintype.expect_const]
    _ ≤ _ := by
        have key := expect_pair_prod (fun i y => (1 - Env.chiZ) * dir (lZ0 y) (adj A f i) + Env.chiZ)
          (fun k y => (1 - Env.chiR) * dir (lR0 y) (-f k) + Env.chiR)
        rw [key, mul_comm]
        refine mul_le_mul (prod_le_prod₀ (fun k _ => expect_nonneg fun y _ => add_nonneg (mul_nonneg c2 (dir_nonneg _ _)) c4)
          fun k _ => ?_) (prod_le_prod₀ (fun i _ => expect_nonneg fun y _ => add_nonneg (mul_nonneg c1 (dir_nonneg _ _)) c3)
          fun i _ => mean_modZ _) (prod_nonneg fun i _ => expect_nonneg fun y _ => add_nonneg (mul_nonneg c1 (dir_nonneg _ _)) c3)
          (prod_nonneg fun k _ => ?_)
        · rw [← modR_neg]; exact mean_modR _
        · exact (expect_nonneg fun y _ => add_nonneg (mul_nonneg c2 (dir_nonneg _ _)) c4).trans (by rw [← modR_neg]; exact mean_modR _)


end R1

/-- A three-valued function has mean at most its low value plus the steps times the chances of reaching them. -/
theorem expect_three_le (T : Fq → Fin 3) (h0 h1 h2 : ℝ) (h01 : h0 ≤ h1) (h12 : h1 ≤ h2) (N1 N2 : ℕ)
    (hB : #(univ.filter fun y => T y ≠ 0) ≤ N1) (hF : #(univ.filter fun y => T y = 2) ≤ N2) :
    𝔼 y, ![h0, h1, h2] (T y) ≤ h0 + (h1 - h0) * (N1 / q) + (h2 - h1) * (N2 / q) := by
  have e : ∀ y, ![h0, h1, h2] (T y) =
      h0 + (h1 - h0) * (if T y ≠ 0 then 1 else 0) + (h2 - h1) * (if T y = 2 then 1 else 0) := fun y => by
    have : T y = 0 ∨ T y = 1 ∨ T y = 2 := by
      generalize T y = t; fin_cases t <;> simp
    rcases this with h | h | h <;> simp [h]
  simp only [e, expect_add_distrib, ← mul_expect, Fintype.expect_const]
  have p1 : 𝔼 y : Fq, (if T y ≠ 0 then (1 : ℝ) else 0) ≤ N1 / q := by
    rw [Fintype.expect_eq_sum_div_card, ZMod.card, sum_boole]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hB) (by positivity)
  have p2 : 𝔼 y : Fq, (if T y = 2 then (1 : ℝ) else 0) ≤ N2 / q := by
    rw [Fintype.expect_eq_sum_div_card, ZMod.card, sum_boole]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hF) (by positivity)
  have := mul_le_mul_of_nonneg_left p1 (sub_nonneg.2 h01)
  have := mul_le_mul_of_nonneg_left p2 (sub_nonneg.2 h12)
  linarith


/-- The tilted inverse weights of the types. -/
def hZ (w : Env.Weights) (t : Fin 3) : ℝ := (if t = 0 then 1 else w.tau) / aw w t
def hR (w : Env.Weights) (t : Fin 3) : ℝ := (if t = 0 then 1 else w.tau) / a'w w t

theorem hZ_eq (w : Env.Weights) : hZ w = ![1 / (1 - w.th), w.tau / (w.th * (1 - w.th3)), w.tau / (w.th * w.th3)] := by
  funext t; fin_cases t <;> simp [hZ, aw]
theorem hR_eq (w : Env.Weights) :
    hR w = ![1 / (1 - w.th'), w.tau / (w.th' * (1 - w.th3')), w.tau / (w.th' * w.th3')] := by
  funext t; fin_cases t <;> simp [hR, a'w]

theorem perZ_eq (w : Env.Weights) (hw : w.Ok) : 1 / (1 - w.th) + (w.tau / (w.th * (1 - w.th3)) - 1 / (1 - w.th)) *
    ((527553 : ℕ) / q) + (w.tau / (w.th * w.th3) - w.tau / (w.th * (1 - w.th3))) * ((63 : ℕ) / q) = Env.perZ w := by
  obtain ⟨h1, h2, h3, h4, -⟩ := hw
  have a1 : 1 - w.th ≠ 0 := by linarith
  have a2 : 1 - w.th3 ≠ 0 := by linarith
  unfold Env.perZ Env.chiZ Env.crossFine
  field_simp
  ring
theorem perR_eq (w : Env.Weights) (hw : w.Ok) : 1 / (1 - w.th') + (w.tau / (w.th' * (1 - w.th3')) - 1 / (1 - w.th')) *
    ((530881 : ℕ) / q) + (w.tau / (w.th' * w.th3') - w.tau / (w.th' * (1 - w.th3'))) * ((63 : ℕ) / q) = Env.perR w := by
  obtain ⟨-, -, -, -, h1, h2, h3, h4, -⟩ := hw
  have a1 : 1 - w.th' ≠ 0 := by linarith
  have a2 : 1 - w.th3' ≠ 0 := by linarith
  unfold Env.perR Env.chiR Env.crossFine
  field_simp
  ring

theorem hZ_mono (w : Env.Weights) (hw : w.Ok) :
    1 / (1 - w.th) ≤ w.tau / (w.th * (1 - w.th3)) ∧ w.tau / (w.th * (1 - w.th3)) ≤ w.tau / (w.th * w.th3) := by
  obtain ⟨h1, h2, h3, h4, -, -, -, -, h9, -, h11, -⟩ := hw
  constructor
  · rw [div_le_div_iff₀ (by linarith) (by nlinarith)]; linarith
  · exact div_le_div_of_nonneg_left h9.le (by positivity) (mul_le_mul_of_nonneg_left (by linarith) h1.le)
theorem hR_mono (w : Env.Weights) (hw : w.Ok) :
    1 / (1 - w.th') ≤ w.tau / (w.th' * (1 - w.th3')) ∧ w.tau / (w.th' * (1 - w.th3')) ≤ w.tau / (w.th' * w.th3') := by
  obtain ⟨-, -, -, -, h1, h2, h3, h4, h9, -, -, h11⟩ := hw
  constructor
  · rw [div_le_div_iff₀ (by linarith) (by nlinarith)]; linarith
  · exact div_le_div_of_nonneg_left h9.le (by positivity) (mul_le_mul_of_nonneg_left (by linarith) h1.le)


section Cap
variable (H : Bytes → Out) (mu : Bytes) (A : Mat) (s : Pair) (n : Named) (hJ : n.J ≠ 2) (hs : Gyre.Online.Short s)

/-- The types, given the coordinates. -/
def tyZ (a : Vec 6 (ZMod 16) × ModPair × ModPair) (i : Fin (5 * 256)) (y : Fq) : Fin 3 :=
  if BandZ H mu A n a i y then (if FitZA H mu s n a i y then 1 else 2) else 0
def tyR (a : Vec 6 (ZMod 16) × ModPair × ModPair) (k : Fin (6 * 256)) (y : Fq) : Fin 3 :=
  if BandR H mu A s n a k y then (if FitRA H mu A s n a k y then 1 else 2) else 0

theorem mean_hZ (w : Env.Weights) (hw : w.Ok) (a : Vec 6 (ZMod 16) × ModPair × ModPair) (i : Fin (5 * 256)) :
    𝔼 y, hZ w (tyZ H mu A s n a i y) ≤ Env.perZ w := by
  rw [hZ_eq]
  have c1 : #(univ.filter fun y => tyZ H mu A s n a i y ≠ 0) ≤ 527553 := by
    refine (card_le_card fun y hy => ?_).trans (countBandZ H mu A n a i)
    simp only [mem_filter, mem_univ, true_and, tyZ] at hy ⊢
    by_contra h; simp [h] at hy
  have c2 : #(univ.filter fun y => tyZ H mu A s n a i y = 2) ≤ 63 := by
    refine (card_le_card fun y hy => ?_).trans (countFitZ H mu s n a i)
    rw [Finset.mem_filter] at hy ⊢
    refine ⟨mem_univ _, fun hf => ?_⟩
    have h2 := hy.2
    unfold tyZ at h2
    split_ifs at h2 <;> simp_all
  have h := expect_three_le (tyZ H mu A s n a i) _ _ _ (hZ_mono w hw).1 (hZ_mono w hw).2 527553 63 c1 c2
  rwa [perZ_eq w hw] at h

theorem mean_hR (w : Env.Weights) (hw : w.Ok) (a : Vec 6 (ZMod 16) × ModPair × ModPair) (k : Fin (6 * 256)) :
    𝔼 y, hR w (tyR H mu A s n a k y) ≤ Env.perR w := by
  rw [hR_eq]
  have c1 : #(univ.filter fun y => tyR H mu A s n a k y ≠ 0) ≤ 530881 := by
    refine (card_le_card fun y hy => ?_).trans (countBandR H mu A s n a k)
    simp only [mem_filter, mem_univ, true_and, tyR] at hy ⊢
    by_contra h; simp [h] at hy
  have c2 : #(univ.filter fun y => tyR H mu A s n a k y = 2) ≤ 63 := by
    refine (card_le_card fun y hy => ?_).trans (countFitR H mu A s n a k)
    rw [Finset.mem_filter] at hy ⊢
    refine ⟨mem_univ _, fun hf => ?_⟩
    have h2 := hy.2
    unfold tyR at h2
    split_ifs at h2 <;> simp_all
  have h := expect_three_le (tyR H mu A s n a k) _ _ _ (hR_mono w hw).1 (hR_mono w hw).2 530881 63 c1 c2
  rwa [perR_eq w hw] at h


include hJ hs in
theorem types_kappa (ω : Draw n × Offsets) :
    (∀ i, typeZ H mu A s n ω i = tyZ H mu A s n (kappa H mu A s n ω).1 i ((kappa H mu A s n ω).2.1 i)) ∧
    ∀ k, typeR H mu A s n ω k = tyR H mu A s n (kappa H mu A s n ω).1 k ((kappa H mu A s n ω).2.2 k) := by
  obtain ⟨b1, b2⟩ := band_kappa H mu A s n hJ hs ω
  obtain ⟨f1, f2⟩ := fits_kappa H mu A s n hJ hs ω
  refine ⟨fun i => ?_, fun k => ?_⟩
  · unfold typeZ tyZ
    by_cases hb : i ∈ (sBand H mu A s n ω).1
    · rw [if_pos hb, if_pos ((b1 i).1 hb)]
      by_cases hf : FitsZ H mu A s n ω i
      · rw [if_pos hf, if_pos ((f1 i).1 hf)]
      · rw [if_neg hf, if_neg fun h => hf ((f1 i).2 h)]
    · rw [if_neg hb, if_neg fun h => hb ((b1 i).2 h)]
  · unfold typeR tyR
    by_cases hb : k ∈ (sBand H mu A s n ω).2
    · rw [if_pos hb, if_pos ((b2 k).1 hb)]
      by_cases hf : FitsR H mu A s n ω k
      · rw [if_pos hf, if_pos ((f2 k).1 hf)]
      · rw [if_neg hf, if_neg fun h => hf ((f2 k).2 h)]
    · rw [if_neg hb, if_neg fun h => hb ((b2 k).2 h)]

omit hJ hs in
theorem typeZ_ne (ω : Draw n × Offsets) (i : Fin (5 * 256)) : typeZ H mu A s n ω i ≠ 0 ↔ i ∈ (sBand H mu A s n ω).1 := by
  unfold typeZ
  by_cases h : i ∈ (sBand H mu A s n ω).1
  · simp only [h, if_true, iff_true]; split_ifs <;> decide
  · simp only [h, if_false, iff_false, not_not]

omit hJ hs in
theorem typeR_ne (ω : Draw n × Offsets) (k : Fin (6 * 256)) : typeR H mu A s n ω k ≠ 0 ↔ k ∈ (sBand H mu A s n ω).2 := by
  unfold typeR
  by_cases h : k ∈ (sBand H mu A s n ω).2
  · simp only [h, if_true, iff_true]; split_ifs <;> decide
  · simp only [h, if_false, iff_false, not_not]

omit hJ hs in
theorem members_eq (ω : Draw n × Offsets) : members (sBand H mu A s n ω) =
    #(univ.filter fun i => typeZ H mu A s n ω i ≠ 0) + #(univ.filter fun k => typeR H mu A s n ω k ≠ 0) := by
  unfold members
  congr 1
  · congr 1; ext i; rw [mem_filter, typeZ_ne]; simp
  · congr 1; ext k; rw [mem_filter, typeR_ne]; simp

end Cap

theorem prod_tilt {ι : Type} [Fintype ι] (t : ι → Fin 3) (τ : ℝ) :
    ∏ i, (if t i = 0 then (1 : ℝ) else τ) = τ ^ #(univ.filter fun i => t i ≠ 0) := by
  rw [prod_ite, prod_const_one, one_mul, prod_const]

theorem tilt_ge {τ : ℝ} (h0 : 0 < τ) (h1 : τ ≤ 1) {m : ℕ} (hm : m ≤ 190) : 1 ≤ τ⁻¹ ^ 190 * τ ^ m := by
  rw [inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity), one_mul]
  exact pow_le_pow_of_le_one h0.le h1 hm


theorem hZ_nonneg (w : Env.Weights) (hw : w.Ok) (t : Fin 3) : 0 ≤ hZ w t := by
  unfold hZ; have := (aw_pos hw t).1; have h9 := hw.2.2.2.2.2.2.2.2.1; split_ifs <;> positivity
theorem hR_nonneg (w : Env.Weights) (hw : w.Ok) (t : Fin 3) : 0 ≤ hR w t := by
  unfold hR; have := (aw_pos hw t).2; have h9 := hw.2.2.2.2.2.2.2.2.1; split_ifs <;> positivity

theorem perZ_nonneg (w : Env.Weights) (hw : w.Ok) : 0 ≤ Env.perZ w := by
  rw [← perZ_eq w hw]
  obtain ⟨a, b⟩ := hZ_mono w hw
  have : (0 : ℝ) ≤ 1 / (1 - w.th) := by have := hw.2.1; rw [one_div]; exact inv_nonneg.2 (by linarith)
  have c1 : (0 : ℝ) ≤ ((527553 : ℕ) : ℝ) / q := by positivity
  have c2 : (0 : ℝ) ≤ ((63 : ℕ) : ℝ) / q := by positivity
  nlinarith
theorem perR_nonneg (w : Env.Weights) (hw : w.Ok) : 0 ≤ Env.perR w := by
  rw [← perR_eq w hw]
  obtain ⟨a, b⟩ := hR_mono w hw
  have : (0 : ℝ) ≤ 1 / (1 - w.th') := by have := hw.2.2.2.2.2.1; rw [one_div]; exact inv_nonneg.2 (by linarith)
  have c1 : (0 : ℝ) ≤ ((530881 : ℕ) : ℝ) / q := by positivity
  have c2 : (0 : ℝ) ≤ ((63 : ℕ) : ℝ) / q := by positivity
  nlinarith

theorem capC_nonneg (w : Env.Weights) (hw : w.Ok) : 0 ≤ Env.capC w := by
  have h9 := hw.2.2.2.2.2.2.2.2.1
  have pz : 0 ≤ Env.perZ w := by
    have := (expect_nonneg (s := (univ : Finset Fq)) fun y _ => hZ_nonneg w hw ((fun _ => (0 : Fin 3)) y))
    rw [← perZ_eq w hw]
    obtain ⟨a, b⟩ := hZ_mono w hw
    have : (0 : ℝ) ≤ 1 / (1 - w.th) := by have := hw.2.1; rw [one_div]; exact inv_nonneg.2 (by linarith)
    have c1 : (0 : ℝ) ≤ ((527553 : ℕ) : ℝ) / q := by positivity
    have c2 : (0 : ℝ) ≤ ((63 : ℕ) : ℝ) / q := by positivity
    nlinarith
  have pr : 0 ≤ Env.perR w := by
    rw [← perR_eq w hw]
    obtain ⟨a, b⟩ := hR_mono w hw
    have : (0 : ℝ) ≤ 1 / (1 - w.th') := by have := hw.2.2.2.2.2.1; rw [one_div]; exact inv_nonneg.2 (by linarith)
    have c1 : (0 : ℝ) ≤ ((530881 : ℕ) : ℝ) / q := by positivity
    have c2 : (0 : ℝ) ≤ ((63 : ℕ) : ℝ) / q := by positivity
    nlinarith
  unfold Env.capC
  positivity


section Cap2
variable (H : Bytes → Out) (mu : Bytes) (A : Mat) (s : Pair) (n : Named) (hJ : n.J ≠ 2) (hs : Gyre.Online.Short s)

theorem inner_cap (w : Env.Weights) (hw : w.Ok) (a : Vec 6 (ZMod 16) × ModPair × ModPair) :
    𝔼 yy : Vec 5 Fq × Vec 6 Fq, w.tau⁻¹ ^ 190 * ((∏ i, hZ w (tyZ H mu A s n a i (yy.1 i))) *
      ∏ k, hR w (tyR H mu A s n a k (yy.2 k))) ≤ Env.capC w := by
  have h9 := hw.2.2.2.2.2.2.2.2.1
  rw [← mul_expect]
  have key := expect_pair_prod (fun i y => hZ w (tyZ H mu A s n a i y)) (fun k y => hR w (tyR H mu A s n a k y))
  rw [key, Env.capC, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have e1 : ∏ _i : Fin (5 * 256), Env.perZ w = Env.perZ w ^ 1280 := by rw [prod_const, card_univ, Fintype.card_fin]
  have e2 : ∏ _k : Fin (6 * 256), Env.perR w = Env.perR w ^ 1536 := by rw [prod_const, card_univ, Fintype.card_fin]
  rw [← e1, ← e2]
  refine mul_le_mul (prod_le_prod₀ (fun i _ => expect_nonneg fun y _ => hZ_nonneg w hw _) fun i _ => mean_hZ H mu A s n w hw a i)
    (prod_le_prod₀ (fun k _ => expect_nonneg fun y _ => hR_nonneg w hw _) fun k _ => mean_hR H mu A s n w hw a k)
    (prod_nonneg fun k _ => expect_nonneg fun y _ => hR_nonneg w hw _) (prod_nonneg fun i _ => ?_)
  exact perZ_nonneg w hw


include hJ hs in
/-- **The cap.** -/
theorem openR3 (w : Env.Weights) (hw : w.Ok) (D : Draw n × Offsets → ℝ)
    (hD : ∀ ω, 190 < members (sBand H mu A s n ω) → D ω = 0) :
    CapHyp (openRun H mu A s n) D (aw w) (a'w w) (Env.capC w) := by
  intro z
  have h9 := hw.2.2.2.2.2.2.2.2.1
  have h10 := hw.2.2.2.2.2.2.2.2.2.1
  set G' : Coord → ℝ := fun t => w.tau⁻¹ ^ 190 * ((∏ i, hZ w (tyZ H mu A s n t.1 i (t.2.1 i))) *
    ∏ k, hR w (tyR H mu A s n t.1 k (t.2.2 k))) with hG'
  have G'nn : ∀ t, 0 ≤ G' t := fun t => by
    simp only [hG']
    exact mul_nonneg (by positivity) (mul_nonneg (prod_nonneg fun i _ => hZ_nonneg w hw _)
      (prod_nonneg fun k _ => hR_nonneg w hw _))
  refine (expect_le_expect (g := fun ω => G' (kappa H mu A s n ω)) fun ω _ => ?_).trans ?_
  · split_ifs with hD0
    · exact G'nn _
    · have hm : members (sBand H mu A s n ω) ≤ 190 := not_lt.1 fun h => hD0 (hD ω h)
      rw [members_eq] at hm
      obtain ⟨tz, tr⟩ := types_kappa H mu A s n hJ hs ω
      simp only [hG', ← tz, ← tr]
      have ez : ∏ i, hZ w (typeZ H mu A s n ω i) = w.tau ^ #(univ.filter fun i => typeZ H mu A s n ω i ≠ 0) /
          ∏ i, aw w (typeZ H mu A s n ω i) := by
        rw [← prod_tilt, ← prod_div_distrib]; rfl
      have er : ∏ k, hR w (typeR H mu A s n ω k) = w.tau ^ #(univ.filter fun k => typeR H mu A s n ω k ≠ 0) /
          ∏ k, a'w w (typeR H mu A s n ω k) := by
        rw [← prod_tilt, ← prod_div_distrib]; rfl
      rw [ez, er]
      have pa : 0 < ∏ i, aw w (typeZ H mu A s n ω i) := prod_pos fun i _ => (aw_pos hw _).1
      have pb : 0 < ∏ k, a'w w (typeR H mu A s n ω k) := prod_pos fun k _ => (aw_pos hw _).2
      have tg := tilt_ge h9 h10 hm
      rw [pow_add] at tg
      show 1 / ((∏ i, aw w (((openRun H mu A s n).pattern ω).1 i)) * ∏ k, a'w w (((openRun H mu A s n).pattern ω).2 k)) ≤ _
      simp only [openRun]
      rw [div_mul_div_comm, ← mul_div_assoc, one_div, inv_eq_one_div]
      exact div_le_div_of_nonneg_right tg (mul_pos pa pb).le
  · have hC := capC_nonneg w hw
    rw [expect_eq_sum_div_card, sum_filter, card_filter]
    set K : ℝ := (Fintype.card (Vec 5 Fq × Vec 6 Fq) : ℝ) with hK
    have key : (∑ t : Coord, if zOfSent t.1.2.2 = z then G' t else 0) /
        (∑ t : Coord, if zOfSent t.1.2.2 = z then (1 : ℝ) else 0) ≤ Env.capC w := by
      have num : ∑ t : Coord, (if zOfSent t.1.2.2 = z then G' t else 0) =
          ∑ a : Vec 6 (ZMod 16) × ModPair × ModPair, if zOfSent a.2.2 = z then ∑ yy, G' (a, yy) else 0 := by
        rw [Fintype.sum_prod_type]
        exact sum_congr rfl fun a _ => by split_ifs <;> simp
      have den : ∑ t : Coord, (if zOfSent t.1.2.2 = z then (1 : ℝ) else 0) =
          ∑ a : Vec 6 (ZMod 16) × ModPair × ModPair, if zOfSent a.2.2 = z then K else 0 := by
        rw [Fintype.sum_prod_type]
        exact sum_congr rfl fun a _ => by split_ifs <;> simp [hK]
      have inner : ∀ a : Vec 6 (ZMod 16) × ModPair × ModPair, ∑ yy, G' (a, yy) ≤ K * Env.capC w := fun a => by
        have e : ∑ yy, G' (a, yy) = K * 𝔼 yy, G' (a, yy) := by
          rw [Fintype.expect_eq_sum_div_card, hK]; field_simp
        rw [e]
        exact mul_le_mul_of_nonneg_left (inner_cap H mu A s n w hw a) (by positivity)
      rw [num, den]
      have hK0 : 0 ≤ K := Nat.cast_nonneg _
      refine div_le_of_le_mul₀ (sum_nonneg fun a _ => by split_ifs; exacts [hK0, le_rfl]) hC ?_
      rw [mul_sum]
      refine sum_le_sum fun a _ => ?_
      split_ifs
      · linarith [inner a]
      · simp
    refine le_of_eq_of_le ?_ key
    refine congrArg₂ (· / ·) ?_ ?_
    · convert (Fintype.sum_bijective _ (kappa_bij H mu A s n hJ hs) _
        (fun t => if zOfSent t.1.2.2 = z then G' t else 0) fun ω => rfl) using 3
      exact Iff.rfl
    · push_cast
      convert (Fintype.sum_bijective _ (kappa_bij H mu A s n hJ hs) _
        (fun t => if zOfSent t.1.2.2 = z then (1 : ℝ) else 0) fun ω => rfl) using 3
      exact Iff.rfl

end Cap2

/-- **The rates of the run of a signer's opened attempts.** -/
theorem openRates : OpenRates := fun H mu A s n hJ hs =>
  ⟨openR1 H mu A s n hJ hs, fun w hw f => openR2 H mu A s n hJ hs w hw f,
    fun w hw D hD => openR3 H mu A s n hJ hs w hw D hD⟩

end Nunatak.Band
