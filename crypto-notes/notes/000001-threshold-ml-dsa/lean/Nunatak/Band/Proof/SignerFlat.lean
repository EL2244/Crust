import Nunatak.Band.Proof.SignerClass
/-! # The centre is flat

On a fixed pattern the centre is `-A h - e + h'`, where `h` and `h'` are the hidden offsets that the pattern reads from the
sent value of the hidden part, and `e` is the shift of the commitment. Given the sent value, which fixes the lengths, the
shift is uniform, so the centre is uniform. -/
noncomputable section
set_option maxRecDepth 100000
namespace Nunatak.Band
open Classical Finset Function Common
open Nunatak.Protocol (Signer pieceOf ModPair complete)
open scoped BigOperators

/-- The hidden offset of a type at a sent value, on `ψ` and on `ψ'`. -/
def hidOfZ (τ : Fin 3) (v : ℕ) : ℕ := if τ = 0 then v % 2 ^ 18 / 8 else if τ = 1 then v % 64 / 8 else 0
def hidOfR (τ : Fin 3) (v : ℕ) : ℕ := if τ = 0 then v % 2 ^ 17 / 16 else if τ = 1 then v % 64 / 16 else 0

/-- The lengths from a sent value. -/
def zOfSent (x : ModPair) : (Fin (5 * 256) → ℕ × ℕ) × (Fin (6 * 256) → ℕ × ℕ) :=
  (fun i => (winZ0 (2 ^ 18 * ((x.1 i).val / 2 ^ 18) + (x.1 i).val % 8), winZ1 (64 * ((x.1 i).val / 64) + (x.1 i).val % 8)),
    fun k => (winR0 (2 ^ 17 * ((x.2 k).val / 2 ^ 17) + (x.2 k).val % 16),
      winR1 (64 * ((x.2 k).val / 64) + (x.2 k).val % 16)))

/-- The centre that a pattern gives at a shift and a sent value. -/
def centreOf (A : Mat) (π : Vec 5 (Fin 3) × Vec 6 (Fin 3)) (e : Vec 6 Fq) (x : ModPair) : Vec 6 Fq :=
  -A.app (fun i => ((hidOfZ (π.1 i) (x.1 i).val : ℕ) : Fq)) - e + fun k => ((hidOfR (π.2 k) (x.2 k).val : ℕ) : Fq)

theorem sum_shift_coord {ι M : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup M] [Fintype M] (j : ι) (a : M)
    (F : M → ℝ) : ∑ ζ : ι → M, F (a + ζ j) = ∑ ζ : ι → M, F (ζ j) := by
  refine Fintype.sum_equiv (Equiv.addRight (Pi.single j a)) _ _ fun ζ => ?_
  simp only [Equiv.coe_addRight, Pi.add_apply, Pi.single_eq_same, add_comm]

section Flat
variable (H : Bytes → Out) (mu : Bytes) (A : Mat) (s : Pair) (n : Named) (hJ : n.J ≠ 2) (hs : Gyre.Online.Short s)
include hJ hs

theorem zOf_eq (ω : Draw n × Offsets) : zOf H mu A s n ω = zOfSent (sSent H mu A s n ω (jS n)) := rfl

theorem sSent_jS (ω : Draw n × Offsets) :
    sSent H mu A s n ω (jS n) = sParts H mu A s n (ω.1, 0) n.J + ω.2 (jS n) := by
  show sParts H mu A s n ω (pieceOf (jS n)) + ω.2 (jS n) = _
  rw [pieceOf_jS n hJ]
  rfl

/-- On its pattern, the centre is the pattern's centre at the shift and the sent value. -/
theorem centre_eq (ω : Draw n × Offsets) :
    (openRun H mu A s n).centre ω = centreOf A ((openRun H mu A s n).pattern ω) ω.1.2.1 (sSent H mu A s n ω (jS n)) := by
  have hy : cY H mu A s n ω = drawY n ω.1 - fun i => (hidZ H mu A s n ω i : Fq) := by
    funext i; rw [Pi.sub_apply, y_split H mu A s n hs ω i]; ring
  have hw : cW H mu A s n ω = drawW A n ω.1 - fun k => (hidR H mu A s n ω k : Fq) := by
    funext k; rw [Pi.sub_apply, w_split H mu A s n hs ω k]; ring
  show A.app (cY H mu A s n ω) - cW H mu A s n ω = _
  rw [hy, hw, drawW, app_sub]
  have e1 : (fun i => (hidZ H mu A s n ω i : Fq)) = fun i => ((hidOfZ (typeZ H mu A s n ω i)
      ((sSent H mu A s n ω (jS n)).1 i).val : ℕ) : Fq) := rfl
  have e2 : (fun k => (hidR H mu A s n ω k : Fq)) = fun k => ((hidOfR (typeR H mu A s n ω k)
      ((sSent H mu A s n ω (jS n)).2 k).val : ℕ) : Fq) := rfl
  rw [e1, e2, centreOf]
  simp only [openRun]
  abel


/-- A sum over the ideal run of a function of the draw and the hidden part's sent value: the sent value is uniform. -/
theorem sum_sent (G : Draw n → ModPair → ℝ) :
    ∑ ω : Draw n × Offsets, G ω.1 (sSent H mu A s n ω (jS n)) = ∑ p : Draw n, ∑ ζ : Offsets, G p (ζ (jS n)) := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun p _ => ?_
  simp only [sSent_jS H mu A s n hJ hs]
  exact sum_shift_coord (jS n) _ (G p)

omit hJ hs in
theorem sum_sub_shift (c : Vec 6 Fq) (φ : Vec 6 Fq → ℝ) : ∑ e : Vec 6 Fq, φ (c - e) = ∑ b, φ b :=
  Fintype.sum_equiv (Equiv.subLeft c) _ _ fun _ => rfl

/-- **The centre is flat.** -/
theorem openFlat : (openRun H mu A s n).Flat := by
  intro z π φ hφ
  refine (expect_le_expect (g := fun ω => φ (centreOf A π ω.1.2.1 (sSent H mu A s n ω (jS n)))) fun ω _ => ?_).trans ?_
  · split_ifs with h
    · rw [centre_eq H mu A s n hJ hs, h]
    · exact hφ _
  rw [expect_eq_sum_div_card, sum_filter, card_filter]
  set c : ModPair → Vec 6 Fq := fun x => -A.app (fun i => ((hidOfZ (π.1 i) (x.1 i).val : ℕ) : Fq)) +
    fun k => ((hidOfR (π.2 k) (x.2 k).val : ℕ) : Fq) with hc
  have hcen (e : Vec 6 Fq) (x : ModPair) : centreOf A π e x = c x - e := by
    simp only [centreOf, hc]; abel
  have key : (∑ p : Draw n, ∑ ζ : Offsets, if zOfSent (ζ (jS n)) = z then φ (centreOf A π p.2.1 (ζ (jS n))) else 0) /
      (∑ p : Draw n, ∑ ζ : Offsets, if zOfSent (ζ (jS n)) = z then (1 : ℝ) else 0) ≤ 𝔼 b, φ b := by
    set Z := ∑ ζ : Offsets, if zOfSent (ζ (jS n)) = z then (1 : ℝ) else 0 with hZ
    obtain ⟨X, hXd⟩ : ∃ X : ℝ, X = (Fintype.card {x // x ∈ fib17 n.J n.X n.g} : ℝ) := ⟨_, rfl⟩
    obtain ⟨U, hUd⟩ : ∃ U : ℝ, U = (Fintype.card Dither : ℝ) := ⟨_, rfl⟩
    have hdraw (g : Vec 6 Fq → ℝ) : ∑ p : Draw n, g p.2.1 = X * (U * ∑ e, g e) := by
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_prod_type, sum_const, card_univ, nsmul_eq_mul, hXd, hUd, ← mul_sum]
    have hnum : ∑ p : Draw n, ∑ ζ : Offsets, (if zOfSent (ζ (jS n)) = z then φ (centreOf A π p.2.1 (ζ (jS n))) else 0) =
        X * U * (∑ b, φ b) * Z := by
      rw [sum_comm]
      have (ζ : Offsets) : ∑ p : Draw n, (if zOfSent (ζ (jS n)) = z then φ (centreOf A π p.2.1 (ζ (jS n))) else 0) =
          (if zOfSent (ζ (jS n)) = z then (1 : ℝ) else 0) * (X * U * ∑ b, φ b) := by
        split_ifs
        · rw [hdraw fun e => φ (centreOf A π e (ζ (jS n))), one_mul]
          simp only [hcen]
          rw [sum_sub_shift, mul_assoc]
        · simp
      simp only [this, ← sum_mul, ← hZ]
      ring
    have hden : ∑ p : Draw n, ∑ ζ : Offsets, (if zOfSent (ζ (jS n)) = z then (1 : ℝ) else 0) =
        X * U * (q : ℝ) ^ 1536 * Z := by
      rw [sum_const, card_univ, nsmul_eq_mul]
      have : (Fintype.card (Draw n) : ℝ) = X * ((q : ℝ) ^ 1536 * U) := by
        simp only [Fintype.card_prod, Nat.cast_mul, hXd, hUd]
        rw [show (Fintype.card (Vec 6 Fq) : ℝ) = (q : ℝ) ^ 1536 from card_pow_fq (6 * 256)]
      rw [this]; ring
    rw [hnum, hden, Fintype.expect_eq_sum_div_card, card_pow_fq (6 * 256)]
    rcases eq_or_ne Z 0 with hz | hz
    · rw [hz]; simp only [mul_zero, zero_div]
      exact div_nonneg (sum_nonneg fun b _ => hφ b) (by positivity)
    · have hX : X ≠ 0 := by rw [hXd]; positivity
      have hU : U ≠ 0 := by rw [hUd]; positivity
      have hq : (q : ℝ) ^ 1536 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (by decide))
      rw [show X * U * (∑ b, φ b) * Z / (X * U * (q : ℝ) ^ 1536 * Z) = (∑ b, φ b) / (q : ℝ) ^ 1536 by
        field_simp]
  refine le_of_eq_of_le ?_ key
  congr 1
  · convert sum_sent H mu A s n hJ hs (fun p x => if zOfSent x = z then φ (centreOf A π p.2.1 x) else 0) using 3
    exact Iff.rfl
  · push_cast
    convert sum_sent H mu A s n hJ hs (fun _ x => if zOfSent x = z then (1 : ℝ) else 0) using 3
    exact Iff.rfl

end Flat
end Nunatak.Band
