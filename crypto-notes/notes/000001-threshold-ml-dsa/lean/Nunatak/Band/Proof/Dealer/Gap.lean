import Nunatak.Band.Proof.Dealer.Runs
import Nunatak.Band.Proof.Dealer.Fiber
import Nunatak.Band.Proof.Dealer.Lift
import Nunatak.Band.Statement.Online
/-! # The dealer's gap against the Fourier bound

Fix the hash, a short key, the named values with `J = C` and the message. The real and the flat chance of an event
are means over the hidden dither `u'_C`, and over the fiber of the hidden nonce piece, of the event at the view in
coordinates: at `w = A y` for the real one, and at `w = A y + e` with `e` uniform for the flat one. The mean over the fiber is
a mixture, over the dither of the hidden nonce piece, of means over products of windows of the nonce. On each product the
view has the form of `piecesV`, with envelopes `psiDY` and `psiDW`, so each term of the mixture differs by at most
half the Fourier bound, and so does the mixture. -/
noncomputable section
set_option maxRecDepth 100000
namespace Nunatak.Band.Dealer
open Classical Finset Function Common Common.Regularity
open LowerBounds.Exact (law fixedHash)
open scoped BigOperators ENNReal

variable {H : Bytes → Out} {mu : Bytes} {A : Mat} {s : Pair} {n : Named}

/-- `ψ` along a window of the nonce. -/
theorem psiAt_window (d : Vec 5 (ZMod 8)) (a : Vec 6 (ZMod 16)) (i : Fin (5 * 256)) (m : ℤ)
    (hm : scale (chal H mu a) (modq s.1) i = (m : Fq)) (j : ℕ) :
    psiAt H mu s n d a i (((ystY n (d i) i + j : ℤ) : Fq)) = ((nstY n (d i) i + 8 * m + 8 * j : ℤ) : Fq) := by
  have hw := psi_window n (d i) i j
  have hu : (ugY n (d i) i : Fq) = (dsum n d i : Fq) - ((n.g i).val : Fq) := by
    simp only [ugY, dsum]; push_cast; ring
  simp only [psiAt, hm]
  rw [hu] at hw
  push_cast at hw ⊢
  linear_combination hw

/-- **The envelope of a window of the nonce.** -/
theorem envelope_nonceD (hs : size s.1 ≤ 4) (d : Vec 5 (ZMod 8)) (a : Vec 6 (ZMod 16)) (i : Fin (5 * 256)) :
    Envelope psiDY (winY n i (d i)) (fz H mu A s n d a i) := by
  obtain ⟨m, hm, hm1⟩ := small_key (H (Gyre.Online.ctOf H mu a)) hs i
  have hb := a0Y_bounds n i
  have hn := nstY_bounds n (d i) i
  have hc := cntY_bounds n (d i) i
  obtain ⟨m0, m1⟩ := abs_le.1 hm1
  have hq : ((q : ℕ) : ℤ) = 8380417 := rfl
  exact envelope_z _ _ (psiAt H mu s n d a i) (ystY n (d i) i) (nstY n (d i) i + 8 * m) hc.1 hc.2
    (by omega) (by omega) (by omega) fun j _ => psiAt_window d a i m hm j

theorem draw_two (hJ : n.J = 2) : n.draw = pure n.offsets := by simp only [Named.draw, if_pos hJ]

/-- The real chance of an event, in coordinates. -/
theorem real_coords (hJ : n.J = 2) (E : Set Seen) :
    ((law ((·.1.1) <$> attempt (fixedHash H) A s n mu)).toOuterMeasure E).toReal =
      𝔼 u : Dither, 𝔼 x : {x // x ∈ fib17 n.J n.X n.g}, (ind (seenC H mu A s n (dither x.1) u
        (nonceOf (update n.X n.J x.1)) (A.app (nonceOf (update n.X n.J x.1))) ∈ E)).toReal := by
  rw [real_event, draw_two hJ, toReal_mean_finset _ _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => ind_le_one _]
  simp only [mean_pure', toReal_mean_unif' fun _ => ind_le_one _]
  rw [expect_comm]
  refine expect_congr rfl fun u _ => expect_congr rfl fun x _ => ?_
  rw [settle_true hJ, seenTrue_eq hJ x.1 (mem_fib17.1 x.2) 0 u, add_zero]

/-- The flat chance of an event, in coordinates. -/
theorem flat_coords (hJ : n.J = 2) (hs : size s.2 ≤ 4) (E : Set Seen) :
    ((law ((·.1) <$> flat (fixedHash H) A (image A s) n mu)).toOuterMeasure E).toReal =
      𝔼 u : Dither, 𝔼 x : {x // x ∈ fib17 n.J n.X n.g}, 𝔼 w : Vec 6 Fq, (ind (seenC H mu A s n (dither x.1) u
        (nonceOf (update n.X n.J x.1)) w ∈ E)).toReal := by
  rw [flat_event, draw_two hJ, toReal_mean_unif' fun _ => mean_le_one _ fun _ => ind_le_one _]
  simp only [mean_pure']
  rw [expect_views H mu A s n, expect_prod]
  simp only [expect_prod]
  have e1 : ∀ x : {x // x ∈ fib17 n.J n.X n.g}, (𝔼 e : Vec 6 Fq, 𝔼 u : Dither,
      (ind (flatSeen H mu A (image A s) n (idealView H mu A s n (x, e, u)) n.offsets ∈ E)).toReal) =
      𝔼 u : Dither, 𝔼 w : Vec 6 Fq, (ind (seenC H mu A s n (dither x.1) u
        (nonceOf (update n.X n.J x.1)) w ∈ E)).toReal := by
    intro x
    rw [expect_comm]
    refine expect_congr rfl fun u _ => ?_
    simp only [idealView]
    simp only [flat_true hJ hs, seenTrue_eq hJ x.1 (mem_fib17.1 x.2)]
    exact Fintype.expect_equiv (Equiv.addLeft (A.app (nonceOf (update n.X n.J x.1)))) _ _ fun _ => rfl
  simp only [e1]
  rw [expect_comm]

/-- A mean whose terms lie within `B` of zero lies there too. -/
theorem abs_expect_le' {ι : Type} [Fintype ι] [Nonempty ι] {f : ι → ℝ} {B : ℝ} (h : ∀ i, |f i| ≤ B) :
    |𝔼 i, f i| ≤ B := by
  have hB : 𝔼 _i : ι, B = B := Fintype.expect_const B
  refine abs_le.2 ⟨?_, ?_⟩
  · have := expect_le_expect (s := univ) fun i _ => neg_le_of_abs_le (h i)
    rw [expect_neg_distrib, hB] at this
    linarith
  · have := expect_le_expect (s := univ) fun i _ => le_of_abs_le (h i)
    rwa [hB] at this

/-- **The dealer's gap is at most half the Fourier bound**, given the envelopes of the windows of the commitment. -/
theorem gap_le (hJ : n.J = 2) (hs1 : size s.1 ≤ 4) (hs2 : size s.2 ≤ 4)
    (hW : ∀ (u : Dither) (a : Vec 6 (ZMod 16)) (k : Fin (6 * 256)),
      Envelope psiDW (@Finset.filter Fq (fun w => cellW A n u k w = a k) (fun _ => Classical.propDecidable _) univ)
        (gr H mu A s n u a k)) :
    gapAt A H s n mu ≤ bound psiDY psiDW A / 2 := by
  unfold gapAt statDist
  refine ciSup_le fun E => ?_
  rw [real_coords hJ E, flat_coords hJ hs2 E, ← expect_sub_distrib]
  refine abs_expect_le' fun u => ?_
  set G : Vec 5 (ZMod 8) → Vec 5 Fq → Vec 6 Fq → ℝ := fun d y w =>
    (ind (seenC H mu A s n d u y w ∈ E)).toReal with hG
  have r1 := mean_fib n hJ fun d y => G d y (A.app y)
  have r2 := mean_fib n hJ fun d y => 𝔼 w : Vec 6 Fq, G d y w
  simp only [hG] at r1 r2
  rw [r1, r2, ← sum_sub_distrib]
  have hc : ∀ d : Vec 5 (ZMod 8), 0 ≤ (#(winsY n d) : ℝ) / (q : ℝ) ^ 1280 := fun d => by positivity
  have hsum : ∑ d : Vec 5 (ZMod 8), (#(winsY n d) : ℝ) / (q : ℝ) ^ 1280 = 1 := by
    rw [← sum_div, div_eq_one_iff_eq (by positivity)]
    have := congrArg (Nat.cast (R := ℝ)) (sum_card_winsY n)
    rw [Nat.cast_sum, Nat.cast_pow] at this
    exact this
  have term : ∀ d : Vec 5 (ZMod 8), |(𝔼 y ∈ winsY n d, (ind (seenC H mu A s n d u y (A.app y) ∈ E)).toReal) -
      𝔼 y ∈ winsY n d, 𝔼 w : Vec 6 Fq, (ind (seenC H mu A s n d u y w ∈ E)).toReal| ≤ bound psiDY psiDW A / 2 := by
    intro d
    have hne : ∀ i, (winY n i (d i)).Nonempty := fun i => by
      rw [← card_pos, winY, card_span _ (cntY_le n _ _)]
      have := (cntY_bounds n (d i) i).1
      omega
    exact piecesV A (fun i => winY n i (d i)) (cellW A n u) (fz H mu A s n d) (gr H mu A s n u) psiDY psiDW
      (fun x => (ind (viewD n x ∈ E)).toReal) hne (fun a i => envelope_nonceD hs1 d a i) (hW u)
      fun x => ⟨ENNReal.toReal_nonneg, by
        have := ind_le_one (viewD n x ∈ E)
        exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)⟩
  calc |∑ d : Vec 5 (ZMod 8), ((#(winsY n d) : ℝ) / (q : ℝ) ^ 1280 *
          𝔼 y ∈ winsY n d, (ind (seenC H mu A s n d u y (A.app y) ∈ E)).toReal -
        (#(winsY n d) : ℝ) / (q : ℝ) ^ 1280 * 𝔼 y ∈ winsY n d, 𝔼 w : Vec 6 Fq,
          (ind (seenC H mu A s n d u y w ∈ E)).toReal)|
      ≤ ∑ d : Vec 5 (ZMod 8), (#(winsY n d) : ℝ) / (q : ℝ) ^ 1280 * (bound psiDY psiDW A / 2) := by
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d _ => ?_)
        rw [← mul_sub, abs_mul, abs_of_nonneg (hc d)]
        exact mul_le_mul_of_nonneg_left (term d) (hc d)
    _ = bound psiDY psiDW A / 2 := by rw [← sum_mul, hsum, one_mul]

end Nunatak.Band.Dealer
