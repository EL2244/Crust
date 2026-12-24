import LowerBounds.Leak.Main
/-! # The premises can be met, and each one is needed

The uniform distribution on the challenges of ML-DSA-65 is fair, so the bounds speak of it. The controls show that the
mean learns nothing if the response is free of the key, as after rejection, and that the bound fails without fair signs. -/
noncomputable section
namespace LowerBounds.Leak.Witness
open Classical Finset Common
open scoped ENNReal NNReal

theorem ball_eq : Ball 49 = Common.Ball := rfl
attribute [local irreducible] LowerBounds.Leak.Ball

/-- The challenge `1 + X + ⋯ + X^48`. -/
def first : Poly := fun k => if k.val < 49 then 1 else 0
theorem first_mem : first ∈ Ball 49 := by
  refine mem_ball.2 ⟨fun e => by unfold first; split_ifs <;> simp, ?_⟩
  have : univ.filter (fun i => first i ≠ 0) = Iio (49 : Fin 256) := by
    ext i; simp [first, Fin.lt_def]
  rw [this, Fin.card_Iio]; rfl

theorem ball_nonempty : (Ball 49).Nonempty := ⟨first, first_mem⟩

/-- The uniform distribution on the challenges of weight 49. -/
def uniform : PMF Poly := PMF.uniformOfFinset (Ball 49) ball_nonempty
theorem uniform_fair : Fair uniform := fun e c => by
  unfold uniform
  rw [PMF.uniformOfFinset_apply, PMF.uniformOfFinset_apply]
  by_cases h : c ∈ Ball 49
  · rw [if_pos h, if_pos (flip_mem_ball e h)]
  · rw [if_neg h, if_neg (mt (flip_mem_ball_iff e c).1 h)]
theorem uniform_ball : ∀ c ∈ uniform.support, c ∈ Ball 49 := fun c h => by
  unfold uniform at h
  rwa [PMF.mem_support_uniformOfFinset_iff] at h

/-- The bound for the stock nonce, with every premise met. -/
theorem stock_closed (s : Vec 5 ℤ) (hs : size s ≤ 4) :
    (stockNonce.run uniform (2 ^ 37) ()).toOuterMeasure {L | average 49 (shown id s L) ≠ s} ≤ 1 / 3 :=
  Main.stock65 _ uniform s le_rfl uniform_fair uniform_ball hs

/-- A signer whose nonce on the second block is uniform on `[-42434, 42434]`. -/
def boxSigner : Signer Unit (Vec 6 ℤ) Poly := ⟨fun _ => (fun y => (y, ())) <$> boxInt 6 (-42434) 84868, fun _ _ => ()⟩
/-- Its root mean square is at most 24,500 and above 24,499, so the premise of `Observer65` is met at its full width. -/
theorem boxSigner_meanSq : boxSigner.MeanSq id (24500 ^ 2) ∧ ¬boxSigner.MeanSq id (24499 ^ 2) := by
  have h : ∀ i, mean (boxSigner.draw ()) (fun p => ENNReal.ofReal ((id p.1 i : ℝ) ^ 2)) = _ := fun i =>
    (mean_map _ _ _).trans (boxInt_meanSq 6 (-42434) 84868 i)
  refine ⟨fun _ i => (h i).le.trans ?_, fun x => ?_⟩
  · rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal (by norm_num)
  · have := (h 0).ge.trans (x () 0)
    rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_le_ofReal_iff (NNReal.coe_nonneg _)] at this
    norm_num at this

/-- **Control: a key-free response.** Let the shown value `x` be drawn with no regard to the key or the challenge, as an
accepted response is after exact rejection sampling. Then the rounded mean is 0, whatever the key is. -/
theorem keyFree (ℓ Q B : ℕ) (v : ℝ≥0) (St α : Type) (P : Signer St α Poly) (st : St) (x : α → Vec ℓ ℤ) (hQ : 0 < Q)
    (hv : 0 < v) (hx : P.MeanSq x v) :
    (P.run uniform Q st).toOuterMeasure {L | average 49 (L.map fun p => (p.2, x p.1)) ≠ 0 ∧ Regular 49 B x L} ≤
      ENNReal.ofReal (bound ℓ 49 Q v 0 B) := by
  have h := Main.averaging ℓ 49 Q 0 B v St α P st uniform x 0 (by norm_num) hQ hv uniform_fair (by simp [size]) hx
  have e : ∀ c : Poly, scale c (0 : Vec ℓ ℤ) = 0 := fun c => by funext i; simp [scale, ringMul]
  simpa only [shown, e, add_zero] using h

/-- **Control: signs that are not fair.** With the one challenge `1` of weight 1 and the one nonce `(1, …, 1)`, the mean of
`c* x` is wrong in each run of each length, though the nonce has mean square 1. -/
theorem unfair (Q : ℕ) (hQ : 0 < Q) :
    ((⟨fun _ => pure ((), ()), fun _ _ => ()⟩ : Signer Unit Unit Poly).run (pure (Pi.single 0 1)) Q ()).toOuterMeasure
      {L | average 1 (shown (fun _ => (1 : Vec 1 ℤ)) 0 L) ≠ 0} = 1 := by
  rw [PMF.toOuterMeasure_apply_eq_one_iff]
  intro L hL h
  have hn := length_of_mem_run _ _ _ _ L hL
  have h1 : ∀ p ∈ shown (fun _ => (1 : Vec 1 ℤ)) 0 L, scale (conj p.1) p.2 0 = 1 := fun p hp => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
    have : x.2 = Pi.single 0 1 := (PMF.mem_support_pure_iff _ _).1 (mem_of_mem_run _ _ _ _ L hL x hx).1
    have e : scale x.2 (0 : Vec 1 ℤ) = 0 := by funext i; simp [scale, ringMul]
    rw [e, this, scale_conj, sum_eq_single 0]
    · simp [coef, ix, Fin.modNat]
    · simp +contextual
    · simp
  have h2 := congrFun h 0
  have hl : (shown (fun _ => (1 : Vec 1 ℤ)) 0 L).length = Q := by simp [shown, hn]
  rw [average, List.map_congr_left h1, List.map_const', hl] at h2
  have : (Q : ℝ) ≠ 0 := by positivity
  simp [this] at h2

end LowerBounds.Leak.Witness
