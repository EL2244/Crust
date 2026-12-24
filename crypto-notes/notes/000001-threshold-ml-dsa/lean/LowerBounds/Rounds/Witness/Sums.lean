import LowerBounds.Rounds.Proof.Sums
/-! # Witnesses and controls for sums of sessions

At weight 60 two challenges sum to a third, and at weight 49 they do so with the shift $X^0$. Three sessions under a split
key meet the premises of `SumVerifies`. A sum that misses the challenge by the one term $X^0$ fails under every hint if the
commitment is not shifted. -/
noncomputable section
namespace LowerBounds.Rounds.Witness
open Classical Finset Common LowerBounds.Leak
attribute [local irreducible] Leak.Ball

theorem times_one (c : Poly) : times (mono 0) c = c := by
  funext k
  rw [times, sum_eq_single k]
  · simp [mono]
  · intro e _ he
    have h1 : ((k - e : Fin 256) : ℕ) ≠ 0 := fun h => he (sub_eq_zero.1 (Fin.ext h)).symm
    have h2 : mono 0 (k - e) = 0 := by
      simp only [mono, ZMod.val_zero]
      rw [if_neg h1.symm, if_neg (by omega)]
    simp [h2]
  · simp

/-- The polynomial with ones at the places from `lo` up to `hi`. -/
def run (lo hi : ℕ) : Poly := fun k => if lo ≤ k.val ∧ k.val < hi then 1 else 0

/-- **Control for parity.** At $\tau = 60$ two challenges sum to a challenge. -/
theorem two_combine : ∃ (c : Fin 2 → Poly) (c' : Poly), (∀ i, c i ∈ Leak.Ball 60) ∧ c' ∈ Leak.Ball 60 ∧
    ∑ i, times (mono 0) (c i) = c' := by
  refine ⟨![run 0 60, run 60 90 - run 30 60], run 0 30 + run 60 90, fun i => ?_, ?_, ?_⟩
  · fin_cases i <;> exact mem_ball.2 ⟨by decide +kernel, by decide +kernel⟩
  · exact mem_ball.2 ⟨by decide +kernel, by decide +kernel⟩
  · simp only [times_one, Fin.sum_univ_two]
    funext k; revert k; decide +kernel

/-- **Parity is no defence.** At $\tau = 49$ two challenges and the shift $X^0$ sum to a challenge. -/
theorem two_shifted : ∃ (c : Fin 2 → Poly) (c' : Poly), (∀ i, c i ∈ Leak.Ball 49) ∧ c' ∈ Leak.Ball 49 ∧
    ∑ i, times (mono 0) (c i) = c' - run 0 1 := by
  refine ⟨![run 1 50, run 50 74 - run 25 50], run 0 25 + run 50 74, fun i => ?_, ?_, ?_⟩
  · fin_cases i <;> exact mem_ball.2 ⟨by decide +kernel, by decide +kernel⟩
  · exact mem_ball.2 ⟨by decide +kernel, by decide +kernel⟩
  · simp only [times_one, Fin.sum_univ_two]
    funext k; revert k; decide +kernel

/-- At $\tau = 49$ three challenges sum to a challenge that equals none of them up to sign. -/
theorem three_combine : ∃ (c : Fin 3 → Poly) (c' : Poly), (∀ i, c i ∈ Leak.Ball 49) ∧ c' ∈ Leak.Ball 49 ∧
    ∑ i, times (mono 0) (c i) = c' ∧ ∀ i, c i ≠ c' ∧ c i ≠ -c' := by
  refine ⟨![run 0 49, run 49 66 + run 100 116 - run 0 16, run 66 82 - run 100 116 - run 16 33], run 33 82, fun i => ?_, ?_, ?_,
    fun i => ?_⟩
  · fin_cases i <;> exact mem_ball.2 ⟨by decide +kernel, by decide +kernel⟩
  · exact mem_ball.2 ⟨by decide +kernel, by decide +kernel⟩
  · simp only [times_one, Fin.sum_univ_three]
    funext k; revert k; decide +kernel
  · fin_cases i
    · exact ⟨fun h => absurd (congrFun h 0) (by decide +kernel), fun h => absurd (congrFun h 0) (by decide +kernel)⟩
    · exact ⟨fun h => absurd (congrFun h 0) (by decide +kernel), fun h => absurd (congrFun h 0) (by decide +kernel)⟩
    · exact ⟨fun h => absurd (congrFun h 16) (by decide +kernel), fun h => absurd (congrFun h 16) (by decide +kernel)⟩

/-- **The premises can be met.** Take any matrix, parts of $\mathbf{s}_1$ and an $\mathbf{s}_2$ of size at most 4, and three
sessions with the nonces `y`, `-y` and 0, whose challenges `d`, `-d` and $c^\ast$ meet $c^\ast$. Let the two parts of `y` have
sizes at most 170,000 and 20,000. The verifier accepts the sum with no hint. -/
theorem three_sign (H : Bytes → Out) (A : Mat) (sH sC : Vec 5 ℤ) (s2 : Vec 6 ℤ) (h1 : size sH ≤ 4) (h2 : size sC ≤ 4)
    (h3 : size s2 ≤ 4) (y : Pair) (hy : size y.1 ≤ 170000) (hy' : size y.2 ≤ 20000) (ρ : Rho) (msg : Bytes) (o : Out) :
    let pk := PK.of (ρ, A) (Common.image A (sH + sC, s2))
    let ct := take 48 (H (take 64 (H (take 64 (H pk.encode) ++ msg)) ++ w1Encode (highBits 0)))
    let c' := sampleInBall (H ct)
    let S : Sessions 3 := ⟨A, sH, sC, s2, ![y, -y, 0], ![sampleInBall o, -sampleInBall o, c'], fun _ => mono 0⟩
    accepts (fun x => (pure (H x) : Prog Empty (fun _ => Unit) Out)) 0 pk msg
      ⟨ct, modq (S.response c'), markHint pk.A pk.t1 (highBits 0) c' (modq (S.response c'))⟩ = pure True := by
  intro pk ct c' S
  have n : Common.image A y + Common.image A (-y) = 0 := by rw [← image_add, add_neg_cancel, image_zero]
  have e : S.target = 0 := by
    simp only [S, Sessions.target, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, image_zero, scale_zero, add_zero]
    rw [← Common.scale_add, n, scale_zero]
  have f (o : Out) : size (scale (sampleInBall o) sH) ≤ 196 := size_scale_challenge_int o h1
  have b : ∀ i, size (S.shown i) ≤ 170196 := fun i => by
    fin_cases i
    · have : size (y.1 + scale (sampleInBall o) sH) ≤ 170000 + 196 := (size_add_le _ _).trans (add_le_add hy (f o))
      simpa [S, Sessions.shown] using this
    · have : size (-y.1 + -scale (sampleInBall o) sH) ≤ 170000 + 196 :=
        (size_add_le _ _).trans (add_le_add (by rw [size_neg_eq]; exact hy) (by rw [size_neg_eq]; exact f o))
      simpa [S, Sessions.shown, neg_scale] using this
    · have : size (S.shown 2) ≤ 196 := by simpa [S, Sessions.shown] using f (H ct)
      exact this.trans (by norm_num)
  have b' : ∀ i, size (S.y i).2 ≤ 20000 := fun i => by
    fin_cases i
    · exact hy'
    · simpa [S, size_neg_eq] using hy'
    · exact size_zero.le.trans (by norm_num)
  obtain ⟨s1, s2'⟩ := sum_sizes_proof 3 S (fun _ => 0) (H ct) 170196 20000 4 (fun _ => rfl) b b' h2 h3
  have hm : S.miss c' = 0 := by simp [S, Sessions.miss, times_one, Fin.sum_univ_three]
  have v := sum_verifies_proof H 0 3 S 0 ρ msg
  simp only [e, zero_scale, sub_zero] at v
  refine v hm (s1.trans_lt (by norm_num)) (s2'.trans_lt (by norm_num)) ?_
  have hp := sum_point_proof 3 S c'
  rw [hm, zero_scale, sub_zero, e] at hp
  rw [weight, Nat.le_zero, card_eq_zero, filter_eq_empty_iff]
  intro i _
  have g := (natAbs_le_size (S.gap c') i).trans s2'
  have l : (decompose (0 : Fq)).2 = 0 := by decide +kernel
  have h1 := high_stable (0 : Fq) (-S.gap c' i) (by rw [l]; omega)
  change ¬decide (highBits (S.A.app (modq (S.response c')) - scale c' (scaleUp (high S.t))) i ≠ highBits 0 i) = true
  rw [hp]
  have q : highBits (0 - modq (S.gap c') : Vec 6 Fq) i = highBits 0 i := by
    change useHint false ((0 - modq (S.gap c') : Vec 6 Fq) i) = useHint false (0 : Fq)
    rw [← h1]; simp [modq]
  rw [q]; simp

/-- The matrix whose first column holds the constant $2^{22}$. -/
def wide : Mat := fun _ j k => if j = 0 ∧ k = 0 then 4194304 else 0

/-- **Control: a miss by one term.** Let $\mathbf{s}_H = (1, 0, \dots)$ be the whole key under `wide`, and let all nonces be
zero. If the challenges miss $c^\ast$ by $X^0$, no hint makes the sum valid at the commitment with no shift. -/
theorem miss_fails (k : ℕ) (c a : Fin k → Poly) (c' : Poly) (h : Vec 6 Bool) :
    let S : Sessions k := ⟨wide, Pi.single 0 1, 0, 0, fun _ => 0, c, a⟩
    S.miss c' = Pi.single 0 1 → ¬Valid S.A (high S.t) (highBits S.target) c' (modq (S.response c'), h) := by
  intro S hm hv
  have e : S.target = 0 := by simp [S, Sessions.target, image_zero, scale_zero]
  have m : modq (Pi.single 0 1 : Vec 5 ℤ) = (Pi.single 0 1 : Vec 5 Fq) := by
    funext i; by_cases hi : i = 0 <;> simp [modq, hi]
  have a1 : S.A.app (modq S.sH) = fun i => wide i.divNat 0 i.modNat := by
    show wide.app (modq (Pi.single 0 1)) = _
    rw [m, app_one]
  have l : low S.t = 0 := by
    have : S.t = fun i => wide i.divNat 0 i.modNat := by
      rw [← a1]; simp [S, Sessions.t, Common.image, modq_zero]
    funext i
    simp only [low_form, this, wide, true_and, Pi.zero_apply]
    split_ifs <;> decide +kernel
  have g : S.gap c' = 0 := by
    rw [Sessions.gap, l]; simp [S, scale_zero]
  have := hv.2 0
  rw [sum_point_proof k S c', e, g, hm, one_scale, a1, modq_zero] at this
  revert this
  show ¬useHint (h 0) (0 - 0 - 4194304) = useHint false 0
  cases h 0 <;> decide +kernel

end LowerBounds.Rounds.Witness
