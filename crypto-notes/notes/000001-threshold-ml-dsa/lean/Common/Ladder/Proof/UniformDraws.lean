import Common.Ladder.Statement.UniformDraws
import Common.Ladder.Proof.OracleLaw
import Common.Tools.Hybrid
import Quantum.Lift.Proof.BallInverse
/-! # The computed answer in place of the exact draw -/
noncomputable section
namespace Common.Ladder
open Classical Function
open scoped ENNReal
attribute [local irreducible] Ball sampleInBall

theorem excess_of_near {α : Type} (p p' : PMF α) {e : ℝ≥0∞} (he : e ≠ ⊤)
    (h : ∀ o, (1 - e.toReal) * (p o).toReal ≤ (p' o).toReal) : excess p p' ≤ e := by
  refine le_trans (ENNReal.tsum_le_tsum fun o => (?_ : _ ≤ e * p o)) (by rw [ENNReal.tsum_mul_left, p.tsum_coe, mul_one])
  have t : e * p o ≠ ⊤ := ENNReal.mul_ne_top he (p.apply_ne_top o)
  rw [tsub_le_iff_left, ← ENNReal.toReal_le_toReal (p.apply_ne_top o) (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, t⟩),
    ENNReal.toReal_add (PMF.apply_ne_top _ _) t, ENNReal.toReal_mul]
  linarith [h o]
theorem excess_inverse {c : Chal} (hc : c ∈ Ball) :
    excess (given (unif Out) (sampleInBall · = c)) ((unif Out).map (BallInverse.sample c)) ≤ 1 / 2 ^ 400 :=
  excess_of_near _ _ (by finiteness) fun o => by
    rw [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_pow, ENNReal.toReal_ofNat]; exact BallInverse.near c hc o
/-- The oracle's table holds challenges of weight 49. -/
def InBall (U : Tab') : Prop := ∀ y c, U y = some c → c ∈ Ball
theorem inBall_step (y : Point) (U : Tab') (h : InBall U) : ∀ r ∈ (oneHost uniformBall y U).support, InBall r.2 ∧ r.1 ∈ Ball := by
  intro r hr
  cases e : U y with
  | some c => rw [oneHost_some _ e, PMF.mem_support_pure_iff] at hr; subst hr; exact ⟨h, h y c e⟩
  | none =>
    rw [oneHost_none _ e, PMF.mem_support_map_iff] at hr
    obtain ⟨c, hc, rfl⟩ := hr
    rw [uniformBall_eq, PMF.mem_support_uniformOfFinset_iff] at hc
    refine ⟨fun y' c' k => ?_, hc⟩
    by_cases l : y' = y
    · subst l; simp only [update_self, Option.some.injEq] at k; exact k ▸ hc
    · exact h y' c' (by simpa only [update_of_ne l] using k)
/-- A table program over the one oracle, as one host on both tables. -/
def atop (m : (x : Bytes) → Tab → One (Out × Tab)) (x : Bytes) (s : Tab × Tab') : PMF (Out × Tab × Tab') :=
  (lawWith (oneHost uniformBall) (m x s.1) s.2).map fun r => (r.1.1, r.1.2, r.2)
theorem atop_near (x : Bytes) (s : Tab × Tab') (h : InBall s.2) : excess (atop merged x s) (atop mergedRun x s) ≤ 1 / 2 ^ 400 := by
  refine (excess_map ..).trans ?_
  unfold merged mergedRun
  cases s.1 x with
  | some o => simp
  | none =>
    simp only [lawWith_sample_bind]
    refine (excess_bind_le_add _ _ fun o _ => ?_).trans_eq (by rw [excess_self, zero_add])
    cases parse x with
    | none => simp
    | some y =>
      simp only [lawWith_bind, lawWith_call]
      refine (excess_bind_le_add _ _ fun r hr => ?_).trans_eq (by rw [excess_self, zero_add])
      refine le_trans (le_of_eq ?_) ((excess_map _ _ fun o' : Out =>
        ((o, update (update s.1 (take 48 o) ((s.1 (take 48 o)).getD o')) x o), r.2)).trans (excess_inverse (inBall_step _ _ h r hr).2))
      simp only [lawWith_sample, lawWith_pure, PMF.bind_map, PMF.map_comp]; rfl
theorem mergedRun_calls (x : Bytes) (T : Tab) : (mergedRun x T).Calls (fun _ => true) 1 := by
  unfold mergedRun
  split
  · trivial
  · intro o
    show Prog.Calls _ (match parse x with | none => _ | some (mu, w1) => _) 1
    split
    · trivial
    · exact ⟨le_rfl, fun _ _ => trivial⟩
theorem point_near {n : ℕ} (ζ : ℕ) (A : Mat) (t : Vec 6 Fq) {p : P World.Target} (hp : p.Calls (fun _ => true) n) :
    win (oneHost uniformBall) ((core p).serve merged (fun _ => none) >>= fun r => check ζ A t r.1) (fun _ => none) ≤
      win (oneHost uniformBall) ((core p).serve mergedRun (fun _ => none) >>= fun r => check ζ A t r.1) (fun _ => none) +
        (n + 2 : ℕ) * (1 / 2 ^ 400) := by
  have hc : (core p).Calls (fun _ => true) (n + 2) :=
    calls_bind hp fun y => calls_bind (m := 0) (challengeOf_calls _ _) fun _ => trivial
  have e (m) : win (oneHost uniformBall) ((core p).serve m (fun _ => none) >>= fun r => check ζ A t r.1) (fun _ => none) =
      mean (lawWith (atop m) (core p) (fun _ => none, fun _ => none)) fun r => win (oneHost uniformBall) (check ζ A t r.1) r.2.2 := by
    rw [win_bind, lawWith_serve]
    exact mean_map (lawWith (atop m) (core p) (fun _ => none, fun _ => none)) (fun r => ((r.1, r.2.1), r.2.2))
      fun r => win (oneHost uniformBall) (check ζ A t r.1.1) r.2
  rw [e, e]
  refine (mean_le_add_excess _ _ fun _ => win_le_one ..).trans (add_le_add_right ?_ _)
  refine excess_lawWith (Inv := fun s => InBall s.2) (o := fun _ => true) (fun x s i r hr => ?_) (fun _ _ _ k => (k rfl).elim)
    (fun x s i _ => atop_near x s i) _ _ _ (law_calls_of_calls hc) (fun _ _ k => by cases k)
  obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  exact lawWith_keeps (Inv := InBall) (fun y U k r hr => (inBall_step y U k r hr).1) _ _ i a ha
theorem uniformDraws : UniformDraws := fun n B hB => by
  have one (m : (x : Bytes) → Tab → One (Out × Tab)) : stmsisOne uniformBall 724481 (fun A t => do
        let rho ← sample (unif Rho)
        let ((mu, w1, z), T) ← (B (rho, A) (-t)).serve m fun _ => none
        let ((_, c), _) ← (challengeOf call mu w1).serve m T
        pure (mu, spread w1 - (A.app z + scale c t), z, c)) =
      (mean (unif Mat) fun A => mean (unif (Vec 6 Fq)) fun t => mean (unif Rho) fun rho =>
        win (oneHost uniformBall) ((core (B (rho, A) (-t))).serve m (fun _ => none) >>= fun r => check 724481 A t r.1)
          fun _ => none).toReal := by
    simp only [stmsisOne, core, bind_assoc, serve_bind', pure_bind]
    rw [pr_one, win_sample_bind]
    simp only [win_sample_bind]; rfl
  have first : stmsisPublished (toOne B) ≤ stmsisPublished (toOneRun B) + (n + 2) / 2 ^ 400 := by
    have e : (((n : ℝ) + 2) / 2 ^ 400) = (((n + 2 : ℕ) : ℝ≥0∞) * (1 / 2 ^ 400)).toReal := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
        ENNReal.toReal_one, mul_one_div]; push_cast; rfl
    refine (one merged).trans_le (le_of_le_of_eq ?_ (congrArg₂ (· + ·) (one mergedRun) e).symm)
    refine toReal_le_add (mean_ne_top _ fun _ => mean_le_one _ fun _ => mean_le_one _ fun _ => win_le_one ..)
      (by finiteness) ?_
    simp only [← mean_add_const]
    exact mean_mono _ fun A _ => mean_mono _ fun t _ => mean_mono _ fun rho _ => point_near _ A t (hB _ _)
  obtain ⟨o1, o2⟩ := oneOracle 724481 n B (by norm_num) hB
  have o3 := uniform_ball.2.2.2 724481 _ _ o2
  refine ⟨first, ?_, fun A t => ?_⟩
  · push_cast at o3
    rw [add_assoc _ (2 : ℝ) 1, show (2 : ℝ) + 1 = 3 by norm_num] at o3
    unfold oracleLoss; unfold stmsisPublished at first ⊢
    generalize (2 : ℝ) ^ 400 = k at *; generalize (2 : ℝ) ^ 384 = l at *
    exact o1.trans (by linarith)
  · rw [toOneRun, sample_bind]
    intro rho
    refine calls_bind (calls_serve_one mergedRun_calls (hB _ _) _) fun ⟨⟨mu, w1, z⟩, T⟩ => ?_
    exact calls_bind (m := 0) (calls_serve_one mergedRun_calls (challengeOf_calls mu w1) T) fun _ => trivial
theorem halves_sum (x : Bytes) (m : ℕ) : ∑ i ∈ Finset.range (2 * m), 16 ^ i * halfByte x i =
    ∑ j ∈ Finset.range m, 256 ^ j * (x.getD (64 + j) 0).val := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have := (x.getD (64 + m) 0).2
    rw [mul_add, mul_one, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, add_assoc, halfByte, halfByte,
      show 2 * m / 2 = m by omega, show (2 * m + 1) / 2 = m by omega, show 2 * m % 2 = 0 by omega,
      show (2 * m + 1) % 2 = 1 by omega, pow_succ, pow_mul, mul_assoc, ← mul_add]
    congr 2; omega
theorem parsePlain : ParsePlain := fun x => by
  split_ifs with h
  · have e : w1Encode (fun i : Fin (6 * 256) => (halfByte x i : ZMod 16)) = x.drop 64 := by
      refine List.ext_getElem (by rw [w1Encode_len, List.length_drop, h]) fun j hj _ => Fin.ext ?_
      rw [w1Encode_len] at hj
      have s : ∑ i : Fin (6 * 256), ((halfByte x i : ZMod 16)).val * 2 ^ (4 * (i : ℕ)) =
          ∑ j ∈ Finset.range 768, 256 ^ j * (x.getD (64 + j) 0).val := by
        rw [← halves_sum, Finset.sum_range]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [ZMod.val_natCast, pow_mul, mul_comm, halfByte, Nat.mod_mod]; rfl
      simp only [w1Encode_form, bitPack, List.getElem_ofFn, Fin.val_ofNat, s, List.getElem_drop]
      rw [digit_sum (fun j => (x.getD (64 + j) 0).2) hj, List.getD_eq_getElem]
    conv_lhs => rw [← List.take_append_drop 64 x, ← e]
    exact parse_append (by rw [List.length_take, h]; rfl) _
  · cases e : parse x with
    | none => rfl
    | some y => exact absurd (parse_len e) h
end Common.Ladder
