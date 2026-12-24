import Fips204.Proof.RoundTrips
import Refine.MoulinMajorityFull.Stock.Proof.Verify
import Refine.MoulinMajorityFull.Stock.Statement.Plain
import Refine.MoulinMajorityFull.Witness.Top.Control
/-! # A control: a program that loses by a forgery

The program of Witness.Top.Control stores a share of the zero key with no approval. A signature with a zero commitment hash,
the zero vector and no hints passes under this key if H is zero at four inputs, which has a chance above 0. -/
noncomputable section
namespace Refine.MoulinMajorityFull.Stock
open Classical Function Common Shared.Games Moulin.Proof MoulinMajority TopWitness MeasureTheory
open scoped ENNReal

theorem zero_serves : ¬ Short (fun _ => 0) := by unfold Short; decide +kernel
/-- The encoding of a zero commitment hash, the zero vector and no hints. -/
def zeroSignature : Bytes :=
  Fips204.sigEncode Fips204.ml65 (.replicate 48 0) (.replicate _ (.replicate _ 0)) (.replicate _ (.replicate _ false))
theorem zero_decoded : zeroSignature.length = 3309 ∧ Fips204.sigDecode Fips204.ml65 zeroSignature =
    (.replicate 48 0, .replicate _ (.replicate _ 0), some (.replicate _ (.replicate _ false))) :=
  (Fips204.roundTrips_hold Fips204.ml65 (.inr (.inl rfl))).2.2 _ _ _ List.length_replicate (fun i j => by simp)
    (by simp [Fips204.weight, Vector.count_replicate])
theorem decoded_zero : decoded zeroSignature = ⟨.replicate 48 0, 0, fun _ => false⟩ := by
  rw [decoded_eq zero_decoded.2]
  unfold Fips204.toSig
  congr 1 <;> funext i <;> simp [Fips204.toVec, modq]
/-- The four inputs of H that Verify reads, if each answer is zero. -/
def read4 : List Bytes := [PK.encode ⟨0, 0, 0⟩, .replicate 64 0 ++ formatted [] [],
  .replicate 64 0 ++ w1Encode fun _ => useHint false 0, .replicate 48 0]
theorem take_zero : take 64 (fun _ => 0) = List.replicate 64 0 ∧ take 48 (fun _ => 0) = List.replicate 48 0 := by decide +kernel
theorem zero_accepts (g : Tables) (hg : ∀ y ∈ read4, g.H y = fun _ => 0) (r : Saved) (h1 : r.rho = 0) (h2 : r.t = 0) :
    Accepts g (r.pk g).encode [] zeroSignature [] := by
  have ct : zeroSignature.take 48 = .replicate 48 0 := Eq.trans
    ((show ∀ s : Bytes, s.take 48 = (decoded s).ct from fun s => by rewrite [decoded, Fips204.sigDecode_form]; rfl) _) (congrArg Sig.ct decoded_zero)
  have t1 : (r.pk g).t1 = 0 := funext fun i => by simp [Saved.pk, h2, high_form, modpm]
  have key : (r.pk g).encode = PK.encode ⟨0, 0, 0⟩ := by rw [PK.encode_form, PK.encode_form, t1, show (r.pk g).rho = 0 from h1]
  refine (accepts_iff g r [] _ [] ?_).2 ⟨by simp, zero_decoded.1, by rw [zero_decoded.2]; rfl, ((verifies_iff g _ _ _).1 ?_).1⟩
  · rw [ct, show g.ora (.h (.replicate 48 0)) = _ from hg _ (by simp [read4])]; exact zero_serves
  · rw [Fips204.fixed_accepts, Fips204.pure_eq_true, decoded_zero, show (xof g).out = g.H from funext (out_eq g), key, t1]
    refine ⟨⟨(Finset.sup_lt_iff (by decide)).2 fun i _ => by simp [centred], ?_⟩, by simp [Common.weight]⟩
    rw [hg (PK.encode ⟨0, 0, 0⟩) (by simp [read4]), take_zero.1, hg (_ ++ formatted [] []) (by simp [read4]), take_zero.1]
    simp only [Mat.app, scale, ringMul, Pi.sub_apply, Pi.zero_apply, mul_zero, Finset.sum_const_zero, Fin.val_zero,
      Nat.cast_zero, zero_mul, sub_zero]
    rw [hg _ (by simp [read4]), take_zero.2]

/-- The attacker brings the program to store its share, asks for the hash of the committee and names the zero signature. -/
def forger : Attacker big (Forgery big) := fun pk =>
  .ask (.committee 0 (committeeOf pk)) fun _ =>
  .ask (.spawn j1 (committeeOf pk) (List.replicate 64 0) 0 calm) fun _ =>
  .ask (.ask j1 .withdrawVouches calm 0) fun _ =>
  .ask (.fn (.hash (encode [label "cohort", committeeOf pk]))) fun a => .ret ⟨j1, a, [], [], zeroSignature⟩
theorem play_forges (g : Tables) (hg : ∀ y ∈ read4, g.H y = fun _ => 0) : (PMF.uniformOfFintype (Party big → Dig)) seed0 ≤
    (play kitB 1 bad g forger).toOuterMeasure {e | ¬ e.2.broke ∧ ForgesUnapproved kitB g e.1 e.2} := by
  set R := committeeOf (keysOf seed0) with hR
  set w0 : World bad g := { pk := keysOf seed0, seeds := seed0 }
  have h1 := step_committee g w0 R (fits_committee g seed0 seed0_ne)
  set w1 : World bad g := { w0 with committees := (0, R) :: w0.committees }
  have h2 := step_spawn g w1 R (List.replicate 64 0) ⟨(0, R), List.mem_cons_self .., rfl⟩ (List.length_replicate ..)
  set w2 : World bad g := { w1 with
    proc := update w1.proc j1 (some (R, false)), calls := update w1.calls j1 0, made := w1.made + 1,
    started := update w1.started j1 (w1.made, R) }
  have h3 := step_ask g w2 R (by simp only [w2, update_self]; try rfl) (by simp only [w2, update_self])
    (fun _ => rfl) (by rw [hR, committee_length]; norm_num)
  have run : distOn (fun x w => (PMF.uniformOfFintype (Fin 3 → Sixty)).map fun u => World.move kitB 1 bad g u x w)
      (forger (keysOf seed0)) w0 = PMF.pure (⟨j1, g.call (.hash (encode [label "cohort", R])), [], [], zeroSignature⟩,
        (World.move kitB 1 bad g 0 (.ask j1 .withdrawVouches calm 0) w2).2) := by
    simp only [forger, distOn, ans_pure, PMF.pure_bind]
    rw [h1]; dsimp only; rw [h2]; rfl
  rw [play, PMF.toOuterMeasure_bind_apply]
  refine le_trans ?_ (ENNReal.le_tsum seed0)
  show _ ≤ _ * (distOn _ (forger (keysOf seed0)) w0).toOuterMeasure _
  rw [run, PMF.toOuterMeasure_pure_apply, if_pos, mul_one]
  rw [h3]
  refine ⟨Bool.false_ne_true, ⟨(rec0 R).clear, ⟨rfl, by rw [clear_committee]; rfl, (rec0 R).bytes g, ?_,
    by rw [clear_called]; exact rec0_read g R (committee_form g seed0 seed0_ne)⟩,
    zero_accepts g hg _ (by simp only [Saved.clear, rec0]) (by simp only [Saved.clear, rec0])⟩, ?_⟩
  · simp only [update_self]; rfl
  · rintro i ⟨e, he, -, -, f, ec⟩
    rcases List.mem_cons.1 he with rfl | he
    · cases ec
    · cases he

theorem forges_holds : ForgesHolds := by
  refine ⟨bad, forger, fun _ => by simp [forger, Law.Calls, Move.isOra], fun _ => by simp [forger, Law.Calls, Move.isOra], fun r => ?_⟩
  have : IsProbabilityMeasure Drawn.dist := by unfold Drawn.dist; infer_instance
  let zero : (z : Point) → Set z.Ans := fun | .inl (.h _) => {fun _ => 0} | _ => Set.univ
  let s : Finset Point := (read4.map fun y => .inl (.h y)).toFinset
  let D : Set Drawn := Set.pi s zero
  have mD : MeasurableSet D := MeasurableSet.pi s.countable_toSet fun _ _ => MeasurableSpace.measurableSet_top
  have one (z : Point) (v : z.Ans) : (Point.dist z).toMeasure {v} = Point.dist z v :=
    PMF.toMeasure_apply_singleton _ _ MeasurableSpace.measurableSet_top
  have pD : Drawn.dist D ≠ 0 := by
    rw [Drawn.dist, Measure.infinitePi_pi _ fun _ _ => MeasurableSpace.measurableSet_top]
    refine Finset.prod_ne_zero_iff.2 fun z hz => ?_
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hz)
    exact fun h => absurd ((one (.inl (.h y)) _).symm.trans h) ((PMF.mem_support_iff _ _).1 (PMF.mem_support_uniformOfFintype _))
  have c0 : (PMF.uniformOfFintype (Party big → Dig)) seed0 ≠ 0 := (PMF.mem_support_iff _ _).1 (PMF.mem_support_uniformOfFintype _)
  refine ENNReal.toReal_pos (lt_of_lt_of_le (pos_iff_ne_zero.2 (mul_ne_zero c0 pD))
    (le_iInf fun u => le_iInf fun _ => le_iInf fun hu => ?_)).ne' ?_
  · rw [← lintegral_indicator_const mD]
    refine lintegral_mono fun d => Set.indicator_le (fun d hd => le_trans (play_forges _ fun y hy => ?_) (hu d)) d
    exact hd _ (List.mem_toFinset.2 (List.mem_map.2 ⟨y, hy, rfl⟩))
  · refine ne_top_of_le_ne_top ENNReal.one_ne_top (iInf_le_of_le (fun _ => 1) (iInf_le_of_le measurable_const
      (iInf_le_of_le (fun d => TopWitness.outer_le_one _ _) ?_)))
    rw [lintegral_const, measure_univ, mul_one]
end Refine.MoulinMajorityFull.Stock
