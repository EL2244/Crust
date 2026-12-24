import Potluck.BlackBox.PredGame
import Potluck.BlackBox.PredTables
import Potluck.Marked.Main
import Faest.Proof.MuPrpReal
import Faest.Proof.CSMain
import Faest.Proof.Tables.OK
/-! The theorems of `Potluck/Spec/BlackBoxPred.lean`. -/
namespace Faest
namespace BlackBox.Pred
open Prog hiding pure bind
open Quantum
open Ctx (ParamsOK)
variable {C : Ctx} {α : Type} {N : Nat} (H : Hash C.P.M)

theorem val_eq_ev (p : Prog C.O α) (f) : val H p f = Prog.ev H p f := by
  induction p with
  | pure a => rfl
  | unif n k ih => rw [val_unif]; exact avg_congr ih
  | query q k ih => exact ih _

theorem real_eq (κ) (p : Prog C.QPrpSig α) (f) :
    ((p.lift (hashOrPrp C H)).lift (S := PrpSig) (S' := Sig.empty) fun x => .pure (C.E κ x)).expect f =
      Prog.ev H (p.lift (C.qPrpRealOracle κ)) f := by
  induction p with
  | pure a => rfl
  | unif n k ih => simp only [lift_unif, expect_unif]; exact avg_congr ih
  | query q k ih =>
    cases q with
    | ro q => exact ih (H q)
    | prp x => exact ih (C.E κ x)

theorem ideal_eq (p : Prog C.QPrpSig α) (t f) :
    ((p.lift (hashOrPrp C H)).simulate (S := PrpSig) lazyPerm t).expect f = Prog.ev H (p.simulate C.qPrpIdealOracle t) f := by
  rw [← val_eq_ev, val, fix, lift_simulate, simulate_lift]
  congr 2; funext q t
  cases q with
  | ro q => rfl
  | prp x => exact (simulate_ask (S := PrpSig) lazyPerm x t).trans (pr_lift_embed _ _).symm

variable (P : Predictor C N) (j : Fin N)

/-- The chance of a hit on presignature `j` when its first `J` marked keys have uniform outputs. -/
noncomputable def stage (J : Nat) : Rat :=
  (C.keyGen (S := Sig.empty)).expect fun kp => Prog.ev H (Marked.hybrid C J kp.1 kp.2) (hit H P kp j)

theorem hit_nonneg (kp pa) : 0 ≤ hit H P kp j pa := expect_nonneg _ fun _ => ind_nonneg _

theorem real_stage (hP : ParamsOK C.P) (hM : Marked.OK C.P) {J} (hJ : J < C.nMarked) :
    C.prpReal (distinguisher C H P j J) = stage H P j J := by
  simp only [stage, ← Marked.marked_real hP hM hJ, expect_avg_comm]
  simp only [Ctx.prpReal, prob_eq, distinguisher, bind_eq, pure_eq, lift_bind, lift_pure, noOracle_eq, pr_lift_embed,
    expect_bind, expect_bits, expect_pure, real_eq, decide_eq_true_eq]
  rfl

theorem ideal_stage (hM : Marked.OK C.P) {J} (hJ : J < C.nMarked) :
    prpIdeal (distinguisher C H P j J) ≤ Marked.gamma * stage H P j (J + 1) := by
  simp only [prpIdeal, prob_eq, distinguisher, bind_eq, pure_eq, simulate_bind, simulate_pure, noOracle_eq,
    pr_simulate_embed, expect_bind, expect_pure, ideal_eq, decide_eq_true_eq, stage, ← expect_mul_left]
  exact expect_mono _ fun kp => Marked.marked_ideal hM hJ H kp.1 kp.2 (g := hit H P kp j) (hit_nonneg H P j kp)

theorem last_stage (hP : ParamsOK C.P) (hM : Marked.OK C.P) (hT : C.TablesOK) (hW : C.WtreeInjective) {g}
    (hg : Guesses C P g) : stage H P j C.nMarked ≤ (g : Rat) / 2 ^ (5 * C.P.lam) :=
  expect_le _ fun kp => Marked.hybrid_last hP hM hT hW H _ _ (hit_nonneg H P j kp) fun pub => by
    simp only [hit, ← expect_lsum]
    exact expect_le_on (guesses_length hg ..) fun l hl =>
      Rat.le_trans (lsum_ind_le_length (s := l) Enum.nodup fun _ _ h => h) (Rat.natCast_le_natCast.2 hl)

theorem pred_abstract (hP : ParamsOK C.P) (hM : Marked.OK C.P) (hT : C.TablesOK) (hW : C.WtreeInjective) {g}
    (hg : Guesses C P g) {η : Rat} (hη : 0 ≤ η) : probMixed H (predGame C N P) ≤ predBound C H N P g η := by
  rw [predBound, sumFin_eq, ← lsum_mul_left]
  refine Rat.le_trans (union_bound H P) (lsum_mono fun j _ => ?_)
  have z : ((C.keyGen (S := Sig.empty)).expect fun kp => val H (C.freshPresig kp.1 kp.2) fun p => hit H P kp j (p.pub, p.a)) =
      stage H P j 0 := by simp only [stage, Marked.hybrid_zero hP hM, val_eq_ev]
  have c := Marked.chain (n := C.nMarked) (P := stage H P j) hη fun J => ideal_stage H P j hM (J := J)
  have s : (Ctx.sumTo C.nMarked fun J => max 0 (stage H P j J - (1 + η) * prpIdeal (distinguisher C H P j J))) =
      Ctx.sumTo C.nMarked fun J => C.advPRP η (distinguisher C H P j J) :=
    congrArg List.sum (List.map_congr_left fun J hJ => by rw [Ctx.advPRP, real_stage H P j hP hM (List.mem_range.1 hJ)])
  have f := (Marked.factor_le (n := C.nMarked) hM.count.2.1).2
  rw [Rat.add_zero, Rat.one_mul] at f
  rw [s, mul_pow', Rat.mul_comm ((1 + η) ^ _)] at c
  have p : 0 ≤ (1 + η) ^ C.nMarked := Rat.pow_nonneg (Rat.add_nonneg (by decide) hη)
  have m (x : Rat) : 0 ≤ max 0 x := by clear c s z f p; grind
  rw [z]
  refine Rat.le_trans c (Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_right f p) ?_)
    (Rat.mul_le_mul_of_nonneg_left (Rat.add_le_add_right.2 (last_stage H P j hP hM hT hW hg))
      (Rat.mul_nonneg (by decide +kernel) p)))
  exact Rat.add_nonneg (expect_nonneg _ fun kp => ev_nonneg _ _ (hit_nonneg H P j kp)) (sumTo_nonneg (fun _ => m _) _)

theorem distinguisher_queries (hM : Marked.OK C.P) (J) : (distinguisher C H P j J).AtMost (fun _ => true) 32 := by
  simp only [distinguisher, bind_eq, pure_eq, noOracle_eq]
  refine Marked.zero_bind (pr_atMost_embed _) fun kp =>
    AtMost.bind (m := 0) ((Marked.marked_prp_queries hM J kp.1 kp.2).lift fun q => ?_) fun _ => (pr_atMost_embed _).map _
  cases q with
  | ro q => trivial
  | prp x => exact atMost_ask (S := PrpSig) (p := fun _ => true) x

end BlackBox.Pred
open BlackBox.Pred

theorem unpredictable : Unpredictable := fun s T b hT hW H _ P _ hg _ hη =>
  pred_abstract H P (faest_OK s T b hT).params (Quantum.Marked.ok s) hT hW hg hη

theorem unpredictableResources : UnpredictableResources := fun s T b => by
  have h := Quantum.Marked.ok s
  refine ⟨h.count.1, ?_, fun H _ P j J => distinguisher_queries H P j h J⟩
  split
  · next e => exact h.count.2.2.2 e
  · exact h.count.2.1

end Faest
