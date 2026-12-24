import Potluck.Quantum.LiftStatic
/-! `RulesSuffice` for quantum forgers. -/
namespace Faest.Static.QRules
open Prog hiding pure bind val
open Thr (ex val ex_bind ex_pure)
open Quantum.Lift (Acts qProbWith_eq ev_ex)
variable {G : Group} (E : Setup G) (F : Prf G)

theorem never (hc : E.corrupt.length < G.t) (A : QuantumForger G) (H) :
    ((quantumPlay E A).against (realPrf F) []).runK H (qinit A.d) (fun r χ =>
      ind (r.1.2.1.2 ≠ [] ∧ (∀ sid, G.Coordinated (·.msg) r.1.2.2 sid) ∧ G.singleUse r.1.2.2 ≠ true) * qnorm χ) ≤ 0 := by
  obtain ⟨B, hB⟩ := Classical.axiomOfChoice fun pk => Classical.axiomOfChoice fun l =>
    Quantum.Lift.dequantise H (dead := (·.2 = [])) (z := ([], [])) rfl (A.run pk l) (qinit A.d)
  have a : Acts H (·.2.1.2 = []) (qinit A.d) (quantumPlay E A) (play E B) :=
    Acts.after G.C.keyGen fun kp => Acts.after (hashing (G.C.label kp.2)) fun lbl => Acts.after (G.deal ⟨kp.1⟩) fun sh =>
      ((hB kp.2 (E.leak sh)).1.simulate (oracles E kp.1 kp.2 lbl sh) {}).map (fun r => (kp.2, r.1, Glue.view E r.2)) fun _ h => h
  rw [a _ (realPrf F) [] _ fun r e => ind_false fun h => h.1 e, ev_ex]
  refine Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (expect_mono_on (g := fun _ => 0)
    (Rules.all_real H F (Rules.messages E H hc B) []) fun r h => ?_) (qnorm_nonneg _)) (by rw [expect_const, Rat.mul_zero]; exact Rat.le_refl)
  rw [ind_false fun k => k.2.2 (h k.2.1)]; exact Rat.le_refl

theorem fixed (hc : E.corrupt.length < G.t) (strong) (A : QuantumForger G) (H) :
    qProbWith H (quantumForges E F strong A) ≤ qProbWith H (quantumGame E F strong A) + qProbWith H (quantumBreaksRules E F A) + 0 := by
  refine Rat.le_trans ?_ (Rat.add_le_add_left.2 (never E F hc A H))
  have hm (pk msg l f) := Thr.Asm.ex_mapList H (Thr.Asm.noCoin_verify G.C pk msg) l f
  simp only [qProbWith_eq, quantumForges, quantumGame, quantumBreaksRules, qWithPrf, quantumExperiment, QProg.run, QProg.against,
    QProg.simulate_bind, QProg.simulate_ofProg, runK_bind, runK_ofProg, QProg.runK_pure, ev_ex, b2r_eq, bind_eq, pure_eq, simulate_bind,
    simulate_pure, Rules.sim_real, ex_bind, ex_pure, hm, ← runK_add, ← Rat.add_mul, Bool.and_eq_true, decide_eq_true_eq]
  refine runK_mono _ _ (fun r χ => Rat.mul_le_mul_of_nonneg_right ?_ (qnorm_nonneg _)) _
  refine Rat.le_trans (Rat.le_trans (ind_mono fun w => ?_) (ind_or_le _ _)) (Rat.add_le_add_right.2 (ind_or_le _ _))
  by_cases u : G.singleUse r.1.2.2 = true
  · exact .inl (.inl ⟨⟨⟨⟨u, w.1.1.1.2⟩, w.1.1.2⟩, w.1.2⟩, w.2⟩)
  by_cases c : ∀ sid, G.Coordinated (·.msg) r.1.2.2 sid
  · exact .inr ⟨List.ne_nil_of_length_pos (Nat.zero_lt_of_lt w.1.2), c, u⟩
  · exact .inl (.inr c)

end QRules

theorem qRulesSuffice : QRulesSuffice := fun _ E F hc strong A =>
  ⟨by simpa only [Rat.add_zero] using QRules.fixed E F hc strong A,
    by simpa only [Rat.add_zero] using Quantum.Lift.transfer (QRules.fixed E F hc strong A)⟩

end Faest.Static
