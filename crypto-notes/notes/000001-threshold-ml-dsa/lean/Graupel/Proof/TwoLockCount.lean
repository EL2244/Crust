import Common.Tools.Prog
import Graupel.LockHides.Proof.Cost
import Graupel.Proof.Layer.Box.Spec
import Shared.Gauss.Lemmas.GadgetFreshGraupel
open Common.Hop Graupel.Lock
namespace Graupel.Proof.Two.Lock
export Graupel.Lock (Rules Few Setting answering calls_moment calls_none few_step mass own_of put_keys readCell serve_idle serve_late serve_opens serve_ready serve_spends plantCount spots_le)
end Graupel.Proof.Two.Lock
noncomputable section
namespace Graupel.Proof.Two.Lock
open Classical Function Common Graupel.Proof.Hops
variable {S : Setting}

theorem solver_sends (T : Tools) (m B) : Sends (fun _ => false) ((reduction S m).run B) (S.cap * (plantCount m * 64)) := by
  refine (T.passes _ _ _ _ _ _ _ _ _ _ _ _ (T.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (solver_reads m)).1).2.1 B _ ?_
  refine own_of (reduction S m) _ _ (fun s => (S.cap - s.1.count) * (plantCount m * 64)) _ (fun _ _ _ => le_rfl) (serve_spends _
    (fun t τ x s => Law.calls_mono (calls_moment _ (a := 0) (b := 0) (d := plantCount m * (64 * 1) + 0) ?_ ?_ ?_ t τ x s)
      (by omega : 0 + (0 + (plantCount m * (64 * 1) + 0)) ≤ plantCount m * 64)) ?_) (fun _ _ _ => trivial) B
  · exact fun _ _ _ _ _ _ => trivial
  · exact fun _ _ => calls_none (fun _ => calls_call _ le_rfl) _
  · exact fun _ _ _ => calls_add (calls_each fun _ => calls_each fun _ => calls_one _) fun _ _ _ => trivial
  · exact fun _ _ _ _ _ => calls_sample _
theorem profiles (T : Tools) : Cost := by
  refine ⟨fun S m => ⟨solver_reads m, solver_steps m, solver_sends T m⟩, spots_le, ?_, by
    rw [mass, show (2 : ℝ) ^ 384 = 16 * 2 ^ 380 by rw [show 384 = 4 + 380 from rfl, pow_add]; norm_num,
      div_mul_cancel_left₀ (by norm_num), one_div]⟩
  have three : (3 : ℝ) ≤ 2 ^ (1.6 : ℝ) := by
    rw [← pow_le_pow_iff_left₀ (by norm_num) (by positivity) (n := 5) (by norm_num), ← Real.rpow_natCast (_ ^ _),
      ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [show (83.6 : ℝ) = (82 : ℕ) + 1.6 by norm_num, Real.rpow_add (by norm_num), Real.rpow_natCast]
  linarith
end Graupel.Proof.Two.Lock
