import Sylvanite.Spec.Suite
import Sylvanite.Proof.Math.Passwords.WebProbeCost
import Sylvanite.Proof.Math.Passwords.WebProbeCells
import Sylvanite.Proof.Math.Passwords.WebProbeKeys
import Sylvanite.Proof.Math.Passwords.BridgeCostRun
import Sylvanite.Proof.HeadlinePasswordsRogueQ
import Sylvanite.Proof.Math.Final.TransferFamily
/-! `Unsounded` from its parts. -/
open ENNReal
namespace Sylvanite.Pw.Probe
open Final Final.Model Harden
variable {Leak : Type} {M : Model Bytes H} (shape : Bytes → Option Shape) (S : Scheme Bytes H Leak) (hard)

/-- The parts that tie the game to the cells. -/
structure Parts (M : Model Bytes H) : Prop where
  absent : ∀ past (A : Adv M Leak _ _ Bool),
    (probing shape true fun x _ => x).play S hard (unseen past A) = keyedRun shape S hard false A
  present : ∀ past (A : Adv M Leak _ _ Bool),
    adv ((probing shape false fun x _ => x).play S hard (unseen past A)) (keyedRun shape S hard true A) ≤
      (probing shape false fun _ w => w.passed).play S hard (unseen past A) true

variable {shape S hard}
theorem unsounded_of {loss} (k : KeyLaw M loss) (m : Monotone loss) (p : Parts shape S hard M) {cL cB cF c : ℕ}
    (hS : S.ClientCosts cL cB cF) (hc : cL + 2 * cB + 2 * cF + 8 ≤ c) :
    Unsounded (M := M) shape (fun g => g.play S hard) (fun b => b.hash + c * b.calls) fun T => 2 * loss T := fun past A b h => by
  have near own : Close (loss (b.hash + c * b.calls)) (keyedRun shape S hard own A) (runP M (onCells shape S hard own A)) := by
    have := k _ _ (cells_cost shape S hard hS own h.hash h.calls)
    rw [runP_prune] at this
    refine Close.mono ?_ (m (Nat.add_le_add_left (Nat.mul_le_mul_right _ hc) _))
    have e x : M.run (keyedBy x (onCells shape S hard own A).prune) = M.run (keyedBy x (onCells shape S hard own A)) := by
      unfold keyedBy Model.run; congr 1; funext t; rw [Comp.run_subst_prune]
    simpa only [e, keyedRun] using this
  refine (adv_triangle _ (keyedRun shape S hard true A) _).trans (add_le_add (p.present past A) ?_)
  beta_reduce
  rw [p.absent, two_mul]
  exact adv_le_of_close ((near true).trans (cells_same shape S hard A ▸ (near false).symm))

open Uc Nizk in
theorem unsounded_spec {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
    {c : ClientCfg P K} {k : KeyCfg P} {T : Final.Setting C (proofs C.hashes c k)} (s : Std T) (f : ℕ → Leak) {ok}
    (hM : M.Pointwise ok) {loss} (l : KeyLaw M loss) (m : Monotone loss) (p : ∀ S : Scheme Bytes H Leak, Parts shape S hard M) :
    Unsounded (M := M) shape (fun g => g.play (specOf T f) hard) (fun b => b.hash + 2 ^ 40 * b.calls) fun T => 2 * loss T :=
  fun past A b h => by
    simp only [play_lazy s f hM hard (probing_linear shape _ _)]
    exact unsounded_of l m (p _) (lazy_costs s f) (by norm_num) past A b h

section
open Suites Headline Quantum
variable (f : ℕ → Leak)

theorem unsounded_rom (s : SuiteId) (p : ∀ S : Scheme Bytes H Leak, Parts shape S hard Rom) :
    Unsounded (M := Rom) shape (s.D.played f hard) (fun b => b.hash + 2 ^ 40 * b.calls) fun T => 2 * (T / 2 ^ 256) :=
  have m : Monotone fun T : ℕ => (T : ℝ≥0∞) / 2 ^ 256 := fun _ _ h => by beta_reduce; gcongr
  unsounded_spec s.std f Pointwise.rom keyLaw_rom m p

theorem unsounded_qrom (R : Reg Final.Bytes) (s : SuiteId) (p : ∀ S : Scheme Bytes H Leak, Parts shape S hard (Qrom R)) :
    Unsounded (M := Qrom R) shape (s.D.played f hard) (fun b => b.hash + 2 ^ 40 * b.calls) fun T => 2 * (T / 2 ^ 126 + 1 / 2 ^ 256) :=
  have m : Monotone fun T : ℕ => (T : ℝ≥0∞) / 2 ^ 126 + 1 / 2 ^ 256 := fun _ _ h => by beta_reduce; gcongr
  unsounded_spec s.std f (Pointwise.extend _ _ _ (Pointwise.rom (Q := Final.Bytes) (R := Pw.H))) (keyLaw_qrom R) m p
end

end Sylvanite.Pw.Probe
