import Flurry.Proof.GuardDom
import Common.MLDSA
import Common.Prog
import Common.Dist
import Common.Oracle
import Common.Tools.Mean
import Common.Basic
import Common.Laws
/-! # Guards: on a run whose invitations differ, the guarded code wins as often as the code without guards -/
noncomputable section
open Common
namespace Flurry
open Classical Finset Function Guard
open scoped ENNReal
namespace Guard
variable {G : Setting} (A : Mat)
/-- The verifier's calls, with its verdict and what it recomputes. -/
def verdict (rho : Rho) (f : Forgery G) : StateT (Mid G) (Prog _ (Plain G)) (Prop × Read) := do
  let ok ← verify (code A).callH f.pk f.msg f.sig; let x ← recompute (code A).callH f.pk f.msg f.sig
  pure (ok ∧ f.r.pk = f.pk.encode ∧ (f.pk.rho = rho → f.pk.A = A), x)
theorem still_verdict (rho f) : Still (verdict (G := G) A rho f) :=
  Still.bind ((still_recompute A _ _ _).bind fun _ => (still_fips A _).bind fun _ => .pure _) fun _ =>
    (still_recompute A _ _ _).bind fun _ => .pure _
theorem ends_eq (g) (W : Forgery G → Prop → Read → Mem G → Mid G → Prop) (rho f s) : ends g (code A) A W rho f s =
    mean (Common.fixed g (verdict A rho f s.2)) fun r => ind (W f r.1.1 r.1.2 s.1 r.2) := by
  have : reading (code A) A W rho f = (fun p => W f p.1 p.2) <$> verdict A rho f := by
    simp only [reading, verdict, map_eq_pure_bind, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
  rw [ends, this]
  show mean (Common.fixed g (verdict A rho f s.2 >>= fun r => pure (W f r.1.1 r.1.2, r.2))) _ = _
  simp only [fx_bind, fx_pure, mean_bind, mean_pure]
theorem ends_guard (g) (W : Forgery G → Prop → Read → Mem G → Mid G → Prop) :
    ends g (guard (code A)) A W = ends g (code A) A W := rfl
end Guard

theorem guards : Guards := fun G E 𝒜 => by
  refine (chance_le 1 0 fun g => ?_).trans_eq (by rw [one_mul, add_zero]; rfl)
  rw [one_mul, add_zero, mean_game, mean_game]
  refine mean_mono _ fun A _ => ?_
  rw [show (pure (Mid.empty 0) : PMF (Mid G)) = PMF.pure _ from rfl, mean_pure, mean_pure]
  refine mean_mono _ fun rho _ => ?_
  refine (worth_le_until (fun s => Tidy s.1 s.2) Bad
    (fun x s b r hr => (fx_leaves g (next_step rho A s.1 s.2 x) r hr).1 b)
    (fun x s j r hr => (fx_leaves g (next_step rho A s.1 s.2 x) r hr).2 j)
    (fun x s F j b hF => dom_step rho A j b x g F hF) (fun f s b => ?_) (fun f s => ?_) _ _).2 ?_
  · rw [ends_eq]
    refine le_zero_iff.1 (mean_le _ fun r hr => (ind_mono (p' := False) ?_).trans_eq ind_false)
    rintro ⟨good, new, -⟩
    rcases Bad.grew (m' := s.1) b (fx_leaves g (still_verdict A rho f s.2) r hr) (.refl _) with b | b | b
    exacts [b good.1, b good.2.1, b new]
  · rw [ends_guard, ends_eq, ends_eq]
    exact mean_mono _ fun r _ => ind_mono fun h => ⟨h.1, h.2.2⟩
  · constructor <;> simp [Mem.empty, Mid.empty, Kept.empty]
end Flurry
