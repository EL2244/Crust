import Sylvanite.Spec.Math.Final.TransferFamily
import Sylvanite.Spec.Final.Play
import Sylvanite.Proof.Math.Final.AverageRom
import Sylvanite.Proof.Math.Final.Rebase
import Sylvanite.Proof.Math.Final.TransferRefineGames
/-! Code that refines a scheme under every function plays, on average, the scheme's games. -/
open ENNReal MeasureTheory
namespace Sylvanite.Final
open Model Scheme
open Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] {Leak α : Type}

namespace Model.Slices
variable {M : Model Q R} (N : M.Slices)

example [DecidableEq Q] (H : ∀ q, R q) : (rom (Q := Q) (R := R)).slice H = Final.fixed H := rfl

theorem mean_apply (c : M.Prog α) (a : α) : Final.mean (fun H => (N.slice H).run c a) = M.run c a := by
  simpa only [Pr, Set.ofPred_eq_eq_singleton, PMF.toOuterMeasure_apply_singleton] using
    N.mean c (· = a)

theorem mean_real (T : Scheme Q R Leak) (A : M.Adv Srv (Srv.Ans Leak) α) (a : α) :
    Final.mean (fun H => T.real (M := N.slice H) A a) = T.real A a := by
  rw [Scheme.real, ← N.mean_apply]
  exact mean_congr fun H => by rw [Scheme.real, serve_re (M := M)]

variable {S : (∀ q, R q) → Scheme Q R Leak} {S' : Scheme Q R Leak} (ρ : ∀ H, (S H).Refines S' H)
include ρ

theorem real (A : M.Adv Srv (Srv.Ans Leak) α) (a : α) :
    Final.mean (fun H => (S H).real (M := N.slice H) A a) = S'.real A a := by
  rw [Scheme.real, ← N.mean_apply]
  refine mean_congr fun H => ?_
  rw [(ρ H).real (N.fixed H), Scheme.real, serve_re (M := M)]

theorem withClients (lim) (A : Env M Leak α) (a : α) :
    Final.mean (fun H => (S H).withClients (M := N.slice H) lim A a) = S'.withClients lim A a := by
  rw [Scheme.withClients, ← N.mean_apply]
  refine mean_congr fun H => ?_
  rw [(ρ H).withClients (N.fixed H), Scheme.withClients, serve_re (M := M)]

theorem pwAdv (g p) (A : M.Adv Pw (Pw.Ans Leak) Bytes) :
    Final.mean (fun H => (S H).pwAdv (M := N.slice H) g p A) = S'.pwAdv g p A := by
  rw [Scheme.pwAdv, ← N.mean_real]
  refine mean_congr fun H => ?_
  rw [(ρ H).pwAdv (N.fixed H)]
  exact congrArg (fun c => S'.real (M := N.slice H) c true)
    (pw_re (M := M) N.init (N.step H) S' g p A)

theorem verifAdv (lim) (A : Env M Leak α) :
    Final.mean (fun H => (S H).verifAdv (M := N.slice H) lim A) = S'.verifAdv lim A := by
  rw [Scheme.verifAdv, ← N.mean_apply]
  refine mean_congr fun H => ?_
  rw [(ρ H).verifAdv (N.fixed H), Scheme.verifAdv, serve_re (M := M)]; rfl

theorem uniqAdv (lim) (A : Env M Leak α) :
    Final.mean (fun H => (S H).uniqAdv (M := N.slice H) lim A) = S'.uniqAdv lim A := by
  rw [Scheme.uniqAdv, ← N.mean]
  refine mean_congr fun H => ?_
  rw [(ρ H).uniqAdv (N.fixed H), Scheme.uniqAdv, serve_re (M := M)]

theorem keyAdv (good) (A : Env M Leak α) :
    Final.mean (fun H => (S H).keyAdv (M := N.slice H) good A) = S'.keyAdv good A := by
  rw [Scheme.keyAdv, ← N.mean_apply]
  refine mean_congr fun H => ?_
  rw [(ρ H).keyAdv (N.fixed H), Scheme.keyAdv, serve_re (M := M)]; rfl

end Model.Slices

omit [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] in
theorem Scheme.Refines.play {S S' : Scheme Q R Leak} {H} (ρ : S.Refines S' H) {M : Model Q R}
    (hM : M.Fixed H) (good) : S.play good M = S'.play good M := by
  simp only [Scheme.play, Play.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext A; rw [ρ.real hM]
  · funext lim A; rw [ρ.withClients hM]
  · funext g p A; exact ρ.pwAdv hM g p A
  · funext lim A; exact ρ.verifAdv hM lim A
  · funext lim A; exact ρ.uniqAdv hM lim A
  · funext A; exact ρ.keyAdv hM good A

omit [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] in
theorem play_fixed_eq {S S' : Scheme Q R Leak} {H} (ρ : Nonempty (S.Refines S' H)) (good) :
    S.play good (fixed H) = S'.play good (fixed H) := ρ.elim fun ρ => ρ.play .fixed good

/-- Code that refines `S'` under every function plays, on average, the games of `S'` in the
random-oracle model. -/
theorem playMean_eq [DecidableEq Q] {S : (∀ q, R q) → Scheme Q R Leak} {S' : Scheme Q R Leak}
    (h : ∀ H, Nonempty ((S H).Refines S' H)) (good) :
    playMean S good = S'.play good (rom Q R) := by
  have ρ := fun H => (h H).some
  simp only [playMean, Scheme.play, Play.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · funext A; exact Slices.rom.real ρ A true
  · funext lim A; exact Slices.rom.withClients ρ lim A true
  · funext g p A; exact Slices.rom.pwAdv ρ g p A
  · funext lim A; exact Slices.rom.verifAdv ρ lim A
  · funext lim A; exact Slices.rom.uniqAdv ρ lim A
  · funext A; exact Slices.rom.keyAdv ρ good A

end Sylvanite.Final
