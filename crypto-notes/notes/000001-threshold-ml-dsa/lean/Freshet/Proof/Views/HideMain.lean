import Freshet.Proof.Views.HideAll
import Freshet.Proof.Views.HideBad
/-! # Two locks: the bound on the flag

The game's flagged run is the run of the step with lock calls under `hostA` (`badMass_eq`). That run and the named run
are coupled until the named run is bad, a hit of the lock or a collision of its tables, and the game's flag is up only
where the named run is bad (`la_le_ln`). The named run is bad with chance at most the loss of the locks (`ln_bad_le`):
its guesses hit with chance at most their number over `|F|` (`Lin.hits_le`), and its tables collide with the chance of
a birthday bound. -/
noncomputable section
namespace Freshet.Views
open Common ShortLived Classical Finset Function
open scoped ENNReal

variable {St : Setting}

/-- **The flagged run is the run with lock calls.** -/
theorem badMass_eq (𝒜 : Adversary St) : badMass St 𝒜 = mean (unif (Rho × Mat)) fun a =>
    mean (lawWith (hLA St a) (𝒜 a) (laStart St)) fun r => ind r.2.2.2 := by
  unfold badMass
  refine congrArg _ (funext fun a => ?_)
  have hfl : fullLocks (St := St) (fun _ => none) (fun _ => none) = fun _ => none := by funext v; simp [fullLocks]
  have h0 : absJ (laStart St) = j1Start St := by
    simp [absJ, laStart, j1Start, absS, hfl, State.empty]
  have hI : LAInv (laStart St) := fun v => Or.inl ⟨rfl, rfl, rfl⟩
  rw [← h0, ← lawWith_abs_inv absJ (fun x u hu => hLA_abs a x u hu) (fun x u hu => hLA_inv a x u hu) (𝒜 a) hI, mean_map]
  rfl

/-- **The game's flag is up only where the named run is bad.** -/
theorem la_le_ln (hV : St.Valid) (𝒜 : Adversary St) (a : Rho × Mat) :
    mean (lawWith (hLA St a) (𝒜 a) (laStart St)) (fun r => ind r.2.2.2) ≤
      mean (lawWith (hLN St a) (𝒜 a) (lnStart St)) (fun r => ind (BadN r.2)) :=
  la_le_ln' hV 𝒜 a

/-- **The named run is bad with chance at most the loss of the locks.** -/
theorem ln_bad_le (_hV : St.Valid) (𝒜 : Adversary St) (qG qV : ℕ) (hG : ∀ a, (𝒜 a).Calls Move.isG qG)
    (hVt : ∀ a, (𝒜 a).Calls Move.isVote qV) (a : Rho × Mat) :
    mean (lawWith (hLN St a) (𝒜 a) (lnStart St)) (fun r => ind (BadN r.2)) ≤
      ENNReal.ofReal (lockLoss St (gCalls St qG qV)) :=
  ln_bad_core 𝒜 qG qV hG hVt a

/-- **The bound that the lock's hiding must give.** -/
theorem badBound : BadBound := by
  intro St 𝒜 qG qV hV hG hVt
  rw [badMass_eq]
  calc mean (unif (Rho × Mat)) (fun a => mean (lawWith (hLA St a) (𝒜 a) (laStart St)) fun r => ind r.2.2.2)
      ≤ mean (unif (Rho × Mat)) (fun _ => ENNReal.ofReal (lockLoss St (gCalls St qG qV))) :=
        mean_mono _ fun a _ => (la_le_ln hV 𝒜 a).trans (ln_bad_le hV 𝒜 qG qV hG hVt a)
    _ = _ := mean_const _ _
end Freshet.Views
