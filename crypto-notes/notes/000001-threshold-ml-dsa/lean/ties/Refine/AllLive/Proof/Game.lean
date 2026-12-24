import Refine.AllLive.Proof.Game.Top
import Refine.AllLive.Statement
import AllLive.Main
/-! # The game on the code is the model's game, and the model's bound holds for it -/
noncomputable section
namespace AllLive.Tie
open Classical Function MeasureTheory Common
open AllLive (Ora rows game)
variable {Y : Setup}

instance (z : Ora Y.r Y.φ.kem) : DiscreteMeasurableSpace z.Ans := ⟨fun _ => trivial⟩
instance (z : Ora Y.r Y.φ.kem) : Countable z.Ans := by
  rcases z with _ | x
  · infer_instance
  · cases x <;> first | infer_instance | (rename_i u; cases u <;> infer_instance)

theorem carried_of (h : Refines) : Carried := fun Y K A hr => by
  have each (g) : wins K A g = fixed g ((game Y.G).play (toModel A)) true := by
    exact wins_eq K g (fun d => let ⟨R, _, M, _⟩ := @h Y.φ (K.O g d) (K.X g d) (K.runs g d); ⟨R, M⟩) hr A
  refine ⟨each, ?_, fun _ _ => counted hr A⟩
  rw [Hop.chance_eq]
  obtain ⟨p, hp⟩ : ∃ p : Prog (Ora Y.r Y.φ.kem) Ora.Ans Bool, p = (game Y.G).play (toModel A) := ⟨_, rfl⟩
  rw [← hp] at each ⊢
  have one (p : PMF Bool) : avg p (fun b => if b then 1 else 0) = p true := by simp [avg, tsum_fintype]
  have mean : lazy Ora.law p (fun _ => none) true =
      ∫⁻ g, fixed g p true ∂Measure.infinitePi fun z : Ora Y.r Y.φ.kem => (Ora.law z).toMeasure := by
    simp only [← one]; exact drawn _ _ _ _ p _
  have ms : Measurable fun g : Y.Tables => fixed g p true := by simp only [← one]; exact measurable_fixed p _
  refine congrArg ENNReal.toReal (Eq.trans (le_antisymm ?_ ?_) mean.symm)
  · exact (iInf_le _ fun g => fixed g p true).trans ((iInf_le _ ms).trans (iInf_le _ fun g => (each g).le))
  · exact le_iInf fun u => le_iInf fun _ => le_iInf fun le => lintegral_mono fun g => (each g).ge.trans (le g)

theorem secure_of (h : Carried) : Secure := fun Y K A S α F q M Qh hr hC hS hh hα hπ hq hA hc hQ => by
  obtain ⟨-, e, counts⟩ := h Y K A hr
  exact e ▸ AllLive.unforgeable Y.G S α F (toModel A) _ M Qh (row_ok hr) hC hS hh hα hπ hq (counts q M hA) hc hQ
end AllLive.Tie
