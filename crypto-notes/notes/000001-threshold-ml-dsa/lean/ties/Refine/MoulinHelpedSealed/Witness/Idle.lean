import Refine.MoulinHelpedSealed.Proof.TransferMean
import MoulinHelped.Proof.LinkMachBase
import MoulinHelped.Witness.Runs.LiarsHost2
/-! # An attacker that makes no call -/
noncomputable section
namespace Refine.MoulinHelpedSealed
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped MoulinHelped.Sealed.OnBytes Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinHelped.Sessions (types holding Shares Room Memory)
open Refine.Helped (Tables Rest upper slice storedBytes Laid Formed part Here)
open Moulin.Proof.Box (Ora)
variable {G : Setup} {V α : Type}
open MeasureTheory
open scoped ENNReal

/-- The game around an attacker that makes no call. -/
def idle (N : Setting G V) (win : Goal (layered N.form) α) (a : α) : Octets G Prop :=
  Common.Prog.bind (MoulinHelped.Sealed.OnBytes.onBytes N).setup fun y : (types G V).Pub × (Party G → Store G × Desk G V) × Unit =>
    let w : Log (layered N.form) := ⟨y.1, G.corrupt.toList.map .corrupt⟩
    (fun b => b ∧ Budget w) <$> ((win a ⟨w, fun i => ((y.2.1 i).1, ({} : Desk G V)), ()⟩).via N.oracle : Octets G Prop)
def onDrawn : (z : Octet G) → Prog Refine.Helped.Point Refine.Helped.Point.Ans (Octet.Ans G z)
  | .inl z => .ask (.inl z) .ret | .inr (.inl f) => .ask (.inr f) .ret | .inr (.inr x) => .ret x.law.support_nonempty.some
theorem chance_pos {N : Setting G V} (K : Kem) (r : Rest) (win : Goal (layered N.form) α) (a : α) (d : Refine.Helped.Drawn)
    (h : True ∈ (fixed (table (tablesOf K r d)) (idle N win a)).support) : 0 < chance N K r win fun _ => pure a := by
  have := countable_drawn
  have _ : ∀ z : Refine.Helped.Point, DiscreteMeasurableSpace z.Ans := fun _ => ⟨fun _ => trivial⟩
  have at' (d : Refine.Helped.Drawn) : fixed d ((idle N win a).via onDrawn) = fixed (table (tablesOf K r d)) (idle N win a) :=
    Linking.Mch.fixed_via _ _ _ (fun z => by rcases z with z | z | z <;> rfl) _
  have same (d : Refine.Helped.Drawn) : play N (tablesOf K r d) win (fun _ => pure a) = fixed d ((idle N win a).via onDrawn) := by
    rw [at', idle, play, playWith]; erw [Hop.fixed_bind]
    refine congrArg _ (funext fun y => (PMF.pure_bind ..).trans ?_)
    rw [Hop.fixed_map]; simp
  have supp (z : Refine.Helped.Point) : d z ∈ (Refine.Helped.Point.dist z).support := by
    rcases z with z | z <;> cases z <;> exact PMF.mem_support_uniformOfFintype _
  have pos : lazy Refine.Helped.Point.dist ((idle N win a).via onDrawn) (fun _ => none) True ≠ 0 :=
    (PMF.mem_support_iff _ _).1 (_root_.Moulin.Base.Four.Wit.Walk.Walk.lazy supp (MoulinHelped.Witness.walk_of_mem_fixed d _ (at' d ▸ h)) _ nofun)
  rw [← avg_true, lazy_eq_integral] at pos
  refine ENNReal.toReal_pos (fun e => pos (le_zero_iff.1 (le_of_le_of_eq (le_iInf fun u => le_iInf fun _ => le_iInf fun hu => ?_) e))) (ne_top_of_le_ne_top
    ENNReal.one_ne_top (iInf_le_of_le (fun _ => 1) (iInf_le_of_le measurable_const (iInf_le_of_le (fun d => PMF.coe_le_one _ _) ?_))))
  · refine lintegral_mono fun d => le_trans (le_of_eq ?_) (hu d)
    exact (avg_true _).trans (congrArg (· True) (same d).symm)
  · have : IsProbabilityMeasure Refine.Helped.Drawn.dist := by unfold Refine.Helped.Drawn.dist; infer_instance
    simp
end Refine.MoulinHelpedSealed
