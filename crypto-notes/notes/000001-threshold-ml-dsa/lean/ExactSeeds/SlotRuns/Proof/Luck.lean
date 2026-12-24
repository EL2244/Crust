import ExactSeeds.SlotRuns.Proof.LuckStep
import ExactSeeds.SlotRuns.Proof.LuckStart
import ExactSeeds.SlotRuns.Proof.Plan
/-! Bad steps are rare, so the two middle games are close. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof
open Classical Finset Function Common Engine Setup
open scoped ENNReal

theorem hopMid_of (step : Step) : HopMid := by
  intro X E μ α B n hn F hF
  have run := run_potential (h := X.mid μ) (h' := X.shown μ) (I := Inv μ none) (Bad := X.Breaks μ)
    (Φ := fun s => Phi μ s.1.1 s.1.2 s.2.2) (K := Sized n) (o := hashing) (o' := offering) (step X μ)
    (fun _ _ _ _ _ i ha hb k => k.step i.ground ha hb) (fun _ _ _ _ _ i ha _ k => phi_step i.ground ha k)
    (F := fun r => if r.2.2.1.foul then 1 else F (r.1, r.2.1.2.signed, r.2.1.2.given))
    (F' := fun r => ind (¬ r.2.2.1.2.foul) * F (r.1, r.2.2.1.1.signed, r.2.2.1.1.given))
    (fun r => by split_ifs; exacts [le_rfl, hF _])
    (fun a s t i => by
      rw [if_neg i.tied.fair.1, ind_pos i.tied.fair.2, one_mul, i.tied.same]
      exact le_rfl)
    (p := B) (bound_hashing hn) (hn.2.2.1.of_le fun x => by rcases x with _ | x <;> [skip; cases x] <;> simp [offering])
    inv_start ⟨by simp [leftStart, Tab.size, Tab.dom], by simp [leftStart, used, Mem.start]⟩
  refine run.trans ?_
  rw [show Phi μ X.leftStart.1.1 X.leftStart.1.2 X.leftStart.2.2 = 0 from phi_start, zero_add, mul_add, add_right_comm, ← add_mul,
    add_assoc]
  refine add_le_add le_rfl (add_le_add ?_ le_rfl)
  rw [← mul_div_assoc]
  refine ENNReal.div_le_div_right ?_ _
  have : n.calls + n.offers ≤ 3 * X.G.all n := by unfold all; nlinarith
  calc _ ≤ ((3 * X.G.all n : ℕ) : ℝ≥0∞) * X.G.all n := mul_le_mul_left (by exact_mod_cast this) _
    _ = _ := by push_cast; ring
end ExactSeeds.SlotRuns.Proof
