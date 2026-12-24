import ExactSeeds.Prep.Witness.Passes
import ExactSeeds.Prep.Witness.Fills
/-! # Witness: a batch among nine holders gives output inside the bound -/
noncomputable section
namespace ExactSeeds.Prep.Witness
open Classical Finset Design
open Common (q mean ind)
open SeedEngine.Setting (real sampler)
open scoped ENNReal

/-- **A batch gives output inside the bound.** On the first request all honest targets get a result whose public values say that the
attempt gives output, but for a chance of `2⁻³⁴`, on the engine and over the preparation. -/
theorem outputs_met (κ : Key) (known : κ.design.setting.Table) (h : κ.design.Sound) : let X := κ.profile; let p := κ.plan known
    let fails (x : κ.design.setting.Dg × κ.design.setting.Replies × (κ.design.setting.H → Option κ.design.setting.Result)) :=
      ind (¬ ∀ j, p.Honest j → ∃ out ∈ x.2.2 j, κ.picker.reading.gives p.prog out.shown .low 0)
    κ.picker.reading.req p.prog = request false ∧ mean ((real X).law (p.run X)) fails ≤ 1 / 2 ^ 34 ∧
      mean ((κ.picker.world h X (sampler tools)).law (p.run X)) fails ≤ 1 / 2 ^ 34 := by
  have read : κ.read (program (κ.order false 0)) = κ.order false 0 :=
    κ.read_of (P := program (κ.order false 0)) (a := none) (if_neg fun c => c.2.2 rfl)
  have req : κ.picker.reading.req (κ.plan known).prog = request false :=
    congrArg (Option.elim · _ Order.r) ((if_pos (congrArg program read)).trans (congrArg some read))
  obtain ⟨real, ideal⟩ := Proof.outputs _ _ h _ κ.design_ok _ κ.serves (q ^ 11) (Nat.one_le_pow _ _ (by decide))
    (realized_met κ).2.2.2.2.2.1 _ (κ.plan_fits known) rfl fun g => g .low 0
  rw [req] at real ideal
  have lt := SeedEngine.Proof.whole_paired κ.paired (realized_met κ).2.2.2.2.2.2.2.1 (passes_met κ known h).2.2.2.1
  have two := add_le_add (node_le κ false 0) (first_gives κ)
  have sum : (1 : ℝ≥0∞) / 2 ^ 220 + 1 / 2 ^ 35 + .ofReal (1 / 2 ^ 120) ≤ 1 / 2 ^ 34 := by
    rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_ofReal (by positivity)]
    simp only [ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_one]
    norm_num
  exact ⟨req, real.trans (two.trans (le_self_add.trans sum)),
    (ideal _ (.inr rfl)).trans ((add_le_add two (ENNReal.ofReal_le_ofReal lt.le)).trans sum)⟩
end ExactSeeds.Prep.Witness
