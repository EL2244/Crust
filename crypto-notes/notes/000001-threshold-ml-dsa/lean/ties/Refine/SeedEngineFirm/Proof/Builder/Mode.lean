import Refine.SeedEngineFirm.Statement.Program
import Refine.SeedEngine.Proof.Full.Firm
import Refine.SeedEngine.Proof.Full.Rules.Wider
/-! # The mode of firm programs -/
noncomputable section
namespace Refine.SeedEngineFirm.Builder
open Aeneas Aeneas.Std seed_engine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch
open seed_engine.program hiding Ring Unit
open Full (Firm FormRing WireRing Held Formed Fine)

scoped instance firmMode : Full.Mode := ⟨true⟩
variable {c : Program} {n : ℕ}
theorem Serves.form {r : Ring} (h : Serves r) : FormRing r := h.imp id fun x => ⟨rfl, x⟩
theorem Has.held {w : ℕ} (h : Has c w) : Held c w := h
theorem Named.formed {f : Form} (h : Named c f) : Formed c f := ⟨fun _ => rfl, h.1, h.2⟩
theorem firm_some (h : Firm c n) : ∃ F, c.plan.firm = some F := Option.isSome_iff_exists.1 h.mode
theorem tallies_same : Batch.tallies = tallies := rfl
theorem tallies_onFirm {f : firm.Firm → firm.Firm} (hf : ∀ F, (f F).tallies = F.tallies) : tallies (onFirm f c).plan = tallies c.plan := by
  unfold tallies onFirm; cases c.plan.firm <;> simp [hf]
theorem fixed_onFirm {f : firm.Firm → firm.Firm} (hf : ∀ F, (f F).span = F.span ∧ (f F).audit = F.audit ∧ (f F).locks = F.locks) :
    Full.fixedOf (onFirm f c).plan = Full.fixedOf c.plan := by
  unfold Full.fixedOf onFirm; cases c.plan.firm <;> simp [hf]
/-- A change of the firm part alone. -/
theorem firm_onFirm (h : Firm c n) (f : firm.Firm → firm.Firm) (hf : ∀ F ∈ c.plan.firm, Full.Extra c.plan.nodes.val.length
    c.plan.steps.val.length c.plan.ties.val.length c.growth.tallies.val c.follows c.plan.checks.val n (f F))
    (hr : lastReveal c.plan ≤ lastReveal (onFirm f c).plan) : Firm (onFirm f c) n :=
  { h with
    mode := (Option.isSome_map ..).trans h.mode
    extra := fun _ e => let ⟨F, x, y⟩ := Option.map_eq_some_iff.1 e; y ▸ hf F x
    rounds := ⟨h.rounds.1.trans (max_le_max le_rfl hr), h.rounds.2⟩ }
theorem firm_onSame (h : Firm c n) (f : firm.Firm → firm.Firm) (ht : ∀ F, (f F).tallies = F.tallies)
    (hf : ∀ F ∈ c.plan.firm, Full.Extra c.plan.nodes.val.length c.plan.steps.val.length c.plan.ties.val.length c.growth.tallies.val c.follows
      c.plan.checks.val n (f F)) : Firm (onFirm f c) n :=
  firm_onFirm h f hf (by unfold lastReveal; rw [tallies_onFirm ht])
theorem reveal_eq (P : Plan) : Full.revealOf P = lastReveal P := rfl

end Refine.SeedEngineFirm.Builder
