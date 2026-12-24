import ExactSeeds.SlotBatch.Statement.Ideal
import ExactSeeds.SlotBatch.Proof.ValuesLate
/-! # The forward draw of a page -/
noncomputable section
namespace ExactSeeds.SlotBatch.Prep.Proof
open Classical Finset Function ExactSeeds.SlotBatch.Proof.Batch
open Batch hiding pick
open Common hiding law
open SeedEngine (Setting)
open SeedEngine.Setting (known)
open scoped BigOperators ENNReal

variable {N : ℕ} {B : Batch.Program N}
variable {G : Setting} [G.Chosen] {Δ : Dealing B} (K : Link G Δ) (L : Reading G N) (A : Mat) (s : G.Func) (rid : G.Dg) (R : G.Record)
/-- The same page, with the openings first and the residues given them. -/
def opensGiven : PMF (Page K) := do
  let r := L.req R.req.prog
  let o ← openings B r; let (k, f, g, ζ) ← ideal B r
  let y : Page K := ⟨o, ← K.spare R.req.prog, Classical.arbitrary _, R, false, false⟩
  let ξ ← redraw B ((y.note K L A s rid).start (heldParts (L.start Δ.rule R.req.prog R.car) r)) o (o.parts B r k f g)
  pure { y with a := K.build R.req.prog (known (s.streams R.req.prog rid)) y.ε { ξ with mask := ζ } (← Δ.rest r) }
theorem opens_eq (hB : B.Sound) : opens K L A s rid R = opensGiven K L A s rid R := ext_mean fun φ => by
  simp only [opens, opensGiven, mean_bind', mean_pure', opensOn_eq]
  refine Eq.trans (congrArg _ (funext fun ε => mean_after SlotBatch.Proof.batchLaw hB
    ((K.note L A R.req.prog (known (s.streams R.req.prog rid)) ε R.named R.stage .blank).start
      (heldParts (L.start Δ.rule R.req.prog R.car) (L.req R.req.prog))) fun o _ ξ =>
    mean (Δ.rest (L.req R.req.prog)) fun κ => φ ⟨o, ε, K.build R.req.prog (known (s.streams R.req.prog rid)) ε ξ κ, R, false, false⟩)) ?_
  simp only [after, mean_bind', mean_pure']
  refine Eq.trans ?_ ((congrArg _ (funext fun o => mean_comm (ideal B _) (K.spare _) _)).trans
    (mean_comm (openings B _) (K.spare _) _)).symm
  rfl
variable {K L A s rid R} in
theorem opens_record {y : Page K} (m : y ∈ (opens K L A s rid R).support) : y.R = R ∧ y.drawn = false ∧ y.mended = false := by
  simp only [opens, bind, PMF.mem_support_bind_iff, pure, PMF.mem_support_pure_iff] at m
  obtain ⟨_, -, _, -, _, -, rfl⟩ := m
  exact ⟨rfl, rfl, rfl⟩
theorem opens_law (hB : B.Sound) : (opens K L A s rid R).map (·.o) = openings B (L.req R.req.prog) := ext_mean fun φ => by
  simp only [opens_eq K L A s rid R hB, opensGiven, mean_map, mean_bind', mean_pure', mean_const]
theorem pages : Pages := fun _ _ _ _ _ K L A s rid R hB => opens_law K L A s rid R hB
end ExactSeeds.SlotBatch.Prep.Proof
