import ExactSeeds.Prep.Statement.Program
import SeedEngine.Proof.PlainWires
/-! # The wires of a batch stand in the first slot and read carried wires that the program names -/
noncomputable section
namespace ExactSeeds.Prep.Witness
open Classical Finset Function Batch Lines Design
open SeedEngine (Setting)
open SeedEngine.Setting (Wire)
open SeedEngine.Proof.Plain
open scoped BigOperators

variable {N : ℕ} {D : Design N} {P : D.setting.Program} {b : Prop} {k k' : SeedEngine.Kind D.base.H D.base.σ}
/-- The wire is placed, and it stands in the first slot. -/
def Fine (P : D.setting.Program) (b : Prop) (w : D.setting.Wire k) : Prop := P.Placed b w ∧ w.slot = D.base.base

theorem Fine.add {w w' : D.setting.Wire k} (h : Fine P b w) (h' : Fine P b w') : Fine P b (w.add w') :=
  ⟨placed_add P h.1 h'.1 (h.2.trans h'.2.symm), h.2⟩
theorem Fine.map {w : D.setting.Wire k} (h : Fine P b w) (m : D.setting.Replies → k.Map k') : Fine P b (w.map m) :=
  ⟨placed_map P h.1 m, h.2⟩
theorem fine_public (c : D.setting.Replies → k.W) : Fine P b (Wire.public' (G := D.setting) D.base.base c) :=
  ⟨placed_public P _ _, rfl⟩
theorem fine_linear {α : Type} [Fintype α] {w : α → D.setting.Wire k} (h : ∀ a, Fine P b (w a)) (c z) :
    Fine P b (linear w c z) := by
  unfold linear
  induction (univ : Finset α).toList with
  | nil => exact fine_public _
  | cons a l ih => exact ((h a).map _).add ih
theorem fine_kept (p o) : Fine P b (Design.kept p o) := ⟨placed_held P _ _ _ _, rfl⟩
variable (y : D.Order)
theorem fine_column (c) : Fine P b (column y c) := ⟨placed_known P _ _ _, rfl⟩
theorem fine_rows (s c z) : Fine P b (rows y s c z) := fine_linear (fun x => fine_column y (s, x)) _ _
theorem fine_bit (ρ x) : Fine P b (bitWire y ρ x) := fine_linear (fun a => by split <;> exact fine_kept ..) _ _
theorem fine_part (Q i t) : Fine P b (partWire y Q i t) := fine_rows y _ _ _
theorem fine_power (u l e) : Fine P b (powerWire y u l e) := by
  unfold powerWire
  split_ifs
  exacts [fine_public _, fine_rows y _ _ _, fine_kept _ _]
theorem fine_drawn (l) : Fine P b (drawnWire (D := D) l) := ⟨placed_drawn P _ _, rfl⟩
theorem fine_leader (l d i) : Fine P b (leaderBit y l d i) := ⟨placed_known P _ _ _, rfl⟩
theorem fine_out (s x w) (h : outWire y s x = some w) : Fine P b w := by
  replace h := (Option.ite_none_right_eq_some.1 h).2
  unfold outForm at h
  split at h
  · cases h; exact (fine_part ..).map _
  · cases h; exact (fine_part ..).map _
  · split_ifs at h
    cases h
    exact ((fine_drawn _).add (fine_public _)).add ⟨placed_ofSet P _ _ _, rfl⟩
  · cases h; exact (fine_linear (fun _ => fine_power ..) _ _).map _
  · cases h; exact (fine_rows ..).map _
  · cases h; exact fine_bit ..
  · cases h; exact fine_bit ..
  · cases h; exact fine_bit ..
  · cases h
theorem fine_side (ι) : Fine P b (side y ι) := by
  obtain ⟨_, c | l, rfl⟩ := ι <;> simp only [side] <;> split_ifs
  exacts [((fine_column ..).map _).add (fine_public _), fine_public _, (fine_drawn _).add (fine_public _), fine_public _]

/-- The attempts name parts with indices below the bound. -/
def Near : Prop := ∀ p ∈ y.r.attempts, p.1.2 < D.n ∧ p.2.2 < D.n
variable {y}
theorem Near.address (h : Near y) {x} (hx : Carries y x) : ∃ a, address y x = some a ∧ a.slot = D.base.base := by
  have mem : y.r.attempts.getD x.1 default ∈ y.r.attempts := by
    rw [List.getD_eq_getElem _ _ hx.1]
    exact List.getElem_mem _
  refine ⟨_, dif_pos ?_, rfl⟩
  split_ifs
  exacts [(h _ mem).1, (h _ mem).2]
theorem Near.nonce (h : Near y) (x) : Fine (program y) b (nonceWire y x) := by
  unfold nonceWire
  dsimp only
  split_ifs with c
  · obtain ⟨a, ha, hs⟩ := h.address c
    exact ⟨placed_carry _ ((if_pos ⟨rfl, c⟩).trans ha) hs, rfl⟩
  all_goals exact fine_part ..
theorem Near.diff (h : Near y) (l) : Fine (program y) b (diffWire y l) := (fine_linear (fun _ => h.nonce _) _ _).add (fine_rows ..)
end ExactSeeds.Prep.Witness
