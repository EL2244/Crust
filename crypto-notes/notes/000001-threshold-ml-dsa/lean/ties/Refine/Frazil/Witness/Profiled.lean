import Refine.Frazil.Proof.Profiled
import Refine.Frazil.Proof.Families
import MoulinTables.Witness.Engine.Panels
import MoulinTables.Witness.Two.Engine.Panels
/-! # Rows of the crate meet the premises of the topmost bounds -/
noncomputable section
namespace Refine.Frazil.Witness
open Aeneas Aeneas.Std Rust frazil Refine.Frazil.Proof
open MoulinTables.Run.Witness (Topmost Below Met shaped any_topmost)

/-- The row 17 of 25 beside 8, in three rounds. -/
def largeRow : profile.Profile := ⟨.Three, 17#usize, 25#usize, 8#usize, 9#usize, Array.make 2#usize [12#usize, 17#usize], 12#usize, .Three, 0#u32, 395684158919#u64, false,
  .All, 8#usize, 0#u32, false, .None, 0#u8⟩
theorem largeRow_listed : Listed largeRow := by
  refine ⟨⟨bare_row ⟨_, rfl, rfl, ?_⟩ ?_ rfl rfl rfl ⟨rfl, rfl, rfl⟩, nofun⟩, rfl, ?_, rfl, rfl, rfl⟩
  all_goals simp [largeRow, Three, nats, Array.make, Spreads, Folds]

/-- **With the holders, panels, seeds, chains and ranking of this row,** deployments on one slot and on nine meet all premises of the bound on digests in three rounds, the bound holds with its figure,
and it is under 2^-93 on blank outputs. Circuits, layouts and readers are those of the model's witnesses, and not the crate's. -/
theorem largeRow_topmost : Listed largeRow ∧ ∀ index piece, ∀ κ ∈ [1, 9], ∃ F : MoulinTables.Run.Frame (modelOf largeRow index piece),
    Fintype.card F.R.Slot = κ ∧ F.most = 128 ∧ ∃ D : F.Deployment, Topmost D (chainsOf largeRow) ∧ Below D (chainsOf largeRow) ∧ Met D (chainsOf largeRow) := by
  refine ⟨largeRow_listed, fun index piece => ?_⟩
  obtain ⟨fit, -, -, ok⟩ := profiled_holds largeRow largeRow_listed.toTabled rfl rfl (by simp [Pulls, largeRow]) index piece
  rw [if_pos (show Three largeRow from rfl)] at ok
  have e : modelOf largeRow index piece = shaped (modelOf largeRow index piece).wide (modelOf largeRow index piece).narrow
    (MoulinTables.devs 17 (chainsOf largeRow)) := rfl
  have h := any_topmost _ _ fit (e ▸ ok.1)
  rw [e]
  exact h

/-! ## Two rounds -/
open MoulinTables.Two.Run.Witness (Site site_topmost nine_topmost)
open MoulinCores (bits)
/-- The profile of the model in two rounds. -/
abbrev twoOf (p : profile.Profile) (index : ℕ → ℕ) (piece : ℕ → ℕ → ℕ) : MoulinTables.Two.Profile := ⟨modelOf p index piece, rowOf p, p.last.val⟩
theorem site_of {p} (hp : Tabled p) (firm : p.firm = false) (all : p.seeds = .All) (lever : ¬ Pulls p 1) (two : ¬ Three p) (index piece) {κ} (hκ : κ ≤ 8) :
    Site (twoOf p index piece) κ := by
  obtain ⟨-, major, seeds, ok⟩ := profiled_holds p hp firm all lever index piece
  rw [if_neg two] at ok
  have z := hp.sizes
  refine ⟨ok, rfl, z.1, major, ⟨z.2.2.2.1, z.2.2.2.2.1.trans (by norm_num), hκ⟩, ?_, seeds⟩
  have k := congrArg Prod.snd hp.kind
  rw [if_neg two] at k
  show Nat.Prime p.last.val
  split_ifs at k <;> (dsimp only at k; rw [k]; norm_num)
/-- **Each row on all sets, in two rounds,** has a deployment on one slot that meets all premises of the bound on digests, with the holders, panels, seeds, chains, ranking and last prime of the row. -/
theorem twoRows_topmost : ∀ p, Tabled p → p.firm = false → p.seeds = .All → ¬ Pulls p 1 → ¬ Three p → ∀ index piece,
    ∃ F : MoulinTables.Two.Run.Frame (twoOf p index piece), Fintype.card F.R.Slot = 1 ∧ F.most = 128 ∧ ∃ D : F.Deployment,
      MoulinTables.Two.Run.Witness.Topmost D (chainsOf p) (1.002 * bits 94) ∧ MoulinTables.Two.Run.Witness.Below D (chainsOf p) (1.002 * bits 94) ∧
        MoulinTables.Two.Run.Witness.Met D (chainsOf p) := by
  intro p hp firm all lever two index piece
  obtain ⟨fit, major, -⟩ := profiled_holds p hp firm all lever index piece
  have z := hp.sizes
  exact site_topmost (site_of hp firm all lever two index piece (Nat.zero_le _))
    ⟨by have : 2 * p.f.val + 1 ≤ p.t.val := major; show p.f.val + 2 ≤ p.n.val; omega, z.2.2.2.2.1⟩ fit rfl
/-- The row 17 of 25 beside 8, in two rounds. -/
def largeTwo : profile.Profile := { largeRow with form := .Two, row := .Two, last := 101#u32, level := 201248897262#u64 }
theorem largeTwo_listed : Listed largeTwo := by
  refine ⟨⟨bare_row ⟨_, rfl, rfl, ?_⟩ ?_ rfl rfl rfl ⟨rfl, rfl, rfl⟩, nofun⟩, rfl, ?_, rfl, rfl, rfl⟩
  all_goals simp [largeTwo, largeRow, Three, nats, Array.make, Spreads, Folds]
/-- **The same on nine slots** for this row, with the figure 1.003 · 2^-117. -/
theorem largeTwo_topmost : Listed largeTwo ∧ ∀ index piece, ∃ F : MoulinTables.Two.Run.Frame (twoOf largeTwo index piece),
    Fintype.card F.R.Slot = 9 ∧ F.most = 128 ∧ ∃ D : F.Deployment,
      MoulinTables.Two.Run.Witness.Topmost D (chainsOf largeTwo) (1.003 * bits 117) ∧ MoulinTables.Two.Run.Witness.Below D (chainsOf largeTwo) (1.003 * bits 117) ∧
        MoulinTables.Two.Run.Witness.Met D (chainsOf largeTwo) := by
  refine ⟨largeTwo_listed, fun index piece => ?_⟩
  have lever : ¬ Pulls largeTwo 1 := by simp [Pulls, largeTwo, largeRow]
  have fit := (profiled_holds largeTwo largeTwo_listed.toTabled rfl rfl lever index piece).1
  have s := site_of largeTwo_listed.toTabled rfl rfl lever nofun index piece (le_refl 8)
  have e : twoOf largeTwo index piece = MoulinTables.Two.Run.Witness.shaped (modelOf largeTwo index piece).wide (modelOf largeTwo index piece).narrow
    (MoulinTables.devs 18 (chainsOf largeTwo)) := rfl
  have h := nine_topmost _ _ fit (e ▸ s)
  rw [e]
  exact h

end Refine.Frazil.Witness
