import Refine.SeedEngineFirm.Proof.Slots.Laws
import Refine.SeedEngine.Proof.Hash
/-! # The coins of a check -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Slots
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)


theorem class_byte (ring : Ring) : program.firm.class ring ⦃ c =>
    bytes [IScalar.hcast .U8 (read_discriminant c : Isize)] = le 1 (classOf ring) ⦄ := by
  cases ring <;> simp only [program.firm.class, spec_ok, classOf] <;> refine List.cons_eq_cons.2 ⟨Fin.ext ?_, rfl⟩ <;>
    simp [IScalar.hcast_val_eq, read_discriminant, firm.pads.Class.read_discriminant]
theorem coins_spec (g : Array U8 64#usize) (c : Usize) (ring : Ring) :
    firm.tally.coins g c ring ⦃ st => Gives st (coinsOf (bytes g.val) c.val ring) 0 ⦄ := by
  unfold firm.tally.coins
  refine spec_bind (class_byte ring) fun a ha => ?_
  simp only [lift, bind_tc_ok]
  refine spec_mono (oracle_spec _ _ (by constructor <;> decide +kernel)) fun r hr => ?_
  have e : le 2 (c.val % 2 ^ UScalarTy.U16.numBits) = le 2 c.val := le_mod 2 c.val
  rw [coinsOf, ← ha, ← e, ← UScalar.cast_val_eq, ← u16_to_le]
  simpa [SeedEngine.joined, Rust.parts] using hr
/-- The coins of the digest at a place of the views. -/
theorem view_coins {β : Type} (views : Slice (Array U8 64#usize)) (i c : Usize) (ring : Ring) (h : i.val < views.val.length)
    {k : mldsa.keccak.Stream → Result β} {post} (hk : ∀ st, Gives st (coinsOf (view views i.val) c.val ring) 0 → k st ⦃ post ⦄) :
    (do let a ← Slice.index_usize views i; let st ← firm.tally.coins a c ring; k st) ⦃ post ⦄ := by
  refine spec_bind (Slice.index_usize_spec views i h) fun a e => spec_bind (coins_spec a c ring) fun st g => hk st ?_
  rwa [view, getElem!_pos _ _ (by simpa using h), List.getElem_map, ← e]

end Refine.SeedEngineFirm.Slots
