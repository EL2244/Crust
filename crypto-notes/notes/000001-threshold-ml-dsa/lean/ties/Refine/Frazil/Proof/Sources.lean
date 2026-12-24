import Refine.Frazil.Proof.Sources.Gather
/-! # The claims on sources.rs -/
noncomputable section
namespace Refine.Frazil
open Aeneas Aeneas.Std Rust frazil Refine.SeedEngine Sources

theorem positions_holds : Positions := fun W => ⟨name_spec,
  by simp [nats, sources.R, sources.R_COIN, sources.GAMMA, sources.LABELS, sources.LABEL_BLOCKS],
  fun y i hy hi => ⟨attempt_spec W y hy, kit_spec W y hy, coin_spec W y hy, step_spec W i hi, seed_spec W y i hy hi,
    keeper_key_spec W y i hy hi, keeper_blind_spec W y i hy hi, coin_key_spec W y i hy hi, verdicts_spec W y hy⟩⟩
theorem signed_met : ∃ k p, Seeded k ∧ k.tag.signed.val ≠ [] ∧ Tabled p ∧ Serving p p.signers.val ∧ Serves k.terms p := by
  let z : Array U8 64#usize := .repeat 64#usize 0#u8
  let one (x : U32) : alloc.vec.Vec U32 := .from [x] (by have := usize_big; simp; omega)
  let p : profile.Profile := ⟨.Three, 5#usize, 9#usize, 3#usize, 3#usize, .make 2#usize [6#usize, 7#usize], 11#usize, .Three, 0#u32,
    392721505934#u64, false, .Signers, 2#usize, 31#u32, false, .None, 0#u8⟩
  have sv : Serving p p.signers.val := ⟨rfl, by decide, by decide⟩
  refine ⟨⟨⟨9#usize, 3#usize, z, .Aes, 3#usize⟩, 0#usize, z, .new _, one 6#u32, .from [.repeat 32#usize 0#u8] (by have := usize_big; simp; omega),
    .new _, .new _, ⟨.new _, 2#usize, 31#u32, one 6#u32⟩, .Run, z, none⟩, p, ⟨by unfold Valid; decide, by decide, ⟨rfl, by decide⟩, by decide,
      .inr ⟨rfl, by decide⟩⟩, by simp [one], ⟨⟨_, rfl, rfl, by rw [if_pos (show Three p from rfl)]; decide⟩,
      by rw [if_pos (show Three p from rfl)]; rfl, rfl, .inr sv, nofun, nofun, fun c => absurd rfl c, fun c => absurd rfl c⟩, sv, rfl, rfl, rfl⟩
theorem signed_holds [X : frazil.Ext] : Signed := ⟨fun _ hk => ⟨hk.seeded, hk.tag.2.2.2⟩, fun _ _ hk => ⟨seeded_on hk, signed_on hk⟩, form_spec,
  fun W _ nm hk => Refine.SeedEngine.Proof.pieces_new_on (X := X.toSeedEngine) W hk.seeds.1 hk.seeds.2 nm, signed_met⟩
theorem weights_holds : Weights := fun _ _ hk => ⟨overQ_spec hk, overP_spec hk, overE_spec hk⟩
theorem spares_holds : Spares := fun _ _ R _ _ _ hk hx => mend_spec R hk hx
theorem expands_holds : Expands := fun _ _ R _ rid a b hk ha hb hs =>
  ⟨expand_spec R hk rid a b ha hb hs, expand_under_spec R hk rid a b ha hb hs⟩

end Refine.Frazil
