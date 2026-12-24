import Refine.StatelessKeygen.Witness.Reach
import Refine.StatelessKeygen.Proof.SeedsMake1
import Refine.Stateless.Proof.RoundsBase
import Refine.StatelessKeygen.Proof.Coord.Stored
/-! # A coordinator starts -/
noncomputable section
namespace Refine.StatelessKeygen.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust Classical nunatak_stateless keygen.coordinator
open Refine.Stateless (Words64)

/-- Fresh bytes that are not zeros. -/
abbrev allOnes : Std.Array U8 32#usize := arr 32#usize 1
theorem not_zeros : code.same allOnes.to_slice (Array.repeat 32#usize 0#u8).to_slice = ok false := by
  obtain ⟨b, e, h⟩ := spec_imp_exists (Stateless.code_same_spec allOnes.to_slice (Array.repeat 32#usize 0#u8).to_slice)
  cases b
  · exact e
  · have := h.1 rfl
    rw [to_slice_val, bytes_arr] at this
    exact absurd (congrArg List.head? this) (by decide)
theorem coordinator_starts (w : Words64) : ∃ c, @Steered outside 0 c ∧ Coord.Shape 0 c := by
  obtain ⟨u, e, s⟩ := exPurpose
  obtain ⟨key, ek, k⟩ := exSlice (zeros 1952) (by simp)
  have st : ShortStart u key key (alloc.vec.Vec.new _).slice := ⟨s, k, k, (by decide : 0 < 2 ^ 20), nofun⟩
  obtain ⟨r, run, g⟩ := spec_imp_exists (@Coord.new_spec outside calls laws w _ _ _ allOnes _ st)
  suffices ∃ c, r = .Ok c from this.elim fun c hc => ⟨c, @Steered.new outside _ _ _ _ _ c st (hc ▸ run), g c hc⟩
  obtain ⟨b, eb, hb⟩ := spec_imp_exists (@well_formed_spec outside calls laws u)
  obtain rfl : b = true := hb.2 (e ▸ serves_purpose)
  have l : ¬ (key.len != ext.ID_PK_LEN) = true := by
    have := congrArg List.length ek
    have n : ext.ID_PK_LEN.val = 1952 := by unfold ext.ID_PK_LEN; rfl
    rw [bytes_length, zeros_length] at this
    simp [UScalar.eq_equiv, n, this]
  unfold Coordinator.new at run
  have i : @ext.identity_hash outside key = ok (arr 64#usize 0) := rfl
  have j : @ext.secret_hash outside key = ok (some (arr 64#usize 0)) := rfl
  simp only [i, j, bind_tc_ok, eb, if_true, l, Bool.false_eq_true, if_false] at run
  have n (a : Option (Std.Array U8 64#usize)) : core.cmp.PartialEq.ne.trait_default
      (nunatak_stateless.core.option.Option.Insts.CoreCmpPartialEqOption
        (Array.Insts.CoreCmpPartialEqArray 64#usize core.cmp.PartialEqU8)) a a = ok false := by
    simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default]
  simp only [n, lift, not_zeros, link.boxed, bind_tc_ok, Bool.false_eq_true, if_false] at run
  iterate 9 obtain ⟨_, -, run⟩ := Stateless.Round.of_bind run
  exact ⟨_, (Result.ok_injective run).symm⟩

end Refine.StatelessKeygen.Witness
