import Refine.Rime.Statement.Sized
import Refine.Rime.Proof.Lengths
/-! # The test of lengths at the head of describe_with -/
namespace Rime.Tie
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime

theorem whole_spec (keys : Slice (alloc.vec.Vec U8)) : describe.whole keys ⦃ b => (b ↔ ∀ k ∈ keys.val, k.val.length = 2592) ⦄ := by
  unfold describe.whole describe.whole_loop
  refine lengths_loop keys 2592 _ (fun j it it' b h e => ?_) fun it it' b e => by simp only [describe.whole_loop.body, e, bind_tc_ok]; rfl
  simp only [describe.whole_loop.body, e, bind_tc_ok]
  step as ⟨v, hv⟩
  have : params.IDENTITY.val = 2592 := by unfold params.IDENTITY; rfl
  have c : (v.len = params.IDENTITY) ↔ v.val.length = 2592 :=
    ⟨fun q => by simpa [this] using congrArg UScalar.val q, fun q => UScalar.eq_of_val_eq (by simpa [this] using q)⟩
  simp only [c, ← hv]
/-- On a name, a list and keys that fit, the call goes on to write. -/
theorem past_test {label : Slice U8} {keys : Slice (alloc.vec.Vec U8)} {m : Result (alloc.vec.Vec U8)} {P : alloc.vec.Vec U8 → Prop}
    (h1 : label.val.length < 256) (h2 : keys.val.length < 256) (h3 : ∀ k ∈ owned keys.val, k.length = 2592) (hm : m ⦃ P ⦄) :
    (if label.len > 255#usize then ok (alloc.vec.Vec.new U8) else if keys.len > 255#usize then ok (alloc.vec.Vec.new U8) else
      describe.whole keys >>= fun b => if b then m else ok (alloc.vec.Vec.new U8)) ⦃ P ⦄ := by
  rw [if_neg (by scalar_tac), if_neg (by scalar_tac)]
  exact spec_bind (whole_spec keys) fun b hb => by rwa [if_pos (hb.2 (lengths_owned.2 h3))]
theorem keys_sized : KeysSized := by
  refine ⟨fun suite options bound t label keys h => ?_, fun d hd => ?_⟩
  · have one (o) : describe.describe_with suite o t label keys ⦃ x => x.val = [] ⦄ := by
      unfold describe.describe_with
      dsimp only
      split
      · exact (spec_ok _).2 rfl
      split
      · exact (spec_ok _).2 rfl
      refine spec_bind (whole_spec keys) fun b hb => ?_
      rw [if_neg fun c => by
        rcases h with h | h | ⟨k, m, h⟩
        · scalar_tac
        · scalar_tac
        · exact h (hb.1 c k m)]
      exact (spec_ok _).2 rfl
    exact ⟨one _, one _⟩
  · have l : d.len = 0#usize := UScalar.eq_of_val_eq (by simp [hd])
    unfold describe.Description.read describe.read_row pack.Reader.new pack.Reader.array pack.Reader.skip
    simp only [bind_tc_ok, l]
    step as ⟨i, hi⟩
    rw [if_pos (by scalar_tac)]
    simp [core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
end Rime.Tie
