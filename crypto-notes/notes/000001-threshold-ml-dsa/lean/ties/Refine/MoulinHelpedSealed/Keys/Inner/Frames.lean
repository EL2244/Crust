import Refine.MoulinHelpedSealed.Keys.Inner.Stands
open Common MoulinMajority MoulinHelped
/-! # Calls of key generation that read neither the list nor the hash -/
noncomputable section
namespace Refine.Helped.ShutKey
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority Refine.Helped.Key
open Refine.Helped.Shut hiding bare Place InnerAt Shown Goes' InnerClaim Inner Turned EarlyGoes
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-- The channel and the state with another hash, list and flag. -/
def putCh (ch : channel.Channel) (a : Array U8 64#usize) (T : alloc.vec.Vec U8) : channel.Channel := { ch with view := a, tail := T }
def put (s : keygen.KeyGen) (a : Array U8 64#usize) (T : alloc.vec.Vec U8) (b : Bool) : keygen.KeyGen :=
  { s with ch := putCh s.ch a T, task := { s.task with sealed := b } }
variable [E : moulin_majority.Ext] (ch : channel.Channel) (s : keygen.KeyGen) (a : Array U8 64#usize) (T : alloc.vec.Vec U8) (b : Bool) (c : committee.Task)
theorem deal_put (e) : engine.Engine.deal e (putCh ch a T) = engine.Engine.deal e ch := rfl
theorem squares_put (e d) : engine.Engine.squares e (putCh ch a T) d = engine.Engine.squares e ch d := rfl
theorem move_put (u) : keygen.KeyGen.move_key (put s a T b) u = keygen.KeyGen.move_key s u := rfl
theorem list_put {F} (S : field.Scalar F) (n p k) : «open».list S (putCh ch a T) n p k = «open».list S ch n p k := rfl
theorem image_put (d) : keygen.KeyGen.list_image (put s a T b) d = keygen.KeyGen.list_image s d := rfl
theorem session_unflag (v) : committee.Task.session (unflag c) v = committee.Task.session c v := rfl
theorem erase_put : channel.Channel.erase_session_keys (putCh ch a T) = (putCh · a T) <$> channel.Channel.erase_session_keys ch := by
  unfold channel.Channel.erase_session_keys
  repeat' first | exact ends rfl | refine both_pair rfl fun _ _ => ?_ | refine both rfl fun _ => ?_ | refine both_ite (fun _ => ?_) (fun _ => ?_) | refine both_un fun _ _ => ?_ | split | dsimp only
theorem derive_put : channel.Channel.derive_session_keys (putCh ch a T) = (putCh · a T) <$> channel.Channel.derive_session_keys ch := by
  unfold channel.Channel.derive_session_keys
  repeat' first | exact ends rfl | refine both_pair rfl fun _ _ => ?_ | refine both rfl fun _ => ?_ | refine both_ite (fun _ => ?_) (fun _ => ?_) | refine both_un fun _ _ => ?_ | split | dsimp only
theorem pair_put (g x k p y) : pairs.Greeting.pair g (putCh ch a T) x k p y = (putCh · a T) <$> pairs.Greeting.pair g ch x k p y := by
  unfold pairs.Greeting.pair
  repeat' first | exact ends rfl | refine both_pair rfl fun _ _ => ?_ | refine both rfl fun _ => ?_ | refine both_ite (fun _ => ?_) (fun _ => ?_) | refine both_un fun _ _ => ?_ | split | dsimp only
theorem pairs_put (it g x y z) : pairs.Greeting.finish_loop it g (putCh ch a T) x y z = (putCh · a T) <$> pairs.Greeting.finish_loop it g ch x y z := by
  refine loop_map _ _ (fun z : core.ops.range.Range Usize × channel.Channel => (z.1, putCh z.2 a T)) _ (fun ⟨it, u⟩ => ?_) (it, ch)
  unfold pairs.Greeting.finish_loop.body
  repeat' first | exact ends rfl | refine both_map (pair_put ..) fun _ => ends rfl | refine both_pair rfl fun _ _ => ?_ | refine both rfl fun _ => ?_ | refine both_ite (fun _ => ?_) (fun _ => ?_) | refine both_un fun _ _ => ?_ | split | dsimp only
theorem finish_put (g d) : pairs.Greeting.finish g (putCh ch a T) { c with sealed := b } d = (fun z => (z.1, putCh z.2 a T)) <$> pairs.Greeting.finish g ch c d := by
  unfold pairs.Greeting.finish
  iterate 6 refine both rfl fun _ => ?_
  exact both_map (pairs_put ..) fun _ => both_map (derive_put ..) fun _ => ends rfl
theorem keep_put (d) : keygen.KeyGen.keep (put s a T b) d = (fun z => (z.1, put z.2 a T b)) <$> keygen.KeyGen.keep s d := by
  unfold keygen.KeyGen.keep
  repeat' first | exact ends rfl | refine both_pair rfl fun _ _ => ?_ | refine both rfl fun _ => ?_ | refine both_ite (fun _ => ?_) (fun _ => ?_) | refine both_un fun _ _ => ?_ | split | dsimp only
theorem read_put (n y) : keygen.KeyGen.read (put s a T b) n y = (fun z => (z.1, put z.2 a T b)) <$> keygen.KeyGen.read s n y := by
  unfold keygen.KeyGen.read
  repeat' first | exact ends rfl | refine both_pair rfl fun _ _ => ?_ | refine both rfl fun _ => ?_ | refine both_ite (fun _ => ?_) (fun _ => ?_) | refine both_un fun _ _ => ?_ | split | dsimp only
theorem program_put (d) : keygen.KeyGen.impl.program (put s a T b) d = (fun z => (z.1, put z.2 a T b)) <$> keygen.KeyGen.impl.program s d := by
  unfold keygen.KeyGen.impl.program
  refine both rfl fun _ => both_ite (fun _ => both_pair rfl fun _ e => both rfl fun cf => ?_) fun _ => both_pair rfl fun _ e => ?_
  · rcases cf with _ | _
    · refine both_map (read_put { s with engine := e } a T b ..) fun ⟨_, _⟩ => both rfl fun cf => ?_
      rcases cf with _ | _
      · exact both rfl fun _ => both_pair rfl fun _ _ => both rfl fun _ => both_pair rfl fun _ _ => ends rfl
      · exact both rfl fun _ => ends rfl
    · exact both rfl fun _ => ends rfl
  · refine both_map (read_put { s with engine := e } a T b ..) fun ⟨_, _⟩ => both rfl fun cf => ?_
    rcases cf with _ | _
    · exact both rfl fun _ => both_pair rfl fun _ _ => both rfl fun _ => both_pair rfl fun _ _ => ends rfl
    · exact both rfl fun _ => ends rfl
theorem check_put (d) : keygen.KeyGen.check (put s a T b) d = (fun z => (z.1, put z.2 a T b)) <$> keygen.KeyGen.check s d := by
  unfold keygen.KeyGen.check
  refine both rfl fun _ => both_pair rfl fun _ _ => both rfl fun cf => ?_
  rcases cf with (_ | _) | _
  · refine both rfl fun _ => both rfl fun _ => both_map (ψ := (putCh · a T)) (erase_put ..) fun _ => ?_
    iterate 5 refine both rfl fun _ => ?_
    exact ends rfl
  · exact ends rfl
  · exact both rfl fun _ => ends rfl
theorem opening_put (d) : keygen.KeyGen.open_image (put s a T b) d = (fun z => (z.1, put z.2 a T b)) <$> keygen.KeyGen.open_image s d := by
  have k (it v p) : keygen.KeyGen.open_image_loop it (putCh s.ch a T) v p = (fun z => (putCh z.1 a T, z.2)) <$> keygen.KeyGen.open_image_loop it s.ch v p := by
    refine loop_map _ _ id _ (fun ⟨it, u⟩ => ?_) _
    unfold keygen.KeyGen.open_image_loop.body
    repeat' first | exact ends rfl | refine both_pair rfl fun _ _ => ?_ | refine both rfl fun _ => ?_ | refine both_ite (fun _ => ?_) (fun _ => ?_) | refine both_un fun _ _ => ?_ | split | dsimp only
  unfold keygen.KeyGen.open_image
  repeat' first | exact ends rfl | refine both_map (k ..) fun ⟨_, _⟩ => ?_ | refine both_pair rfl fun _ _ => ?_ | refine both rfl fun _ => ?_ | refine both_ite (fun _ => ?_) (fun _ => ?_) | refine both_un fun _ _ => ?_ | split | dsimp only
/-- The share under another name. -/
def renamed (a : Array U8 64#usize) : core.result.Result committee.Share Abort → core.result.Result committee.Share Abort
  | .Ok x => .Ok { x with «public» := { x.public with «name» := a } } | r => r
theorem both_residual {A β γ : Type} {φ : β → γ} (r) {k : core.result.Result A Abort → Result β} {k' : core.result.Result A Abort → Result γ}
    (g : ∀ e, k' (.Err e) = φ <$> k (.Err e)) :
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual A (core.convert.FromSame Abort) r >>= k' =
      φ <$> (core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual A (core.convert.FromSame Abort) r >>= k) := by
  rcases r with i | e
  · exact nomatch i
  · rw [residual_eq, bind_tc_ok, bind_tc_ok]; exact g e
theorem share_put (d) : keygen.KeyGen.share (put s a T b) d = (fun z => (renamed a z.1, put z.2 a T b)) <$> keygen.KeyGen.share s d := by
  unfold keygen.KeyGen.share
  repeat' first | exact ends rfl | exact both_residual _ fun _ => ends rfl | refine both_pair rfl fun _ _ => ?_ | refine both rfl fun _ => ?_ | refine both_ite (fun _ => ?_) (fun _ => ?_) | refine both_un fun _ _ => ?_ | split | dsimp only
theorem tail_send (m) : channel.Channel.send { ch with tail := T } m = (fun z => (z.1, { z.2 with tail := T })) <$> channel.Channel.send ch m := by
  obtain ⟨fields, entries⟩ := m
  unfold channel.Channel.send
  refine both rfl fun m => both_map (ψ := fun z => ({ z.1 with tail := T }, z.2)) ?_ fun ⟨_, _⟩ => ?_
  · refine loop_map _ _ id _ (fun ⟨it, a⟩ => ?_) _
    unfold channel.Channel.send_loop.body
    repeat' first | exact ends rfl | refine both_pair rfl fun _ _ => ?_ | refine both rfl fun _ => ?_ | refine both_ite (fun _ => ?_) (fun _ => ?_) | refine both_un fun _ _ => ?_ | split | dsimp only
  · simp only [Std.uncurry_apply_pair]
    repeat' first | exact ends rfl | refine both_pair rfl fun _ _ => ?_ | refine both rfl fun _ => ?_ | refine both_ite (fun _ => ?_) (fun _ => ?_) | refine both_un fun _ _ => ?_ | split | dsimp only
end Refine.Helped.ShutKey
