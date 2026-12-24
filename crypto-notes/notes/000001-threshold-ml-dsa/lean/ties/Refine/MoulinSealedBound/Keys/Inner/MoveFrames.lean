import Refine.MoulinSealedBound.Keys.Inner.MoveStands
open Common MoulinMajority
/-! # Calls of resharing that read neither the list nor the task -/
set_option maxRecDepth 4000
noncomputable section
namespace Refine.Moulin.ShutMove
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority Refine.Moulin.Reshare
open Refine.Moulin.Shut hiding bare Place InnerAt Shown Goes' InnerClaim Inner Turned
open Refine.Moulin.ShutKey (host keyAfter greeting)
variable [E : moulin_majority.Ext] (ch : channel.Channel) (s : reshare.Reshare) (a : Array U8 64#usize) (t : committee.Task)
theorem pair_view (g c k j y) : pairs.Greeting.pair g (viewCh ch a) c k j y = (viewCh · a) <$> pairs.Greeting.pair g ch c k j y := by
  unfold pairs.Greeting.pair
  repeat' first | exact ends rfl | refine both_pair rfl fun _ _ => ?_ | refine both rfl fun _ => ?_ | refine both_ite (fun _ => ?_) (fun _ => ?_) | refine both_un fun _ _ => ?_ | split | dsimp only
theorem derive_view : channel.Channel.derive_session_keys (viewCh ch a) = (viewCh · a) <$> channel.Channel.derive_session_keys ch := by
  unfold channel.Channel.derive_session_keys
  repeat' first | exact ends rfl | refine both_pair rfl fun _ _ => ?_ | refine both rfl fun _ => ?_ | refine both_ite (fun _ => ?_) (fun _ => ?_) | refine both_un fun _ _ => ?_ | split | dsimp only
theorem finish_view (g d) : pairs.Greeting.finish g (viewCh ch a) t d = (fun z => (z.1, viewCh z.2 a)) <$> pairs.Greeting.finish g ch t d := by
  unfold pairs.Greeting.finish
  iterate 6 refine both rfl fun _ => ?_
  refine both_map (ψ := (viewCh · a)) ?_ fun _ => both_map (derive_view ..) fun _ => ends rfl
  refine loop_map _ _ (fun z : core.ops.range.Range Usize × channel.Channel => (z.1, viewCh z.2 a)) _ (fun z => ?_) (_, ch)
  obtain ⟨it, c⟩ := z
  dsimp only
  unfold pairs.Greeting.finish_loop.body
  repeat' first | exact ends rfl | refine both_map (pair_view ..) fun _ => ends rfl | refine both_pair rfl fun _ _ => ?_ | refine both rfl fun _ => ?_ | refine both_un fun _ _ => ?_ | split | dsimp only
theorem pair_bare (g c k j y) : pairs.Greeting.pair g (bareCh ch) c k j y = bareCh <$> pairs.Greeting.pair g ch c k j y := by
  unfold pairs.Greeting.pair
  repeat' first | exact ends rfl | refine both_pair rfl fun _ _ => ?_ | refine both rfl fun _ => ?_ | refine both_ite (fun _ => ?_) (fun _ => ?_) | refine both_un fun _ _ => ?_ | split | dsimp only
theorem finish_bare (g d) : pairs.Greeting.finish g (bareCh ch) t d = (fun z => (z.1, bareCh z.2)) <$> pairs.Greeting.finish g ch t d := by
  unfold pairs.Greeting.finish
  iterate 6 refine both rfl fun _ => ?_
  refine both_map (ψ := bareCh) ?_ fun _ => both_map (derive_bare ..) fun _ => ends rfl
  refine loop_map _ _ (fun z : core.ops.range.Range Usize × channel.Channel => (z.1, bareCh z.2)) _ (fun z => ?_) (_, ch)
  obtain ⟨it, c⟩ := z
  dsimp only
  unfold pairs.Greeting.finish_loop.body
  repeat' first | exact ends rfl | refine both_map (pair_bare ..) fun _ => ends rfl | refine both_pair rfl fun _ _ => ?_ | refine both rfl fun _ => ?_ | refine both_un fun _ _ => ?_ | split | dsimp only
omit E in
theorem close_bare : channel.Channel.close (bareCh ch) = bareCh <$> channel.Channel.close ch := by
  unfold channel.Channel.close
  repeat' first | exact ends rfl | refine both_pair rfl fun _ _ => ?_ | refine both rfl fun _ => ?_ | refine both_ite (fun _ => ?_) (fun _ => ?_) | refine both_un fun _ _ => ?_ | split | dsimp only
theorem deal_bare (d) : reshare.Reshare.deal (bare s.task s) d = (fun z => (z.1, bare s.task z.2)) <$> reshare.Reshare.deal s d := by
  unfold reshare.Reshare.deal
  refine both_pair rfl fun _ _ => both_map (finish_bare ..) fun ⟨_, _⟩ => ?_
  simp only [Std.uncurry_apply_pair]
  repeat' first | exact ends rfl | refine both_pair rfl fun _ _ => ?_ | refine both rfl fun _ => ?_ | refine both_ite (fun _ => ?_) (fun _ => ?_) | refine both_un fun _ _ => ?_ | split | dsimp only
theorem dealt_bare (d) : reshare.Reshare.dealt (bare t s) d = (fun z => (z.1, bare t z.2)) <$> reshare.Reshare.dealt s d := by
  unfold reshare.Reshare.dealt
  repeat' first | exact ends rfl | refine both_map (erase_bare ..) fun _ => ?_ | refine both_pair rfl fun _ _ => ?_ | refine both rfl fun _ => ?_ | refine both_un fun _ _ => ?_ | split | dsimp only
theorem sum_bare : reshare.Reshare.sum (bare t s) = (fun z => (z.1, bare t z.2)) <$> reshare.Reshare.sum s := by
  unfold reshare.Reshare.sum
  repeat' first | exact ends rfl | refine both_pair rfl fun _ _ => ?_ | refine both rfl fun _ => ?_ | refine both_ite (fun _ => ?_) (fun _ => ?_) | refine both_un fun _ _ => ?_ | split | dsimp only
theorem coin_bare (d) : reshare.Reshare.coin (bare t s) d = (fun z => (z.1, bare t z.2)) <$> reshare.Reshare.coin s d := by
  unfold reshare.Reshare.coin
  repeat' first | exact ends rfl | refine both_pair rfl fun _ _ => ?_ | refine both rfl fun _ => ?_ | refine both_ite (fun _ => ?_) (fun _ => ?_) | refine both_un fun _ _ => ?_ | split | dsimp only
theorem rows_bare (d) : reshare.Reshare.rows (bare t s) d = (fun z => (z.1, bare t z.2)) <$> reshare.Reshare.rows s d := by
  unfold reshare.Reshare.rows
  repeat' first | exact ends rfl | refine both_map (send_bare ..) fun ⟨_, _⟩ => ?_ | refine both_map (close_bare ..) fun _ => ?_ | refine both_pair rfl fun _ _ => ?_ | refine both rfl fun _ => ?_ | refine both_ite (fun _ => ?_) (fun _ => ?_) | refine both_un fun _ _ => ?_ | simp only [Std.uncurry_apply_pair] | split | dsimp only
theorem store_bare (d) : reshare.Reshare.store (bare t s) d = (fun z => (z.1, bare t z.2)) <$> reshare.Reshare.store s d := by
  unfold reshare.Reshare.store
  repeat' first | exact ends rfl | refine both_map (send_bare ..) fun ⟨_, _⟩ => ?_ | refine both_pair rfl fun _ _ => ?_ | refine both rfl fun _ => ?_ | refine both_ite (fun _ => ?_) (fun _ => ?_) | refine both_un fun _ _ => ?_ | simp only [Std.uncurry_apply_pair] | split | dsimp only
/-- Past round 2 no step reads the task. -/
theorem dispatch_bare (d) (h : s.ch.round.val ≠ 2) : dispatch (bare t s) d = (fun z => (z.1, bare t z.2)) <$> dispatch s d := by
  have sent (m m' : Result ((alloc.vec.Vec wire.Field × alloc.vec.Vec (secret.Secret (alloc.vec.Vec U8))) × reshare.Reshare)) (e : m' = (fun z => (z.1, bare t z.2)) <$> m) :
      (do let (message, s2) ← m'; let (v, c) ← channel.Channel.send s2.ch message; ok (.Ok (.Send v), { s2 with ch := c }) : Result Reshare.Out) =
      (fun z : Reshare.Out => (z.1, bare t z.2)) <$> (do let (message, s2) ← m; let (v, c) ← channel.Channel.send s2.ch message; ok (.Ok (.Send v), { s2 with ch := c }) : Result Reshare.Out) :=
    both_map e fun ⟨_, _⟩ => both_map (send_bare ..) fun ⟨_, _⟩ => ends rfl
  unfold dispatch
  show (match s.ch.round.val with | 2 => _ | 3 => _ | 4 => _ | 5 => _ | 6 => _ | 7 => _ | _ => _) = _
  generalize s.ch.round.val = n at h
  rcases n with _ | _ | _ | _ | _ | _ | _ | _ | n
  exacts [ends rfl, ends rfl, absurd rfl h, sent _ _ (dealt_bare ..), sent _ _ (sum_bare ..), sent _ _ (coin_bare ..), rows_bare .., store_bare .., ends rfl]
end Refine.Moulin.ShutMove
