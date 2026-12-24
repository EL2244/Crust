import Refine.MoulinHelpedSealed.ChosenMoves.Inner.MoveStands
import Refine.MoulinHelpedSealed.Keys.Inner.Frames
open Common MoulinMajority MoulinHelped
/-! # Calls of resharing that read neither the list nor the task -/
set_option maxRecDepth 4000
noncomputable section
namespace Refine.Helped.ShutMove
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority Refine.Helped.Reshare
open moulin_helped.reshare (Reshare)
open Refine.Helped.Shut hiding bare Place InnerAt Shown Goes' InnerClaim Inner Turned
open Refine.Helped.ShutKey (host keyAfter greeting)
variable [E : moulin_majority.Ext] (ch : channel.Channel) (s : Reshare) (a : Array U8 64#usize) (t : committee.Task)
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
/-- The message leaves in a sealed session, where no key is erased. In round 4 an old party ends. -/
def finish' (old : Bool) (s : Reshare) (m : alloc.vec.Vec wire.Field × alloc.vec.Vec (secret.Secret (alloc.vec.Vec U8))) : Result Reshare.Out := do
  let (v, c2) ← channel.Channel.send s.ch m
  let (c3, leaves) ← if old then ok (c2, decide (c2.round = 4#usize)) else ok (c2, false)
  if leaves then do
    let c4 ← channel.Channel.close c3
    let a ← deal.none
    let b ← deal.none
    ok (.Ok (.Done none v), { s with ch := c4, own := b, held := a })
  else ok (.Ok (.Send v), { s with ch := c3 })
theorem finish_sealed (h : s.task.sealed = true) (old m) : Reshare.finish old s m = finish' old s m := by
  unfold Reshare.finish finish'
  simp only [h, if_true, ite_self, bind_tc_ok]
/-- The part of a sealed round past round 2 that follows the tests of the reply. -/
def dispatch' (s : Reshare) (d : wire.Landed) : Result Reshare.Out := do
  let v ← group.Group.olds s.ch.group
  let old ← channel.Channel.among s.ch v.deref
  match s.ch.round.val with
  | 3 => do
    let a ← if old then ok s.held else deal.Deal.take theDeal s.ch s.own d 0#usize
    let c1 := { s.ch with session_keys := alloc.vec.Vec.new U8 }
    let i ← group.Group.size c1.group
    let all ← group.span 0#usize i
    let f ← wire.Field.new c1.group .Echo (Array.make 5#usize [100#u8, 101#u8, 97#u8, 108#u8, 116#u8]).to_slice all.deref all.deref
      (Std.Array.empty pack.Vector).to_slice
    let m ← channel.single f (alloc.vec.Vec.new U8)
    finish' old { s with ch := c1, held := a } m
  | 4 => Reshare.sums s >>= finish' old s
  | 5 => Reshare.start_test s d >>= fun r => finish' old r.2 r.1
  | _ => Reshare.testing s d
/-- The code with another task and another list. -/
def put (T : alloc.vec.Vec U8) (s : Reshare) : Reshare := { s with ch := { s.ch with tail := T }, task := t }
variable (T : alloc.vec.Vec U8)
omit E in
theorem start_put (d) : Reshare.start_test (put t T s) d = (fun z => (z.1, put t T z.2)) <$> Reshare.start_test s d := by
  unfold Reshare.start_test
  repeat' first | exact ends rfl | refine both_pair rfl fun _ _ => ?_ | refine both rfl fun _ => ?_ | refine both_un fun _ _ => ?_
theorem kept_task {β : Type} {f : Result (β × Reshare)} {r} (e : f = ok r) (h : f = (fun z => (z.1, put t T z.2)) <$> f) : r.2.task = t := by
  rw [e, map_ok] at h
  exact congrArg (·.2.task) (Result.ok_injective h)
theorem dispatch_sealed (h : s.task.sealed = true) (d) (r : s.ch.round.val ≠ 2) : dispatch s d = dispatch' s d := by
  unfold dispatch dispatch'
  refine congrArg _ (funext fun v => congrArg _ (funext fun old => ?_))
  generalize s.ch.round.val = n at r
  rcases n with _ | _ | _ | _ | _ | _ | n
  · rfl
  · rfl
  · exact absurd rfl r
  · iterate 5 refine congrArg (Bind.bind _) (funext fun _ => ?_)
    exact finish_sealed _ (by exact h) ..
  · exact congrArg (Bind.bind _) (funext fun m => finish_sealed s h old m)
  · show Reshare.start_test s d >>= _ = Reshare.start_test s d >>= _
    rw [show Reshare.start_test s d = _ from start_put s s.task s.ch.tail d, then_map, then_map]
    exact congrArg (Bind.bind _) (funext fun z => finish_sealed _ (by exact h) ..)
  · rfl
theorem finish_put' (old m) : finish' old (put t T s) m = (fun z => (z.1, put t T z.2)) <$> finish' old s m := by
  unfold finish'
  refine both_map (ShutKey.tail_send ..) fun ⟨_, _⟩ => ?_
  cases old <;> simp only [Std.uncurry_apply_pair, if_true, if_false, Bool.false_eq_true, bind_tc_ok, close_eq, deal_none]
  · exact ends rfl
  · exact both_ite (fun _ => ends rfl) fun _ => ends rfl
theorem testing_put (d) : Reshare.testing (put t T s) d = (fun z => (z.1, put t T z.2)) <$> Reshare.testing s d := by
  unfold Reshare.testing
  repeat' first | exact ends rfl | refine both_map (ShutKey.tail_send ..) fun ⟨_, _⟩ => ?_ | refine both_pair rfl fun _ _ => ?_ | refine both rfl fun _ => ?_ | refine both_un fun _ _ => ?_ | simp only [Std.uncurry_apply_pair] | split | dsimp only
/-- Past round 2 no step reads the list or the task. -/
theorem dispatch_put (d) : dispatch' (put t T s) d = (fun z => (z.1, put t T z.2)) <$> dispatch' s d := by
  unfold dispatch'
  refine both rfl fun v => both rfl fun old => ?_
  show (match s.ch.round.val with | 3 => _ | 4 => _ | 5 => _ | _ => _) = _
  generalize s.ch.round.val = n
  rcases n with _ | _ | _ | _ | _ | _ | n
  iterate 3 exact testing_put ..
  · refine both rfl fun a => ?_
    iterate 4 refine both rfl fun _ => ?_
    exact finish_put' { s with ch := { s.ch with session_keys := alloc.vec.Vec.new U8 }, held := a } t T ..
  · exact both rfl fun _ => finish_put' ..
  · exact both_map (start_put ..) fun _ => finish_put' ..
  · exact testing_put ..
omit E in
theorem forget_put : Reshare.forget (put t T s) = put t T <$> Reshare.forget s := by
  unfold Reshare.forget
  iterate 4 refine both rfl fun _ => ?_
  exact ends rfl
end Refine.Helped.ShutMove
