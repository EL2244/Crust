import Refine.MoulinHelpedSealed.Inner.Loops
open Common MoulinMajority MoulinHelped
/-! # Calls that do not read the list, the parts of the task or its flag -/
noncomputable section
namespace Refine.Helped.Shut
open Rust hiding le span_loop slice_eq array_eq
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority
variable [E : moulin_majority.Ext] {P : Type} (I : prepare.Program P) (ch : channel.Channel) (s : prepare.Prepare P) (c : committee.Task)
/-! ## Calls that only read -/
theorem rest_bare : channel.Channel.rest (bareCh ch) = channel.Channel.rest ch := rfl
theorem keys_bare : channel.Channel.impl.session_keys (bareCh ch) = channel.Channel.impl.session_keys ch := rfl
theorem party_bare : channel.Channel.is_party (bareCh ch) = channel.Channel.is_party ch := rfl
theorem symbols_bare {F} (S : field.Scalar F) (d o) : «open».own_symbols S (bareCh ch) d o = «open».own_symbols S ch d o := rfl
theorem spread_bare {F} (S : field.Scalar F) (n p k) : «open».spread S (bareCh ch) n p k = «open».spread S ch n p k := rfl
theorem gathered_bare {F} (S : field.Scalar F) (d k) : «open».gathered S (bareCh ch) d k = «open».gathered S ch d k := rfl
theorem disclose_bare : prepare.Prepare.disclose I (bare s) = prepare.Prepare.disclose I s := rfl
theorem new_bare : prepare.Either.Insts.Moulin_majorityPrepareProgram.new (bareTask c) = prepare.Either.Insts.Moulin_majorityPrepareProgram.new c := rfl
theorem dithers_bare (a) : rounding.Dithers.new (bareTask c) a = rounding.Dithers.new c a := rfl
theorem candidates_bare : rounding.candidates (bareTask c) = rounding.candidates c := rfl
theorem committed_bare : prepare.committed_seeds (bareTask c) = prepare.committed_seeds c := rfl
theorem audit_bare (a w) : rounding.Audit.draw (bareTask c) a w = rounding.Audit.draw c a w := rfl
/-! ## Calls that change the channel or the batch -/
theorem test_bare (y) : channel.Channel.test (bareCh ch) y = (fun z => (z.1, bareCh z.2)) <$> channel.Channel.test ch y := by
  unfold channel.Channel.test
  repeat' first | exact ends rfl | refine both_pair rfl fun _ _ => ?_ | refine both rfl fun _ => ?_ | refine both_ite (fun _ => ?_) (fun _ => ?_) | refine both_un fun _ _ => ?_ | split | dsimp only
theorem send_bare (m) : channel.Channel.send (bareCh ch) m = (fun z => (z.1, bareCh z.2)) <$> channel.Channel.send ch m := by
  obtain ⟨fields, entries⟩ := m
  unfold channel.Channel.send
  refine both rfl fun m => both_map (ψ := fun z => (bareCh z.1, z.2)) ?_ fun ⟨_, _⟩ => ?_
  · refine loop_map _ _ id _ (fun ⟨it, a⟩ => ?_) _
    unfold channel.Channel.send_loop.body
    repeat' first | exact ends rfl | refine both_pair rfl fun _ _ => ?_ | refine both rfl fun _ => ?_ | refine both_ite (fun _ => ?_) (fun _ => ?_) | refine both_un fun _ _ => ?_ | split | dsimp only
  · simp only [Std.uncurry_apply_pair]
    repeat' first | exact ends rfl | refine both_pair rfl fun _ _ => ?_ | refine both rfl fun _ => ?_ | refine both_ite (fun _ => ?_) (fun _ => ?_) | refine both_un fun _ _ => ?_ | split | dsimp only
theorem derive_bare : channel.Channel.derive_session_keys (bareCh ch) = bareCh <$> channel.Channel.derive_session_keys ch := by
  unfold channel.Channel.derive_session_keys
  repeat' first | exact ends rfl | refine both_pair rfl fun _ _ => ?_ | refine both rfl fun _ => ?_ | refine both_ite (fun _ => ?_) (fun _ => ?_) | refine both_un fun _ _ => ?_ | split | dsimp only
theorem narrow_bare : channel.Channel.narrow (bareCh ch) = bareCh <$> channel.Channel.narrow ch := by
  unfold channel.Channel.narrow
  repeat' first | exact ends rfl | refine both_pair rfl fun _ _ => ?_ | refine both rfl fun _ => ?_ | refine both_ite (fun _ => ?_) (fun _ => ?_) | refine both_un fun _ _ => ?_ | split | dsimp only
theorem erase_bare : channel.Channel.erase_session_keys (bareCh ch) = bareCh <$> channel.Channel.erase_session_keys ch := by
  unfold channel.Channel.erase_session_keys
  repeat' first | exact ends rfl | refine both_pair rfl fun _ _ => ?_ | refine both rfl fun _ => ?_ | refine both_ite (fun _ => ?_) (fun _ => ?_) | refine both_un fun _ _ => ?_ | split | dsimp only
theorem ready_bare (o d) : prepare.Prepare.ready I (bare s) o d = (fun z => (z.1, bare z.2)) <$> prepare.Prepare.ready I s o d := by
  unfold prepare.Prepare.ready
  repeat' first | exact ends rfl | refine both_pair rfl fun _ _ => ?_ | refine both rfl fun _ => ?_ | refine both_ite (fun _ => ?_) (fun _ => ?_) | refine both_un fun _ _ => ?_ | split | dsimp only
theorem commit_bare (o) : prepare.Prepare.commit I (bare s) o = (fun z => (z.1, bare z.2)) <$> prepare.Prepare.commit I s o := by
  unfold prepare.Prepare.commit
  refine both_map (erase_bare _) fun c => ?_
  iterate 6 refine both rfl fun _ => ?_
  refine both_map (send_bare _ _) fun ⟨_, _⟩ => ?_
  simp only [Std.uncurry_apply_pair]
  repeat' first | exact ends rfl | refine both_pair rfl fun _ _ => ?_ | refine both rfl fun _ => ?_ | refine both_ite (fun _ => ?_) (fun _ => ?_) | refine both_un fun _ _ => ?_ | split | dsimp only
theorem load_bare (o) : prepare.Prepare.load I (bare s) o = (fun z => (z.1, bare z.2)) <$> prepare.Prepare.load I s o := by
  unfold prepare.Prepare.load
  refine both_map (narrow_bare _) fun c => both_pair rfl fun _ _ => ?_
  iterate 4 refine both rfl fun _ => ?_
  refine both_pair rfl fun _ _ => both_map (send_bare _ _) fun ⟨_, _⟩ => ends rfl
theorem early_send_bare (m) (r : s.early.ch.round ≠ 2#usize) :
    prepare.Prepare.send I (bare s) m = (fun z => (z.1, bare z.2)) <$> prepare.Prepare.send I s m := by
  obtain ⟨fields, entries⟩ := m
  have r' : (bare s).early.ch.round ≠ 2#usize := r
  unfold prepare.Prepare.send
  simp only [if_neg r, if_neg r']
  exact both_map (send_bare _ _) fun ⟨_, _⟩ => ends rfl
theorem test_closes {y r ch'} (e : channel.Channel.test ch y = ok (r, ch')) : ch' = { ch with fields := alloc.vec.Vec.new _, listed := alloc.vec.Vec.new _ } := by
  have k : channel.Channel.test ch y = (fun z => (z.1, { ch with fields := alloc.vec.Vec.new _, listed := alloc.vec.Vec.new _ })) <$> channel.Channel.test ch y := by
    unfold channel.Channel.test
    simp only [take_vec, bind_tc_ok, Std.uncurry_apply_pair]
    repeat' first | exact ends rfl | refine both_pair rfl fun _ _ => ?_ | refine both rfl fun _ => ?_ | refine both_ite (fun _ => ?_) (fun _ => ?_) | refine both_un fun _ _ => ?_ | split | dsimp only
  rw [e, map_ok] at k
  exact congrArg (·.2) (Result.ok_injective k)
/-! ## The programs, which do not read the hash either -/
/-- The channel with another hash and without the list, and the same for all that a program reads. -/
def viewCh (ch : channel.Channel) (v : Array U8 64#usize) : channel.Channel := { bareCh ch with view := v }
abbrev viewEarly (e : prepare.Early) (v : Array U8 64#usize) : prepare.Early := { bareEarly e with ch := viewCh e.ch v }
variable (e : prepare.Early) (v : Array U8 64#usize)
theorem pairs_view (it side n o a b) : packed.dealing.streams_loop it (viewCh ch v) side n o a b =
    (fun z => (viewCh z.1 v, z.2)) <$> packed.dealing.streams_loop it ch side n o a b := by
  refine loop_map _ _ id _ (fun ⟨it, a, b, d⟩ => ?_) _
  unfold packed.dealing.streams_loop.body
  repeat' first | exact ends rfl | refine both_pair rfl fun _ _ => ?_ | refine both rfl fun _ => ?_ | refine both_ite (fun _ => ?_) (fun _ => ?_) | refine both_un fun _ _ => ?_ | split | dsimp only
theorem streams_view {F} (S : field.Scalar F) (l k side n o) : packed.dealing.streams S (viewCh ch v) l k side n o = packed.dealing.streams S ch l k side n o := by
  unfold packed.dealing.streams
  simp only [pairs_view, then_map]
  refine congrArg _ (funext fun ⟨_, _, _⟩ => ?_)
  simp only [Std.uncurry_apply_pair]; rfl
theorem covered_view (it l w n x a) : packed.Packed.show_loop it l w (viewEarly e v) n x a =
    (fun z => (viewEarly z.1 v, z.2)) <$> packed.Packed.show_loop it l w e n x a := by
  refine loop_map _ _ id _ (fun ⟨it, a⟩ => ?_) _
  unfold packed.Packed.show_loop.body
  repeat' first | exact ends rfl | refine both_pair rfl fun _ _ => ?_ | refine both rfl fun _ => ?_ | refine both_ite (fun _ => ?_) (fun _ => ?_) | refine both_un fun _ _ => ?_ | split | dsimp only
theorem show_view (p n x) : packed.Packed.show p (viewEarly e v) n x = packed.Packed.show p e n x := by
  unfold packed.Packed.show
  simp only [covered_view, then_map]
  refine congrArg _ (funext fun _ => congrArg _ (funext fun _ => congrArg _ (funext fun ⟨_, _⟩ => ?_)))
  simp only [Std.uncurry_apply_pair]; rfl
theorem inner_view (it g b x m) : plain.Plain.impl.nonces_loop0_loop1 it g (viewEarly e v) b x m =
    (fun z => (z.1, viewEarly z.2 v)) <$> plain.Plain.impl.nonces_loop0_loop1 it g e b x m := by
  refine loop_map _ _ id _ (fun ⟨it, a⟩ => ?_) _
  unfold plain.Plain.impl.nonces_loop0_loop1.body
  repeat' first | exact ends rfl | refine both_pair rfl fun _ _ => ?_ | refine both rfl fun _ => ?_ | refine both_ite (fun _ => ?_) (fun _ => ?_) | refine both_un fun _ _ => ?_ | split | dsimp only
theorem nonces_view (p x) : plain.Plain.impl.nonces p (viewEarly e v) x = plain.Plain.impl.nonces p e x := by
  have k (it) : plain.Plain.impl.nonces_loop0 it p (viewEarly e v) x = plain.Plain.impl.nonces_loop0 it p e x := by
    refine (loop_map _ _ (fun z => (z.1, z.2.1, viewEarly z.2.2 v)) id (fun ⟨it, a, b⟩ => ?_) (it, p, e)).trans (id_map _)
    unfold plain.Plain.impl.nonces_loop0.body
    repeat' first | exact ends rfl | refine both_map (inner_view ..) fun ⟨_, _⟩ => ends rfl | refine both_pair rfl fun _ _ => ?_ | refine both rfl fun _ => ?_ | refine both_ite (fun _ => ?_) (fun _ => ?_) | refine both_un fun _ _ => ?_ | split | dsimp only
  unfold plain.Plain.impl.nonces
  simp only [k]
theorem covering_view (a n) : packed.dealing.covering (viewCh ch v) a n = packed.dealing.covering ch a n := by
  unfold packed.dealing.covering; simp only [streams_view]
theorem outputs_view {F} (S : field.Scalar F) (l b k o n) : packed.dealing.outputs S (viewCh ch v) l b k o n = packed.dealing.outputs S ch l b k o n := by
  unfold packed.dealing.outputs; simp only [streams_view]; rfl
theorem covers_view (l t y) : packed.dealing.covers (viewCh ch v) l t y = packed.dealing.covers ch l t y := by
  unfold packed.dealing.covers; simp only [covering_view, outputs_view]; rfl
theorem dealt_view {F} (S : field.Scalar F) (k a n) : packed.dealing.dealt S (viewCh ch v) k a n = packed.dealing.dealt S ch k a n := by
  unfold packed.dealing.dealt; simp only [streams_view]
theorem dealing_view {F} (S : field.Scalar F) (l u a f y) : packed.dealing.deal S (viewCh ch v) l u a f y = packed.dealing.deal S ch l u a f y := by
  unfold packed.dealing.deal; simp only [outputs_view, dealt_view]; rfl
theorem sending_view (l) : packed.dealing.send (viewCh ch v) l = packed.dealing.send ch l := by
  unfold packed.dealing.send; simp only [covers_view, dealing_view]
theorem deal_view (p) : packed.Packed.deal p (viewCh ch v) = packed.Packed.deal p ch := by
  unfold packed.Packed.deal; simp only [sending_view]; rfl
theorem third_view (p d) : packed.Packed.third p (viewEarly e v) d = packed.Packed.third p e d := by
  unfold packed.Packed.third; simp only [show_view]; rfl
theorem fourth_view (p d) : packed.Packed.fourth p (viewEarly e v) d = packed.Packed.fourth p e d := by
  unfold packed.Packed.fourth; simp only [show_view]; rfl
theorem program_view (p d) : packed.Packed.program p (viewEarly e v) d = packed.Packed.program p e d := by
  unfold packed.Packed.program; simp only [show_view]; rfl
theorem packed_view (p d) : packed.Packed.step p (viewEarly e v) d = packed.Packed.step p e d := by
  unfold packed.Packed.step; simp only [deal_view, third_view, fourth_view, program_view]; rfl
theorem middle_view (p d) : plain.Plain.program p (viewEarly e v) d = plain.Plain.program p e d := by
  unfold plain.Plain.program; simp only [nonces_view]; rfl
theorem plain_view (p d) : plain.Plain.step p (viewEarly e v) d = plain.Plain.step p e d := by
  unfold plain.Plain.step; simp only [middle_view]; rfl
theorem step_frame (p e d v) : prepare.Either.Insts.Moulin_majorityPrepareProgram.step p e d =
    prepare.Either.Insts.Moulin_majorityPrepareProgram.step p { bareEarly e with ch := { bareCh e.ch with view := v } } d := by
  show _ = prepare.Either.Insts.Moulin_majorityPrepareProgram.step p (viewEarly e v) d
  unfold prepare.Either.Insts.Moulin_majorityPrepareProgram.step
  simp only [plain_view, packed_view]
end Refine.Helped.Shut
