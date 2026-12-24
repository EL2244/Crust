import Refine.Stateless.Proof.RoundsBase
/-! # A start and a round never give the abort Cache -/
noncomputable section
namespace Refine.Stateless.Round
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust _root_.Stateless _root_.Stateless.Sessions nunatak_stateless
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

deriving instance DecidableEq for nunatak_stateless.Abort
/-- The result is no abort Cache. -/
def Free {α : Type} (r : Res α) : Prop := ∀ a, r = .Err a → a ≠ .Cache
theorem Free.ok {α : Type} {v : α} : Free (.Ok v) := fun _ e => by cases e
theorem Free.err {α : Type} {a : Abort} (h : a ≠ .Cache) : Free (.Err a : Res α) := fun _ e => by cases e; exact h
theorem Free.named {α : Type} {r : Res α} {a : Abort} (e : r = .Err a) (h : Free r) : a ≠ .Cache := h a e
theorem or_free {α : Type} {o : Option α} {a : Abort} (h : a ≠ .Cache) : Part (core.option.Option.ok_or o a) Free := by
  cases o
  · exact Part.ret (Free.err h)
  · exact Part.ret Free.ok
theorem turned {U : Type} {r} : Part (core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual U
    Abort.Insts.CoreConvertFromAbort r) Free := by
  rcases r with v | a
  · cases v
  · cases a <;> simp only [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      Abort.Insts.CoreConvertFromAbort, Abort.Insts.CoreConvertFromAbort.from, bind_tc_ok] <;> exact Part.ret (Free.err (by decide))
variable [nunatak_stateless.Ext]
theorem assemble_free {a0 a1 a2 a3 a4 a5} : Part (party.Run.assemble a0 a1 a2 a3 a4 a5) fun y => Free y := by
  unfold party.Run.assemble
  repeat' first
    | with_reducible first
      | (apply Part.use (or_free (by decide)); intro _ _) | apply or_free (by decide) | (apply Part.tried <;> intro _ _) | apply Part.passed
      | (apply Part.passes; exact .err (Free.named ‹_› ‹_›)) | (apply Part.bind; intro _ _) | apply Part.pair
      | (apply Part.ite <;> intro _)
      | (apply Part.ret; first | apply Free.ok | assumption | apply Free.err) | assumption | exact Free.named ‹_› ‹_› | decide
theorem check_tag_free {a0 a1 a2 a3 a4 a5} : Part (party.Run.check_tag a0 a1 a2 a3 a4 a5) fun y => Free y := by
  unfold party.Run.check_tag
  repeat' first
    | with_reducible first
      | (apply Part.bind; intro _ _) | apply Part.pair | (apply Part.ite <;> intro _)
      | (apply Part.ret; first | apply Free.ok | assumption | apply Free.err) | assumption | exact Free.named ‹_› ‹_› | decide
theorem read_free {a0 a1 a2} : Part (link.read a0 a1 a2) fun y => Free y.1 := by
  unfold link.read
  repeat' first
    | with_reducible first
      | (apply Part.bind; intro _ _) | (apply Part.ite <;> intro _)
      | (apply Part.ret; first | apply Free.ok | assumption | apply Free.err) | assumption | exact Free.named ‹_› ‹_› | decide
theorem read_tag_free {a0 a1} : Part (party.read_tag a0 a1) fun y => Free y.1 := by
  unfold party.read_tag
  repeat' first
    | with_reducible first
      | (apply Part.use read_free; intro _ _) | (apply Part.use (or_free (by decide)); intro _ _) | apply or_free (by decide)
      | (apply Part.tried <;> intro _ _) | apply Part.passed | (apply Part.passes; exact .err (Free.named ‹_› ‹_›))
      | (apply Part.bind; intro _ _) | apply Part.pair
      | (apply Part.ret; first | apply Free.ok | assumption | apply Free.err) | assumption | exact Free.named ‹_› ‹_› | decide
theorem unpack_free {a0 a1 a2 a3} : Part (link.unpack a0 a1 a2 a3) fun y => Free y.1 := by
  unfold link.unpack
  repeat' first
    | with_reducible first
      | (apply Part.use read_free; intro _ _) | (apply Part.tried <;> intro _ _) | apply Part.passed
      | (apply Part.passes; exact .err (Free.named ‹_› ‹_›)) | (apply Part.bind; intro _ _) | apply Part.pair
     
      | (apply Part.ret; first | apply Free.ok | assumption | apply Free.err) | assumption | exact Free.named ‹_› ‹_› | decide
theorem read_values_free {a0 a1 a2} : Part (party.read_values a0 a1 a2) fun y => Free y.1 := by
  unfold party.read_values
  repeat' first
    | with_reducible first
      | (apply Part.use unpack_free; intro _ _) | (apply Part.tried <;> intro _ _) | apply Part.passed
      | (apply Part.passes; exact .err (Free.named ‹_› ‹_›)) | (apply Part.bind; intro _ _) | apply Part.pair
      | (apply Part.ite <;> intro _)
      | (apply Part.ret; first | apply Free.ok | assumption | apply Free.err) | assumption | exact Free.named ‹_› ‹_› | decide
theorem take_release_free {a0 a1 a2 a3 a4} : Part (party.Run.take_release a0 a1 a2 a3 a4) fun y => Free y.1 := by
  unfold party.Run.take_release
  repeat' first
    | with_reducible first
      | (apply Part.use assemble_free; intro _ _) | (apply Part.use check_tag_free; intro _ _)
      | (apply Part.use read_tag_free; intro _ _) | (apply Part.use read_values_free; intro _ _)
      | (apply Part.use unpack_free; intro _ _) | (apply Part.tried <;> intro _ _) | apply Part.passed
      | (apply Part.passes; exact .err (Free.named ‹_› ‹_›)) | (apply Part.bind; intro _ _) | apply Part.pair
     
      | (apply Part.ret; first | apply Free.ok | assumption | apply Free.err) | assumption | exact Free.named ‹_› ‹_› | decide
theorem read_byte_free {a0 a1} : Part (link.read_byte a0 a1) fun y => Free y.1 := by
  unfold link.read_byte
  repeat' first
    | with_reducible first
      | (apply Part.use read_free; intro _ _) | (apply Part.tried <;> intro _ _) | apply Part.passed
      | (apply Part.passes; exact .err (Free.named ‹_› ‹_›)) | (apply Part.bind; intro _ _) | apply Part.pair
     
      | (apply Part.ret; first | apply Free.ok | assumption | apply Free.err) | assumption | exact Free.named ‹_› ‹_› | decide
theorem check_refusal_free {a0 a1 a2 a3 a4} : Part (party.Run.check_refusal a0 a1 a2 a3 a4) fun y => Free y.1 := by
  unfold party.Run.check_refusal
  repeat' first
    | with_reducible first
      | (apply Part.use check_tag_free; intro _ _) | (apply Part.use read_tag_free; intro _ _)
      | (apply Part.use read_values_free; intro _ _) | (apply Part.use read_byte_free; intro _ _)
      | (apply Part.tried <;> intro _ _) | apply Part.passed | (apply Part.passes; exact .err (Free.named ‹_› ‹_›))
      | (apply Part.bind; intro _ _) | apply Part.pair | (apply Part.ite <;> intro _)
      | (apply Part.ret; first | apply Free.ok | assumption | apply Free.err) | assumption | exact Free.named ‹_› ‹_› | decide
theorem passing_free {a0 a1 a2} : Part (party.Run.passing a0 a1 a2) fun y => Free y := by
  unfold party.Run.passing
  repeat' first
    | with_reducible first
      | (apply Part.bind; intro _ _) | (apply Part.ite <;> intro _)
      | (apply Part.ret; first | apply Free.ok | assumption | apply Free.err) | assumption | exact Free.named ‹_› ‹_› | decide
    | dsimp only
    | split
theorem read_u32_free {a0 a1} : Part (link.read_u32 a0 a1) fun y => Free y.1 := by
  unfold link.read_u32
  repeat' first
    | with_reducible first
      | (apply Part.use read_free; intro _ _) | (apply Part.tried <;> intro _ _) | apply Part.passed
      | (apply Part.passes; exact .err (Free.named ‹_› ‹_›)) | (apply Part.bind; intro _ _) | apply Part.pair
     
      | (apply Part.ret; first | apply Free.ok | assumption | apply Free.err) | assumption | exact Free.named ‹_› ‹_› | decide
theorem nine_nonce_free {a0 a1 a2 a3 a4 a5} : Part (party.Run.nine_nonce a0 a1 a2 a3 a4 a5) fun y => Free y.1 := by
  unfold party.Run.nine_nonce
  repeat' first
    | with_reducible first
      | (apply Part.use take_release_free; intro _ _) | (apply Part.use check_refusal_free; intro _ _)
      | (apply Part.use passing_free; intro _ _) | (apply Part.use read_u32_free; intro _ _)
      | (apply Part.use read_byte_free; intro _ _) | (apply Part.tried <;> intro _ _) | apply Part.passed
      | (apply Part.passes; exact .err (Free.named ‹_› ‹_›)) | (apply Part.bind; intro _ _) | apply Part.pair
      | (apply Part.ite <;> intro _)
      | (apply Part.ret; first | apply Free.ok | assumption | apply Free.err) | assumption | exact Free.named ‹_› ‹_› | decide
theorem step_nine_loop_free {a0 a1 a2 a3 a4 a5 a6 a7} (h : a7 ≠ .Cache) :
    Part (party.Run.step_nine_loop a0 a1 a2 a3 a4 a5 a6 a7) fun y => y.2.2.2 ≠ .Cache := by
  unfold party.Run.step_nine_loop
  refine .range _ (fun y => y.2.2.2.2 ≠ .Cache) (fun it ⟨_, _, _, _, w⟩ h => ?_) _ _ h
  simp only [party.Run.step_nine_loop.body]
  refine .use (.next it) fun ⟨o, _⟩ hn => .pair ?_
  rcases o with _ | i
  · exact .ret h
  repeat' first
    | with_reducible (apply Part.use nine_nonce_free; intro _ _) | with_reducible (apply Part.bind; intro _ _)
    | with_reducible apply Part.pair | with_reducible (apply Part.ite <;> intro _)
    | (with_reducible apply Part.ret); exact ⟨by first | exact h | exact Free.named ‹_ = _› ‹_›, hn rfl⟩ | split
theorem step_nine_free {a0 a1 a2} : Part (party.Run.step_nine a0 a1 a2) fun y => Free y.1 := by
  unfold party.Run.step_nine
  repeat' first
    | with_reducible first
      | (apply Part.use (step_nine_loop_free (by decide)); intro _ _) | (apply Part.bind; intro _ _) | apply Part.pair
      | (apply Part.ite <;> intro _)
      | (apply Part.ret; first | apply Free.ok | assumption | apply Free.err) | assumption | exact Free.named ‹_› ‹_› | decide
theorem eight_decision_free {a0 a1 a2 a3 a4 a5 a6} : Part (party.Run.eight_decision a0 a1 a2 a3 a4 a5 a6) fun y => Free y.1 := by
  unfold party.Run.eight_decision
  repeat' first
    | with_reducible first
      | (apply Part.use check_tag_free; intro _ _) | (apply Part.use read_tag_free; intro _ _)
      | (apply Part.use read_values_free; intro _ _) | (apply Part.tried <;> intro _ _) | apply Part.passed
      | (apply Part.passes; exact .err (Free.named ‹_› ‹_›)) | (apply Part.bind; intro _ _) | apply Part.pair
      | (apply Part.ite <;> intro _)
      | (apply Part.ret; first | apply Free.ok | assumption | apply Free.err) | assumption | exact Free.named ‹_› ‹_› | decide
    | dsimp only
    | split
theorem check_window_free {a0 a1 a2 a3 a4} : Part (party.Run.check_window a0 a1 a2 a3 a4) fun y => Free y.1 := by
  unfold party.Run.check_window
  repeat' first
    | with_reducible first
      | (apply Part.use check_tag_free; intro _ _) | (apply Part.use read_tag_free; intro _ _)
      | (apply Part.use read_values_free; intro _ _) | (apply Part.use read_byte_free; intro _ _)
      | (apply Part.tried <;> intro _ _) | apply Part.passed | (apply Part.passes; exact .err (Free.named ‹_› ‹_›))
      | (apply Part.bind; intro _ _) | apply Part.pair | (apply Part.ite <;> intro _)
      | (apply Part.ret; first | apply Free.ok | assumption | apply Free.err) | assumption | exact Free.named ‹_› ‹_› | decide
theorem eight_item_free {a0 a1 a2 a3 a4 a5} : Part (party.Run.eight_item a0 a1 a2 a3 a4 a5) fun y => Free y.1 := by
  unfold party.Run.eight_item
  repeat' first
    | with_reducible first
      | (apply Part.use check_tag_free; intro _ _) | (apply Part.use read_tag_free; intro _ _)
      | (apply Part.use read_values_free; intro _ _) | (apply Part.use check_window_free; intro _ _)
      | (apply Part.use read_byte_free; intro _ _) | (apply Part.tried <;> intro _ _) | apply Part.passed
      | (apply Part.passes; exact .err (Free.named ‹_› ‹_›)) | (apply Part.bind; intro _ _) | apply Part.pair
      | (apply Part.ite <;> intro _)
      | (apply Part.ret; first | apply Free.ok | assumption | apply Free.err) | assumption | exact Free.named ‹_› ‹_› | decide
    | dsimp only
    | split
theorem eight_nonce_loop_free {a0 a1 a2 a3 a4 a5 a6 a7 a8} (h : a8 ≠ .Cache) :
    Part (party.Run.eight_nonce_loop a0 a1 a2 a3 a4 a5 a6 a7 a8) fun y => y.2.2.2.2 ≠ .Cache := by
  unfold party.Run.eight_nonce_loop
  refine .range _ (fun y => y.2.2.2.2 ≠ .Cache) (fun it ⟨_, _, _, _, w⟩ h => ?_) _ _ h
  simp only [party.Run.eight_nonce_loop.body]
  refine .use (.next it) fun ⟨o, _⟩ hn => .pair ?_
  rcases o with _ | i
  · exact .ret h
  repeat' first
    | with_reducible (apply Part.use eight_item_free; intro _ _) | with_reducible (apply Part.bind; intro _ _)
    | with_reducible apply Part.pair | with_reducible (apply Part.ite <;> intro _)
    | (with_reducible apply Part.ret); exact ⟨by first | exact h | exact Free.named ‹_ = _› ‹_›, hn rfl⟩ | split
theorem eight_nonce_free {a0 a1 a2 a3 a4 a5 a6} : Part (party.Run.eight_nonce a0 a1 a2 a3 a4 a5 a6) fun y => Free y.1 := by
  unfold party.Run.eight_nonce
  repeat' first
    | with_reducible first
      | (apply Part.use eight_decision_free; intro _ _) | (apply Part.use (eight_nonce_loop_free (by decide)); intro _ _)
      | (apply Part.tried <;> intro _ _) | apply Part.passed | (apply Part.passes; exact .err (Free.named ‹_› ‹_›))
      | (apply Part.bind; intro _ _) | apply Part.pair | (apply Part.ite <;> intro _)
      | (apply Part.ret; first | apply Free.ok | assumption | apply Free.err) | assumption | exact Free.named ‹_› ‹_› | decide
    | dsimp only
    | split
theorem step_eight_loop_free {a0 a1 a2 a3 a4 a5 a6 a7 a8} (h : a8 ≠ .Cache) :
    Part (party.Run.step_eight_loop a0 a1 a2 a3 a4 a5 a6 a7 a8) fun y => y.2.2.2.2 ≠ .Cache := by
  unfold party.Run.step_eight_loop
  refine .range _ (fun y => y.2.2.2.2.2 ≠ .Cache) (fun it ⟨_, _, _, _, _, w⟩ h => ?_) _ _ h
  simp only [party.Run.step_eight_loop.body]
  refine .use (.next it) fun ⟨o, _⟩ hn => .pair ?_
  rcases o with _ | i
  · exact .ret h
  repeat' first
    | with_reducible (apply Part.use eight_nonce_free; intro _ _) | with_reducible (apply Part.bind; intro _ _)
    | with_reducible apply Part.pair | with_reducible (apply Part.ite <;> intro _)
    | (with_reducible apply Part.ret); exact ⟨by first | exact h | exact Free.named ‹_ = _› ‹_›, hn rfl⟩ | split
theorem step_eight_free {a0 a1 a2} : Part (party.Run.step_eight a0 a1 a2) fun y => Free y.1 := by
  unfold party.Run.step_eight
  repeat' first
    | with_reducible first
      | (apply Part.use (step_eight_loop_free (by decide)); intro _ _) | (apply Part.bind; intro _ _) | apply Part.pair
      | (apply Part.ite <;> intro _)
      | (apply Part.ret; first | apply Free.ok | assumption | apply Free.err) | assumption | exact Free.named ‹_› ‹_› | decide
theorem check_six_free {a0 a1 a2 a3 a4 a5} : Part (party.Run.check_six a0 a1 a2 a3 a4 a5) fun y => Free y.1 := by
  unfold party.Run.check_six
  repeat' first
    | with_reducible first
      | (apply Part.use check_tag_free; intro _ _) | (apply Part.use read_tag_free; intro _ _)
      | (apply Part.use read_values_free; intro _ _) | (apply Part.tried <;> intro _ _) | apply Part.passed
      | (apply Part.passes; exact .err (Free.named ‹_› ‹_›)) | (apply Part.bind; intro _ _) | apply Part.pair
     
      | (apply Part.ret; first | apply Free.ok | assumption | apply Free.err) | assumption | exact Free.named ‹_› ‹_› | decide
theorem step_seven_loop0_free {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35} (h : a35 ≠ .Cache) :
    Part (party.Run.step_seven_loop0 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35) fun y => y.2.2.2 ≠ .Cache := by
  unfold party.Run.step_seven_loop0
  refine .range _ (fun y => y.2.2.2 ≠ .Cache) (fun it ⟨_, _, _, w⟩ h => ?_) _ _ h
  simp only [party.Run.step_seven_loop0.body]
  refine .use (.next it) fun ⟨o, _⟩ hn => .pair ?_
  rcases o with _ | i
  · exact .ret h
  repeat' first
    | with_reducible (apply Part.use check_six_free; intro _ _) | with_reducible (apply Part.bind; intro _ _)
    | with_reducible apply Part.pair | with_reducible (apply Part.ite <;> intro _)
    | (with_reducible apply Part.ret); exact ⟨by first | exact h | exact Free.named ‹_ = _› ‹_›, hn rfl⟩ | split
theorem step_seven_free {a0 a1 a2} : Part (party.Run.step_seven a0 a1 a2) fun y => Free y.1 := by
  unfold party.Run.step_seven
  repeat' first
    | with_reducible first
      | (apply Part.use (step_seven_loop0_free (by decide)); intro _ _) | (apply Part.bind; intro _ _) | apply Part.pair
      | (apply Part.ite <;> intro _)
      | (apply Part.ret; first | apply Free.ok | assumption | apply Free.err) | assumption | exact Free.named ‹_› ‹_› | decide
theorem read_words_free {a0 a1 a2} : Part (link.read_words a0 a1 a2) fun y => Free y.1 := by
  unfold link.read_words
  repeat' first
    | with_reducible first
      | (apply Part.use read_free; intro _ _) | (apply Part.tried <;> intro _ _) | apply Part.passed
      | (apply Part.passes; exact .err (Free.named ‹_› ‹_›)) | (apply Part.bind; intro _ _) | apply Part.pair
     
      | (apply Part.ret; first | apply Free.ok | assumption | apply Free.err) | assumption | exact Free.named ‹_› ‹_› | decide
theorem words_of_free {a0} : Part (party.words_of a0) fun y => Free y := by
  unfold party.words_of
  repeat' first
    | with_reducible first
      | (apply Part.use read_words_free; intro _ _) | (apply Part.bind; intro _ _) | apply Part.pair
      | (apply Part.ite <;> intro _)
      | (apply Part.ret; first | apply Free.ok | assumption | apply Free.err) | assumption | exact Free.named ‹_› ‹_› | decide
theorem read_key_free {a0 a1} : Part (link.read_key a0 a1) fun y => Free y.1 := by
  unfold link.read_key
  repeat' first
    | with_reducible first
      | (apply Part.use read_free; intro _ _) | (apply Part.tried <;> intro _ _) | apply Part.passed
      | (apply Part.passes; exact .err (Free.named ‹_› ‹_›)) | (apply Part.bind; intro _ _) | apply Part.pair
     
      | (apply Part.ret; first | apply Free.ok | assumption | apply Free.err) | assumption | exact Free.named ‹_› ‹_› | decide
theorem unmask_free {a0 a1 a2} : Part (party.Run.unmask a0 a1 a2) fun y => Free y.1 := by
  unfold party.Run.unmask
  repeat' first
    | with_reducible first
      | (apply Part.use words_of_free; intro _ _) | (apply Part.use read_free; intro _ _)
      | (apply Part.use read_key_free; intro _ _) | (apply Part.use (or_free (by decide)); intro _ _) | apply or_free (by decide)
      | (apply Part.tried <;> intro _ _) | apply Part.passed | (apply Part.passes; exact .err (Free.named ‹_› ‹_›))
      | (apply Part.bind; intro _ _) | apply Part.pair | (apply Part.ite <;> intro _)
      | (apply Part.ret; first | apply Free.ok | assumption | apply Free.err) | assumption | exact Free.named ‹_› ‹_› | decide
theorem read_view_free {a0 a1} : Part (link.read_view a0 a1) fun y => Free y.1 := by
  unfold link.read_view
  repeat' first
    | with_reducible first
      | (apply Part.use read_free; intro _ _) | (apply Part.tried <;> intro _ _) | apply Part.passed
      | (apply Part.passes; exact .err (Free.named ‹_› ‹_›)) | (apply Part.bind; intro _ _) | apply Part.pair
     
      | (apply Part.ret; first | apply Free.ok | assumption | apply Free.err) | assumption | exact Free.named ‹_› ‹_› | decide
theorem check_pair_from_free {a0} : Part (check.pair_from a0) fun y => Free y := by
  unfold check.pair_from
  repeat' first
    | with_reducible first
      | (apply Part.bind; intro _ _) | (apply Part.ite <;> intro _)
      | (apply Part.ret; first | apply Free.ok | assumption | apply Free.err) | assumption | exact Free.named ‹_› ‹_› | decide
    | dsimp only
    | split
theorem read_verdict_free {a0} : Part (party.read_verdict a0) fun y => Free y := by
  unfold party.read_verdict
  repeat' first
    | with_reducible first
      | (apply Part.use read_free; intro _ _) | (apply Part.use read_view_free; intro _ _)
      | (apply Part.use check_pair_from_free; intro _ _) | (apply Part.tried <;> intro _ _) | apply Part.passed
      | (apply Part.passes; exact .err (Free.named ‹_› ‹_›)) | (apply Part.bind; intro _ _) | apply Part.pair
      | (apply Part.ite <;> intro _)
      | (apply Part.ret; first | apply Free.ok | assumption | apply Free.err) | assumption | exact Free.named ‹_› ‹_› | decide
theorem verdicts_free {a0 a1 a2} : Part (party.Run.verdicts a0 a1 a2) fun y => Free y.1 := by
  unfold party.Run.verdicts
  repeat' first
    | with_reducible first
      | (apply Part.use read_verdict_free; intro _ _) | (apply Part.tried <;> intro _ _) | apply Part.passed
      | (apply Part.passes; exact .err (Free.named ‹_› ‹_›)) | (apply Part.bind; intro _ _) | apply Part.pair
      | (apply Part.ite <;> intro _)
      | (apply Part.ret; first | apply Free.ok | assumption | apply Free.err) | assumption | exact Free.named ‹_› ‹_› | decide
theorem check_coin_of_free {a0 a1 a2} : Part (check.coin_of a0 a1 a2) fun y => Free y := by
  unfold check.coin_of
  repeat' first
    | with_reducible first
      | (apply Part.bind; intro _ _) | apply Part.pair | (apply Part.ite <;> intro _)
      | (apply Part.ret; first | apply Free.ok | assumption | apply Free.err) | assumption | exact Free.named ‹_› ‹_› | decide
    | dsimp only
    | split
theorem check_first_level_free {a0 a1 a2 a3 a4} : Part (check.first_level a0 a1 a2 a3 a4) fun y => Free y.1 := by
  unfold check.first_level
  repeat' first
    | with_reducible first
      | (apply Part.use check_coin_of_free; intro _ _) | (apply Part.use turned; intro _ _) | apply turned
      | (apply Part.tried <;> intro _ _) | apply Part.passed | (apply Part.passes; exact .err (Free.named ‹_› ‹_›))
      | (apply Part.bind; intro _ _) | apply Part.pair
      | (apply Part.ret; first | apply Free.ok | assumption | apply Free.err) | assumption | exact Free.named ‹_› ‹_› | decide
    | dsimp only
    | split
theorem check_first_loop_free {a0 a1 a2 a3 a4 a5 a6} (h : a6 ≠ .Cache) :
    Part (check.first_loop a0 a1 a2 a3 a4 a5 a6) fun y => y.2.2 ≠ .Cache := by
  unfold check.first_loop
  refine .range _ (fun y => y.2.2.2 ≠ .Cache) (fun it ⟨_, _, _, w⟩ h => ?_) _ _ h
  simp only [check.first_loop.body]
  refine .use (.next it) fun ⟨o, _⟩ hn => .pair ?_
  rcases o with _ | i
  · exact .ret h
  repeat' first
    | with_reducible (apply Part.use check_first_level_free; intro _ _) | with_reducible (apply Part.bind; intro _ _)
    | with_reducible apply Part.pair | with_reducible (apply Part.ite <;> intro _)
    | (with_reducible apply Part.ret); exact ⟨by first | exact h | exact Free.named ‹_ = _› ‹_›, hn rfl⟩ | split
theorem check_first_free {a0 a1 a2 a3 a4} : Part (check.first a0 a1 a2 a3 a4) fun y => Free y := by
  unfold check.first
  repeat' first
    | with_reducible first
      | (apply Part.use check_coin_of_free; intro _ _) | (apply Part.use (check_first_loop_free (by decide)); intro _ _)
      | (apply Part.use turned; intro _ _) | apply turned | (apply Part.tried <;> intro _ _) | apply Part.passed
      | (apply Part.passes; exact .err (Free.named ‹_› ‹_›)) | (apply Part.bind; intro _ _) | apply Part.pair
      | (apply Part.ite <;> intro _)
      | (apply Part.ret; first | apply Free.ok | assumption | apply Free.err) | assumption | exact Free.named ‹_› ‹_› | decide
    | dsimp only
    | split
theorem check_second_level_free {a0 a1 a2 a3 a4 a5 a6} : Part (check.second_level a0 a1 a2 a3 a4 a5 a6) fun y => Free y.1 := by
  unfold check.second_level
  repeat' first
    | with_reducible first
      | (apply Part.use read_free; intro _ _) | (apply Part.use turned; intro _ _) | apply turned
      | (apply Part.tried <;> intro _ _) | apply Part.passed | (apply Part.passes; exact .err (Free.named ‹_› ‹_›))
      | (apply Part.bind; intro _ _) | apply Part.pair
      | (apply Part.ret; first | apply Free.ok | assumption | apply Free.err) | assumption | exact Free.named ‹_› ‹_› | decide
    | dsimp only
    | split
theorem check_second_loop_free {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9} (h : a9 ≠ .Cache) :
    Part (check.second_loop a0 a1 a2 a3 a4 a5 a6 a7 a8 a9) fun y => y.2.2.2.2.2 ≠ .Cache := by
  unfold check.second_loop
  refine .range _ (fun y => y.2.2.2.2.2.2 ≠ .Cache) (fun it ⟨_, _, _, _, _, _, w⟩ h => ?_) _ _ h
  simp only [check.second_loop.body]
  refine .use (.next it) fun ⟨o, _⟩ hn => .pair ?_
  rcases o with _ | i
  · exact .ret h
  repeat' first
    | with_reducible (apply Part.use check_second_level_free; intro _ _) | with_reducible (apply Part.bind; intro _ _)
    | with_reducible apply Part.pair | with_reducible (apply Part.ite <;> intro _)
    | (with_reducible apply Part.ret); exact ⟨by first | exact h | exact Free.named ‹_ = _› ‹_›, hn rfl⟩ | split
theorem check_second_free {a0 a1 a2 a3 a4 a5} : Part (check.second a0 a1 a2 a3 a4 a5) fun y => Free y := by
  unfold check.second
  repeat' first
    | with_reducible first
      | (apply Part.use (check_second_loop_free (by decide)); intro _ _) | (apply Part.use turned; intro _ _) | apply turned
      | (apply Part.bind; intro _ _) | apply Part.pair | (apply Part.ite <;> intro _)
      | (apply Part.ret; first | apply Free.ok | assumption | apply Free.err) | assumption | exact Free.named ‹_› ‹_› | decide
    | dsimp only
    | split
theorem hear_dealer_free {a0 a1 a2 a3} : Part (party.Run.hear_dealer a0 a1 a2 a3) fun y => Free y.1 := by
  unfold party.Run.hear_dealer
  repeat' first
    | with_reducible first
      | (apply Part.use read_free; intro _ _) | (apply Part.use check_first_free; intro _ _)
      | (apply Part.use check_second_free; intro _ _) | (apply Part.tried <;> intro _ _) | apply Part.passed
      | (apply Part.passes; exact .err (Free.named ‹_› ‹_›)) | (apply Part.bind; intro _ _) | apply Part.pair
      | (apply Part.ite <;> intro _)
      | (apply Part.ret; first | apply Free.ok | assumption | apply Free.err) | assumption | exact Free.named ‹_› ‹_› | decide
theorem hear_other_free {a0 a1 a2} : Part (party.Run.hear_other a0 a1 a2) fun y => Free y.1 := by
  unfold party.Run.hear_other
  repeat' first
    | with_reducible first
      | (apply Part.use read_free; intro _ _) | (apply Part.use read_words_free; intro _ _)
      | (apply Part.use check_second_free; intro _ _) | (apply Part.tried <;> intro _ _) | apply Part.passed
      | (apply Part.passes; exact .err (Free.named ‹_› ‹_›)) | (apply Part.bind; intro _ _) | apply Part.pair
      | (apply Part.ite <;> intro _)
      | (apply Part.ret; first | apply Free.ok | assumption | apply Free.err) | assumption | exact Free.named ‹_› ‹_› | decide
theorem read_tag_into_free {a0 a1 a2} : Part (party.read_tag_into a0 a1 a2) fun y => Free y.1 := by
  unfold party.read_tag_into
  repeat' first
    | with_reducible first
      | (apply Part.use read_tag_free; intro _ _) | (apply Part.tried <;> intro _ _) | apply Part.passed
      | (apply Part.passes; exact .err (Free.named ‹_› ‹_›)) | (apply Part.bind; intro _ _) | apply Part.pair
     
      | (apply Part.ret; first | apply Free.ok | assumption | apply Free.err) | assumption | exact Free.named ‹_› ‹_› | decide
theorem read_tags_loop_free {a0 a1 a2 a3 a4 a5} (h : a5 ≠ .Cache) :
    Part (party.read_tags_loop a0 a1 a2 a3 a4 a5) fun y => y.2.2.2 ≠ .Cache := by
  unfold party.read_tags_loop
  refine .range _ (fun y => y.2.2.2 ≠ .Cache) (fun it ⟨_, _, _, w⟩ h => ?_) _ _ h
  simp only [party.read_tags_loop.body]
  refine .use (.next it) fun ⟨o, _⟩ hn => .pair ?_
  rcases o with _ | i
  · exact .ret h
  repeat' first
    | with_reducible (apply Part.use read_tag_into_free; intro _ _) | with_reducible (apply Part.bind; intro _ _)
    | with_reducible apply Part.pair | with_reducible (apply Part.ite <;> intro _)
    | (with_reducible apply Part.ret); exact ⟨by first | exact h | exact Free.named ‹_ = _› ‹_›, hn rfl⟩ | split
theorem read_tags_free {a0 a1 a2} : Part (party.read_tags a0 a1 a2) fun y => Free y.1 := by
  unfold party.read_tags
  repeat' first
    | with_reducible first
      | (apply Part.use (read_tags_loop_free (by decide)); intro _ _) | (apply Part.bind; intro _ _) | apply Part.pair
      | (apply Part.ite <;> intro _)
      | (apply Part.ret; first | apply Free.ok | assumption | apply Free.err) | assumption | exact Free.named ‹_› ‹_› | decide
theorem hear_proofs_free {a0 a1 a2} : Part (party.Run.hear_proofs a0 a1 a2) fun y => Free y.1 := by
  unfold party.Run.hear_proofs
  repeat' first
    | with_reducible first
      | (apply Part.use hear_dealer_free; intro _ _) | (apply Part.use hear_other_free; intro _ _)
      | (apply Part.use read_tags_free; intro _ _) | (apply Part.use read_key_free; intro _ _)
      | (apply Part.tried <;> intro _ _) | apply Part.passed | (apply Part.passes; exact .err (Free.named ‹_› ‹_›))
      | (apply Part.bind; intro _ _) | apply Part.pair | (apply Part.ite <;> intro _)
      | (apply Part.ret; first | apply Free.ok | assumption | apply Free.err) | assumption | exact Free.named ‹_› ‹_› | decide
theorem check_prove_level_free {a0 a1 a2 a3 a4 a5 a6} : Part (check.prove_level a0 a1 a2 a3 a4 a5 a6) fun y => Free y.1 := by
  unfold check.prove_level
  repeat' first
    | with_reducible first
      | (apply Part.use turned; intro _ _) | apply turned | (apply Part.bind; intro _ _) | apply Part.pair
     
      | (apply Part.ret; first | apply Free.ok | assumption | apply Free.err) | assumption | exact Free.named ‹_› ‹_› | decide
    | dsimp only
    | split
theorem check_prove_loop_free {a0 a1 a2 a3 a4 a5 a6 a7 a8} (h : a8 ≠ .Cache) :
    Part (check.prove_loop a0 a1 a2 a3 a4 a5 a6 a7 a8) fun y => y.2.2.2.2 ≠ .Cache := by
  unfold check.prove_loop
  refine .range _ (fun y => y.2.2.2.2.2.2.2 ≠ .Cache) (fun it ⟨_, _, _, _, _, _, _, w⟩ h => ?_) _ _ h
  simp only [check.prove_loop.body]
  refine .use (.next it) fun ⟨o, _⟩ hn => .pair ?_
  rcases o with _ | i
  · exact .ret h
  repeat' first
    | with_reducible (apply Part.use check_prove_level_free; intro _ _) | with_reducible (apply Part.bind; intro _ _)
    | with_reducible apply Part.pair | with_reducible (apply Part.ite <;> intro _)
    | (with_reducible apply Part.ret); exact ⟨by first | exact h | exact Free.named ‹_ = _› ‹_›, hn rfl⟩ | split
theorem check_prove_free {a0 a1 a2 a3 a4 a5 a6} : Part (check.prove a0 a1 a2 a3 a4 a5 a6) fun y => Free y := by
  unfold check.prove
  repeat' first
    | with_reducible first
      | (apply Part.use (check_prove_loop_free (by decide)); intro _ _) | (apply Part.use turned; intro _ _) | apply turned
      | (apply Part.bind; intro _ _) | apply Part.pair | (apply Part.ite <;> intro _)
      | (apply Part.ret; first | apply Free.ok | assumption | apply Free.err) | assumption | exact Free.named ‹_› ‹_› | decide
    | dsimp only
    | split
theorem proof_round_free {a0 a1} : Part (party.Run.proof_round a0 a1) fun y => Free y.1 := by
  unfold party.Run.proof_round
  repeat' first
    | with_reducible first
      | (apply Part.use check_prove_free; intro _ _) | (apply Part.tried <;> intro _ _) | apply Part.passed
      | (apply Part.passes; exact .err (Free.named ‹_› ‹_›)) | (apply Part.bind; intro _ _) | apply Part.pair
      | (apply Part.ite <;> intro _)
      | (apply Part.ret; first | apply Free.ok | assumption | apply Free.err) | assumption | exact Free.named ‹_› ‹_› | decide
theorem receive_dealt_free {a0 a1} : Part (party.Run.receive_dealt a0 a1) fun y => Free y.1 := by
  unfold party.Run.receive_dealt
  repeat' first
    | with_reducible first
      | (apply Part.use words_of_free; intro _ _) | (apply Part.tried <;> intro _ _) | apply Part.passed
      | (apply Part.passes; exact .err (Free.named ‹_› ‹_›)) | (apply Part.bind; intro _ _) | (apply Part.ite <;> intro _)
     
      | (apply Part.ret; first | apply Free.ok | assumption | apply Free.err) | assumption | exact Free.named ‹_› ‹_› | decide
theorem evaluator_round_free {a0 a1 a2 a3} : Part (party.Run.evaluator_round a0 a1 a2 a3) fun y => Free y.1 := by
  unfold party.Run.evaluator_round
  repeat' first
    | with_reducible first
      | (apply Part.use step_nine_free; intro _ _) | (apply Part.use step_eight_free; intro _ _)
      | (apply Part.use step_seven_free; intro _ _) | (apply Part.use words_of_free; intro _ _)
      | (apply Part.use unmask_free; intro _ _) | (apply Part.use verdicts_free; intro _ _)
      | (apply Part.use hear_proofs_free; intro _ _) | (apply Part.use proof_round_free; intro _ _)
      | (apply Part.use receive_dealt_free; intro _ _) | apply proof_round_free | (apply Part.tried <;> intro _ _)
      | apply Part.passed | (apply Part.passes; exact .err (Free.named ‹_› ‹_›)) | (apply Part.bind; intro _ _)
      | apply Part.pair | (apply Part.ite <;> intro _)
      | (apply Part.ret; first | apply Free.ok | assumption | apply Free.err) | assumption | exact Free.named ‹_› ‹_› | decide
theorem dealer_verdict_free {a0 a1 a2 a3 a4 a5} : Part (party.Run.dealer_verdict a0 a1 a2 a3 a4 a5) fun y => Free y := by
  unfold party.Run.dealer_verdict
  repeat' first
    | with_reducible first
      | (apply Part.use read_free; intro _ _) | (apply Part.use read_view_free; intro _ _)
      | (apply Part.use check_first_free; intro _ _) | (apply Part.tried <;> intro _ _) | apply Part.passed
      | (apply Part.passes; exact .err (Free.named ‹_› ‹_›)) | (apply Part.bind; intro _ _) | apply Part.pair
      | (apply Part.ite <;> intro _)
      | (apply Part.ret; first | apply Free.ok | assumption | apply Free.err) | assumption | exact Free.named ‹_› ‹_› | decide
theorem dealer_proof_free {a0 a1} : Part (party.Run.dealer_proof a0 a1) fun y => Free y.1 := by
  unfold party.Run.dealer_proof
  repeat' first
    | with_reducible first
      | (apply Part.use check_prove_free; intro _ _) | (apply Part.tried <;> intro _ _) | apply Part.passed
      | (apply Part.passes; exact .err (Free.named ‹_› ‹_›)) | (apply Part.bind; intro _ _) | apply Part.pair
      | (apply Part.ite <;> intro _)
      | (apply Part.ret; first | apply Free.ok | assumption | apply Free.err) | assumption | exact Free.named ‹_› ‹_› | decide
theorem dealer_round_free {a0 a1 a2} : Part (party.Run.dealer_round a0 a1 a2) fun y => Free y.1 := by
  unfold party.Run.dealer_round
  repeat' first
    | with_reducible first
      | (apply Part.use dealer_verdict_free; intro _ _) | (apply Part.use dealer_proof_free; intro _ _)
      | (apply Part.tried <;> intro _ _) | apply Part.passed | (apply Part.passes; exact .err (Free.named ‹_› ‹_›))
      | (apply Part.bind; intro _ _) | apply Part.pair | (apply Part.ite <;> intro _)
      | (apply Part.ret; first | apply Free.ok | assumption | apply Free.err) | assumption | exact Free.named ‹_› ‹_› | decide
theorem decrypt_free {a0 a1 a2 a3 a4} : Part (link.decrypt a0 a1 a2 a3 a4) fun y => Free y := by
  unfold link.decrypt
  repeat' first
    | with_reducible first
      | (apply Part.bind; intro _ _) | apply Part.pair | (apply Part.ite <;> intro _)
      | (apply Part.ret; first | apply Free.ok | assumption | apply Free.err) | assumption | exact Free.named ‹_› ‹_› | decide
theorem decrypt_named_free {a0 a1 a2 a3 a4 a5} : Part (link.decrypt_named a0 a1 a2 a3 a4 a5) fun y => Free y := by
  unfold link.decrypt_named
  repeat' first
    | with_reducible first
      | apply decrypt_free | (apply Part.bind; intro _ _) | apply Part.pair | (apply Part.ite <;> intro _)
      | (apply Part.ret; first | apply Free.ok | assumption | apply Free.err) | assumption | exact Free.named ‹_› ‹_› | decide
    | dsimp only
theorem open_from_free {a0 a1 a2 a3 a4 a5} : Part (party.Run.open_from a0 a1 a2 a3 a4 a5) fun y => Free y.1 := by
  unfold party.Run.open_from
  repeat' first
    | with_reducible first
      | (apply Part.use decrypt_named_free; intro _ _) | (apply Part.tried <;> intro _ _) | apply Part.passed
      | (apply Part.passes; exact .err (Free.named ‹_› ‹_›)) | (apply Part.bind; intro _ _) | apply Part.pair
      | (apply Part.ite <;> intro _)
      | (apply Part.ret; first | apply Free.ok | assumption | apply Free.err) | assumption | exact Free.named ‹_› ‹_› | decide
    | dsimp only
    | split
theorem open_delivery_loop_free {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37} (h : a37 ≠ .Cache) :
    Part (party.Run.open_delivery_loop a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29 a30 a31 a32 a33 a34 a35 a36 a37) fun y => y.2.2 ≠ .Cache := by
  unfold party.Run.open_delivery_loop
  refine .range _ (fun y => y.2.2 ≠ .Cache) (fun it ⟨_, _, w⟩ h => ?_) _ _ h
  simp only [party.Run.open_delivery_loop.body]
  refine .use (.next it) fun ⟨o, _⟩ hn => .pair ?_
  rcases o with _ | i
  · exact .ret h
  repeat' first
    | with_reducible (apply Part.use open_from_free; intro _ _) | with_reducible (apply Part.bind; intro _ _)
    | with_reducible apply Part.pair | with_reducible (apply Part.ite <;> intro _)
    | (with_reducible apply Part.ret); exact ⟨by first | exact h | exact Free.named ‹_ = _› ‹_›, hn rfl⟩ | split
theorem open_delivery_free {a0 a1 a2} : Part (party.Run.open_delivery a0 a1 a2) fun y => Free y := by
  unfold party.Run.open_delivery
  repeat' first
    | with_reducible first
      | (apply Part.use (open_delivery_loop_free (by decide)); intro _ _) | (apply Part.bind; intro _ _) | apply Part.pair
      | (apply Part.ite <;> intro _)
      | (apply Part.ret; first | apply Free.ok | assumption | apply Free.err) | assumption | exact Free.named ‹_› ‹_› | decide
theorem step_free {a0 a1 a2} : Part (party.Run.step a0 a1 a2) fun y => Free y.1 := by
  unfold party.Run.step
  refine Part.ite (fun _ => Part.ret (Free.err (by decide))) fun _ => Part.use open_delivery_free fun _ _ => ?_
  refine Part.tried (fun _ _ => Part.bind fun _ _ => Part.use (Q := fun y => Free y.2) ?_ fun _ _ => ?_) fun _ _ => ?_
  · split
    · exact Part.use dealer_round_free fun ⟨_, _⟩ h => Part.pair (Part.ret h)
    · exact Part.use evaluator_round_free fun ⟨_, _⟩ h => Part.pair (Part.ret h)
    · exact Part.use evaluator_round_free fun ⟨_, _⟩ h => Part.pair (Part.ret h)
  all_goals repeat' first
    | with_reducible first
      | (apply Part.use evaluator_round_free; intro _ _) | (apply Part.use dealer_round_free; intro _ _)
      | (apply Part.use open_delivery_free; intro _ _) | apply evaluator_round_free | apply dealer_round_free
      | (apply Part.tried <;> intro _ _) | apply Part.passed | (apply Part.passes; exact .err (Free.named ‹_› ‹_›))
      | (apply Part.bind; intro _ _) | apply Part.pair | (apply Part.ite <;> intro _)
      | (apply Part.ret; first | apply Free.ok | assumption | apply Free.err) | assumption | exact Free.named ‹_› ‹_› | decide
    | dsimp only
    | split
theorem needed_facts_free {a0 a1 a2 a3} : Part (party.needed_facts a0 a1 a2 a3) fun y => Free y := by
  unfold party.needed_facts
  repeat' first
    | with_reducible first
      | (apply Part.bind; intro _ _) | apply Part.pair | (apply Part.ite <;> intro _)
      | (apply Part.ret; first | apply Free.ok | assumption | apply Free.err) | assumption | exact Free.named ‹_› ‹_› | decide
theorem start_free {a0 a1 a2} : Part (party.Run.start a0 a1 a2) fun y => Free y := by
  unfold party.Run.start
  repeat' first
    | with_reducible first
      | (apply Part.use needed_facts_free; intro _ _) | (apply Part.use (or_free (by decide)); intro _ _) | apply or_free (by decide)
      | (apply Part.tried <;> intro _ _) | apply Part.passed | (apply Part.passes; exact .err (Free.named ‹_› ‹_›))
      | (apply Part.bind; intro _ _) | apply Part.pair | (apply Part.ite <;> intro _)
      | (apply Part.ret; first | apply Free.ok | assumption | apply Free.err) | assumption | exact Free.named ‹_› ‹_› | decide
theorem through_free (k : keys.Keys) (l : List link.Delivery) (y) : Part (through k l y) Free := by
  induction l generalizing y with
  | nil => exact Part.ret Free.ok
  | cons d l ih =>
    refine Part.use step_free fun ⟨z, r⟩ h => Part.pair ?_
    cases z with
    | Ok p => exact ih _
    | Err a => exact Part.ret (Free.err (h a rfl))

end Refine.Stateless.Round
