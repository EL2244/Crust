import Refine.Yedoma.Proof.Builder.Top
import Refine.Yedoma.Proof.Sets
/-! # The builder is an instance of the trait -/
namespace Refine.Yedoma
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust yedoma Builder
open _root_.seed_engine.program (Wire Public)
open Refine.SeedEngine (Words64)
variable [X : Engine]

theorem panel_follows (hw : Words64) (c : gates.Builder) : Follows (gates.Builder.panel c) (nextPanel (.of c)) Eq IsBuilder := by
  intro U t h
  obtain ⟨_, _, e0, h⟩ := run_bind.1 h
  cases e0
  obtain ⟨_, _, e1, h⟩ := run_bind.1 h
  obtain ⟨⟨h1, h2, h3⟩, e2⟩ := run_need.1 e1
  cases e2; cases h
  simp only [Builder.of] at h1 h2 h3
  have := usize_big
  unfold gates.Builder.panel
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  have f := ((Proof.onSets hw).2.2 c.preparers).2.2 j c.narrow (.inr h1) (by omega)
  step with f.2 as ⟨U, hU⟩
  simp [hU, IsBuilder, Builder.of, hi, show j.val = c.turn.val by omega]
theorem open_follows (hw : Words64) (c : gates.Builder) (a : Wire) (r : Usize) :
    Follows (gates.Builder.Insts.YedomaGatesGatesWirePublic.open c a r) (Builder.open a r.val (.of c)) Eq IsBuilder := by
  intro p t h
  obtain ⟨S, b', e1, h⟩ := run_bind.1 h
  obtain ⟨U, b, e0, e1⟩ := run_bind.1 e1
  have f := panel_follows hw c U b e0
  have small : b.narrow ≤ 32 := by
    obtain ⟨_, _, e0, h⟩ := run_bind.1 e0
    cases e0
    obtain ⟨_, _, e1, h⟩ := run_bind.1 h
    obtain ⟨x, e2⟩ := run_need.1 e1
    cases e2; cases h; exact x.2.2
  unfold gates.Builder.Insts.YedomaGatesGatesWirePublic.open
  step with f as ⟨U', c', a1, a2⟩
  subst a1 a2
  obtain ⟨_, _, e2, e1⟩ := run_bind.1 e1
  cases e2
  apply spec_bind (Pₘ := fun V => V = S ∧ b' = .of c')
  · rw [run_ite] at e1
    split at e1
    · next q => cases e1; simp [show c'.guards = 0#u32 from q]
    · next q =>
      obtain ⟨n, _, e2, e1⟩ := run_bind.1 e1
      obtain ⟨k, e, rfl, -, rfl⟩ := on_reads e2
      cases e1
      have small : c'.narrow.val ≤ 32 := small
      have := usize_big
      have : c'.narrow.val * c'.narrow.val ≤ 32 * 32 := Nat.mul_le_mul small small
      rw [if_pos (by simpa using (show ¬ c'.guards = 0#u32 from q))]
      simp only [gates.Builder.Insts.YedomaGatesGatesWirePublic.count, yedoma.seed_engine.program.Program.count, e, bind_tc_ok]
      step as ⟨i, hi⟩
      have : i.val * c'.narrow.val ≤ 64 * (32 * 32) := by rw [hi, mul_assoc]; omega
      step as ⟨j, hj⟩
      have key : k ≤ j ↔ k.val ≤ 64 * (Builder.of c').narrow * (Builder.of c').narrow := by rw [UScalar.le_equiv, hj, hi]; rfl
      split
      · next x => rw [spec_ok, if_pos (key.1 x)]; try rfl
      · next x => rw [spec_ok, if_neg (key.not.1 x)]; try rfl
  rintro _ ⟨rfl, rfl⟩
  obtain ⟨-, q, e, k⟩ := on_answers h
  have : form [] (some a) = ⟨alloc.vec.Vec.new _, some a, none⟩ := form_of (alloc.vec.Vec.new _) _
  simp only [word_of_val, this] at e
  simpa [seed_engine.program.Form.impl.linear, yedoma.seed_engine.program.Program.open, e] using k
theorem new_follows (hw : Words64) (t p) (h : t.f.val < 32) : Tells (gates.Builder.new t p) (Builder.new t p) IsBuilder := by
  intro b e
  obtain ⟨c, e0, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨⟨_, c'⟩, e1, e⟩ := Option.bind_eq_some_iff.1 e
  cases e
  have e0 := returns_eq_some.1 e0
  have e1 := (run_changes.1 e1).2
  have f := ((Proof.onSets hw).2.2 p.preparers).2.1
  have := usize_big
  simp only [gates.Builder.new, yedoma.seed_engine.program.Program.new, yedoma.seed_engine.program.Program.follow, e0, bind_tc_ok]
  by_cases q : 1 < t.slots.val
  · have : t.slots > 1#usize := q
    simp only [this, if_true, bind_assoc]
    step with f as ⟨k, hk⟩
    simp [e1, IsBuilder, Builder.of, upon, q, hk, columnsOf]
  · have : ¬ t.slots > 1#usize := q
    simp only [this, if_false]
    step as ⟨j, hj⟩
    simp [e1, IsBuilder, Builder.of, upon, q, hj, columnsOf]

theorem tracks (hw : Words64) : Tracks gates.Builder.Insts.YedomaGatesGatesWirePublic Builder.gates IsBuilder where
  copy _ := rfl
  count := by
    rintro c _ w rfl n h
    obtain ⟨⟨_, p⟩, e, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨k, e', g, -⟩ := run_reads.1 e
    exact spec_of_eq e' (under_eq.1 g)
  ready := by
    rintro c _ w rfl n h
    obtain ⟨⟨_, p⟩, e, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨k, e', g, -⟩ := run_reads.1 e
    exact spec_of_eq e' (under_eq.1 g).1
  xor := by
    rintro c _ a b rfl w t h
    obtain ⟨-, p, e, k⟩ := on_answers h
    simpa [gates.Builder.Insts.YedomaGatesGatesWirePublic.xor, yedoma.seed_engine.program.Program.xor, e] using k
  not := by
    rintro c _ a rfl w t h
    obtain ⟨-, p, e, k⟩ := on_answers h
    simpa [gates.Builder.Insts.YedomaGatesGatesWirePublic.not, yedoma.seed_engine.program.Program.not, e] using k
  and := by
    rintro c _ a b rfl w t h
    obtain ⟨-, p, e, k⟩ := on_answers h
    simpa [gates.Builder.Insts.YedomaGatesGatesWirePublic.and, yedoma.seed_engine.program.Program.and, e] using k
  zeros := by
    rintro c _ n rfl w t h
    obtain ⟨-, p, e, k⟩ := on_answers h
    rw [word_of_val] at e
    simpa [gates.Builder.Insts.YedomaGatesGatesWirePublic.zeros, yedoma.seed_engine.program.Program.zeros, e] using k
  concat := by
    rintro c _ l rfl w t h
    obtain ⟨p, e, k⟩ := concat_call h
    simpa [gates.Builder.Insts.YedomaGatesGatesWirePublic.concat, yedoma.seed_engine.program.Program.concat, e] using k
  keep := by
    rintro c _ l a rfl w t h
    obtain ⟨-, p, e, k⟩ := on_answers (show on (Build.keep l.val a c.preparers) (.of c) = _ from h)
    rw [form_of] at e
    simpa [gates.Builder.Insts.YedomaGatesGatesWirePublic.keep, yedoma.seed_engine.program.Program.keep, e] using k
  keepTop := by rintro c _ l a rfl; exact keepTop_follows c l a
  dot := by
    rintro c _ a b z rfl w t h
    obtain ⟨-, p, e, k⟩ := on_answers (show on (Build.keepDot (.of a) (.of b) (.of z) c.preparers 0) (.of c) = _ from h)
    simp only [dotOf, view, Side.of, Sizes.of, word_of_val, signed_of_val, show word 0 = 0#usize from word_of_val 0#usize] at e
    simpa [gates.Builder.Insts.YedomaGatesGatesWirePublic.dot, gates.view, yedoma.seed_engine.program.Program.keep_dot, e] using k
  «open» := by rintro c _ a r rfl; exact open_follows hw c a r
  small s := by
    refine ⟨fun n h => ?_, fun l h => ?_, fun a b z h => ?_⟩ <;> obtain ⟨r, h⟩ := Option.ne_none_iff_exists'.1 h
    · obtain ⟨p, e, -⟩ := run_on.1 h
      exact (run_answers.1 e).1
    · obtain ⟨p, e, -⟩ := run_on.1 h
      exact (run_answers.1 e).1
    · obtain ⟨p, e, -⟩ := run_on.1 (show on (Build.keepDot a b z s.preparers 0) s = _ from h)
      exact (run_answers.1 e).1.1

omit X in
theorem Proof.builderFollows : BuilderFollows := fun hw _ => ⟨tracks hw, new_follows hw, fun c =>
  ⟨guard_follows c, turnTo_follows c, fixed_follows c⟩⟩
end Refine.Yedoma
