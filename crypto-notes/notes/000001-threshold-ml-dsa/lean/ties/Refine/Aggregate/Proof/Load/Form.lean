import Refine.Aggregate.Proof.Decode.Base
import Refine.Aggregate.Proof.Field.Wide
import Refine.Aggregate.Proof.Load.Good
open aggregate_verify.table

namespace Refine.Aggregate.Load.Form
open Aeneas Aeneas.Std Result Aeneas.Std.WP Refine.Aggregate.Packed aggregate_verify Refine.Aggregate.Load.Dec Refine.Aggregate.Load.Chk

@[step] theorem four_spec (e : field.E 4#usize) : terms.four e ⦃ w => w = e ⦄ := by
  unfold terms.four
  obtain ⟨a0, a1, a2, a3, ha⟩ := Field.four e
  step*
  refine Std.Array.ext _ _ ?_
  simp [*]

@[step] theorem from_four_spec (w : Array U64 4#usize) : terms.from_four 4#usize w ⦃ e => e = w ⦄ := by
  unfold terms.from_four
  obtain ⟨a0, a1, a2, a3, ha⟩ := Field.four w
  step*
  refine Std.Array.ext _ _ ?_
  simp [*]

@[step] theorem term_key_spec (t : terms.Term 4#usize) : terms.term_key t ⦃ _ => True ⦄ := by
  unfold terms.term_key
  step*

@[step] theorem before_spec (a b : Array U64 11#usize) : terms.before a b ⦃ _ => True ⦄ := by
  unfold terms.before
  have hl : terms.before_loop a b 0#usize ⦃ i => i.val ≤ 10 ⦄ := by
    unfold terms.before_loop
    refine loop.spec_decr_nat (fun i => 10 - i.val) (fun i => i.val ≤ 10) _ _ _ ?_ (by simp)
    intro i hi
    unfold terms.before_loop.body
    step*
  step with hl
  step*

@[step] theorem ends_below_spec (s d n : U64) (bits : U32) (h : 1 ≤ n.val) (hb : bits.val < 64) :
    terms.ends_below s d n bits ⦃ r => r = true → s.val + d.val * (n.val - 1) < 2 ^ bits.val ⦄ := by
  unfold terms.ends_below
  step as ⟨i, hi⟩
  step as ⟨o, ho⟩
  have hp : 1 <<< bits.val % U64.size = 2 ^ bits.val := by
    rw [Nat.one_shiftLeft]; exact Nat.mod_eq_of_lt (by simp [U64.size, U64.numBits]; exact Nat.pow_lt_pow_right (by omega) hb)
  rcases o with _ | x
  · simp
  · simp only [hi] at ho
    step*

def EntryOk (rb : ℕ) (x : U8 × U8 × U8 × field.E 4#usize) : Prop := x.1.val < 4 ∧ x.2.1.val < 2 ^ rb ∧ x.2.2.1.val < 64

theorem entries_spec (rb : U32) (v : alloc.vec.Vec (U8 × U8 × U8 × field.E 4#usize)) (h : rb.val ≤ 6) :
    terms.Template.formed_loop0 ⟨0#usize, v.len⟩ rb v 0#u32 ⦃ r => r = true → ∀ x ∈ v.val, EntryOk rb.val x ⦄ := by
  unfold terms.Template.formed_loop0
  have hp : 1 <<< rb.val % U32.size = 2 ^ rb.val ∧ 2 ^ rb.val ≤ 64 := by
    have : ∀ n ≤ 6, 1 <<< n % 2 ^ 32 = 2 ^ n ∧ 2 ^ n ≤ 64 := by decide
    simpa [U32.size, U32.numBits] using this _ h
  refine exit_loop (fun i _ => ∀ x ∈ v.val.take i, EntryOk rb.val x) (by simp) (by simp) ?_ ?_
  · intro i it it' s hi e hI
    unfold terms.Template.formed_loop0.body
    simp only [e, bind_tc_ok]
    have hi : i.val < v.val.length := by simpa using hi
    step as ⟨sel, r, c, x, hx⟩
    step*
    refine all_upto hi hI ?_
    rw [← hx]
    exact ⟨by scalar_tac, by scalar_tac, by scalar_tac⟩
  · intro it s e hI
    unfold terms.Template.formed_loop0.body
    simpa [e] using hI

@[step] theorem template_spec (p : terms.Template 4#usize) : terms.Template.formed p ⦃ r => r = true →
    (p.rb.val = 5 ∨ p.rb.val = 6) ∧ 1 ≤ p.entries.val.length ∧ ∀ x ∈ p.entries.val, EntryOk p.rb.val x ⦄ := by
  unfold terms.Template.formed
  have same : @terms.Template.formed_loop1 4#usize = @terms.Template.formed_loop0 4#usize := rfl
  rw [same]
  by_cases he : p.entries.val = []
  · simp [alloc.vec.Vec.is_empty, he]
  have : 1 ≤ p.entries.val.length := List.length_pos_iff.2 he
  simp only [alloc.vec.Vec.is_empty, List.isEmpty_iff, he, bind_tc_ok]
  simp only [Bool.false_eq_true, decide_false, if_false]
  split
  · exact spec_mono (entries_spec _ _ (by scalar_tac)) fun r h e => ⟨by scalar_tac, this, h e⟩
  split
  · exact spec_mono (entries_spec _ _ (by scalar_tac)) fun r h e => ⟨by scalar_tac, this, h e⟩
  · simp

def DimOk (mu m : ℕ) (d : terms.TypeDims) : Prop :=
  6 ≤ d.mu.val ∧ d.mu.val ≤ mu ∧ d.rb.val ≤ d.m.val ∧ d.m.val ≤ m ∧ (d.rb.val = 5 ∨ d.rb.val = 6)

@[step] theorem types_spec (t : terms.Terms 4#usize) : terms.Terms.types_formed t ⦃ r => r = true →
    ∀ d ∈ t.types.val, DimOk t.mu_max.val t.m_max.val d ⦄ := by
  unfold terms.Terms.types_formed terms.Terms.types_formed_loop
  refine exit_loop0 (fun i => ∀ x ∈ t.types.val.take i, DimOk t.mu_max.val t.m_max.val x) (by simp) (by simp) ?_ ?_
  · intro i it it' hi e hI
    unfold terms.Terms.types_formed_loop.body
    simp only [e, bind_tc_ok]
    have hi : i.val < t.types.val.length := by simpa using hi
    step as ⟨d, hd⟩
    step*
    all_goals
      refine all_upto hi hI ?_
      rw [← hd]
      exact ⟨by scalar_tac, by scalar_tac, by scalar_tac, by scalar_tac, by scalar_tac⟩
  · intro it e hI
    unfold terms.Terms.types_formed_loop.body
    simpa [e] using hI

def TplOk (p : terms.Template 4#usize) : Prop :=
  (p.rb.val = 5 ∨ p.rb.val = 6) ∧ p.entries.val.length ≤ 2 ^ 22 ∧ ∀ x ∈ p.entries.val, EntryOk p.rb.val x

@[step] theorem templates_spec (t : terms.Terms 4#usize) : terms.Terms.templates_formed t ⦃ r => r = true →
    t.templates.val.length ≤ 2 ^ 22 ∧ ∀ p ∈ t.templates.val, TplOk p ⦄ := by
  unfold terms.Terms.templates_formed terms.Terms.templates_formed_loop
  step with shl_22 as ⟨room, hr⟩
  refine exit_loop (fun i (s : Usize) => i + s.val ≤ 2 ^ 22 ∧ ∀ x ∈ t.templates.val.take i, TplOk x) (by simp)
    (by simp [hr]) ?_ ?_
  · intro i it it' s hi e ⟨h1, hI⟩
    unfold terms.Terms.templates_formed_loop.body
    simp only [e, bind_tc_ok]
    have hi : i.val < t.templates.val.length := by simpa using hi
    step as ⟨p, hp⟩
    step as ⟨b, hb⟩
    step*
    obtain ⟨b1, b2, b3⟩ := hb ‹_›
    refine ⟨by scalar_tac, all_upto hi hI ?_⟩
    rw [← hp]
    exact ⟨b1, by scalar_tac, b3⟩
  · intro it s e ⟨h1, hI⟩
    unfold terms.Terms.templates_formed_loop.body
    simp only [e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, fun _ => ⟨by scalar_tac, by simpa using hI⟩⟩

def TermOk (t : terms.Terms 4#usize) (x : terms.Term 4#usize) : Prop :=
  ∃ d ∈ t.types.val[x.ty.val]?, ∃ p ∈ t.templates.val[x.tpl.val]?, p.rb.val = d.rb.val ∧ 1 ≤ x.run.len.val ∧
    x.run.r0.val + x.run.sr.val * (x.run.len.val - 1) < 2 ^ (d.m.val - d.rb.val) ∧
    x.run.c0.val + x.run.sc.val * (x.run.len.val - 1) < 2 ^ (d.mu.val - 6)

@[step] theorem term_spec (t : terms.Terms 4#usize) (x : terms.Term 4#usize) (h1 : t.mu_max.val ≤ 29)
    (h2 : t.m_max.val ≤ 30) (h : ∀ d ∈ t.types.val, DimOk t.mu_max.val t.m_max.val d) :
    terms.Terms.term_formed t x ⦃ r => r = true → TermOk t x ⦄ := by
  unfold terms.Terms.term_formed
  step as ⟨i, hi⟩
  have hi : i.val = x.ty.val := by simp [hi]
  split
  · simp
  step as ⟨j, hj⟩
  have hj : j.val = x.tpl.val := by simp [hj]
  split
  · simp
  step as ⟨i', hi'⟩
  have hi' : i'.val = x.ty.val := by simp [hi']
  step as ⟨d, hd⟩
  step as ⟨j', hj'⟩
  have hj' : j'.val = x.tpl.val := by simp [hj']
  step as ⟨p, hp⟩
  obtain ⟨d1, d2, d3, d4, d5⟩ := h d (hd ▸ List.getElem_mem _)
  split
  · simp
  step
  split
  · simp
  split
  · simp
  have : ∃ b1, (if x.run.sr = 0#u64 then ok (decide (x.run.sc = 0#u64)) else ok false : Result Bool) = ok b1 := by
    split <;> exact ⟨_, rfl⟩
  obtain ⟨b1, e⟩ := this
  simp only [e, bind_tc_ok]
  split
  · simp
  step as ⟨k, hk⟩
  step as ⟨b2, hb2⟩
  split
  · step as ⟨k', hk'⟩
    step as ⟨b3, hb3⟩
    have e3 : b3 = true := ‹_›
    refine ⟨d, by simp [hd, ← hi'], p, by simp [hp, ← hj'], by scalar_tac, by scalar_tac, ?_, ?_⟩
    · rw [← hk]; exact hb2 ‹_›
    · rw [← hk']; exact hb3 e3
  · simp

@[step] theorem terms_spec (t : terms.Terms 4#usize) (h1 : t.mu_max.val ≤ 29) (h2 : t.m_max.val ≤ 30)
    (h : ∀ d ∈ t.types.val, DimOk t.mu_max.val t.m_max.val d) (h' : ∀ p ∈ t.templates.val, TplOk p) :
    terms.Terms.terms_formed t ⦃ r => r = true → ∀ x ∈ t.terms.val, TermOk t x ∧ x.run.len.val ≤ 2 ^ 30 ⦄ := by
  unfold terms.Terms.terms_formed terms.Terms.terms_formed_loop
  step as ⟨pairs, hr⟩
  have hr : pairs.val = 2 ^ 30 := by rw [hr]; scalar_tac
  step as ⟨ex⟩
  refine exit_loop (fun i (s : U64 × U64) => s.1.val ≤ 2 ^ 30 ∧
    ∀ x ∈ t.terms.val.take i, TermOk t x ∧ x.run.len.val ≤ 2 ^ 30) (by simp) (by simp [hr]) ?_ ?_
  · rintro i it it' ⟨s1, s2⟩ hi e ⟨h0, hI⟩
    unfold terms.Terms.terms_formed_loop.body
    simp only [e, bind_tc_ok]
    have hi : i.val < t.terms.val.length := by simpa using hi
    step as ⟨x, hx⟩
    step with term_spec t x h1 h2 h as ⟨b, hb⟩
    split
    swap
    · simp
    have ok := hb ‹_›
    split
    · simp
    have hl : x.run.len.val ≤ 2 ^ 30 := by scalar_tac
    have next := all_upto (P := fun x => TermOk t x ∧ x.run.len.val ≤ 2 ^ 30) hi hI (hx ▸ ⟨ok, hl⟩)
    obtain ⟨d, -, p, hp, -⟩ := ok
    obtain ⟨hp1, hp2⟩ := List.getElem?_eq_some_iff.1 hp
    have hp3 := (h' p (hp2 ▸ List.getElem_mem _)).2.1
    have hm := Nat.mul_le_mul hl hp3
    split
    · step
      step
      step
      step
      step
      split
      swap
      · simp
      step as ⟨j, hj⟩
      have hj : j.val = x.tpl.val := by simp [hj]
      step as ⟨q, hq⟩
      have : q = p := by simp [hq, hj, hp2]
      subst this
      step as ⟨n, hn⟩
      have hn : n.val = q.entries.val.length := by simp [hn]
      step*
    · step as ⟨j, hj⟩
      have hj : j.val = x.tpl.val := by simp [hj]
      step as ⟨q, hq⟩
      have : q = p := by simp [hq, hj, hp2]
      subst this
      step as ⟨n, hn⟩
      have hn : n.val = q.entries.val.length := by simp [hn]
      step*
  · rintro it ⟨s1, s2⟩ e ⟨h1, hI⟩
    unfold terms.Terms.terms_formed_loop.body
    simp only [e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, fun _ => by simpa using hI⟩

theorem check_form_spec (t : terms.Terms 4#usize) : terms.Terms.check_form t ⦃ r => IfOk r fun _ =>
    (printed t).formed = true ∧ t.terms.val.length ≤ 2 ^ 22 ∧ t.templates.val.length ≤ 2 ^ 22 ⦄ := by
  unfold terms.Terms.check_form
  iterate 4 (split; · simp)
  have : t.lty.val ≤ 16 := by scalar_tac
  step with shl_usize as ⟨n, hn⟩
  split
  · simp
  step with shl_22 as ⟨m, hm⟩
  split
  · simp
  step as ⟨b, hb⟩
  split
  swap
  · simp
  have hb := hb ‹_›
  step as ⟨b1, hb1⟩
  split
  swap
  · simp
  obtain ⟨c1, c2⟩ := hb1 ‹_›
  step as ⟨b2, hb2⟩
  split
  swap
  · simp
  have hb2 := hb2 ‹_›
  simp only [spec_ok, ifOk_ok]
  refine ⟨?_, by scalar_tac, c1⟩
  simp only [RList.formed, printed, Bool.and_eq_true, decide_eq_true_eq, List.all_map, List.all_eq_true,
    Function.comp, List.length_map]
  refine ⟨⟨⟨⟨⟨⟨⟨decide_eq_true this, decide_eq_true (by scalar_tac)⟩, decide_eq_true (by scalar_tac)⟩,
    decide_eq_true (by scalar_tac)⟩, by scalar_tac⟩, fun d hd => ?_⟩,
    fun p hp => ?_⟩, fun x hx => ?_⟩
  · simpa [RList.dimOk, DimOk, and_assoc] using hb d hd
  · obtain ⟨p1, -, p2⟩ := c2 p hp
    simp only [tplOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.all_map, List.all_eq_true, Function.comp]
    exact ⟨p1, fun x hx => ⟨⟨(p2 x hx).1, (p2 x hx).2.1⟩, (p2 x hx).2.2⟩⟩
  · obtain ⟨⟨d, hd, p, hp, q1, q2, q3, q4⟩, q5⟩ := hb2 x hx
    rw [Option.mem_def] at hd hp
    simp only [List.getElem?_toArray, List.getElem?_map, hd, hp, Option.map_some, termOk, Bool.and_eq_true,
      decide_eq_true_eq]
    exact ⟨⟨⟨⟨q1, q2⟩, q5⟩, q3⟩, q4⟩

theorem formSpec : FormSpec := fun t => spec_mono (check_form_spec t) fun r h e => by
  subst e
  exact good_of_formed h.1 h.2.1 h.2.2

end Refine.Aggregate.Load.Form
