import NistP.GoSmall.Trace.Link.Sixes
import NistP.GoSmall.Trace.Link.Numbers
/-! # A call that does what its plan says meets its contract -/
namespace NistP.GoSmall.Trace.Link
open Isa NistP.GoSmall.Words
set_option exponentiation.threshold 600
variable {F : Forms} {lanes : Bool} {C : Curve} {h : Pair C F} {R : C.S} {Q : C.Point} {sh : Sums} {Φ : Call → St (impl h lanes) → Option (St (impl h lanes))}

theorem meets_plan (hR : R = 2 ^ (64 * F.words)) {Z k P} (e : plan C.toParams F lanes Z k = some P) (B : Behaves Φ k P) : Meets (impl h lanes) (ideal C R Q sh) Φ k := by
  obtain ⟨name, args, f, n⟩ := k
  have w := words_pos h
  have hb : 2 ≤ C.bytes ∧ C.bytes ≤ 128 := by rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
  have h66 : C.bytes ≤ 66 := by rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
  unfold plan at e
  dsimp only at e
  split at e
  · exact meets_vector ‹_› e B
  split at e
  · obtain ⟨⟨n0, h1⟩, e⟩ := Option.ite_none_right_eq_some.1 e
    obtain ⟨x, e1, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨t, e2, rfl⟩ := Option.map_eq_some_iff.1 e
    exact meets_six ‹_› ‹_› n0 h1 e1 e2 B
  split at e <;> (try simp only [ne_eq, Option.ite_none_left_eq_some, Option.ite_none_right_eq_some, Option.some.injEq, not_not, Bool.not_eq_eq_eq_not, Bool.not_true, List.all_eq_true] at e)
  · obtain ⟨rfl, e⟩ := e
    split at e
    · cases e; subst name; exact meets_mul B
    split at e
    · cases e; subst name; exact meets_sub B
    · obtain ⟨rfl, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 e; exact meets_add B
  · obtain ⟨⟨rfl, rfl, n1⟩, rfl⟩ := e; exact meets_sqr n1 B
  · obtain ⟨⟨rfl, rfl⟩, rfl⟩ := e; exact meets_words B
  · obtain ⟨⟨rfl, rfl, lt⟩, rfl⟩ := e; exact meets_setWords (decide_eq_true lt) B
  · obtain ⟨rfl, e⟩ := e
    split at e
    · cases e; subst name; exact meets_setWords rfl B
    · obtain ⟨rfl, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 e; exact meets_negate B
  · obtain ⟨⟨rfl, rfl, -⟩, rfl⟩ := e; exact meets_put B
  · obtain ⟨⟨rfl, rfl, l, m, rfl⟩, rfl⟩ := e
    exact meets_scan l (by simp only [List.mem_cons, List.not_mem_nil, or_false] at m; rcases w with w | w <;> rw [w] at m <;> omega) B
  · obtain ⟨⟨rfl, rfl, l, m, rfl, sd⟩, rfl⟩ := e
    exact meets_pick sd l (by simp only [List.mem_cons, List.not_mem_nil, or_false] at m; rcases w with w | w <;> rw [w] at m <;> omega) B
  · obtain ⟨⟨rfl, rfl, m, sm, rfl⟩, rfl⟩ := e
    exact meets_three (by simp only [List.mem_cons, List.not_mem_nil, or_false] at m; omega) sm B
  · split at e
    · obtain ⟨⟨rfl, n0, l, sm⟩, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 e
      subst name; exact meets_leftmost' n0 l (List.all_eq_true.2 sm) hb B
    split at e
    · obtain ⟨⟨rfl, n0, l, sm, -⟩, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 e
      subst name; exact meets_setBytes' n0 l (List.all_eq_true.2 sm) B
    split at e; · cases e
    obtain rfl : n = _ := by by_contra x; exact ‹¬ (_ ∨ _)› (.inl x)
    split at e
    · obtain ⟨⟨rfl, rfl⟩, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 e; exact meets_readDER (by omega) ‹_› B
    · obtain ⟨⟨rfl, rfl, l, s⟩, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 e; exact meets_writeDER (by omega) ‹_› l (List.all_eq_true.2 s) B
    · cases e
  · split at e
    · obtain ⟨⟨rfl, rfl, lt, sm, -⟩, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 e; exact meets_touch ‹_› lt (List.all_eq_true.2 sm) B
    · cases e
  · obtain ⟨rfl, e⟩ := e
    split at e
    · cases e; subst name; exact meets_setBytes B
    split at e
    · cases e; subst name; exact meets_leftmost B
    split at e
    · cases e; subst name; exact meets_veil B
    split at e
    · cases e; subst name; exact meets_unveil B
    · obtain ⟨rfl, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 e; exact meets_isZero B
  · obtain ⟨⟨rfl, e, rfl⟩, rfl⟩ := e; exact meets_fillBytes (by omega) B
  · split at e
    · cases e; obtain ⟨rfl, rfl⟩ := ‹_ ∧ _›; exact meets_sum rfl B
    · obtain ⟨⟨rfl, rfl⟩, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 e; exact meets_diff rfl B
  · split at e
    · cases e; obtain ⟨rfl, rfl, lt⟩ := ‹_ ∧ _›; exact meets_sum (decide_eq_true lt) B
    split at e
    · cases e; obtain ⟨rfl, rfl, lt⟩ := ‹_ ∧ _›; exact meets_diff (decide_eq_true lt) B
    · obtain ⟨⟨rfl, rfl, lt⟩, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 e; exact meets_half (decide_eq_true lt) B
  · obtain ⟨c, e⟩ := e
    obtain rfl : n = 1 := by by_contra x; exact c (.inl x)
    split at e
    · cases e; subst name; exact meets_inRange B
    · obtain ⟨rfl, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 e; exact meets_reduce B
  · obtain ⟨⟨hn, rfl, -⟩, rfl⟩ := e; exact meets_inverse hR (by omega) hn B
  · obtain ⟨⟨rfl, rfl, sm⟩, rfl⟩ := e; exact meets_product hR sm B
  · obtain ⟨⟨rfl, -, rfl, rfl, -, n0⟩, rfl⟩ := e; exact meets_digits n0 B
  · cases e

theorem meets_isPlain {k} (p : isPlain F lanes k) (B : ∀ s d, plain s.mem k (k.args.map (value s.env)) = some d → Φ k s = some ⟨s.mem, fun i => if i = k.first then d else s.env i⟩) :
    Meets (impl h lanes) (ideal C R Q sh) Φ k := by
  obtain ⟨name, args, f, n⟩ := k
  simp only [isPlain, Bool.and_eq_true, beq_iff_eq] at p
  obtain ⟨rfl, p⟩ := p
  split at p <;> simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, List.mem_range, List.contains_iff_mem, Bool.false_eq_true, Bool.or_eq_true] at p
  · refine meets_done p.1.1.2 p.2 p.1.1.1 (fun l c => by simp [l, c] at p) fun s => B s _ ?_
    have : name ≠ "length" := fun e => by have := congrArg String.length (p.1.1.1.symm.trans e); rw [String.length_append] at this; exact absurd (Nat.le.intro ((add_comm ..).trans this)) (by decide)
    unfold plain; split <;> simp_all
  · exact meets_unary p B
  · obtain ⟨⟨rfl, a⟩, b⟩ := p; exact meets_cut a b B
  · subst p; exact meets_length B
  · obtain ⟨⟨⟨rfl, a⟩, b⟩, c⟩ := p; exact meets_bytes a b (List.all_eq_true.2 c) B
  · rcases p with p | ⟨rfl, p⟩
    · exact meets_op p.1.1 p.1.2 p.2 B
    · split at p; exacts [meets_byte (of_decide_eq_true p) B, nomatch p]

/-- STATUS: a call that acts on words as its plan says meets the contract that the traces ask of it. -/
theorem meets (hR : R = 2 ^ (64 * F.words)) {Z k} (c : covered C.toParams F lanes Z k) (D : Does (ideal C R Q sh) Z Φ k) : Meets (impl h lanes) (ideal C R Q sh) Φ k := by
  simp only [covered, Bool.or_eq_true, Option.isSome_iff_exists] at c
  rcases c with ((c | c) | c) | ⟨P, c⟩
  exacts [meets_builtIn c, D.2.2 c, meets_isPlain c (D.2.1 c), meets_plan hR c (D.1 P c)]

end NistP.GoSmall.Trace.Link
