import Refine.GyreHelpedBatch.Proof.RelayBase
import Refine.GyreHelpedBatch.Proof.LinkThird
/-! # The routing of the links -/
noncomputable section
namespace Refine.GyreHelpedBatch.Relay
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open WP (spec_mono spec_ok)

variable [Wide] (replies : Slice (alloc.vec.Vec U8)) (a : Usize) (hn : replies.val.length ≤ 2048) (ha : a.val < 2 ^ 32)
omit [Wide] in
theorem place_eq (p q : Usize) (h : p.val ≠ q.val) : links.place p q ⦃ r => r.val = if q.val < p.val then q.val else q.val - 1 ⦄ := by
  unfold links.place
  split
  · rw [if_pos (by scalar_tac)]; exact (spec_ok _).2 rfl
  · rw [if_neg (by scalar_tac)]; step as ⟨r, hr⟩; exact hr
omit [Wide] in
theorem key_bytes : ext.KEY_BYTES.val = 1568 := by unfold ext.KEY_BYTES; rfl
omit [Wide] in
theorem ct_bytes : ext.CIPHERTEXT_BYTES.val = 1568 := by unfold ext.CIPHERTEXT_BYTES; rfl
omit [Wide] in
theorem cut_le (b : Bytes) (a n : ℕ) : (cut b a n).length ≤ n := by simp [cut]
include hn ha
theorem route_first_spec : links.route_first replies a ⦃ r =>
    Gives (owned ·.val = ·) r (orMalformed (relayFirst (replyOf replies.val) replies.val.length a)) ⦄ := by
  have := Wide.max
  have k1 := key_bytes
  have k2 := ct_bytes
  have ln : replies.len.val = replies.val.length := by simp
  unfold links.route_first links.route_first_loop0 relayFirst relayLinks
  refine WP.spec_bind (test_loop _ (fun p => (replyOf replies.val p).length = a.val + replies.val.length * 1568) _ ?_ ?_) fun k g => ?_
  · intro i it it' k hi e
    simp only [links.route_first_loop0.body, links.first_bytes, e, bind_tc_ok, Std.uncurry_apply_pair]
    split
    · step with reply_at replies i (by omega) as ⟨v, _, v2⟩
      step as ⟨i1, h1⟩
      step as ⟨i2, h2⟩
      step as ⟨i3, h3⟩
      step as ⟨i4, h4⟩
      refine ⟨_, rfl, ?_⟩
      rw [← v2, bytes_length, decide_eq_true_eq, UScalar.eq_equiv]
      simp only [‹k = true›, true_and, alloc.vec.Vec.len_val, alloc.vec.Vec.length]
      rw [k2] at h2
      omega
    · exact (spec_ok _).2 ⟨_, rfl, by simp [*]⟩
  · intro it it' k e
    simp [links.route_first_loop0.body, e]
  rw [ln] at g
  split
  swap
  · rw [if_neg fun t => ‹¬ _› (g.2 t)]; exact (spec_ok _).2 rfl
  have P := g.1 ‹_›
  rw [if_pos P]
  unfold links.route_first_loop1
  refine WP.spec_bind (map_loop _ (bytes ·.val) (fun q => (List.range replies.val.length).flatMap fun p => if p = q then [] else
      cut (replyOf replies.val p) a.val 1568 ++ cut (replyOf replies.val p) (a.val + 1568 + (if q < p then q else q - 1) * 1568) 1568) 0#usize _ _
    (by simp) (by omega) (by simp) ?_ ?_) fun o ho => (spec_ok _).2 (by simpa [Gives, orMalformed, owned, List.range_eq_range'] using ho)
  · intro q it it' o hq e ho
    simp only [links.route_first_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    have : i1.val * i2.val ≤ 2048 * 3136 := Nat.mul_le_mul (by omega) (by omega)
    step as ⟨i3, _⟩
    unfold links.route_first_loop1_loop0
    refine WP.spec_bind (write_loop _ (fun v : alloc.vec.Vec U8 => v.val) (fun p => if p = q.val then [] else cut (replyOf replies.val p) a.val 1568 ++
      cut (replyOf replies.val p) (a.val + 1568 + (if q.val < p then q.val else q.val - 1) * 1568) 1568) _ _ (by omega) (by simp) (fun p _ => ?_) ?_ ?_)
      fun v hv => ?_
    · split
      · simp
      · rw [List.length_append]; exact (Nat.add_le_add (cut_le ..) (cut_le ..)).trans (by norm_num)
    · intro p it it' v hp e hv
      simp only [links.route_first_loop1_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      split
      · have ne : p.val ≠ q.val := by scalar_tac
        rw [if_neg ne]
        step as ⟨j0, g0⟩
        step with place_eq p q ne as ⟨j1, g1⟩
        have b1 : j1.val + 1 < replies.val.length := by rw [g1]; split <;> omega
        rw [← g1]
        step as ⟨j2, g2⟩
        rw [k2] at g2
        step as ⟨j3, g3⟩
        step with reply_at replies p (by omega) as ⟨u, _, u2⟩
        have lu : u.val.length = a.val + replies.val.length * 1568 := by rw [← bytes_length, u2]; exact P _ (by omega)
        step as ⟨j4, g4⟩
        refine WP.spec_bind (cut_spec u a j4 1568 (by omega) (by omega)) fun s ⟨s1, s2⟩ => ?_
        step with Rust.extend_spec v s (by omega) as ⟨v1, w1⟩
        step with reply_at replies p (by omega) as ⟨u', _, u2'⟩
        have lu' : u'.val.length = a.val + replies.val.length * 1568 := by rw [← bytes_length, u2']; exact P _ (by omega)
        step as ⟨j5, g5⟩
        refine WP.spec_bind (cut_spec u' j3 j5 1568 (by omega) (by omega)) fun s' ⟨s1', s2'⟩ => ?_
        step with Rust.extend_spec v1 s' (by rw [w1, List.length_append]; omega) as ⟨v2, w2⟩
        refine ⟨_, rfl, ?_⟩
        rw [w2, w1, bytes_append, bytes_append, s1, s1', u2, u2', List.append_assoc, show j3.val = a.val + 1568 + j1.val * 1568 by omega]
      · rw [if_pos (by scalar_tac)]; exact (spec_ok _).2 ⟨_, rfl, by simp⟩
    · intro it it' v e
      simp [links.route_first_loop1_loop0.body, e]
    · step as ⟨o1, ho1⟩
      exact ⟨v, o1, rfl, ho1, by rw [hv, ln]; rfl⟩
  · intro it it' o e
    simp [links.route_first_loop1.body, e]
theorem route_second_spec [Streams] : links.route_second replies a ⦃ r =>
    Gives (owned ·.val = ·) r (orMalformed (relaySecond (replyOf replies.val) replies.val.length a)) ⦄ := by
  have := Wide.max
  have k2 := ct_bytes
  have ln : replies.len.val = replies.val.length := by simp
  unfold links.route_second links.route_second_loop0 relaySecond relayLinks
  step as ⟨each, he⟩
  refine WP.spec_bind (test_loop _ (fun p => (replyOf replies.val p).length = a.val + (replies.val.length - 1) * 1600) _ ?_ ?_) fun k g => ?_
  · intro i it it' k hi e
    simp only [links.route_second_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    split
    · step with reply_at replies i (by omega) as ⟨v, _, v2⟩
      step with second_bytes_spec replies.len (by omega) (by omega) as ⟨i1, h1⟩
      have : a.val + i1.val ≤ Usize.max := by omega
      step as ⟨i4, h4⟩
      refine ⟨_, rfl, ?_⟩
      rw [← v2, bytes_length, decide_eq_true_eq, UScalar.eq_equiv]
      simp only [‹k = true›, true_and, alloc.vec.Vec.len_val, alloc.vec.Vec.length]
      omega
    · exact (spec_ok _).2 ⟨_, rfl, by simp [*]⟩
  · intro it it' k e
    simp [links.route_second_loop0.body, e]
  rw [ln] at g
  split
  swap
  · rw [if_neg fun t => ‹¬ _› (g.2 t)]; exact (spec_ok _).2 rfl
  have P := g.1 ‹_›
  rw [if_pos P]
  unfold links.route_second_loop1
  refine WP.spec_bind (map_loop _ (bytes ·.val) (fun q => (List.range replies.val.length).flatMap fun p => if p = q then [] else
      cut (replyOf replies.val p) (a.val + (if q < p then q else q - 1) * 1600) 1600) 0#usize _ _
    (by simp) (by omega) (by simp) ?_ ?_) fun o ho => (spec_ok _).2 (by simpa [Gives, orMalformed, owned, List.range_eq_range'] using ho)
  · intro q it it' o hq e ho
    simp only [links.route_second_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step with second_bytes_spec replies.len (by omega) (by omega) as ⟨i1, h1⟩
    unfold links.route_second_loop1_loop0
    refine WP.spec_bind (write_loop _ (fun v : alloc.vec.Vec U8 => v.val) (fun p => if p = q.val then [] else
      cut (replyOf replies.val p) (a.val + (if q.val < p then q.val else q.val - 1) * 1600) 1600) _ _ (by omega) (by simp) (fun p _ => ?_) ?_ ?_)
      fun v hv => ?_
    · split
      · simp
      · exact (cut_le ..).trans (by norm_num)
    · intro p it it' v hp e hv
      simp only [links.route_second_loop1_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      split
      · have ne : p.val ≠ q.val := by scalar_tac
        have he : each.val = 1600 := by omega
        rw [if_neg ne]
        step with place_eq p q ne as ⟨j1, g1⟩
        have b1 : j1.val + 1 < replies.val.length := by rw [g1]; split <;> omega
        rw [← g1]
        have : j1.val * each.val ≤ 2048 * 1600 := Nat.mul_le_mul (by omega) (by omega)
        step as ⟨j2, g2⟩
        rw [he] at g2
        step as ⟨j3, g3⟩
        step with reply_at replies p (by omega) as ⟨u, _, u2⟩
        have lu : u.val.length = a.val + (replies.val.length - 1) * 1600 := by rw [← bytes_length, u2]; exact P _ (by omega)
        step as ⟨j4, g4⟩
        refine WP.spec_bind (cut_spec u j3 j4 1600 (by omega) (by omega)) fun s ⟨s1, s2⟩ => ?_
        step with Rust.extend_spec v s (by omega) as ⟨v1, w1⟩
        refine ⟨_, rfl, ?_⟩
        rw [w1, bytes_append, s1, u2, show j3.val = a.val + j1.val * 1600 by omega]
      · rw [if_pos (by scalar_tac)]; exact (spec_ok _).2 ⟨_, rfl, by simp⟩
    · intro it it' v e
      simp [links.route_second_loop1_loop0.body, e]
    · step as ⟨o1, ho1⟩
      exact ⟨v, o1, rfl, ho1, by rw [hv, ln]; rfl⟩
  · intro it it' o e
    simp [links.route_second_loop1.body, e]
end Refine.GyreHelpedBatch.Relay
