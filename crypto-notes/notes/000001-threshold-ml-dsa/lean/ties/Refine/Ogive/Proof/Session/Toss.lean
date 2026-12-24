import Refine.Ogive.Proof.Session.Blocks
/-! # The coin of a list -/
noncomputable section
namespace Refine.Ogive.Sess
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust ogive
open Common hiding fixed part
open Fips204 (part)
variable [X : ogive.Ext] {φ : Fns} {y : coordinator.Coordinator} {c : Coordinator} {x : session.Session} {s : Session}

/-- The blocks of the coin after the first k replies. -/
def tossed (three : Bool) (r : ℕ → Bytes) : ℕ → ℕ → Bytes
  | 0 => fun _ => zeros 32
  | k + 1 =>
    let own := if three then k else k / 2
    let other := if three then (k + 2) % 3 else 1 - k / 2
    let B := Function.update (tossed three r k) own (xor (tossed three r k own) ((r k).take 32))
    Function.update B other (xor (B other) ((r k).drop 32))
omit X in
theorem tossed_three (r : ℕ → Bytes) (h : ∀ p < 3, (r p).length = 64) :
    (List.range 3).flatMap (tossed true r 3) = (List.range 3).flatMap fun g => xor ((r g).take 32) ((r ((g + 1) % 3)).drop 32) := by
  have h0 := h 0 (by omega)
  simp only [List.range_succ, List.range_zero, List.flatMap_append, List.nil_append, List.flatMap_singleton, tossed, if_true]
  simp [Function.update, zeros_xor, h0, xor_comm ((r 2).take 32)]
omit X in
theorem tossed_pairs (r : ℕ → Bytes) (h : ∀ p < 4, (r p).length = 64) :
    (List.range 2).flatMap (tossed false r 4) = (List.range 2).flatMap fun g =>
      xor (xor ((r (2 * g)).take 32) ((r (2 * g + 1)).take 32)) (xor ((r (2 - 2 * g)).drop 32) ((r (3 - 2 * g)).drop 32)) := by
  have h0 := h 0 (by omega)
  simp only [List.range_succ, List.range_zero, List.flatMap_append, List.nil_append, List.flatMap_singleton, tossed]
  simp [Function.update, zeros_xor, h0, xor_assoc]
  rw [← xor_assoc, xor_comm, xor_assoc]
omit X in
theorem tossed_eq (f : Form) (r : List Bytes) (h : ∀ p < (if f = .three then 3 else 4), (r[p]!).length = 64) :
    (List.range (if f = .three then 3 else 2)).flatMap (tossed (f = .three) (r[·]!) (if f = .three then 3 else 4)) =
      Session.coinOf r f := by
  unfold Session.coinOf
  by_cases c : f = .three
  · simp only [c, if_true] at h ⊢
    exact tossed_three _ h
  · simp only [c, if_false] at h ⊢
    exact tossed_pairs _ h
theorem toss_loop_spec (v : alloc.vec.Vec U8) (replies : Slice (alloc.vec.Vec U8)) (three : Bool) (n : Usize) {w G : ℕ}
    (hw : w = if three then 3 else 4) (hG : G = if three then 3 else 2) (hn : n.val = w) (hr : Shaped replies w 64)
    (hv : Blocks v.val G fun _ => zeros 32) :
    session.Session.toss_loop ⟨0#usize, n⟩ v replies three ⦃ u => Blocks u.val G (tossed three ((owned replies.val)[·]!) w) ⦄ := by
  unfold session.Session.toss_loop
  refine index_loop _ (fun k (u : alloc.vec.Vec U8) => Blocks u.val G (tossed three ((owned replies.val)[·]!) k)) _ _ _ _ (by simp) hv ?_ ?_
  · intro i it it' u hi e hu
    unfold session.Session.toss_loop.body
    simp only [e, bind_tc_ok]
    have hi : i.val < w := hn ▸ hi
    refine spec_bind (Pₘ := fun z : Usize × Usize => z.1.val = (if three then i.val else i.val / 2) ∧
      z.2.val = if three then (i.val + 2) % 3 else 1 - i.val / 2) ?_ ?_
    · cases three
      · simp only [Bool.false_eq_true, if_false] at hw ⊢
        step*
      · simp only [if_true] at hw ⊢
        step*
    rintro ⟨own, other⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    have g1 : own.val < G := by cases three <;> simp at * <;> omega
    have g2 : other.val < G := by cases three <;> simp at * <;> omega
    have g3 : G ≤ 3 := by cases three <;> simp at * <;> omega
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨d, hd⟩
    refine spec_bind (block_mut hu g1 a d ha (by omega)) ?_
    rintro ⟨s1, back⟩ ⟨l1, e1, k1⟩
    refine spec_bind (reply_spec hr i hi) fun r1 ⟨lr, er⟩ => spec_bind (vec_to r1 32#usize (by simp; omega)) fun t ht => ?_
    refine spec_bind (xor_spec s1 t (by simp [ht, Slice.length]; omega)) fun s2 ⟨l2, e2⟩ => ?_
    have hu2 := k1 s2 (l2.trans l1)
    step as ⟨a', ha'⟩
    step as ⟨b', hb'⟩
    step as ⟨d', hd'⟩
    refine spec_bind (block_mut hu2 g2 a' d' ha' (by omega)) ?_
    rintro ⟨s3, back'⟩ ⟨l3, e3, k3⟩
    refine spec_bind (reply_spec hr i hi) fun r2 ⟨lr', er'⟩ => spec_bind (vec_from r2 32#usize (by simp; omega)) fun t' ht' => ?_
    refine spec_bind (xor_spec s3 t' (by simp [ht', Slice.length]; omega)) fun s4 ⟨l4, e4⟩ => (spec_ok _).2 ⟨_, rfl, ?_⟩
    have := k3 s4 (l4.trans l3)
    rw [e4, e3, e2, e1, ht, ht', bytes_take, bytes_drop, er, er', h1, h2] at this
    exact this
  · intro it it' u e hu
    unfold session.Session.toss_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hn ▸ hu⟩
theorem toss_spec (h : IsDesk y c) (replies : Slice (alloc.vec.Vec U8)) : session.Session.toss x y replies ⦃ r x' =>
    (∃ e, r = .Err e ∧ c.lengths (owned replies.val) 64 = .error (why e)) ∨ r = .Ok () ∧ c.lengths (owned replies.val) 64 = .ok () ∧
      ∃ v, x' = { x with coin := v } ∧ Same v (Session.coinOf (owned replies.val) c.g.τ.form) ∧ v.val.length ≤ 96 ⦄ := by
  unfold session.Session.toss
  refine spec_bind (desk_lengths_spec h replies 64#usize) fun r hr => ?_
  rcases hr.cases with ⟨a, b, rfl, e, -⟩ | ⟨a, rfl, e⟩
  · have sh := shaped_of h e
    simp only [branch_ok, bind_tc_ok, group.Group.form, three_is h]
    refine spec_bind (Pₘ := fun n : Usize => n.val = 32 * if c.g.τ.form = .three then 3 else 2) (by split_ifs <;> simp_all) fun n hn => ?_
    refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun v ⟨hv, _⟩ => ?_
    refine spec_bind (toss_loop_spec v replies _ _ (w := c.g.τ.width) (G := if c.g.τ.form = .three then 3 else 2) (by simp [Terms.width])
      (by simp) (by simpa using sh.1) sh (by rw [hv, hn]; exact Blocks.zero _)) fun u hu => (spec_ok _).2 (.inr ⟨rfl, e, u, rfl, ?_, ?_⟩)
    · rw [Same, hu.flat, ← tossed_eq]
      · rfl
      · intro p hp
        rw [owned_get _ (by rw [sh.1]; exact hp), bytes_length]; exact sh.2 p hp
    · rw [hu.1]; split_ifs <;> omega
  · simp only [branch_err, bind_tc_ok, residual_err]
    exact (spec_ok _).2 (.inl ⟨a, rfl, e⟩)
end Refine.Ogive.Sess
