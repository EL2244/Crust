import Refine.Ogive.Proof.Session.Word
/-! # The replies to Score -/
noncomputable section
namespace Refine.Ogive.Sess
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust ogive
open Common hiding fixed part
open Fips204 (part)
variable [X : ogive.Ext] {φ : Fns} {y : coordinator.Coordinator} {c : Coordinator} {x : session.Session} {s : Session}

/-- The values that place p lacks. -/
def told (r : List Bytes) (ρ : Row) (n p : ℕ) : Bytes := pack ρ.bits (upTo n (Session.value r ρ n ((p + 1) % 3)))
theorem word_spec (h : IsDesk y c) (hs : IsSession c.g.τ x s) (h3 : c.g.τ.form = .three) (replies : Slice (alloc.vec.Vec U8)) :
    session.Session.word x y replies ⦃ r => Gave (fun a (_ : Unit) => a.1.val = Session.word (owned replies.val) c.g.τ.row s.stage.length ∧
      owned a.2.val = upTo 3 (told (owned replies.val) c.g.τ.row s.stage.length)) r
      (c.lengths (owned replies.val) ((c.g.τ.row.replyBits s.stage.length + 7) / 8) >>= fun _ => need (∀ p < 3,
        HoldsBits (owned replies.val)[p]! (c.g.τ.row.replyBits s.stage.length)) .malformed) ⦄ := by
  have := usize_big
  have hr := h.g.terms.row
  have w3 : c.g.τ.width = 3 := if_pos h3
  have ls : x.stage.len.val = s.stage.length := by simp [hs.stage.1.length_eq]
  have l64 := hs.stage.2.1
  rw [← ls] at l64 ⊢
  obtain ⟨-, -, g2, -⟩ := Row.G_le hr.1
  unfold session.Session.word
  simp only [group.Group.row, bind_tc_ok, lift]
  generalize x.stage.len = n at l64 ⊢
  refine spec_bind (circle_spec hr) fun size hsize => spec_bind (reply_bits_spec hr n l64) fun bits hbits => ?_
  have ew : (UScalar.cast .Usize y.g.terms.row.bits).val = c.g.τ.row.bits := by
    rw [cast_usize _ y.g.terms.row.bits.hBounds, hr.fields.2.2.2.2.2.2.2.2.1]
  generalize UScalar.cast .Usize y.g.terms.row.bits = width at ew ⊢
  step as ⟨len, hlen⟩
  refine lengths_bind h replies len (by rw [hlen, hbits]; rfl) (post := fun st r => Gave _ r st) (fun e => ?_) fun sh => ?_
  · simp only [branch_err, bind_tc_ok, residual_err]
    exact (spec_ok _).2 rfl
  simp only [branch_ok, bind_tc_ok]
  rw [w3] at sh
  generalize hR : owned replies.val = R
  unfold session.Session.word_loop0
  refine span_loop stepsSize _ (fun k (z : U64 × alloc.vec.Vec (alloc.vec.Vec U8)) => (∀ j < k, HoldsBits R[j]! (c.g.τ.row.replyBits n.val)) ∧
    z.1.val = ((List.range k).flatMap fun p => upTo n.val (term R c.g.τ.row n.val p)).foldl (· ^^^ ·) 0 ∧
    owned z.2.val = upTo k (told R c.g.τ.row n.val)) _ _ _ _ ⟨by simp, rfl, rfl⟩ ?_ ?_
  · rintro p it it' ⟨w, t⟩ - hp e ⟨e1, e2, e3⟩
    dsimp only at e2 e3
    have hp : p.val < 3 := hp
    have lt : t.val.length = p.val := by rw [← owned_length, e3, upTo_length]
    unfold session.Session.word_loop0.body
    simp only [e, bind_tc_ok]
    refine spec_bind (reply_spec sh p hp) fun v ⟨_, ev⟩ => spec_bind (holds_bits_spec _ _) fun b hb => ?_
    rw [deref_val, ev, hR, hbits] at hb
    split
    · rename_i cb
      have cb : HoldsBits R[p.val]! (c.g.τ.row.replyBits n.val) := by simpa [hb] using cb
      step as ⟨i, hi⟩
      step as ⟨i1, hi1⟩
      refine spec_bind (slice_index _ i1 (by rw [sh.1]; omega)) fun leader hl => ?_
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      refine spec_bind (slice_index _ i3 (by rw [sh.1]; omega)) fun holder hh => ?_
      have : n.val * c.g.τ.row.bits ≤ 64 * 7 := by gcongr
      step as ⟨i4, hi4⟩
      refine spec_bind (umul _ _ (2 * n.val * c.g.τ.row.bits) (by rw [hi4, ew]) (by rw [Nat.mul_assoc]; omega)) fun a ha => ?_
      refine spec_bind (umul _ _ (n.val * c.g.τ.row.bits) (by rw [ew]) (by omega)) fun i5 hi5 => ?_
      refine spec_bind (bits_new_spec i5) fun lacked hlk => ?_
      refine spec_bind (word_inner hr.1 replies n size width p a l64 sh hsize ew hp leader holder (by rw [hl, hi1, hi]) (by rw [hh, hi3, hi2])
        ha w lacked (hi5 ▸ hlk)) ?_
      rintro ⟨w1, lk⟩ ⟨k1, k2⟩
      rw [hR] at k1 k2
      step as ⟨v3, hv3⟩
      step as ⟨t1, ht1⟩
      refine .inl ⟨_, rfl, fun j hj => ?_, ?_, ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with d | rfl
        exacts [e1 j d, cb]
      · rw [List.range_succ, List.flatMap_append, List.foldl_append, ← e2, List.flatMap_singleton]; exact k1
      · rw [ht1, owned_concat, e3, upTo_succ, hv3, deref_val, k2]; rfl
    · rename_i cb
      have cb : ¬ HoldsBits R[p.val]! (c.g.τ.row.replyBits n.val) := by simpa [hb] using cb
      refine (spec_ok _).2 (.inr ⟨_, rfl, ?_⟩)
      rw [need_neg fun k => cb (k _ hp)]; rfl
  · rintro it it' ⟨w, t⟩ e ⟨e1, e2, e3⟩
    unfold session.Session.word_loop0.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [need_pos (p := ∀ p < 3, _) e1]
    exact ⟨e2, e3⟩
omit X in
theorem word_lt (r : List Bytes) (ρ : Row) (n : ℕ) : Session.word r ρ n < 2 ^ n := by
  have (l : List ℕ) (a : ℕ) (ha : a < 2 ^ n) (hl : ∀ z ∈ l, z < 2 ^ n) : l.foldl (· ^^^ ·) a < 2 ^ n := by
    induction l generalizing a with
    | nil => exact ha
    | cons b l ih => exact ih _ (Nat.xor_lt_two_pow ha (hl b (by simp))) fun z hz => hl z (by simp [hz])
  refine this _ _ (by positivity) fun z hz => ?_
  obtain ⟨p, -, hp⟩ := List.mem_flatMap.1 hz
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hp
  exact term_lt r ρ (List.mem_range.1 hk)
omit X in
theorem lowest {w n : ℕ} (h0 : w ≠ 0) (hw : w < 2 ^ n) (hn : n ≤ 64) :
    (List.range 64).findIdx w.testBit = sInf {e | w.testBit e} ∧ sInf {e | w.testBit e} < n := by
  obtain ⟨e, he⟩ := Nat.exists_testBit_of_ne_zero h0
  have m : w.testBit (sInf {e | w.testBit e}) := Nat.sInf_mem (s := {e | w.testBit e}) ⟨e, he⟩
  have lt : sInf {e | w.testBit e} < n := by
    by_contra c
    rw [Nat.testBit_lt_two_pow (hw.trans_le (Nat.pow_le_pow_right (by decide) (not_lt.1 c)))] at m
    cases m
  refine ⟨?_, lt⟩
  rw [List.findIdx_eq (by simp; omega)]
  refine ⟨by simpa using m, fun j hj => ?_⟩
  have := Nat.notMem_of_lt_sInf hj
  simpa using this
theorem scored_spec (hX : Computes φ) (h : IsDesk y c) (hs : IsSession c.g.τ x s) (h3 : c.g.τ.form = .three)
    (replies : Slice (alloc.vec.Vec U8)) : session.Session.scored x y replies ⦃ Goes c (s.scored φ c (owned replies.val)) ⦄ := by
  have := usize_big
  have l64 := hs.stage.2.1
  have l3 : x.digests.val.length = 3 := by rw [← hs.digests.2, ← hs.digests.1, List.length_map]
  unfold session.Session.scored Session.scored
  refine spec_bind (word_spec h hs h3 replies) fun r hr => ?_
  generalize owned replies.val = R at hr ⊢
  have split {α : Type} (a b : Step Unit) (f : Unit → Step α) : (a >>= fun _ => b >>= f) = (a >>= fun _ => b) >>= f := by cases a <;> rfl
  dsimp only
  rw [split]
  rcases hr.cases with ⟨⟨w, t⟩, b, rfl, e, e1, e2⟩ | ⟨a, rfl, e⟩
  swap
  · simp only [e, branch_err, bind_tc_ok, residual_err, step_err]
    exact (spec_ok _).2 ⟨rfl, h⟩
  simp only [e, branch_ok, bind_tc_ok, step_ok]
  dsimp only at e1 e2
  have lt : t.val.length = 3 := by rw [← owned_length, e2, upTo_length]
  have small : ∀ v ∈ t.val, v.val.length ≤ cap := fun v hv => by
    have : bytes v.val ∈ owned t.val := List.mem_map_of_mem hv
    rw [e2] at this
    obtain ⟨p, -, hp⟩ := List.mem_map.1 this
    have : c.g.τ.row.bits * s.stage.length ≤ 7 * 64 := by have := (Row.G_le h.g.terms.row.1).2.2.1; gcongr
    rw [← bytes_length, ← hp, told, pack_length, upTo_length]; unfold cap; omega
  change (if w = 0#u64 then _ else _) ⦃ Goes c (if Session.word R c.g.τ.row s.stage.length = 0 then s.test φ c (upTo 3 (told R c.g.τ.row s.stage.length)) else _) ⦄
  rw [← e2, ← e1]
  by_cases c0 : w.val = 0
  · rw [if_pos (by scalar_tac), if_pos c0]
    exact test_spec hX h hs t (fun _ => lt) small
  · rw [if_neg (by scalar_tac), if_neg c0]
    obtain ⟨k1, k2⟩ := lowest c0 (e1 ▸ word_lt ..) l64
    step as ⟨i, hi⟩
    rw [k1] at hi
    have ei : (UScalar.cast .Usize i).val = sInf {e | w.val.testBit e} := by rw [cast_usize _ i.hBounds, hi]
    simp only [lift, bind_tc_ok]
    generalize UScalar.cast .Usize i = k at ei ⊢
    rw [← ei] at k2 ⊢
    refine spec_bind (Pₘ := fun r => bytes r.val = s.id) (id_spec (x := x) hs) fun nm hnm => ?_
    have e8 : (UScalar.cast .U8 k).val = k.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
    step as ⟨i3, hi3⟩
    refine spec_bind (join_spec _ _ (by simp; omega)) fun v hv => ?_
    have eh : bytes v.val = s.id ++ le 1 (k.val + 1) := by
      rw [hv, bytes_append, Array.val_to_slice, hnm, ← e8, ← hi3, le_one]; simp
    refine spec_bind (asks_spec hX _ true _ _ (fun _ => ⟨by rw [deref_val]; exact lt, l3⟩)
      (by have := congrArg List.length eh; simp [id_length hs] at this; simp [Slice.length, this, cap]) (by rw [deref_val]; exact small)) ?_
    rintro ⟨out, x'⟩ ⟨ho, d, rfl, hd⟩
    simp only [deref_val, eh, if_true, hs.digests.1, e2] at ho hd
    exact (spec_ok _).2 ⟨⟨⟨hs.names, hs.text, hs.plan, rfl, hs.attempts, hs.done, hs.stage, ⟨rfl, fun _ => k2⟩,
      ⟨hd.trans (by rw [ho]; rfl), by simp [Session.ask, hs.digests.2]⟩, hs.taken⟩, ho⟩, h⟩
end Refine.Ogive.Sess
