import Refine.PingoHelped.Statement.Heads
import Refine.PingoHelped.Proof.Own
import Refine.Pingo.Proof.Keys.Deal
import Refine.Pingo.Proof.Store.Sets
/-! # Sets as words -/
noncomputable section
namespace Refine.PingoHelped
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_helped
open pingo (Abort)
open Common (Bytes Dig Fq Pair)
open _root_.Pingo
open Refine.Mldsa (Gives read AllRed Red)
open Refine.Glaze (Flow label cshake stream digest two Runs)
open Refine.Pingo (P take num done need orElse ends many within lex hashed putBits getBits Record image' matrix Words64 Res Left IsRow IsSeeds Counts word Digest slice)
open List (ofFn range)
open Refine.Pingo
open ControlFlow

theorem mem_members {G p : ℕ} : p ∈ members G ↔ p < 64 ∧ G.testBit p := by simp [members]
theorem members_sorted (G : ℕ) : (members G).Pairwise (· < ·) := List.pairwise_lt_range.filter _
theorem members_nodup (G : ℕ) : (members G).Nodup := List.nodup_range.filter _
theorem bit_mem {G : ℕ} (h : G < 2 ^ 64) (p : ℕ) : G.testBit p ↔ p ∈ members G := by
  rw [mem_members]
  refine ⟨fun t => ⟨?_, t⟩, And.right⟩
  by_contra c
  rw [Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))] at t
  cases t
theorem u64_lt (x : U64) : x.val < 2 ^ 64 := by scalar_tac
theorem size_le (G : ℕ) : size G ≤ 64 := (List.length_filter_le ..).trans (by simp)
theorem within_lt {w n : ℕ} : w &&& (2 ^ n - 1) = w ↔ w < 2 ^ n := by
  rw [Nat.and_two_pow_sub_one_eq_mod]
  exact ⟨fun h => h ▸ Nat.mod_lt _ (by positivity), Nat.mod_eq_of_lt⟩
theorem lt_of_bit {w n p : ℕ} (h : w < 2 ^ n) (t : w.testBit p) : p < n := by
  by_contra c
  rw [Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))] at t
  cases t
theorem size_pos {G : ℕ} (h : G < 2 ^ 64) (h0 : G ≠ 0) : 0 < size G := by
  obtain ⟨p, t⟩ := Nat.exists_testBit_of_ne_zero h0
  exact List.length_pos_of_mem ((bit_mem h p).1 t)
theorem size_le_of_lt {G n : ℕ} (h : G < 2 ^ n) : size G ≤ n := by
  have := ((members_nodup G).subperm (l₂ := range n) fun p hp => List.mem_range.2 (lt_of_bit h (mem_members.1 hp).2)).length_le
  rwa [List.length_range] at this
theorem mem_lex_iff {n : ℕ} (hn : n ≤ 64) (c w : ℕ) : w ∈ lex (range n) c ↔ w < 2 ^ n ∧ size w = c := by
  rw [mem_lex]
  constructor
  · rintro ⟨U, hU, rfl⟩
    refine ⟨Nat.lt_pow_two_of_testBit _ fun p hp => ?_, hU ▸ Sto.pop_word hn U⟩
    rw [Bool.eq_false_iff, Ne, Sd.testBit_word']; rintro ⟨u, -, e⟩; have := u.2; omega
  · rintro ⟨h, rfl⟩
    exact ⟨_, (Sto.pop_word hn _).symm.trans (congrArg Sto.pop (Sto.word_bits h)), Sto.word_bits h⟩
theorem length_le_pow {l : List ℕ} {n : ℕ} (hl : l.Nodup) (h : ∀ w ∈ l, w < 2 ^ n) : l.length ≤ 2 ^ n := by
  have := (hl.subperm (l₂ := range (2 ^ n)) fun w hw => List.mem_range.2 (h w hw)).length_le
  rwa [List.length_range] at this
theorem size_eq_card (G : ℕ) : size G = (members G).toFinset.card := (List.toFinset_card_of_nodup (members_nodup G)).symm
theorem members_pow {p : ℕ} (h : p < 64) : members (2 ^ p) = [p] :=
  List.Pairwise.eq_of_mem_iff (members_sorted _) (by simp) fun a => by
    simp only [mem_members, Nat.testBit_two_pow, decide_eq_true_eq, List.mem_singleton]; omega
theorem pair_bit {a b : ℕ} (h : a ≠ b) (p : ℕ) : (2 ^ a + 2 ^ b).testBit p ↔ p = a ∨ p = b := by
  have o {a b : ℕ} (l : b < a) : 2 ^ a + 2 ^ b = 2 ^ a ||| 2 ^ b := by
    simpa using Nat.two_pow_add_eq_or_of_lt (Nat.pow_lt_pow_right (by norm_num) l) 1
  rcases Nat.lt_or_gt_of_ne h with l | l
  · rw [Nat.add_comm, o l]; simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq]; omega
  · rw [o l]; simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq]; omega

theorem size_spec (x : U64) : rows.size x ⦃ r => r.val = size x.val ⦄ := by
  have := size_le x.val
  unfold rows.size
  step with Sto.count_spec x as ⟨i, hi⟩
  have e : Sto.pop x.val = size x.val := rfl
  rw [UScalar.cast_val_eq, hi, e]
  exact Nat.mod_eq_of_lt (by scalar_tac)
theorem tail_spec (x : U64) : rows.tail x ⦃ r => members r.val = (members x.val).tail ⦄ := by
  unfold rows.tail
  simp only [lift, bind_tc_ok, spec_ok]
  have : (x &&& core.num.U64.wrapping_sub x 1#u64).val = x.val &&& (x.val - 1) := by
    rw [UScalar.val_and]
    by_cases z : x.val = 0
    · simp [z]
    · congr 1
      have := u64_lt x
      simp only [core.num.U64.wrapping_sub, UScalar.wrapping_sub_val_eq, UScalar.size, UScalarTy.numBits]
      simp only [UScalar.ofNatCore_val_eq]
      omega
  rw [this, members, members, ← Kg.filter_tail]
  exact List.filter_congr fun p _ => Kg.clear_bit p x.val
theorem xor_val (x y : U64) : (x ^^^ y).val = x.val ^^^ y.val := by simp
theorem least_spec (x : U64) (h : members x.val ≠ []) : rows.least x ⦃ r => r.val = 2 ^ (members x.val)[0]! ⦄ := by
  unfold rows.least
  step with tail_spec x as ⟨t, ht⟩
  obtain ⟨a, l, e⟩ := List.exists_cons_of_ne_nil h
  have nd := members_nodup x.val
  rw [e] at ht nd ⊢
  refine Nat.eq_of_testBit_eq fun p => ?_
  have b1 := bit_mem (u64_lt x) p
  have b2 := bit_mem (u64_lt t) p
  rw [e] at b1
  rw [ht] at b2
  rw [xor_val, Nat.testBit_xor, Nat.testBit_two_pow, Bool.eq_iff_iff]
  simp only [List.tail_cons, List.mem_cons, List.getElem!_cons_zero, decide_eq_true_eq] at b1 b2 ⊢
  have n := (List.nodup_cons.1 nd).1
  by_cases c : a = p
  · subst c
    rw [b1.2 (.inl rfl), Bool.eq_false_iff.2 fun q => n (b2.1 q)]; simp
  · have : x.val.testBit p = t.val.testBit p := by rw [Bool.eq_iff_iff, b1, b2]; exact or_iff_right fun q => c q.symm
    rw [this]; simp [c]
theorem member_spec (x : U64) (k : Usize) (h : k.val < size x.val) : rows.member x k ⦃ r => r.val = (members x.val)[k.val]! ⦄ := by
  unfold rows.member
  have inner : rows.member_loop ⟨0#usize, k⟩ x ⦃ y => members y.val = (members x.val).drop k.val ⦄ := by
    unfold rows.member_loop
    refine index_loop _ (fun n (y : U64) => members y.val = (members x.val).drop n) _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro i it it' y hi e q
      simp only [rows.member_loop.body, e, bind_tc_ok, uncurry_apply_pair]
      step with tail_spec y as ⟨z, hz⟩
      exact ⟨_, rfl, by rw [hz, q, List.tail_drop]⟩
    · rintro it it' y e q
      simpa only [rows.member_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok, done.injEq, exists_eq_left'] using q
  step with inner as ⟨y, hy⟩
  step as ⟨t, ht⟩
  rw [List.drop_eq_getElem_cons h] at hy
  have e := Kg.find_head _ _ _ _ hy
  have lt : (members x.val)[k.val]'h < 64 := (mem_members.1 (List.getElem_mem h)).1
  rw [UScalar.cast_val_eq, ht, e, getElem!_pos (members x.val) k.val h]
  exact Nat.mod_eq_of_lt (by scalar_tac)
/-- No member of a lies outside b. -/
theorem clear_iff (a b : U64) : a &&& ~~~b = 0#u64 ↔ a.val &&& b.val = a.val := by
  have u (p q : U64) : p = q ↔ p.bv = q.bv := ⟨congrArg _, fun e => by cases p; cases q; cases e; rfl⟩
  rw [u, ← UScalar.val_and, ← UScalar.eq_equiv, u]
  show a.bv &&& ~~~b.bv = 0#64 ↔ a.bv &&& b.bv = a.bv
  constructor <;> intro h <;> ext i hi <;> have := congrArg (·.getLsbD i) h <;> simp at this ⊢
  · cases q : a.bv[i] <;> simp_all
  · cases q : a.bv[i] <;> simp_all
theorem not_bit (b : U64) (p : ℕ) (hp : p < 64) : (~~~b).val.testBit p = !b.val.testBit p := by
  show (~~~b.bv).toNat.testBit p = !b.bv.toNat.testBit p
  rw [BitVec.testBit_toNat, BitVec.testBit_toNat, BitVec.getLsbD_not]; simp [hp]

end Refine.PingoHelped
