import Refine.Rime87.Proof.Base
import Refine.Rime87.Proof.Lists
import Refine.Rime87.Proof.PackMath
import Rust.Rime.Funs.Sets
/-! # sets.rs -/
namespace Rime.Mldsa87.MaskedForm.Tie
variable [Form]
set_option linter.unusedSectionVars false
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Finset Common Rust rime Rime.Mldsa87.Encoding

/-- The number of set bits of m below place k. -/
def ones (m k : ℕ) : ℕ := ((List.range k).filter m.testBit).length
theorem ones_succ (m k : ℕ) : ones m (k + 1) = ones m k + (m.testBit k).toNat := by
  simp only [ones, List.range_succ, List.filter_append, List.length_append]
  cases h : m.testBit k <;> simp [h]
theorem ones_le (m k : ℕ) : ones m k ≤ k := (List.length_filter_le ..).trans (by simp)
theorem ones_card (m k : ℕ) : ones m k = #(bitsOf k m) := by
  rw [ones, ← List.toFinset_card_of_nodup (List.nodup_range.filter _), ← card_map Fin.valEmbedding]
  congr 1; ext j
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range, mem_map, mem_bitsOf, Fin.valEmbedding_apply]
  exact ⟨fun ⟨a, b⟩ => ⟨⟨j, a⟩, b, rfl⟩, fun ⟨a, b, c⟩ => c ▸ ⟨a.2, b⟩⟩
theorem ones_high {m n : ℕ} (h : m < 2 ^ n) {k : ℕ} (hk : n ≤ k) : ones m k = ones m n := by
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih => rw [ones_succ, ih, high_bit h (by omega)]; rfl
theorem lt_of_ones {m n k : ℕ} (hm : m < 2 ^ k) (h : ones m k = ones m n) : m < 2 ^ n := by
  refine Nat.lt_pow_two_of_testBit _ fun i hi => ?_
  by_contra c
  have hik : i < k := by by_contra c'; exact c (by simp [high_bit hm c'])
  have mono : ∀ a b, a ≤ b → ones m a ≤ ones m b := fun a b hab => by
    induction b, hab using Nat.le_induction with
    | base => rfl
    | succ b _ ih => rw [ones_succ]; omega
  have h1 := mono n i hi
  have h2 := mono (i + 1) k hik
  rw [ones_succ, Bool.eq_false_iff.not.1 c |> not_not.1] at h2
  simp at h2; omega
theorem ones_rank {n : ℕ} (S : Finset (Fin n)) (i : Fin n) : ones (setNo S) i = rank S i := by
  rw [ones_card, rank, ← card_map Fin.valEmbedding, ← card_map Fin.valEmbedding]
  congr 1; ext j
  simp only [mem_map, mem_bitsOf, testBit_setNo, mem_filter, Fin.valEmbedding_apply]
  exact ⟨fun ⟨a, ⟨b, c⟩, d⟩ => ⟨_, ⟨c, a.2⟩, d⟩, fun ⟨a, ⟨b, c⟩, d⟩ => ⟨⟨a, c⟩, ⟨a.2, b⟩, d⟩⟩
theorem ones_setNo {n k : ℕ} (S : Finset (Fin n)) (h : n ≤ k) : ones (setNo S) k = #S := by
  rw [ones_high (setNo_lt S) h, ones_card, bitsOf_setNo]
theorem u16_lt (s : U16) : s.val < 2 ^ 16 := by scalar_tac

@[step] theorem has_spec (s i : U16) : sets.has s i ⦃ r => r = (decide (1 ≤ i.val) && s.val.testBit (i.val - 1)) ⦄ := by
  unfold sets.has
  split_ifs with h h'
  · have h0 : 1 ≤ i.val := by scalar_tac
    step as ⟨a, ha⟩
    step as ⟨b, hb, _⟩
    simp only [lift, bind_tc_ok, spec_ok, decide_eq_true h0, Bool.true_and]
    rw [Bool.eq_iff_iff, decide_eq_true_iff, UScalar.eq_equiv, UScalar.val_and, hb, ha, Nat.testBit, Nat.and_comm]
    have : (1#u16).val &&& s.val >>> (i.val - 1) ≤ 1 := Nat.and_le_left
    simp only [bne_iff_ne, ne_eq, show (1#u16).val = 1 from rfl] at this ⊢
    omega
  · exact (spec_ok _).2 (by rw [high_bit (u16_lt s) (by scalar_tac), Bool.and_false])
  · exact (spec_ok _).2 (by rw [decide_eq_false (by scalar_tac), Bool.false_and])
@[step] theorem place_spec (s i : U16) : sets.place s i ⦃ r => r.val = ones s.val (i.val - 1) ⦄ := by
  have hu := usize_big
  unfold sets.place sets.place_loop
  refine span_loop steps16 _ (fun k (c : Usize) => c.val = ones s.val (k - 1)) _ _ _ _ rfl ?_ ?_
  · intro j it it' c h1 hj e h
    unfold sets.place_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨b, hb⟩
    have h1 : 1 ≤ j.val := h1
    have e1 : ones s.val (j.val + 1 - 1) = ones s.val (j.val - 1) + b.toNat := by
      rw [hb, decide_eq_true h1, Bool.true_and, ← ones_succ]; congr 1; omega
    have := ones_le s.val (j.val - 1)
    split_ifs with c
    · step as ⟨d, hd⟩
      exact .inl ⟨_, rfl, by rw [e1, c, hd, h]; rfl⟩
    · exact (spec_ok _).2 (.inl ⟨_, rfl, by rw [e1, Bool.eq_false_iff.2 c, h]; rfl⟩)
  · intro it it' c e h
    unfold sets.place_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h.trans (by congr 1; simp; omega)⟩
@[step] theorem size_spec (s : U16) : sets.size s ⦃ r => r.val = ones s.val 16 ⦄ := by
  unfold sets.size
  step as ⟨i, hi⟩
  have := ones_le s.val 16
  rw [UScalar.cast_val_eq, hi]
  exact Nat.mod_eq_of_lt (by simp; omega)
@[step] theorem members_spec (s : U16) :
    sets.members s ⦃ r => nats r.val = ((List.range 16).filter s.val.testBit).map (· + 1) ⦄ := by
  have hu := usize_big
  unfold sets.members sets.members_loop
  refine span_loop steps16 _ (fun k (c : alloc.vec.Vec U16) => nats c.val = ((List.range (k - 1)).filter s.val.testBit).map (· + 1))
    _ _ _ _ rfl ?_ ?_
  · intro j it it' c h1 hj e h
    unfold sets.members_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨b, hb⟩
    have h1 : 1 ≤ j.val := h1
    rw [decide_eq_true h1, Bool.true_and] at hb
    have e1 : List.range (j.val + 1 - 1) = List.range (j.val - 1) ++ [j.val - 1] := by
      rw [← List.range_succ]; congr 1; omega
    have hl : c.val.length ≤ j.val := by
      have := congrArg List.length h
      have := ones_le s.val (j.val - 1)
      simp [ones] at *; omega
    split_ifs with c
    · step as ⟨d, hd⟩
      refine .inl ⟨_, rfl, ?_⟩
      rw [e1, List.filter_append, hd, nats_append, h, List.map_append, List.filter_cons_of_pos (hb ▸ c)]
      simp [nats]; omega
    · refine (spec_ok _).2 (.inl ⟨_, rfl, ?_⟩)
      rw [e1, List.filter_append, h, List.filter_cons_of_neg (hb ▸ c)]; simp
  · intro it it' c e h
    unfold sets.members_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
@[step] theorem sets_spec (n count : U16) (hn : n.val ≤ 16) :
    sets.sets n count ⦃ r => nats r.val = (List.range (2 ^ n.val)).filter fun m => #(bitsOf n.val m) = count.val ⦄ := by
  have hu := usize_big
  have hp : 2 ^ n.val ≤ 2 ^ 16 := Nat.pow_le_pow_right (by norm_num) hn
  unfold sets.sets sets.sets_loop
  step as ⟨top, ht⟩
  replace ht : top.val = 2 ^ n.val := by
    rw [ht, Nat.shiftLeft_eq, one_mul]
    exact Nat.mod_eq_of_lt (by simp [U32.size, U32.numBits]; omega)
  refine span_loop steps32 _ (fun k (c : alloc.vec.Vec U16) => nats c.val = (List.range k).filter fun m => #(bitsOf n.val m) = count.val)
    _ _ _ _ rfl ?_ ?_
  · intro j it it' c _ hj e h
    unfold sets.sets_loop.body
    simp only [e, bind_tc_ok, lift]
    have hc : (UScalar.cast .U16 j).val = j.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
    step as ⟨b, hb⟩
    rw [hc, ones_high (n := n.val) (by omega) hn, ones_card] at hb
    have hl : c.val.length ≤ j.val := by
      have := congrArg List.length h
      have := List.length_filter_le (fun m => decide (#(bitsOf n.val m) = count.val)) (List.range j.val)
      simp at *; omega
    split_ifs with c
    · step as ⟨d, hd⟩
      refine .inl ⟨_, rfl, ?_⟩
      rw [List.range_succ, List.filter_append, hd, nats_append, h, List.filter_cons_of_pos (by rw [← hb, c]; simp)]
      simp [nats, hc]
    · refine (spec_ok _).2 (.inl ⟨_, rfl, ?_⟩)
      rw [List.range_succ, List.filter_append, h, List.filter_cons_of_neg (by rw [← hb]; simpa [UScalar.eq_equiv] using c)]; simp
  · intro it it' c e h
    unfold sets.sets_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [h, ← ht]; simp⟩
/-- The least party outside c, which is 17 if c holds all sixteen. -/
@[step] theorem dealer_spec (c : U16) :
    sets.dealer c ⦃ r => 1 ≤ r.val ∧ r.val ≤ 17 ∧ ¬ c.val.testBit (r.val - 1) ∧ ∀ k < r.val - 1, c.val.testBit k ⦄ := by
  unfold sets.dealer sets.dealer_loop
  refine loop.spec_decr_nat (fun i => 17 - i.val) (fun i => 1 ≤ i.val ∧ i.val ≤ 17 ∧ ∀ k < i.val - 1, c.val.testBit k) _ _ _ ?_
    ⟨by simp, by simp, by simp⟩
  rintro i ⟨h1, h2, h3⟩
  unfold sets.dealer_loop.body
  step as ⟨b, hb⟩
  rw [decide_eq_true h1, Bool.true_and] at hb
  split_ifs with e
  · have : i.val - 1 < 16 := by by_contra z; rw [hb, high_bit (u16_lt c) z] at e; cases e
    step as ⟨j, hj⟩
    refine ⟨by omega, by omega, fun k hk => ?_, by omega⟩
    by_cases z : k = i.val - 1
    exacts [z ▸ hb ▸ e, h3 k (by omega)]
  · exact (spec_ok _).2 ⟨h1, h2, hb ▸ e, h3⟩
/-- A loop that keeps the items of a list that pass a test. -/
theorem keep_loop {T : Type} [Inhabited T] (l : List T) (p : T → Bool) (n : Usize) (hn : n.val = l.length)
    (body : Span × alloc.vec.Vec T → Result (ControlFlow (Span × alloc.vec.Vec T) (alloc.vec.Vec T)))
    (hs : ∀ (i : Usize) it it' x, i.val < l.length → nextOf it = ok (some i, it') → x.val.length ≤ i.val →
      body (it, x) ⦃ r => ∃ y, r = cont (it', y) ∧ y.val = x.val ++ [l[i.val]!].filter p ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = done x ⦄) :
    loop body (⟨0#usize, n⟩, alloc.vec.Vec.new T) ⦃ r => r.val = l.filter p ⦄ := by
  refine index_loop body (fun k x => x.val = (l.take k).filter p) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' x hi e h
    refine spec_mono (hs i it it' x (by omega) e (by rw [h]; exact (List.length_filter_le ..).trans (by simp))) ?_
    rintro _ ⟨y, rfl, hy⟩
    exact ⟨_, rfl, by rw [hy, h, List.take_add_one, List.filter_append, List.getElem?_eq_getElem (by omega), getElem!_pos]; rfl⟩
  · intro it it' x e h
    exact spec_mono (hd it it' x e) fun _ e => ⟨x, e, by rw [h, hn, List.take_length]⟩
@[step] theorem without_spec (l : Slice U16) (j : U16) :
    sets.without l j ⦃ r => r.val = l.val.filter fun s => !(decide (1 ≤ j.val) && s.val.testBit (j.val - 1)) ⦄ := by
  unfold sets.without sets.without_loop
  refine keep_loop l.val _ _ (by simp) _ ?_ ?_
  · intro i it it' x hi e hx
    unfold sets.without_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (slice_index l i hi) fun a ha => ?_
    step as ⟨b, hb⟩
    split_ifs with c
    · exact (spec_ok _).2 ⟨_, rfl, by rw [List.filter_cons_of_neg (by rw [← ha, ← hb, c]; simp)]; simp⟩
    · refine spec_bind (slice_index l i hi) fun a' ha' => ?_
      step as ⟨y, hy⟩
      exact ⟨_, rfl, by rw [hy, List.filter_cons_of_pos (by rw [← ha, ← hb]; simpa using c), ha']; simp⟩
  · intro it it' x e
    unfold sets.without_loop.body
    simp [e]
theorem nats_get {ty : UScalarTy} (l : List (UScalar ty)) (j : ℕ) : (nats l)[j]! = (l[j]!).val := by
  simp only [nats, List.getElem!_eq_getElem?_getD, List.getElem?_map]
  cases l[j]? <;> simp
theorem find_loop (l : List ℕ) (c : ℕ) (body : Usize → Result (ControlFlow Usize Usize))
    (hb : ∀ a : Usize, body a ⦃ r => if a.val < l.length ∧ l[a.val]! ≠ c then ∃ b, r = cont b ∧ b.val = a.val + 1 else r = done a ⦄) :
    loop body 0#usize ⦃ r => r.val = l.idxOf c ⦄ := by
  refine loop.spec_decr_nat (fun a => l.length - a.val) (fun a => a.val ≤ l.length ∧ ∀ k < a.val, l[k]! ≠ c) _ _ _ ?_ ⟨by simp, by simp⟩
  rintro a ⟨h1, h2⟩
  refine spec_mono (hb a) fun r hr => ?_
  split_ifs at hr with z
  · obtain ⟨b, rfl, e⟩ := hr
    refine ⟨⟨by omega, fun k hk => ?_⟩, by omega⟩
    by_cases y : k = a.val
    exacts [y ▸ z.2, h2 k (by omega)]
  · subst hr
    show a.val = _
    rcases h1.lt_or_eq with h | h
    · refine ((List.findIdx_eq h).2 ⟨?_, fun k hk => ?_⟩).symm
      · rw [← getElem!_pos l _ h, beq_iff_eq]; by_contra y; exact z ⟨h, y⟩
      · rw [← getElem!_pos l k (by omega)]; simpa using h2 k hk
    · rw [h, List.idxOf_eq_length fun y => ?_]
      obtain ⟨k, hk, rfl⟩ := mem_get y
      exact h2 k (by omega) rfl
@[step] theorem index_spec (l : Slice U16) (c : U16) : sets.index l c ⦃ r => r.val = (nats l.val).idxOf c.val ⦄ := by
  unfold sets.index sets.index_loop
  refine find_loop (nats l.val) c.val _ fun a => ?_
  unfold sets.index_loop.body
  dsimp only
  by_cases h : a.val < l.val.length
  · rw [if_pos (by scalar_tac)]
    refine spec_bind (slice_index l a h) fun x hx => ?_
    have hx' : (nats l.val)[a.val]! = x.val := by rw [nats_get, hx]
    by_cases e : x = c
    · rw [if_neg (by simp [e]), spec_ok, if_neg (by simp [hx', e])]
    · rw [if_pos (by simpa using e)]
      step as ⟨b, hb⟩
      rw [if_pos ⟨by simpa using h, by rw [hx']; exact fun z => e (UScalar.eq_of_val_eq z)⟩]; exact ⟨_, rfl, hb⟩
  · rw [if_neg (by scalar_tac), spec_ok, if_neg (by simp [h])]
section Model
variable {n : ℕ} {S : Finset (Fin n)} {i j : Fin n} {s p q : U16} {G : Setting}
theorem IsSet.bit (hs : IsSet s S) (hp : IsParty p i) : (decide (1 ≤ p.val) && s.val.testBit (p.val - 1)) = decide (i ∈ S) := by
  rw [hp, hs, Bool.eq_iff_iff]; simp [testBit_setNo]
theorem has_model (hs : IsSet s S) (hp : IsParty p i) : sets.has s p ⦃ r => r = decide (i ∈ S) ⦄ :=
  spec_mono (has_spec s p) fun _ h => h.trans (hs.bit hp)
theorem place_model (hs : IsSet s S) (hp : IsParty p i) : sets.place s p ⦃ r => r.val = rank S i ⦄ :=
  spec_mono (place_spec s p) fun _ h => by rw [h, hs, hp, Nat.add_sub_cancel, ones_rank]
theorem size_model (hn : n ≤ 16) (hs : IsSet s S) : sets.size s ⦃ r => r.val = #S ⦄ :=
  spec_mono (size_spec s) fun _ h => by rw [h, hs, ones_setNo S hn]
theorem members_nums (hn : n ≤ 16) (S : Finset (Fin n)) :
    ((List.range 16).filter (setNo S).testBit).map (· + 1) = (listOf S).map (·.val + 1) :=
  sorted_ext (List.pairwise_map.2 ((List.pairwise_lt_range.filter _).imp fun h => by simpa using h))
    (List.pairwise_map.2 ((listOf_sorted S).imp fun h => by simpa using h)) fun x => by
    simp only [List.mem_map, List.mem_filter, List.mem_range, testBit_setNo, mem_listOf]
    exact ⟨fun ⟨a, ⟨_, b, c⟩, d⟩ => ⟨_, c, d⟩, fun ⟨a, b, d⟩ => ⟨a, ⟨by omega, a.2, b⟩, d⟩⟩
theorem members_model (hn : n ≤ 16) (hs : IsSet s S) : sets.members s ⦃ r => AreParties r.val (listOf S) ⦄ :=
  spec_mono (members_spec s) fun _ h => by rw [AreParties, h, hs, members_nums hn]
theorem others_in_model (hn : n ≤ 16) (hs : IsSet s S) (hp : IsParty p i) :
    sets.others_in s p ⦃ r => AreParties r.val (listOf (S.erase i)) ⦄ := by
  have := i.2
  have hp' : p.val = i.val + 1 := hp
  unfold sets.others_in
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  simp only [lift, bind_tc_ok]
  refine members_model hn (Nat.eq_of_testBit_eq fun k => ?_)
  have e : b.val = 2 ^ i.val := by
    rw [hb, Nat.shiftLeft_eq, one_mul, ha, hp', Nat.add_sub_cancel]
    exact Nat.mod_eq_of_lt ((Nat.pow_lt_pow_right (by norm_num) (by omega : i.val < 16)).trans_eq (by simp [U16.size, U16.numBits]))
  have e' : (~~~ b).val = 2 ^ 16 - (2 ^ i.val + 1) := by
    rw [← e]; show (~~~ b.bv).toNat = _; rw [BitVec.toNat_not]; show 2 ^ 16 - 1 - b.val = _; omega
  rw [UScalar.val_and, Nat.testBit_and, e', Nat.testBit_two_pow_sub_succ (Nat.pow_lt_pow_right (by norm_num) (by omega)), hs,
    Nat.testBit_two_pow, Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, testBit_setNo, mem_erase, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not, ne_eq, Fin.ext_iff]
  exact ⟨fun ⟨⟨a, b⟩, _, c⟩ => ⟨a, fun e => c e.symm, b⟩, fun ⟨a, b, c⟩ => ⟨⟨a, c⟩, by omega, fun e => b e.symm⟩⟩
/-- The word names a set of t parties among the first n, which holds party i. -/
@[step] theorem quorum_spec (t m s p : U16) (hm : m.val ≤ 16) : sets.quorum t m s p ⦃ r => r = true ↔
    s.val < 2 ^ m.val ∧ #(bitsOf m.val s.val) = t.val ∧ 1 ≤ p.val ∧ s.val.testBit (p.val - 1) ⦄ := by
  unfold sets.quorum
  step as ⟨a, ha⟩
  split_ifs with h
  · step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    simp only [lift, bind_tc_ok]
    rw [hb, Nat.add_sub_cancel] at hc
    have h' : a.val = t.val := by rw [h]
    split_ifs with h2
    · have h2' : c.val = t.val := by rw [h2]; simp
      step as ⟨r, hr⟩
      rw [hr, Bool.and_eq_true, decide_eq_true_iff, ← ones_card, ← hc]
      exact ⟨fun z => ⟨lt_of_ones (u16_lt s) (by omega), h2', z⟩, fun z => z.2.2⟩
    · refine (spec_ok _).2 ⟨by simp, fun z => absurd (UScalar.eq_of_val_eq ?_) h2⟩
      rw [hc, ones_card, z.2.1]; simp
  · refine (spec_ok _).2 ⟨by simp, fun z => absurd (UScalar.eq_of_val_eq ?_) h⟩
    rw [ha, ones_high z.1 hm, ones_card, z.2.1]
theorem quorum_model {t m : U16} (hm : m.val = n) (hn : n ≤ 16) (hp : IsParty p i) :
    sets.quorum t m s p ⦃ r => r = true ↔ ∃ S : Finset (Fin n), IsSet s S ∧ #S = t.val ∧ i ∈ S ⦄ := by
  subst hm
  refine spec_mono (quorum_spec t m s p hn) fun r h => h.trans ?_
  rw [hp, Nat.add_sub_cancel]
  exact ⟨fun ⟨a, b, _, c⟩ => ⟨_, (setNo_bitsOf a).symm, b, (mem_bitsOf ..).2 c⟩,
    fun ⟨S, a, b, c⟩ => by rw [a, bitsOf_setNo]; exact ⟨setNo_lt S, b, by omega, (testBit_setNo ..).2 ⟨_, c⟩⟩⟩
/-- The words name the sets of a list of piece sets. -/
abbrev ArePieces (l : List U16) (x : List (PieceSet G)) : Prop := AreSets l (x.map (·.1))
theorem ArePieces.length {l : List U16} {x : List (PieceSet G)} (h : ArePieces l x) : l.length = x.length := by
  simpa using congrArg List.length h
theorem ArePieces.get {l : List U16} {x : List (PieceSet G)} (h : ArePieces l x) {k : ℕ} (hk : k < x.length) : IsSet l[k]! x[k].1 := by
  rw [IsSet, ← nats_get, h, getElem!_pos _ k (by simpa using hk)]; simp
theorem ArePieces.filter {l : List U16} {x : List (PieceSet G)} (h : ArePieces l x) (f : U16 → Bool) (g : PieceSet G → Bool)
    (e : ∀ s C, IsSet s C.1 → f s = g C) : ArePieces (l.filter f) (x.filter g) := by
  induction x generalizing l with
  | nil => cases l with | nil => rfl | cons => cases h
  | cons C x ih => cases l with
    | nil => cases h
    | cons a l =>
      obtain ⟨h1, h2⟩ := List.cons.inj h
      rw [List.filter_cons, List.filter_cons, e a C h1]
      split
      exacts [congrArg₂ List.cons h1 (ih h2), ih h2]
theorem ArePieces.idxOf {l : List U16} {x : List (PieceSet G)} (h : ArePieces l x) {C : PieceSet G} (hs : IsSet s C.1) :
    (nats l).idxOf s.val = x.idxOf C := by
  rw [h, hs, List.map_map]
  clear h
  induction x with
  | nil => rfl
  | cons D x ih =>
    rw [List.map_cons, List.idxOf_cons, List.idxOf_cons, ih]
    refine if_congr ?_ rfl rfl
    rw [beq_iff_eq, beq_iff_eq]; exact ⟨fun e => Subtype.ext (setNo_injective e), fun e => by rw [e]; rfl⟩
variable (G) {t m : U16}
theorem pieces_model (ht : t.val = G.t) (hm : m.val = G.n) (h1 : 1 ≤ G.t) (hn : G.n ≤ 16) :
    sets.pieces t m ⦃ r => ArePieces r.val (pieceSets G) ⦄ := by
  unfold sets.pieces
  step as ⟨a, ha⟩
  refine spec_mono (sets_spec m a (by omega)) fun r h => ?_
  rw [ArePieces, AreSets, h, List.map_map, ha, ht, hm]
  exact pieceSets_nums.symm
variable {G}
theorem dealer_model {C : PieceSet G} {j : Party G} (hs : IsSet s C.1) (hj : dealer C = some j) : sets.dealer s ⦃ r => IsParty r j ⦄ := by
  refine spec_mono (dealer_spec s) fun r ⟨h1, _, h3, h4⟩ => ?_
  obtain ⟨a, b⟩ := (dealer_iff ..).1 hj
  rw [hs] at h3 h4
  simp only [testBit_setNo] at h3 h4
  rcases lt_trichotomy (r.val - 1) j.val with c | c | c
  · exact absurd ⟨_, b ⟨_, by omega⟩ c⟩ h3
  · show r.val = _; omega
  · exact absurd (h4 _ c).2 a
theorem without_model {l : Slice U16} {x : List (PieceSet G)} {j : Party G} (h : ArePieces l.val x) (hq : IsParty q j) :
    sets.without l q ⦃ r => ArePieces r.val (x.filter (j ∉ ·.1)) ⦄ :=
  spec_mono (without_spec l q) fun _ e => e ▸ h.filter _ _ fun _ _ hs => by rw [hs.bit hq]; simp
variable (G)
theorem dealt_model {i : Party G} (ht : t.val = G.t) (hm : m.val = G.n) (h1 : 1 ≤ G.t) (h2 : G.t ≤ G.n) (hn : G.n ≤ 16) (hp : IsParty p i) :
    sets.dealt t m p ⦃ r => ArePieces r.val (dealtBy i) ⦄ := by
  unfold sets.dealt sets.dealt_loop
  refine spec_bind (pieces_model G ht hm h1 hn) fun all hall => ?_
  classical
  let f : U16 → Bool := fun s => ∃ C : PieceSet G, IsSet s C.1 ∧ dealer C = some i
  have hf : ∀ s (C : PieceSet G), IsSet s C.1 → f s = decide (dealer C = some i) := fun s C hs =>
    decide_eq_decide.2 ⟨fun ⟨D, a, b⟩ => by rwa [← Subtype.ext (setNo_injective (a.symm.trans hs))], fun b => ⟨C, hs, b⟩⟩
  refine spec_mono (keep_loop all.val f _ (by simp) _ ?_ ?_) fun r e => e ▸ hall.filter _ _ hf
  · intro k it it' x hk e hx
    unfold sets.dealt_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (vec_index all k hk) fun a ha => ?_
    have hk' : k.val < (pieceSets G).length := hall.length ▸ hk
    have hs := hall.get hk'
    obtain ⟨j, hj⟩ := dealer_some h1 h2 (pieceSets G)[k.val]
    refine spec_bind (dealer_model (ha ▸ hs) hj) fun d hd => ?_
    have : d = p ↔ j = i := by rw [UScalar.eq_equiv, hd, hp, Fin.ext_iff]; omega
    split_ifs with c
    · refine spec_bind (vec_index all k hk) fun a' ha' => ?_
      step as ⟨y, hy⟩
      exact ⟨_, rfl, by rw [hy, List.filter_cons_of_pos (by rw [hf _ _ hs, hj, this.1 c]; simp), ha']; simp⟩
    · exact (spec_ok _).2 ⟨_, rfl, by rw [List.filter_cons_of_neg (by rw [hf _ _ hs, hj]; simpa using mt this.2 c)]; simp⟩
  · intro it it' x e
    unfold sets.dealt_loop.body
    simp [e]
theorem held_model {i : Party G} (ht : t.val = G.t) (hm : m.val = G.n) (h1 : 1 ≤ G.t) (hn : G.n ≤ 16) (hp : IsParty p i) :
    sets.held t m p ⦃ r => ArePieces r.val (held i) ⦄ := by
  unfold sets.held
  exact spec_bind (pieces_model G ht hm h1 hn) fun all hall => without_model (by simpa using hall) hp
theorem sent_model {i j : Party G} (ht : t.val = G.t) (hm : m.val = G.n) (h1 : 1 ≤ G.t) (h2 : G.t ≤ G.n) (hn : G.n ≤ 16)
    (hp : IsParty p i) (hq : IsParty q j) : sets.sent t m p q ⦃ r => ArePieces r.val (sent i j) ⦄ := by
  unfold sets.sent
  exact spec_bind (dealt_model G ht hm h1 h2 hn hp) fun all hall => without_model (by simpa using hall) hq
/-- The list of all sets of count parties: each entry names such a set, and each such set is named. -/
theorem sets_model {count : U16} (hm : m.val = n) (hn : n ≤ 16) : sets.sets m count ⦃ r => r.val.length ≤ 2 ^ n ∧
    (∀ s ∈ r.val, ∃ S : Finset (Fin n), IsSet s S ∧ #S = count.val) ∧ ∀ S : Finset (Fin n), #S = count.val → ∃ s ∈ r.val, IsSet s S ⦄ := by
  subst hm
  refine spec_mono (sets_spec m count hn) fun r h => ⟨?_, fun s hs => ?_, fun S hS => ?_⟩
  · rw [← nats_length, h]; exact (List.length_filter_le ..).trans (by simp)
  · have : s.val ∈ nats r.val := List.mem_map_of_mem hs
    rw [h, List.mem_filter, List.mem_range, decide_eq_true_iff] at this
    exact ⟨_, (setNo_bitsOf this.1).symm, this.2⟩
  · have : setNo S ∈ nats r.val := by rw [h]; simpa using ⟨setNo_lt S, hS⟩
    obtain ⟨s, a, b⟩ := List.mem_map.1 this
    exact ⟨s, a, b⟩
end Model
end Rime.Mldsa87.MaskedForm.Tie
