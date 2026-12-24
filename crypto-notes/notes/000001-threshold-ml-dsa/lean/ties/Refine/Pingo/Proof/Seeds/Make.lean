import Pingo.Seeds.Main
import Refine.Pingo.Proof.Seeds.Model
import Refine.Pingo.Proof.Seeds.Points
/-! # The sets, their groups and the weights of interpolation -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
namespace Sd
open Finset

theorem testBit_word' {n : ℕ} (U : Finset (Fin n)) (p : ℕ) : (word U).testBit p = true ↔ ∃ u ∈ U, u.val = p := by
  have := Finset.toFinset_bitIndices_sum_two_pow (U.map Fin.valEmbedding)
  rw [sum_map] at this
  rw [← Nat.mem_bitIndices, ← List.mem_toFinset, word]
  simp only [Fin.valEmbedding_apply] at this
  rw [this]; simp
theorem word_lt {n : ℕ} (U : Finset (Fin n)) : word U < 2 ^ n := Nat.lt_pow_two_of_testBit _ fun i hi => by
  rw [Bool.eq_false_iff, ne_eq, testBit_word']; rintro ⟨u, -, rfl⟩; exact absurd u.2 (by omega)
theorem word_inj {n : ℕ} {U V : Finset (Fin n)} (h : word U = word V) : U = V := by
  ext p; rw [← testBit_word, h, testBit_word]
/-- The count of set bits. -/
def ones (u : ℕ) : ℕ := ((List.range 32).filter u.testBit).length
theorem ones_word {n : ℕ} (hn : n ≤ 32) (U : Finset (Fin n)) : ones (word U) = #U := by
  rw [ones, ← List.toFinset_card_of_nodup (List.nodup_range.filter _), ← card_map Fin.valEmbedding]
  congr 1; ext p
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range, testBit_word', mem_map, Fin.valEmbedding_apply]
  exact ⟨fun h => h.2, fun ⟨u, hu, e⟩ => ⟨by have := u.2; omega, u, hu, e⟩⟩
theorem exists_word {n u : ℕ} (h : u < 2 ^ n) : ∃ U : Finset (Fin n), word U = u := by
  refine ⟨univ.filter fun p => u.testBit p.val, Nat.eq_of_testBit_eq fun i => Bool.eq_iff_iff.2 ?_⟩
  rw [testBit_word']
  refine ⟨fun ⟨p, hp, e⟩ => e ▸ (mem_filter.1 hp).2, fun c => ⟨⟨i, ?_⟩, mem_filter.2 ⟨mem_univ _, c⟩, rfl⟩⟩
  by_contra d
  rw [Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by norm_num) (not_lt.1 d)))] at c
  cases c
theorem exists_sets {T f : ℕ} (hT : T ≤ 32) (L : List ℕ) (h : ∀ u ∈ L, u < 2 ^ T ∧ ones u = f) : ∃ l : List (Sets T f), L = l.map (word ·.1) := by
  induction L with
  | nil => exact ⟨[], rfl⟩
  | cons u L ih =>
    obtain ⟨l, e⟩ := ih fun v hv => h v (List.mem_cons_of_mem _ hv)
    obtain ⟨h1, h2⟩ := h u List.mem_cons_self
    obtain ⟨U, rfl⟩ := exists_word h1
    exact ⟨⟨U, (ones_word hT U).symm.trans h2⟩ :: l, by rw [e]; rfl⟩
theorem low_bit {ty} {x y z o : UScalar ty} {k : ℕ} (hy : y.val = x.val >>> k) (hz : z = y &&& o) (ho : o.val = 1) :
    z.val = 0 ↔ ¬ x.val.testBit k = true := by
  rw [hz, Scalar.and_low (k := 1) ho, hy, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
  simp only [decide_eq_true_eq]; omega

theorem sets_spec (t f me : Usize) (ht : t.val ≤ 17) (hm : me.val < 32) : seeds.sets t f me ⦃ r =>
    nats r.val = (List.range (2 ^ t.val)).filter fun u => ones u = f.val ∧ ¬ u.testBit me.val ⦄ := by
  unfold seeds.sets seeds.sets_loop
  step as ⟨b, hb, _⟩
  have le : 2 ^ t.val ≤ 2 ^ 17 := Nat.pow_le_pow_right (by norm_num) ht
  have vb : b.val = 2 ^ t.val := by
    rw [hb, Nat.one_shiftLeft]; exact Nat.mod_eq_of_lt (by simp only [U32.size, U32.numBits, UScalarTy.numBits]; omega)
  have big := @usize_big
  refine span_loop steps32 _ (fun k (y : alloc.vec.Vec U32) => nats y.val = (List.range k).filter fun u => ones u = f.val ∧ ¬ u.testBit me.val)
    _ _ _ _ rfl ?_ ?_
  · intro u it it' y _ hu e h
    have yl : y.val.length ≤ u.val := by
      rw [← nats_length, h]; exact (List.length_filter_le _ _).trans (by simp)
    simp only [seeds.sets_loop.body, e, bind_tc_ok]
    have co : core.num.U32.count_ones u ⦃ r => r.val = ones u.val ⦄ := by
      have : ones u.val ≤ 32 := (List.length_filter_le _ _).trans (by simp)
      exact (spec_ok _).2 (u32_mk_val _ (by unfold ones at this; omega))
    step with co as ⟨k, hk⟩
    step as ⟨k1, hk1⟩
    have c : k1.val = ones u.val := by rw [hk1, U32.cast_Usize_val_eq, hk]
    rw [List.range_succ (n := u.val), List.filter_append, ← h]
    split
    · rename_i d
      have d : ones u.val = f.val := by rw [← c, d]
      step as ⟨i2, h2, _⟩
      simp only [lift, bind_tc_ok]
      have z := low_bit (o := 1#u32) h2 rfl rfl
      split
      · rename_i d2
        step as ⟨y1, hy⟩
        have := z.1 (by rw [d2]; rfl)
        exact .inl ⟨_, rfl, by rw [hy]; simp [nats, d, this]⟩
      · rename_i d2
        have : u.val.testBit me.val = true := not_not.1 fun n => d2 (UScalar.eq_of_val_eq (z.2 n))
        exact (spec_ok _).2 (.inl ⟨_, rfl, by simp [this]⟩)
    · rename_i d
      have : ones u.val ≠ f.val := fun n => d (UScalar.eq_of_val_eq (c.trans n))
      exact (spec_ok _).2 (.inl ⟨_, rfl, by simp [this]⟩)
  · intro it it' y e h
    simp only [seeds.sets_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [vb] using h⟩

theorem group_spec {T N f : ℕ} (S : Fin T ↪ Fin N) (hT : T ≤ 32) (hN : N ≤ 64) (set : Slice Usize) (hs : nats set.val = List.ofFn (S · |>.val))
    (U : Sets T f) (u : U32) (hu : u.val = word U.1) : seeds.group set u ⦃ r => r.val = word (Seeds.group S U) ⦄ := by
  unfold seeds.group seeds.group_loop
  have len : set.val.length = T := by simpa using congrArg List.length hs
  refine index_loop _ (fun k (y : U64) => ∀ b, y.val.testBit b = true ↔ ∃ p : Fin T, p.val < k ∧ p ∉ U.1 ∧ (S p).val = b) _ _ _ _ (by simp)
    (by simp) ?_ ?_
  · intro p it it' y hp e h
    have hp : p.val < T := by simpa [len] using hp
    simp only [seeds.group_loop.body, e, bind_tc_ok, lift]
    step as ⟨i, hi, _⟩
    have z := low_bit (o := 1#u32) hi rfl rfl
    rw [hu, show p.val = (⟨p.val, hp⟩ : Fin T).val from rfl, testBit_word] at z
    split
    · rename_i d
      have d := z.1 (by rw [d]; rfl)
      step as ⟨i2, h2⟩
      have v2 : i2.val = (S ⟨p.val, hp⟩).val := by
        rw [h2, ← nats_bang _ _ (by omega), hs, getElem!_pos _ _ (by simpa using hp), List.getElem_ofFn]
      have := (S ⟨p.val, hp⟩).2
      step as ⟨i3, h3, _⟩
      have v3 : i3.val = 2 ^ (S ⟨p.val, hp⟩).val := by
        rw [h3, v2, Nat.one_shiftLeft]
        exact Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.pow_lt_pow_right (by norm_num) (show _ < 64 by omega)) (by simp [U64.size, U64.numBits]))
      refine ⟨_, rfl, fun b => ?_⟩
      rw [UScalar.val_or, Nat.testBit_or, Bool.or_eq_true, h, v3, Nat.testBit_two_pow, decide_eq_true_eq]
      refine ⟨fun c => c.elim (fun ⟨q, q1, q2⟩ => ⟨q, by omega, q2⟩) fun c => ⟨_, by simp, d, c⟩, fun ⟨q, q1, q2, q3⟩ => ?_⟩
      by_cases c : q.val < p.val
      · exact .inl ⟨q, c, q2, q3⟩
      · exact .inr ((Fin.ext (by simp; omega) : (⟨p.val, hp⟩ : Fin T) = q) ▸ q3)
    · rename_i d
      have d : (⟨p.val, hp⟩ : Fin T) ∈ U.1 := not_not.1 fun n => d (UScalar.eq_of_val_eq (z.2 n))
      refine (spec_ok _).2 ⟨_, rfl, fun b => (h b).trans ⟨fun ⟨q, q1, q2⟩ => ⟨q, by omega, q2⟩, fun ⟨q, q1, q2, q3⟩ => ⟨q, ?_, q2, q3⟩⟩⟩
      by_contra c
      exact q2 ((Fin.ext (by simp; omega) : (⟨p.val, hp⟩ : Fin T) = q) ▸ d)
  · intro it it' y e h
    simp only [seeds.group_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, Nat.eq_of_testBit_eq fun b => Bool.eq_iff_iff.2 ?_⟩
    rw [h, testBit_word', Seeds.group]
    simp [len]

theorem new_spec (hx : Laws) {T N f : ℕ} {π : Places T F} (hπ : Counts π) (S : Fin T ↪ Fin N) (set : Slice Usize) (f' me : Usize) (v)
    (hN : N ≤ 64) (hs : nats set.val = List.ofFn (S · |>.val)) (hf : f'.val = f) : seeds.Seeds.new set f' me v ⦃ r =>
      (SizesOfRow T f → me.val < T → v.length = (T - 1).choose f → r.isSome) ∧ ∀ s ∈ r, s.seeds = v ∧ s.me = me ∧ (nats s.sets.val).Pairwise (· < ·) ∧ ∃ j σ, IsSeeds π s j (fun U : Sets T f => word (Seeds.group S U)) σ ⦄ := by
  unfold seeds.Seeds.new
  have len : set.len.val = T := by simpa using congrArg List.length hs
  have most : params.MOST_SIGNERS.val = 17 := by simp [params.MOST_SIGNERS]
  have row : SizesOfRow T f → T ≤ 17 ∧ f < T := fun h => by
    simp only [SizesOfRow, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;> omega
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
    core.mem.take, alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_tc_ok, uncurry_apply_pair]
  split; · exact (spec_ok _).2 ⟨fun h _ _ => by have := row h; scalar_tac, by simp⟩
  split; · exact (spec_ok _).2 ⟨fun h _ _ => by scalar_tac, by simp⟩
  split; · exact (spec_ok _).2 ⟨fun h _ _ => by have := row h; scalar_tac, by simp⟩
  have hT : T ≤ 17 := by scalar_tac
  have hm : me.val < T := by scalar_tac
  have hfT : f < T := by scalar_tac
  step with sets_spec set.len f' me (by omega) (by omega) as ⟨sets, h1⟩
  rw [len, hf] at h1
  obtain ⟨l, hl⟩ := exists_sets (T := T) (f := f) (by omega) (nats sets.val) fun u hu => by
    rw [h1, List.mem_filter, List.mem_range] at hu; exact ⟨hu.1, (of_decide_eq_true hu.2).1⟩
  have pw : (nats sets.val).Pairwise (· < ·) := h1 ▸ List.pairwise_lt_range.filter _
  have nd : l.Nodup := List.Nodup.of_map _ (hl ▸ pw.imp ne_of_lt)
  have mem : ∀ U, U ∈ l ↔ (⟨me.val, hm⟩ : Fin T) ∉ U.1 := fun U => by
    rw [← testBit_word, ← List.mem_map_of_injective (f := fun U : Sets T f => word U.1) fun _ _ e => Subtype.ext (word_inj e), ← hl, h1]
    simp [word_lt, ones_word (show T ≤ 32 by omega), U.2]
  have ll : sets.val.length = l.length := by simpa using congrArg List.length hl
  have count : l.length = (T - 1).choose f := by
    rw [← (Seeds.hiddenCount T f ⟨me.val, hm⟩).1, ← List.toFinset_card_of_nodup nd]
    exact congrArg _ (Finset.ext fun U => by simp [mem])
  split; · exact (spec_ok _).2 ⟨fun h _ c => by scalar_tac, by simp⟩
  have lv : v.val.length = l.length := by scalar_tac
  have g : seeds.Seeds.new_loop ⟨0#usize, sets.len⟩ set sets (alloc.vec.Vec.with_capacity U64 sets.len) ⦃ r =>
      nats r.val = l.map fun U => word (Seeds.group S U) ⦄ := by
    unfold seeds.Seeds.new_loop
    refine index_loop _ (fun k (y : alloc.vec.Vec U64) => nats y.val = (l.take k).map fun U => word (Seeds.group S U)) _ _ _ _ (by simp) rfl ?_ ?_
    · intro i it it' y hi e h
      have hi : i.val < l.length := by simpa [ll] using hi
      have yl : y.val.length = i.val := by simpa [hi.le] using congrArg List.length h
      have := sets.property
      simp only [seeds.Seeds.new_loop.body, e, bind_tc_ok]
      step as ⟨u, hu⟩
      step with group_spec S (by omega) hN set hs l[i.val] u (by rw [hu, ← nats_bang _ _ (by omega), hl, getElem!_pos _ _ (by simpa using hi),
        List.getElem_map]) as ⟨w, hw⟩
      step as ⟨y1, hy⟩
      exact ⟨_, rfl, by rw [hy, List.take_succ_eq_append_getElem hi, List.map_append, ← h, nats_append]; simp [nats, hw]⟩
    · intro it it' y e h
      simp only [seeds.Seeds.new_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [ll])] at h⟩
  step with g as ⟨gs, hg⟩
  step with hx.weights π ⟨me.val, hm⟩ l set.len me (alloc.vec.Vec.deref sets) hπ hT len rfl (fun U hU => (mem U).1 hU) (by simpa using hl) as ⟨o, ho, some⟩
  rcases o with _ | ⟨w, z⟩
  · simpa using fun h => absurd (some h nd) (by simp)
  · simp only [branch_some, bind_tc_ok]
    refine (spec_ok _).2 ⟨fun _ _ _ => rfl, ?_⟩
    rintro s ⟨⟩
    refine ⟨rfl, rfl, pw, ⟨me.val, hm⟩, fun U => bytes (v.val[l.idxOf U]!).val, len, hf, rfl, hfT, hT, l, nd, mem, hl, hg, ?_, ho _ rfl⟩
    refine List.ext_getElem (by simpa using lv) fun i h1 h2 => ?_
    simp only [List.getElem_map, nd.idxOf_getElem]
    rw [getElem!_pos]

theorem lagrange_spec {T : ℕ} {π : Places T F} (hπ : Counts π) (t : Usize) (ht : t.val = T) (hT : T ≤ 17) :
    seeds.lagrange t ⦃ r => Holds r.val (List.ofFn π.weight) ⦄ := by
  unfold seeds.lagrange seeds.lagrange_loop0
  have big := @usize_big
  let w (j : ℕ) : F := (∏ l ∈ range T with l ≠ j, ((l + 1 : ℕ) : F)) * (∏ l ∈ range T with l ≠ j, ((l : F) - j))⁻¹
  refine index_loop _ (fun k (y : alloc.vec.Vec field.Fe) => Holds y.val ((List.range k).map w)) _ _ _ _ (by simp) holds_nil ?_ ?_
  · intro j it it' y hj e h
    have yl : y.val.length = j.val := by simpa using h.length
    simp only [seeds.lagrange_loop0.body, e, bind_tc_ok]
    have inner : seeds.lagrange_loop0_loop0 ⟨0#usize, t⟩ j field.Fe.ONE field.Fe.ONE ⦃ a b =>
        Is a (∏ l ∈ range T with l ≠ j.val, ((l + 1 : ℕ) : F)) ∧ Is b (∏ l ∈ range T with l ≠ j.val, ((l : F) - j.val)) ⦄ := by
      unfold seeds.lagrange_loop0_loop0
      refine index_loop _ (fun k (y : field.Fe × field.Fe) => Is y.1 (∏ l ∈ range k with l ≠ j.val, ((l + 1 : ℕ) : F)) ∧
        Is y.2 (∏ l ∈ range k with l ≠ j.val, ((l : F) - j.val))) _ _ _ _ (by simp) ⟨by simpa using one_is, by simpa using one_is⟩ ?_ ?_
      · rintro l it it' ⟨a, b⟩ hl e ⟨h1, h2⟩
        simp only [seeds.lagrange_loop0_loop0.body, e, bind_tc_ok] at *
        show (if (l != j) = true then _ else _) ⦃ _ ⦄
        split
        · rename_i d
          have d : l.val ≠ j.val := fun n => by simp [UScalar.eq_of_val_eq n] at d
          step as ⟨i, hi⟩
          have vi : i.val = l.val := by rw [hi, usize_cast_u64]
          step as ⟨i1, hi1⟩
          step as ⟨f, hf⟩
          step as ⟨a1, ha⟩
          have c : ∀ x : Usize, x.val < 17 → (UScalar.hcast .I128 x).val = x.val := fun x hx => by
            rw [UScalar.hcast_val_eq]; exact Int.bmod_eq_of_le (by simp) (by simp [IScalarTy.numBits]; omega)
          have c1 := c l (by omega)
          have c2 := c j (by omega)
          simp only [lift, bind_tc_ok]
          step as ⟨i4, hi4⟩
          step as ⟨f1, hf1⟩
          step as ⟨b1, hb⟩
          refine ⟨_, rfl, ?_, ?_⟩ <;> rw [range_add_one, filter_insert, if_pos d, prod_insert (by simp), mul_comm]
          · exact ⟨ha.1, by rw [ha.2, h1.2, hf.2, hi1, vi]⟩
          · exact ⟨hb.1, by rw [hb.2, h2.2, hf1.2, hi4, c1, c2]; push_cast; rfl⟩
        · rename_i d
          have d : ¬ l.val ≠ j.val := fun n => d (by simpa using fun e : l = j => n (e ▸ rfl))
          exact (spec_ok _).2 ⟨_, rfl, by rwa [range_add_one, filter_insert, if_neg d], by rwa [range_add_one, filter_insert, if_neg d]⟩
      · rintro it it' ⟨a, b⟩ e h
        simp only [seeds.lagrange_loop0_loop0.body, e, bind_tc_ok]
        rw [ht] at h
        exact (spec_ok (ControlFlow.done (a, b))).2 ⟨(a, b), rfl, h⟩
    step with inner as ⟨a, b, ha, hb⟩
    step as ⟨f, hf⟩
    step as ⟨f1, hf1⟩
    step as ⟨y1, hy⟩
    exact ⟨_, rfl, by rw [hy, range_snoc]; exact h.snoc ⟨hf1.1, by rw [hf1.2, ha.2, hf.2, hb.2]⟩⟩
  · intro it it' y e h
    simp only [seeds.lagrange_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    have : List.ofFn π.weight = (List.range T).map w := List.ext_getElem (by simp) fun j h1 _ => by
      have h1 : j < T := by simpa using h1
      have e : ∀ u : ℕ → F, ∏ l ∈ range T with l ≠ j, u l = ∏ l ∈ univ.erase (⟨j, h1⟩ : Fin T), u l.val := fun u => by
        rw [prod_filter, prod_range, ← filter_ne', prod_filter]; simp [Fin.ext_iff]
      simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range, w, e, Places.weight, div_eq_mul_inv, hπ _]
      rw [prod_mul_distrib, prod_inv_distrib]
      congr 3; funext l; push_cast; ring
    rwa [this, ← ht]

theorem mask_of_spec (s : Std.Array U16 13#usize) : seeds.mask_of s ⦃ r => r.val = ∑ l ∈ range 13, 2 ^ l * ((s.val[l]!).val % 2) ⦄ := by
  unfold seeds.mask_of seeds.mask_of_loop
  have n : params.SCORE_BITS.val = 13 := by simp [params.SCORE_BITS]
  refine index_loop _ (fun k (y : U16) => y.val = ∑ l ∈ range k, 2 ^ l * ((s.val[l]!).val % 2) ∧ y.val < 2 ^ k) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro l it it' y hl e ⟨h1, h2⟩
    simp only [seeds.mask_of_loop.body, e, bind_tc_ok, lift]
    step as ⟨i, hi⟩
    step as ⟨i2, hi2, _⟩
    have lt : i.val % 2 < 2 := Nat.mod_lt _ (by norm_num)
    have p : 2 ^ l.val ≤ 2 ^ 12 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have v : i2.val = i.val % 2 * 2 ^ l.val := by
      rw [hi2, Scalar.and_low (k := 1) rfl, Nat.shiftLeft_eq]
      exact Nat.mod_eq_of_lt (by simp only [U16.size, U16.numBits, UScalarTy.numBits, pow_one]; nlinarith)
    have := Scalar.or_high h2 v
    refine ⟨_, rfl, ?_, ?_⟩
    · rw [this, sum_range_succ, ← h1, getElem!_pos s.val l.val (by scalar_tac), ← hi]; ring
    · rw [this, pow_succ]; nlinarith
  · rintro it it' y e h
    simp only [seeds.mask_of_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [h.1, n]⟩

theorem _root_.Refine.Pingo.makes : Laws → Makes := by
  intro hx _ T π hπ
  refine ⟨fun N f S set f' me v hN hs hf => new_spec hx hπ S set f' me v hN hs hf, lagrange_spec hπ, fun f i b s hs => ?_⟩
  refine spec_mono (mask_of_spec s) fun r hr => ?_
  rw [hr, Coin.mask, sum_range]
  refine sum_congr rfl fun l _ => ?_
  rw [Coin.maskBit, getElem!_pos s.val l.val (by simp), ← nats_bang _ _ (by simp), hs, getElem!_pos _ _ (by simp), List.getElem_ofFn]

end Sd
end Refine.Pingo
