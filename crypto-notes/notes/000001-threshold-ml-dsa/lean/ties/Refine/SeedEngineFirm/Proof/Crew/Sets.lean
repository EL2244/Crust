import Refine.SeedEngineFirm.Proof.Crew.Point
import Refine.SeedEngine.Proof.Keys
/-! # The sets of a crew, and its keys -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Crew
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Finset Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof Fit
open Common (Bytes)
open Start Reader

theorem admits_spec (W : Words64) (t : keys.Terms) (P : U32) : firm.crew.admits t P ⦃ r => (r = true ↔ Staffed t P.val) ⦄ := by
  unfold firm.crew.admits Staffed
  have := @usize_big
  step with valid_spec W t as ⟨b, hb⟩
  split <;> rename_i c
  swap
  · exact (spec_ok _).2 (by simp [← hb, c])
  have v := hb.1 c
  have s := sizes v
  step as ⟨i, hi⟩
  step as ⟨i1, h1⟩
  split <;> rename_i c1 <;> rw [UScalar.eq_equiv] at c1
  swap
  · exact (spec_ok _).2 (by simp; omega)
  step as ⟨i2, h2⟩
  split <;> rename_i c2 <;> rw [UScalar.eq_equiv] at c2
  swap
  · exact (spec_ok _).2 (by simp; omega)
  step as ⟨i3, h3⟩
  split <;> rename_i c3 <;> rw [UScalar.eq_equiv, h3] at c3
  swap
  · exact (spec_ok _).2 (by simpa using fun _ _ _ k => absurd (shr_zero.2 k) c3)
  step as ⟨i4, h4⟩
  have e : (UScalar.cast .Usize i4).val = i4.val := U32.cast_Usize_val_eq i4
  simp only [Std.lift, bind_tc_ok]
  step as ⟨i6, h6⟩
  simp only [decide_eq_true_eq, nums.1, e, h4, h6, v, shr_zero.1 c3, true_and]
  omega
/-- The members with the ranks in B. -/
def byRank (P B : ℕ) : ℕ := ∑ r ∈ members B, 2 ^ (listed P)[r]!
theorem testBit_pows (s : Finset ℕ) (j : ℕ) : (∑ l ∈ s, 2 ^ l).testBit j = true ↔ j ∈ s := by
  rw [← Nat.mem_bitIndices, ← List.mem_toFinset, Finset.toFinset_bitIndices_sum_two_pow]
theorem listed_lt {P a b : ℕ} (hb : b < (listed P).length) (h : a < b) : (listed P)[a]! < (listed P)[b]! := by
  rw [getElem!_pos _ a (by omega), getElem!_pos _ b hb]
  exact List.pairwise_iff_getElem.1 (listed_sorted P) a b _ _ h
theorem testBit_byRank {P B : ℕ} (hB : B < 2 ^ (listed P).length) (j : ℕ) : (byRank P B).testBit j = true ↔ ∃ r ∈ members B, (listed P)[r]! = j := by
  rw [byRank, ← sum_image (g := fun r => (listed P)[r]!) (f := (2 ^ ·)) fun a ha b hb e => ?_, testBit_pows, mem_image]
  rcases lt_trichotomy a b with c | c | c
  exacts [absurd e (listed_lt (members_lt hB hb) c).ne, c, absurd e (listed_lt (members_lt hB ha) c).ne']
theorem byRank_lt {P A B : ℕ} (hB : B < 2 ^ (listed P).length) (h : A < B) : byRank P A < byRank P B := by
  have l32 := listed_le P
  have at' {C r} (hC : C < 2 ^ (listed P).length) (hr : r < (listed P).length) : (byRank P C).testBit (listed P)[r]! = C.testBit r :=
    Bool.eq_iff_iff.2 ((testBit_byRank hC _).trans ⟨fun ⟨q, hq, e⟩ => by
      rcases lt_trichotomy q r with c | rfl | c
      exacts [absurd e (listed_lt hr c).ne, (mem_members.1 hq).2, absurd e (listed_lt (members_lt hC hq) c).ne'],
      fun c => ⟨r, mem_members.2 ⟨by omega, c⟩, rfl⟩⟩)
  obtain ⟨i, i1, i2⟩ := Nat.exists_most_significant_bit (n := A ^^^ B) (Nat.xor_ne_zero_iff.2 h.ne)
  have up (j) (hj : i < j) : A.testBit j = B.testBit j := by simpa [Nat.testBit_xor] using i2 j hj
  have hb : B.testBit i = true ∧ A.testBit i = false := by
    rw [Nat.testBit_xor] at i1
    cases a : A.testBit i <;> cases b : B.testBit i <;> simp [a, b] at i1 ⊢
    exact absurd (Nat.lt_of_testBit i b a fun j hj => (up j hj).symm) (by omega)
  have lt : i < (listed P).length := (Nat.pow_lt_pow_iff_right (by decide)).1 ((Nat.ge_two_pow_of_testBit hb.1).trans_lt hB)
  refine Nat.lt_of_testBit (listed P)[i]! ((at' (h.trans hB) lt).trans hb.2) ((at' hB lt).trans hb.1) fun j hj => Bool.eq_iff_iff.2 ?_
  rw [testBit_byRank hB, testBit_byRank (h.trans hB)]
  refine exists_congr fun r => and_congr_left fun e => ?_
  rw [mem_members, mem_members, up r (not_le.1 fun c => ?_)]
  rcases c.lt_or_eq with c | rfl
  · have := listed_lt lt c; omega
  · omega
theorem covers_lt {t : keys.Terms} {B : ℕ} (h : B ∈ covers t) : B < 2 ^ t.n.val := List.mem_range.1 (List.mem_filter.1 h).1
/-- The terms for as many holders as there are preparers. -/
def ranks (t : keys.Terms) (P : ℕ) : keys.Terms := { t with n := ⟨.ofNat _ #(members P)⟩, slots := ⟨.ofNat _ (#(members P) - 2 * t.f.val)⟩ }
theorem ranks_n (t : keys.Terms) (P : ℕ) : (ranks t P).n.val = (listed P).length :=
  (usize_mk_val _ (by have := members_le P; have := @usize_big; omega)).trans (listed_length P).symm
theorem crewSets_eq {t P} (h : Staffed t P) : crewSets t P = (covers (ranks t P)).map (byRank P) := if_pos h
theorem crewSets_sorted (t P) : (crewSets t P).Pairwise (· < ·) := by
  by_cases h : Staffed t P
  · rw [crewSets_eq h, List.pairwise_map]
    exact (List.pairwise_lt_range.filter _).imp_of_mem fun _ hb => byRank_lt (ranks_n t P ▸ covers_lt hb)
  · rw [show crewSets t P = [] from if_neg h]; exact .nil
theorem covers_spec' (W : Words64) (t : keys.Terms) (P : U32) : firm.crew.covers t P ⦃ r => nats r.val = crewSets t P.val ⦄ := by
  unfold firm.crew.covers
  step as ⟨all, ha⟩
  step with admits_spec W t P as ⟨b, hb⟩
  split <;> rename_i c
  swap
  · exact (spec_ok _).2 (if_neg fun k => c (hb.2 k)).symm
  have h := hb.1 c
  have s := sizes h.1
  have := @usize_big
  have la : all.val.length = #(members P.val) := by rw [← nats_length, ha, listed_length]
  have le : #(members P.val) ≤ t.n.val := by simpa using card_le_card (members_range h.2.2.2.1)
  have big := h.2.2.2.2
  step as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  have e : ({ t with n := all.len, slots := i3 } : keys.Terms) = ranks t P.val := by
    unfold ranks
    congr 1 <;> refine UScalar.eq_of_val_eq ?_ <;> rw [usize_mk_val _ (by omega)] <;> simp at h3 ⊢ <;> omega
  have v : Valid (ranks t P.val) := by
    obtain ⟨⟨v1, -, -, v4, -⟩, n, -⟩ := h
    rw [← e]
    refine ⟨v1, by simp; omega, by simp; omega, (Nat.choose_le_choose _ (by simp; omega)).trans v4, ?_⟩
    simp at h3 ⊢; omega
  rw [e]
  step with covers_spec W _ v as ⟨out, ho⟩
  unfold firm.crew.covers_loop
  refine cells_loop (Is := Eq) (Is' := fun (a : U32) y => a.val = y) (n := out.val.length) (u := fun i => out.val[i]!) (fun i => byRank P.val (out.val[i]!).val)
    (fun x : alloc.vec.Vec U32 => x.val) (fun _ _ => True) _ _ _ _ (by simp) ⟨rfl, fun _ _ => rfl⟩ trivial ?_ ?_
  · intro i it it' x hi nx lx hx _
    have lt := covers_lt (t := ranks t P.val) (B := (out.val[i.val]!).val) (by rw [← ho]; exact List.mem_map_of_mem (at_mem hi))
    rw [ranks_n] at lt
    simp only [firm.crew.covers_loop.body, nx, bind_tc_ok, uncurry_apply_pair, alloc.vec.Vec.index_slice_index, vec_at x i (by omega), hx]
    generalize out.val[i.val]! = B at lt ⊢
    have ranked : firm.crew.ranked all.deref B ⦃ r => r.val = byRank P.val B.val ⦄ := by
      unfold firm.crew.ranked firm.crew.ranked_loop
      step as ⟨rs, hr⟩
      refine each_loop _ (fun L (z : U32) => ∀ j, z.val.testBit j = true ↔ ∃ r ∈ L, (listed P.val)[r]! = j) _ hr _ (by simp) _ (by simp) ?_ ?_
      · intro q it it' z L k1 _ _ m nx hz
        have lo := members_lt lt m
        have ea : (all.val[(rs.val[q.val]!).val]!).val = (listed P.val)[(rs.val[q.val]!).val]! := by rw [nats_bang, ha]
        have l32 := (mem_members.1 (listed_at lo)).1
        simp only [firm.crew.ranked_loop.body, nx, bind_tc_ok, uncurry_apply_pair, alloc.vec.Vec.index_slice_index, vec_at rs q k1, Std.lift,
          slice_at all.deref _ (show (rs.val[q.val]!).val < _ by rw [deref_val, la, ← listed_length]; exact lo), deref_val]
        step with U32.ShiftLeft_spec _ all.val[(rs.val[q.val]!).val]! (by omega) as ⟨a, a1, _⟩
        refine ⟨_, rfl, fun j => ?_⟩
        rw [UScalar.val_or, Nat.testBit_or, Bool.or_eq_true, hz, one_shl (by omega) a1, Nat.testBit_two_pow, ea]
        simp only [List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left, decide_eq_true_eq]
      · intro it it' z nx hz
        simp only [firm.crew.ranked_loop.body, nx, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, Nat.eq_of_testBit_eq fun j => Bool.eq_iff_iff.2 (by simp only [hz, testBit_byRank lt, mem_listed'])⟩
    step with ranked as ⟨a, ea⟩
    step as ⟨_, back, _, hb⟩
    exact ⟨_, a, rfl, by simp [hb], ea⟩
  · intro it it' x nx k _
    simp only [firm.crew.covers_loop.body, nx, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, (map_of_get k.1 k.2).trans ?_⟩
    rw [crewSets_eq h, ← ho]
    exact List.ext_getElem (by simp) fun i a b => by
      rw [List.getElem_map, List.getElem_range, getElem!_pos out.val i (by simpa using a)]; simp [nats]
theorem with_spec (all : Slice U32) (j : Usize) (hj : j.val < 32) : firm.crew.with all j ⦃ r => nats r.val = (nats all.val).filter (·.testBit j.val) ⦄ := by
  unfold firm.crew.with firm.crew.with_loop
  have := all.property
  refine index_loop _ (fun a (v : alloc.vec.Vec U32) => nats v.val = ((nats all.val).take a).filter (·.testBit j.val)) _ _ _ _ (by simp) rfl ?_ ?_
  · intro i it it' v hi e hv
    have hi : i.val < all.val.length := by simpa using hi
    have hl : v.val.length ≤ i.val := by rw [← nats_length, hv]; exact (List.length_filter_le ..).trans (by simp)
    simp only [firm.crew.with_loop.body, e, bind_tc_ok, uncurry_apply_pair, slice_at all i hi, take_next (show i.val < (nats all.val).length by simpa),
      List.filter_append, ← nats_bang]
    refine spec_mono (part_turn _ j hj (P := fun r => ∃ w, r = cont (it', w) ∧ w.val = v.val ++ [all.val[i.val]!]) fun _ => ?_) fun r hr => ?_
    · step as ⟨w, hw⟩
      exact ⟨w, rfl, hw⟩
    · split at hr <;> rename_i c
      · obtain ⟨w, rfl, hw⟩ := hr
        exact ⟨_, rfl, by rw [hw, nats_append, hv, List.filter_cons_of_pos (by exact c)]; rfl⟩
      · exact ⟨_, hr, by rw [hv, List.filter_cons_of_neg (by exact c)]; simp⟩
  · intro it it' v e hv
    simp only [firm.crew.with_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at hv⟩
theorem paired_spec (me : Usize) (others : Slice Usize) (asked : alloc.vec.Vec U32) {V : ℕ} (hm : me.val < 32) (ho : nats others.val = listed V)
    (hV : me.val ∉ members V) (hl : asked.val.length + 33 ≤ Usize.max) :
    firm.crew.paired me others asked ⦃ r => nats r.val = nats asked.val ++ (listed V).map fun l => 2 ^ me.val + 2 ^ l ⦄ := by
  unfold firm.crew.paired firm.crew.paired_loop
  refine part_loop _ (fun L (v : alloc.vec.Vec U32) => nats v.val = nats asked.val ++ L.map fun l => 2 ^ me.val + 2 ^ l) _ ho subset_rfl _ (by simp) _ (by simp) ?_ ?_
  · intro i it it' v L k1 _ _ m l32' e hv
    have l32 := (mem_members.1 m).1
    simp only [firm.crew.paired_loop.body, e, bind_tc_ok, uncurry_apply_pair, slice_at others i k1, Std.lift, (mem_members.1 m).2, if_true]
    generalize others.val[i.val]! = l at m l32 ⊢
    step as ⟨a, a1⟩
    step as ⟨b, b1⟩
    have lv : v.val.length = asked.val.length + L.length := by simpa using congrArg List.length hv
    step as ⟨w, hw⟩
    refine ⟨_, rfl, ?_⟩
    rw [hw, nats_append, hv, List.map_append, List.append_assoc]
    refine congrArg (_ ++ _ ++ [·]) ?_ |>.trans (List.append_assoc ..) |> (List.append_assoc ..).symm.trans
    dsimp only
    rw [UScalar.val_or, one_shl hm a1, one_shl l32 b1, add_of_disjoint _ _ (by
      rw [Nat.and_two_pow, Nat.testBit_two_pow, decide_eq_false fun c : me.val = l.val => hV (c ▸ m)]; simp)]
  · intro it it' v e hv
    simp only [firm.crew.paired_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hv⟩

end Refine.SeedEngineFirm.Proof.Crew
