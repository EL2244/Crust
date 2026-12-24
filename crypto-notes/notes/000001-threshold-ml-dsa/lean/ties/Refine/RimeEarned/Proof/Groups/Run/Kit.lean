import Refine.RimeEarned.Proof.Groups.Run.Joined
/-! # Small calls of run.rs -/
noncomputable section
namespace Refine.RimeEarned.Groups
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed Under rq ri si vq vi)
open Fips204.Keccak (cshake256 encodeString)
open Rime (ascii xorBytes)
open RimeCappedAny (subsets)
open Basics
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {ρ : Row}
namespace Rn
omit [rime_earned.Ext] in section
/-- Party number a among the parties other than i. -/
def other (i a : ℕ) : ℕ := if a < i then a else a + 1
theorem others_eq {N i : ℕ} (hi : i < N) : (List.range N).erase i = (List.range (N - 1)).map (other i) := by
  refine order_ext (fun _ _ => lt_asymm) (List.pairwise_lt_range.sublist List.erase_sublist)
    (List.pairwise_map.2 (List.pairwise_lt_range.imp fun h => by unfold other; split_ifs <;> omega)) fun u => ?_
  rw [List.nodup_range.mem_erase_iff, List.mem_range, List.mem_map]
  refine ⟨fun ⟨a, b⟩ => ⟨if u < i then u else u - 1, by rw [List.mem_range]; split_ifs <;> omega, by unfold other; split_ifs <;> omega⟩, ?_⟩
  rintro ⟨a, ha, rfl⟩
  rw [List.mem_range] at ha
  unfold other; split_ifs <;> omega
theorem other_lt {N i a : ℕ} (ha : a < N - 1) : other i a < N ∧ other i a ≠ i := by unfold other; split_ifs <;> omega
theorem other_sum {i : ℕ} (f : ℕ → ℕ) (hf : f i = 0) (a : ℕ) : ∑ l ∈ range (other i (a + 1)), f l = ∑ l ∈ range (other i a), f l + f (other i a) := by
  unfold other
  split_ifs with c c' c'
  · rw [sum_range_succ]
  · omega
  · rw [sum_range_succ, sum_range_succ, show a + 1 = i by omega, hf, add_zero]
  · rw [sum_range_succ]
theorem other_zero {i : ℕ} (f : ℕ → ℕ) (hf : f i = 0) : ∑ l ∈ range (other i 0), f l = 0 := by
  unfold other
  split_ifs with c
  · rfl
  · simpa [show i = 0 by omega] using hf
theorem other_last {N i : ℕ} (hi : i < N) : other i (N - 1) = N := by unfold other; split_ifs <;> omega
theorem nats_get {ty} (l : List (UScalar ty)) (j : ℕ) : (nats l)[j]! = (l[j]!).val := by
  simp only [nats, List.getElem!_eq_getElem?_getD, List.getElem?_map]; cases l[j]? <;> first | rfl | simp
theorem places_map (l : List ℕ) (P : ℕ → Bool) : ((List.range l.length).filter fun x => P l[x]!).map (l[·]!) = l.filter P := by
  have e : (List.range l.length).map (l[·]!) = l := List.ext_getElem (by simp) fun j _ h => by simp [List.getElem?_eq_getElem h]
  conv_rhs => rw [← e, List.filter_map]
  rfl
theorem mem_held {ρ : Row} {i H : ℕ} : H ∈ holding ρ (2 ^ i) ↔ H ∈ ordered (all ρ.N) ρ.h ∧ H.testBit i = true := by
  rw [holding, List.mem_filter, decide_eq_true_iff, sub_iff]
  exact and_congr_right fun _ => ⟨fun h => h i (by simp), fun h u b => by rw [Nat.testBit_two_pow, decide_eq_true_iff] at b; rwa [← b]⟩
theorem dealer_mem (h3 : Three ρ) {H : ℕ} (hH : H ∈ ordered (all ρ.N) ρ.h) : dealer ρ H < ρ.N ∧ H.testBit (dealer ρ H) = true := by
  have nums := h3.nums.1
  have a32 : all ρ.N < 2 ^ 32 := (Nat.sub_lt (by positivity) one_pos).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))
  obtain ⟨sub, sz⟩ := (mem_ordered a32).1 hH
  have mem : dealer ρ H ∈ members H := get_mem (by rw [← size, sz]; exact Nat.mod_lt _ (by omega))
  exact ⟨by simpa [testBit_all] using sub_iff.1 sub _ (mem_members.1 mem).2, (mem_members.1 mem).2⟩
theorem handed_from (ρ : Row) (i j : ℕ) : handed ρ j i = (holding ρ (2 ^ i)).filter (dealer ρ · = j) := by
  rw [handed, holding, List.filter_filter]
  refine List.filter_congr fun H hH => ?_
  have := mem_held (ρ := ρ) (i := i) (H := H)
  rw [holding, List.mem_filter, decide_eq_true_iff] at this
  rw [Bool.eq_iff_iff]; simp only [decide_eq_true_iff, Bool.and_eq_true]; tauto
theorem handed_to (h3 : Three ρ) (i j : ℕ) : handed ρ i j = ((holding ρ (2 ^ i)).filter (dealer ρ · = i)).filter (·.testBit j) := by
  rw [← handed_from, handed, handed, List.filter_filter]
  refine List.filter_congr fun H hH => ?_
  have := (dealer_mem h3 hH).2
  rw [Bool.eq_iff_iff]; simp only [decide_eq_true_iff, Bool.and_eq_true]
  exact ⟨fun a => ⟨a.2, a.1, a.1 ▸ this⟩, fun a => ⟨a.2.1, a.1⟩⟩
theorem held_nodup (ρ : Row) (G : ℕ) : (holding ρ G).Nodup := (ordered_nodup _ _).filter _
theorem held_le (h3 : Three ρ) (G : ℕ) : (holding ρ G).length ≤ 53130 := by
  have := h3.nums.1
  refine (List.length_filter_le _ _).trans ?_
  rw [ordered_length, size, members_all (by omega), List.length_range]
  rcases this with ⟨-, a, b⟩ | ⟨-, a, b | b⟩ <;> rw [a, b] <;> decide +kernel
theorem count_all (l : List ℕ) (f : ℕ → ℕ) (N : ℕ) (h : ∀ H ∈ l, f H < N) : ∑ j ∈ range N, (l.filter (f · = j)).length = l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have e (j : ℕ) : ((a :: l).filter (f · = j)).length = (l.filter (f · = j)).length + if f a = j then 1 else 0 := by
      by_cases c : f a = j <;> simp [List.filter_cons, c]
    simp only [e, sum_add_distrib, ih fun H hH => h H (List.mem_cons_of_mem _ hH), sum_ite_eq, mem_range, h a (by simp), if_true,
      List.length_cons]
theorem xor_append {a b c e : Bytes} (h : a.length = c.length) : xorBytes (a ++ b) (c ++ e) = xorBytes a c ++ xorBytes b e :=
  List.zipWith_append h
theorem xor_length (a b : Bytes) : (xorBytes a b).length = min a.length b.length := List.length_zipWith
end
theorem dealers_call (h3 : Three ρ) (n : Usize) (hn : n.val = ρ.N) (held : Slice U32) (hh : ∀ H ∈ nats held.val, H ∈ ordered (all ρ.N) ρ.h) :
    groups.run.dealers n held ⦃ r => nats r.val = (nats held.val).map (dealer ρ) ⦄ := by
  have := held.property
  unfold groups.run.dealers groups.run.dealers_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec Usize) => nats r.val = ((nats held.val).take k).map (dealer ρ)) _ _ _ _ (by simp) rfl ?_ ?_
  · rintro a it it' r ha e h
    have ha : a.val < held.val.length := by simpa using ha
    have lr : r.val.length = a.val := by have := congrArg List.length h; simp at this; omega
    unfold groups.run.dealers_loop.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (slice_index held a ha) fun H hH => spec_bind (dealer_call h3 n hn H
      (hh _ (by rw [hH, ← nats_get]; exact get_mem (by simpa using ha)))) fun y hy => ?_
    step as ⟨r', hr⟩
    refine ⟨_, rfl, ?_⟩
    rw [take_succ_get _ _ (by simpa using ha), List.map_append, ← h, hr, nats_get, ← hH, List.map_singleton, ← hy.1]; simp [nats]
  · rintro it it' r e h
    unfold groups.run.dealers_loop.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at h⟩
theorem dealt_by_call (v : Slice Usize) (j : Usize) :
    groups.run.dealt_by v j ⦃ r => nats r.val = (List.range v.val.length).filter fun x => (nats v.val)[x]! = j.val ⦄ := by
  have := v.property
  unfold groups.run.dealt_by groups.run.dealt_by_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec Usize) => nats r.val = (List.range k).filter fun x => (nats v.val)[x]! = j.val)
    _ _ _ _ (by simp) rfl ?_ ?_
  · rintro a it it' r ha e h
    have ha : a.val < v.val.length := by simpa using ha
    have lr : r.val.length ≤ a.val := by
      have := List.length_filter_le (fun x => decide ((nats v.val)[x]! = j.val)) (List.range a.val)
      rw [← h] at this; simpa using this
    unfold groups.run.dealt_by_loop.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (slice_index v a ha) fun y hy => ?_
    rw [List.range_succ, List.filter_append, List.filter_singleton, nats_get, ← hy, ← h]
    split_ifs with c
    · step as ⟨r', hr⟩
      exact ⟨_, rfl, by simp [hr, nats, c]⟩
    · exact (spec_ok _).2 ⟨_, rfl, by simp [show y.val ≠ j.val from fun z => c (UScalar.eq_of_val_eq z)]⟩
  · rintro it it' r e h
    unfold groups.run.dealt_by_loop.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩
theorem held_by_call (held : Slice U32) (v : Slice Usize) (hv : ∀ x ∈ nats v.val, x < held.val.length) (j : Usize) (hj : j.val < 32) :
    groups.run.held_by held v j ⦃ r => nats r.val = (nats v.val).filter fun x => ((nats held.val)[x]!).testBit j.val ⦄ := by
  have := v.property
  unfold groups.run.held_by groups.run.held_by_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec Usize) => nats r.val = ((nats v.val).take k).filter fun x => ((nats held.val)[x]!).testBit j.val)
    _ _ _ _ (by simp) rfl ?_ ?_
  · rintro a it it' r ha e h
    have ha : a.val < v.val.length := by simpa using ha
    have lr : r.val.length ≤ a.val := by
      have := List.length_filter_le (fun x => ((nats held.val)[x]!).testBit j.val) ((nats v.val).take a.val)
      rw [← h] at this; simp at this; omega
    unfold groups.run.held_by_loop.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair, lift]
    refine spec_bind (slice_index v a ha) fun y hy => spec_bind (slice_index held y (hv _ (by
      rw [hy, ← nats_get]; exact get_mem (by simpa using ha)))) fun H hH => spec_bind (bit_one H j hj) fun s hs => ?_
    rw [take_succ_get _ _ (by simpa using ha), List.filter_append, List.filter_singleton, nats_get v.val, ← hy, nats_get, ← hH, ← h]
    split_ifs with c
    · refine spec_bind (slice_index v a ha) fun y' hy' => ?_
      step as ⟨r', hr⟩
      exact ⟨_, rfl, by simp [hr, nats, hs.1 c, hy', hy]⟩
    · exact (spec_ok _).2 ⟨_, rfl, by simp [show H.val.testBit j.val = false by simpa using mt hs.2 c]⟩
  · rintro it it' r e h
    unfold groups.run.held_by_loop.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at h⟩
theorem cover_call (t f : Slice U8) (h : t.val.length = f.val.length) :
    groups.run.cover t f ⦃ r => bytes r.val = xorBytes (bytes t.val) (bytes f.val) ∧ r.val.length = t.val.length ⦄ := by
  unfold groups.run.cover groups.run.cover_loop
  refine spec_mono (fill_list (fun (v : Slice U8) => v.val) _ (fun j y => y = t.val[j]! ^^^ f.val[j]!) _ _ _ (by simp) (by simp) ?_ ?_) ?_
  · intro i it it' y _ hi e hl _ same
    have hi : i.val < t.val.length := by simpa using hi
    unfold groups.run.cover_loop.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair, lift]
    refine spec_bind (slice_index f i (h ▸ hi)) fun p hp => spec_bind (slice_index y i (by omega)) fun q hq => ?_
    step as ⟨s, hs⟩
    exact ⟨s, by rw [hs, hp, hq, same _ (.inr le_rfl)]; simp, rfl⟩
  · intro it it' y e
    unfold groups.run.cover_loop.body
    simp [e]
  · rintro r ⟨hl, hr, -⟩
    refine ⟨ext_get (by simp [xorBytes, hl, h]) fun j hj => ?_, hl⟩
    have hj : j < t.val.length := by simpa [hl] using hj
    rw [bytes_get, hr j (by simp) (by simpa using hj), getElem!_pos (xorBytes _ _) j (by simp [xorBytes, ← h, hj]), getElem!_pos t.val j hj,
      getElem!_pos f.val j (h ▸ hj)]
    simp only [xorBytes, bytes, List.getElem_zipWith, List.getElem_map]
    refine Fin.ext ?_
    rw [byte_val, UScalar.val_xor]
    exact (Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (n := 8) (byte _).isLt (byte _).isLt)).symm
theorem stream_call {x t l} (h : IsHk x t l) (n : Usize) : groups.run.stream x n ⦃ r => bytes r.val = first (Hk t l) n.val ⦄ := by
  unfold groups.run.stream
  step as ⟨v, hv, lv⟩
  simp only [wipe.Wiped.new, bind_tc_ok, lift, alloc.vec.Vec.deref_mut]
  refine spec_bind h.finish fun s hs => spec_bind (Mldsa.squeeze_spec s _ hs) fun ⟨_, y⟩ ⟨_, h2, _⟩ => (spec_ok _).2 ?_
  have lv : v.val.length = n.val := lv
  exact h2.trans (by rw [← read_first, ← lv]; rfl)
theorem differ_call (a b : Slice SignedPoly) (h : a.val = b.val) (hl : a.val.length = 15) : groups.run.differ a b ⦃ r => r.val = 0 ⦄ := by
  have := @usize_big
  unfold groups.run.differ groups.run.differ_loop
  step as ⟨n, hn⟩
  refine index_loop _ (fun _ (r : I32) => r.val = 0) _ _ _ _ (by simp) rfl ?_ ?_
  · rintro c it it' r hc e hr
    obtain rfl : r = 0#i32 := IScalar.eq_of_val_eq hr
    have hc : c.val < 3840 := by simp [hl] at hn; omega
    unfold groups.run.differ_loop.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair, lift]
    step as ⟨i, hi⟩; step as ⟨i1, h1⟩
    refine spec_bind (slice_index a i (by omega)) fun p hp => spec_bind (array_index p i1 (by simp; omega)) fun y hy => ?_
    step as ⟨i3, h3⟩; step as ⟨i4, h4⟩
    refine spec_bind (slice_index b i3 (by rw [← h]; omega)) fun p' hp' => spec_bind (array_index p' i4 (by simp; omega)) fun z hz =>
      (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [show z = y by rw [hz, hy, hp', hp, h, h1, h4, hi, h3]]
    simp [IScalar.val, IScalar.bv_or, IScalar.bv_xor]
  · rintro it it' r e h
    unfold groups.run.differ_loop.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem total_call (v : Slice (alloc.vec.Vec U8)) (hl : v.val.length ≤ 32) (h : ∀ a < v.val.length, (v.val[a]!).val.length ≤ 4480) :
    groups.run.total v ⦃ r => r.val ≤ 4480 * 32 ⦄ := by
  have := @usize_big
  unfold groups.run.total groups.run.total_loop
  refine index_loop _ (fun k (r : Usize) => r.val ≤ 4480 * k) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro a it it' r ha e hr
    have ha : a.val < v.val.length := by simpa using ha
    unfold groups.run.total_loop.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (slice_index v a ha) fun w hw => ?_
    have := h _ ha
    rw [← hw] at this
    step as ⟨s, hs⟩
    exact ⟨_, rfl, by simp at hs; omega⟩
  · rintro it it' r e hr
    unfold groups.run.total_loop.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simp at hr; omega⟩
theorem draw_call (N : Usize) (x : groups.run.KeyGen) (kind : U8) (a : Usize) (ha : a.val < 2 ^ 32) :
    groups.run.KeyGen.draw N x kind a ⦃ r => bytes r.val = first (Hk "draw" [bytes x.run.val, le 1 kind.val, le 4 a.val]) N.val ⦄ := by
  unfold groups.run.KeyGen.draw
  simp only [lift, bind_tc_ok, whole_index]
  refine spec_bind (hk_spec _ "draw" (by rw [Array.val_to_slice]; decide) (by simp)) fun x0 h0 => spec_bind (h0.with _) fun x1 h1 =>
    spec_bind (h1.with _) fun x2 h2 => spec_bind (h2.with _) fun x3 h3 => spec_mono (secret_call h3 N) fun r hr => ?_
  simp only [List.nil_append, List.cons_append, Array.val_to_slice, u32_to_le] at hr
  rw [hr, UScalar.cast_val_eq, Nat.mod_eq_of_lt (by simpa using ha), le_one]; rfl
theorem other_call (x : groups.run.KeyGen) (a : Usize) (ha : a.val < 64) : groups.run.KeyGen.other x a ⦃ r => r.val = other x.i.val a.val ⦄ := by
  have := @usize_big
  unfold groups.run.KeyGen.other other
  simp only [lift, bind_tc_ok]
  have := bool_size (decide (a ≥ x.i))
  have := Bool.toNat_le (decide (a ≥ x.i))
  step as ⟨r, hr⟩
  rw [hr, bool_size]
  by_cases c : a.val < x.i.val
  · rw [if_pos c, decide_eq_false (by simpa using c)]; rfl
  · rw [if_neg c, decide_eq_true (by simpa using c)]; rfl
theorem pair_call (x : groups.run.KeyGen) (hi : x.i.val < 32) (a : Usize) (ha : a.val < 31) :
    groups.run.KeyGen.pair x a ⦃ r => r.val = 2 ^ x.i.val ||| 2 ^ other x.i.val a.val ⦄ := by
  unfold groups.run.KeyGen.pair
  refine spec_bind (one_shl _ hi) fun y hy => spec_bind (other_call x a (by omega)) fun j hj =>
    spec_bind (one_shl j (by rw [hj]; unfold other; split_ifs <;> omega)) fun z hz => (spec_ok _).2 ?_
  rw [UScalar.val_or, hy, hz, hj]
end Rn
end Refine.RimeEarned.Groups
