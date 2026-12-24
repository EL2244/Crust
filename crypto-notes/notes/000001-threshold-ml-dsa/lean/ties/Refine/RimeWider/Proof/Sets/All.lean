import Refine.RimeWider.Proof.Sets.Choose
/-! # The call lists::all -/
noncomputable section
namespace Refine.RimeWider
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first blocks unpackAt word fqs IsMat IsPick chal Picked hat polys)
open AllLive (coef shift wt Filter)
open Refine.Mldsa (Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix IsPublicOn)
open Refine.Gauss (IsShape flat)
open AllLive.Tie (slice_index get_set ext_get)
open Sets

theorem Sets.all_nats_get (l : List Usize) (j : ℕ) : (nats l)[j]! = (l[j]!).val := by
  simp only [nats, List.getElem!_eq_getElem?_getD, List.getElem?_map]
  cases l[j]? <;> rfl
/-- The word with bit j set for each entry j. -/
def Sets.all_word (x : List ℕ) : ℕ := (x.map (2 ^ ·)).sum
theorem Sets.all_word_lt {x : List ℕ} {n : ℕ} (h : x.Nodup) (hn : ∀ j ∈ x, j < n) : all_word x < 2 ^ n := by
  rw [all_word, ← List.sum_toFinset _ h]
  exact Nat.geomSum_lt le_rfl fun j hj => hn j (List.mem_toFinset.1 hj)
theorem Sets.all_word_bitset {x : List ℕ} (h : x.Nodup) : bitset (x.map (1 + ·)).toFinset = all_word x := by
  rw [bitset, List.sum_toFinset _ (h.map fun _ _ e => Nat.add_left_cancel e), List.map_map, all_word]
  exact congrArg List.sum (List.map_congr_left fun j _ => by simp)

theorem Sets.all_picked_spec (pick : Slice Usize) (up : (nats pick.val).Pairwise (· < ·)) (hb : ∀ j ∈ nats pick.val, j < 64) :
    lists.picked pick ⦃ s => s.val = all_word (nats pick.val) ⦄ := by
  unfold lists.picked lists.picked_loop
  refine index_loop _ (fun k (s : U64) => s.val = all_word ((nats pick.val).take k)) _ _ _ _ (by simp) (by simp [all_word]) ?_ ?_
  · intro i it it' s hi e hs
    have hi : i.val < pick.val.length := by simpa using hi
    have hi' : i.val < (nats pick.val).length := by rwa [nats_length]
    unfold lists.picked_loop.body
    simp only [e, bind_tc_ok, lift]
    refine spec_bind (slice_index pick i hi) fun u hu => ?_
    have eu : u.val = (nats pick.val)[i.val] := by rw [hu, ← all_nats_get, getElem!_pos]
    have lt : u.val < 64 := eu ▸ hb _ (List.getElem_mem hi')
    refine spec_bind (U64.ShiftLeft_spec _ u lt) fun y ⟨hy, _⟩ => ?_
    have ey : y.val = 2 ^ u.val := by
      have : 2 ^ u.val < 2 ^ 64 := Nat.pow_lt_pow_right (by norm_num) lt
      rw [hy, Nat.shiftLeft_eq, U64.size, U64.numBits]
      simp only [UScalarTy.U64_numBits_eq]
      rw [show (1#u64).val = 1 from rfl, one_mul]; exact Nat.mod_eq_of_lt this
    have low : s.val < 2 ^ u.val := by
      rw [hs]
      refine all_word_lt ((up.imp ne_of_lt).sublist (List.take_sublist _ _)) fun j hj => ?_
      obtain ⟨m, hm, rfl⟩ := List.mem_take_iff_getElem.1 hj
      rw [eu]
      exact List.pairwise_iff_getElem.1 up _ _ _ _ (by omega)
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    have o := Nat.two_pow_add_eq_or_of_lt low 1
    rw [mul_one] at o
    rw [UScalar.val_or, ey, Nat.or_comm, ← o, List.take_add_one, List.getElem?_eq_getElem hi', ← eu, hs]
    simp [all_word, Nat.add_comm]
  · intro it it' s e hs
    unfold lists.picked_loop.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hs, List.take_of_length_le (by simp)]

theorem Sets.all_rising_spec (pick : Slice Usize) (n : Usize) (hn : pick.val.length ≤ n.val) : lists.rising pick n ⦃ a =>
    a.val ≤ pick.val.length ∧ (∀ j, a.val ≤ j → j < pick.val.length → (nats pick.val)[j]! = n.val - pick.val.length + j) ∧
      (a.val ≠ 0 → (nats pick.val)[a.val - 1]! ≠ n.val - pick.val.length + a.val - 1) ⦄ := by
  unfold lists.rising lists.rising_loop
  refine loop.spec_decr_nat (fun a : Usize => a.val) (fun a => a.val ≤ pick.val.length ∧
    ∀ j, a.val ≤ j → j < pick.val.length → (nats pick.val)[j]! = n.val - pick.val.length + j) _ _ _ ?_
    ⟨by simp, fun j h h' => by simp at h; omega⟩
  rintro a ⟨h1, h2⟩
  unfold lists.rising_loop.body
  split_ifs with c
  · have c : 0 < a.val := c
    step as ⟨i, hi⟩
    refine spec_bind (slice_index pick i (by omega)) fun u hu => ?_
    have eu : u.val = (nats pick.val)[a.val - 1]! := by rw [hu, all_nats_get, hi]
    have el : (Slice.len pick).val = pick.val.length := by simp
    have := n.hBounds
    step as ⟨i3, h3⟩
    step as ⟨i4, h4⟩
    step as ⟨i5, h5⟩
    split_ifs with d
    · have d : u.val = i5.val := congrArg UScalar.val d
      step as ⟨a1, ha1⟩
      refine ⟨by omega, fun j hj hj' => ?_, by omega⟩
      by_cases q : j = a.val - 1
      · rw [q, ← eu]; omega
      · exact h2 j (by omega) hj'
    · have d : u.val ≠ i5.val := fun q => d (UScalar.eq_of_val_eq q)
      exact (spec_ok _).2 ⟨h1, h2, fun _ => by rw [← eu]; omega⟩
  · have c : ¬ 0 < a.val := c
    exact (spec_ok _).2 ⟨h1, h2, fun q => by omega⟩

theorem Sets.all_raise_spec (pick : Slice Usize) (a : Usize) (h1 : 1 ≤ a.val) (ha : a.val ≤ pick.val.length)
    (hl : pick.val.length ≤ 64) (hb : (nats pick.val)[a.val - 1]! < 64) : lists.raise pick a ⦃ r => nats r.val =
      (nats pick.val).take (a.val - 1) ++ List.range' ((nats pick.val)[a.val - 1]! + 1) (pick.val.length - a.val + 1) ⦄ := by
  have big : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  unfold lists.raise lists.raise_loop
  step as ⟨i, hi⟩
  refine spec_bind (slice_index pick i (by omega)) fun u hu => ?_
  have eu : u.val = (nats pick.val)[a.val - 1]! := by rw [hu, all_nats_get, hi]
  rw [← eu] at hb ⊢
  step as ⟨w, hw⟩
  step as ⟨p, hp⟩
  have lp : p.val.length = pick.val.length := by simp [hp]
  refine index_loop _ (fun k (r : Slice Usize) => a.val ≤ k ∧ r.val.length = pick.val.length ∧
    ∀ j < k, (r.val[j]!).val = if j < a.val - 1 then (pick.val[j]!).val else u.val + 1 + (j - (a.val - 1))) _ _ _ _
    (by simp [lp, ha]) ⟨le_rfl, lp, fun j hj => ?_⟩ ?_ ?_
  · rw [hp, Slice.set_val_eq, get_set _ _ _ _ (by omega)]
    split_ifs <;> first | rfl | omega
  · rintro b it it' r hb' e ⟨g0, g1, g2⟩
    have hb' : b.val < pick.val.length := by simpa [lp] using hb'
    unfold lists.raise_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨c, hc⟩
    refine spec_bind (slice_index r c (by omega)) fun v hv => ?_
    have ev := g2 c.val (by omega)
    rw [← hv, if_neg (by omega)] at ev
    step as ⟨z, hz⟩
    step as ⟨r', hr'⟩
    refine ⟨_, rfl, by omega, by simp [hr', g1], fun j hj => ?_⟩
    rw [hr', Slice.set_val_eq, get_set _ _ _ _ (by omega)]
    by_cases q : j = b.val
    · rw [if_pos q, if_neg (by omega)]; omega
    · rw [if_neg q]; exact g2 j (by omega)
  · rintro it it' r e ⟨-, g1, g2⟩
    unfold lists.raise_loop.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ext_get (by simp [g1]; omega) fun j hj => ?_⟩
    rw [nats_length, g1] at hj
    rw [all_nats_get, g2 j (by simpa [lp] using hj), List.getElem!_eq_getElem?_getD (l := _ ++ _), List.getElem?_append,
      List.length_take, nats_length, min_eq_left (by omega)]
    split_ifs with c
    · rw [List.getElem?_take, if_pos c, ← List.getElem!_eq_getElem?_getD, all_nats_get]
    · rw [List.getElem?_range' (by omega)]; simp

theorem Sets.all_start_spec (count : Usize) (pick : alloc.vec.Vec Usize) (h : pick.val.length = count.val) :
    lists.all_loop0 ⟨0#usize, count⟩ pick ⦃ r => nats r.val = List.range' 0 count.val ⦄ := by
  unfold lists.all_loop0
  refine index_loop _ (fun k (r : alloc.vec.Vec Usize) => r.val.length = count.val ∧ ∀ j < k, (r.val[j]!).val = j) _ _ _ _
    (by simp) ⟨h, fun j hj => by simp at hj⟩ ?_ ?_
  · rintro i it it' r hi e ⟨g1, g2⟩
    unfold lists.all_loop0.body
    simp only [e, bind_tc_ok]
    step as ⟨x, back, _, hback⟩
    refine ⟨_, rfl, by simp [hback, g1], fun j hj => ?_⟩
    rw [hback, alloc.vec.Vec.set_val_eq, get_set _ _ _ _ (by omega)]
    by_cases q : j = i.val
    · rw [if_pos q, q]
    · rw [if_neg q]; exact g2 j (by omega)
  · rintro it it' r e ⟨g1, g2⟩
    unfold lists.all_loop0.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ext_get (by simp [g1]) fun j hj => ?_⟩
    rw [nats_length, g1] at hj
    rw [all_nats_get, g2 j hj, List.getElem!_eq_getElem?_getD, List.getElem?_range' hj]; simp

theorem Sets.all_walk_spec (n : Usize) (k : ℕ) (hn : n.val ≤ 64) (hk : k ≤ n.val) (hc : n.val.choose k < 2 ^ 31)
    (pick : alloc.vec.Vec Usize) (h : nats pick.val = List.range' 0 k) : lists.all_loop1 n (alloc.vec.Vec.new U64) pick true
      ⦃ v => nats v.val = (sublists k (List.range' 0 n.val)).map all_word ⦄ := by
  have big : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac
  obtain ⟨link, hd⟩ := all_linked n.val n.val 0 k (by omega) hk
  have len : (sublists k (List.range' 0 n.val)).length = n.val.choose k := by rw [all_sublists_length, List.length_range']
  have mem : ∀ x ∈ sublists k (List.range' 0 n.val), x.length = k ∧ x.Pairwise (· < ·) ∧ ∀ j ∈ x, j < n.val := fun x hx => by
    obtain ⟨s, e⟩ := (all_mem_sublists _ _ x).1 hx
    exact ⟨e, (List.pairwise_lt_range' ..).sublist s, fun j hj => by have := List.mem_range'_1.1 (s.subset hj); omega⟩
  generalize sublists k (List.range' 0 n.val) = L at *
  unfold lists.all_loop1
  refine loop.spec_decr_nat (fun x : alloc.vec.Vec U64 × alloc.vec.Vec Usize × Bool => L.length - x.1.val.length)
    (fun x => nats x.1.val = (L.take x.1.val.length).map all_word ∧
      L[x.1.val.length]? = if x.2.2 then some (nats x.2.1.val) else none) _ _ _ ?_
    ⟨by simp [nats], by rw [h, ← hd, List.head?_eq_getElem?]; rfl⟩
  rintro ⟨out, p, more⟩ ⟨g1, g2⟩
  dsimp only at g1 g2 ⊢
  unfold lists.all_loop1.body
  split_ifs with c
  · rw [if_pos c] at g2
    obtain ⟨lt, -⟩ := List.getElem?_eq_some_iff.1 g2
    obtain ⟨m1, m2, m3⟩ := mem _ (List.mem_of_getElem? g2)
    rw [nats_length] at m1
    have dv : (alloc.vec.Vec.deref p).val = p.val := Slice.from_val ..
    refine spec_bind (all_picked_spec _ (dv ▸ m2) fun j hj => (m3 j (dv ▸ hj)).trans_le hn) fun s hs => ?_
    refine spec_bind (alloc.vec.Vec.push_spec out s (by omega)) fun out1 ho => ?_
    refine spec_bind (all_rising_spec _ n (by rw [dv]; omega)) fun a ⟨a1, a2, a3⟩ => ?_
    rw [dv] at hs a1 a2 a3
    have l1 : out1.val.length = out.val.length + 1 := by simp [ho]
    have g1' : nats out1.val = (L.take out1.val.length).map all_word := by
      rw [l1, List.take_add_one, g2, List.map_append, ← g1, ho, nats_append]
      simp [nats, hs]
    have nx := (all_linked_get n.val L _ _ link g2).symm.trans
      (all_next_eq n.val (nats p.val) a.val (by rw [nats_length]; omega) (by rwa [nats_length]) (by rwa [nats_length])
        (by rwa [nats_length]))
    split_ifs with d
    · have d : a.val ≠ 0 := by simpa [UScalar.eq_equiv] using d
      have lt64 : (nats p.val)[a.val - 1]! < 64 := by
        have q : a.val - 1 < (nats p.val).length := by rw [nats_length]; omega
        rw [getElem!_pos (nats p.val) _ q]; exact (m3 _ (List.getElem_mem q)).trans_le hn
      simp only [lift, alloc.vec.Vec.deref_mut, bind_tc_ok]
      refine spec_bind (all_raise_spec p.slice a (by omega) a1 (by show p.val.length ≤ 64; omega) lt64) fun r hr => ?_
      refine (spec_ok _).2 ⟨⟨g1', ?_⟩, by dsimp only; omega⟩
      rw [if_neg d, nats_length] at nx
      dsimp only
      rw [l1, nx]
      exact congrArg some hr.symm
    · have d : a.val = 0 := by simpa [UScalar.eq_equiv] using d
      refine (spec_ok _).2 ⟨⟨g1', ?_⟩, by dsimp only; omega⟩
      rw [if_pos d] at nx
      dsimp only
      rw [l1, nx]; rfl
  · rw [if_neg c, List.getElem?_eq_none_iff] at g2
    exact (spec_ok _).2 (g1.trans (by rw [List.take_of_length_le g2]))

theorem all_spec (n count : U16) (h : n.val ≤ 64) (hc : n.val.choose count.val < 2 ^ 31) :
    lists.all n count ⦃ v => IsSets v.val (allSets n.val count.val) ⦄ := by
  unfold lists.all
  simp only [lift, bind_tc_ok]
  have e1 := core.convert.num.FromUsizeU16.from_val_eq n
  have e2 := core.convert.num.FromUsizeU16.from_val_eq count
  generalize core.convert.num.FromUsizeU16.from n = n1 at *
  generalize core.convert.num.FromUsizeU16.from count = c1 at *
  split_ifs with c
  · have c : n1.val < c1.val := c
    have z : allSets n.val count.val = [] := by
      rw [← List.length_eq_zero_iff, allSets_length, Nat.choose_eq_zero_of_lt (by omega)]
    exact (spec_ok _).2 (by rw [IsSets, z]; rfl)
  · have c : ¬ n1.val < c1.val := c
    refine spec_bind (alloc.vec.from_elem_spec _ _ c1 rfl) fun p hp => ?_
    refine spec_bind (all_start_spec c1 p hp.2) fun p1 h1 => ?_
    refine spec_mono (all_walk_spec n1 c1.val (by omega) (by omega) (by rwa [e1, e2]) p1 h1) fun v hv => ?_
    rw [IsSets, hv, allSets, e1, e2, ← List.map_add_range' (s := 0) (step := 1) (a := 1), all_sublists_map, List.map_map, List.map_map]
    refine List.map_congr_left fun x hx => (all_word_bitset ?_).symm
    exact (List.nodup_range' ..).sublist ((all_mem_sublists _ _ x).1 hx).1
end Refine.RimeWider
