import Refine.RimeEarned.Proof.Pieces.Sets.Calls
/-! # The calls of family.rs -/
noncomputable section
namespace Refine.RimeEarned.Pieces
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped rime_earned.pieces RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
open RimeCappedAny (Parties subsets bitset holding whole Size)
open Basics
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}

omit [rime_earned.Ext] in section
/-- The word with bit j set for each entry j. -/
def word (x : List ℕ) : ℕ := (x.map (2 ^ ·)).sum
theorem word_lt {x : List ℕ} {n : ℕ} (h : x.Nodup) (hn : ∀ j ∈ x, j < n) : word x < 2 ^ n := by
  rw [word, ← List.sum_toFinset _ h]
  exact Nat.geomSum_lt le_rfl fun j hj => hn j (List.mem_toFinset.1 hj)
end
theorem picked_spec (pick : Slice Usize) (up : (nats pick.val).Pairwise (· < ·)) (hb : ∀ j ∈ nats pick.val, j < 64) :
    family.picked pick ⦃ s => s.val = word (nats pick.val) ⦄ := by
  unfold family.picked family.picked_loop
  refine index_loop _ (fun k (s : U64) => s.val = word ((nats pick.val).take k)) _ _ _ _ (by simp) (by simp [word]) ?_ ?_
  · intro i it it' s hi e hs
    have hi : i.val < pick.val.length := by simpa using hi
    have hi' : i.val < (nats pick.val).length := by rwa [nats_length]
    unfold family.picked_loop.body
    simp only [e, bind_tc_ok, lift]
    refine spec_bind (slice_index pick i hi) fun u hu => ?_
    have eu : u.val = (nats pick.val)[i.val] := by rw [hu, ← Picks.size_get, getElem!_pos]
    have lt : u.val < 64 := eu ▸ hb _ (List.getElem_mem hi')
    refine spec_bind (U64.ShiftLeft_spec _ u lt) fun y ⟨hy, _⟩ => ?_
    have ey : y.val = 2 ^ u.val := by
      have : 2 ^ u.val < 2 ^ 64 := Nat.pow_lt_pow_right (by norm_num) lt
      rw [hy, Nat.shiftLeft_eq, U64.size, U64.numBits]
      simp only [UScalarTy.U64_numBits_eq]
      rw [show (1#u64).val = 1 from rfl, one_mul]; exact Nat.mod_eq_of_lt this
    have low : s.val < 2 ^ u.val := by
      rw [hs]
      refine word_lt ((up.imp ne_of_lt).sublist (List.take_sublist _ _)) fun j hj => ?_
      obtain ⟨m, hm, rfl⟩ := List.mem_take_iff_getElem.1 hj
      rw [eu]
      exact List.pairwise_iff_getElem.1 up _ _ _ _ (by omega)
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    have o := Nat.two_pow_add_eq_or_of_lt low 1
    rw [mul_one] at o
    rw [UScalar.val_or, ey, Nat.or_comm, ← o, List.take_add_one, List.getElem?_eq_getElem hi', ← eu, hs]
    simp [word, Nat.add_comm]
  · intro it it' s e hs
    unfold family.picked_loop.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hs, List.take_of_length_le (by simp)]

theorem subsets_spec (ρ : Row) (n k : Usize) (hn : n.val = ρ.N) (h : ρ.N ≤ 19) : family.all n k ⦃ v => AreSets v.val (ρ.sets k.val) ⦄ := by
  have big := @usize_big
  suffices s : family.all n k ⦃ v => nats v.val = (Picks.lists n.val k.val).map word ⦄ by
    refine spec_mono s fun v hv => (are_sets_iff fun S hS => ⟨(mem_sets.1 hS).2.1, fun j hj => ((mem_sets.1 hS).2.2 j hj).1⟩).2 ?_
    rw [hv, Row.sets, ← hn, ← List.map_add_range' (s := 0) (step := 1) (a := 1), Picks.subsets_map, List.map_map]
    exact List.map_congr_left fun y _ => by simp [word, bitset, Function.comp_def]
  have len := Picks.lists_length n.val k.val
  have lb : (Picks.lists n.val k.val).length ≤ 2 ^ 19 :=
    len ▸ (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  unfold family.all
  split_ifs with c
  · have c : n.val < k.val := c
    rw [Nat.choose_eq_zero_of_lt c, List.length_eq_zero_iff] at len
    exact (spec_ok _).2 (by rw [len]; rfl)
  have c : k.val ≤ n.val := Nat.le_of_not_lt c
  refine spec_bind (Picks.first_spec k) fun pick h0 => ?_
  unfold family.all_loop
  refine loop.spec_decr_nat (fun x : alloc.vec.Vec U64 × alloc.vec.Vec Usize × Bool => (Picks.lists n.val k.val).length - x.1.val.length)
    (fun x => nats x.1.val = ((Picks.lists n.val k.val).take x.1.val.length).map word ∧
      (Picks.lists n.val k.val)[x.1.val.length]? = if x.2.2 then some (nats x.2.1.val) else none) _ _ _ ?_
    ⟨by simp [nats], by rw [h0]; exact Picks.lists_zero c⟩
  rintro ⟨out, p, more⟩ ⟨g1, g2⟩
  dsimp only at g1 g2 ⊢
  unfold family.all_loop.body
  split_ifs with d
  · rw [if_pos d] at g2
    obtain ⟨lt, -⟩ := List.getElem?_eq_some_iff.1 g2
    obtain ⟨-, m2, m3⟩ := Picks.mem_lists (List.mem_of_getElem? g2)
    refine spec_bind (picked_spec _ (by rw [deref_val]; exact m2) fun j hj => by rw [deref_val] at hj; have := m3 j hj; omega) fun s hs => ?_
    refine spec_bind (alloc.vec.Vec.push_spec out s (by omega)) fun out1 ho => ?_
    rw [deref_val] at hs
    have l1 : out1.val.length = out.val.length + 1 := by simp [ho]
    simp only [lift, alloc.vec.Vec.deref_mut, bind_tc_ok]
    refine spec_bind (Picks.next_spec n (by omega) p.slice g2) fun ⟨m, r⟩ hr => (spec_ok _).2 ⟨⟨?_, ?_⟩, by dsimp only; omega⟩
    · dsimp only
      rw [l1, List.take_add_one, g2, List.map_append, ← g1, ho, nats_append]
      simp [nats, hs]
    · dsimp only at hr ⊢
      rw [l1]; exact hr
  · rw [if_neg d, List.getElem?_eq_none_iff] at g2
    exact (spec_ok _).2 (g1.trans (by rw [List.take_of_length_le g2]))
theorem g_spec (h : IsRow x ρ) : params.Row.holders x ⦃ r => r.val = ρ.g ⦄ := RimeEarned.holders_spec h.first
theorem holders_spec (h : IsRow x ρ) : family.holders x ⦃ v => AreSets v.val ρ.holders ⦄ := by
  unfold family.holders
  refine spec_bind (g_spec h) fun b hb => spec_mono (subsets_spec ρ _ b h.n h.counted.N.2) fun v hv => ?_
  rwa [hb] at hv
theorem held_spec (h : IsRow x ρ) {i : ℕ} (hi : 1 ≤ i ∧ i ≤ ρ.N) : family.held x ⦃ n => n.val = (ρ.held i).length ⦄ := by
  have := h.counted.N; have := h.counted.g; have := h.n
  unfold family.held
  step as ⟨a, ha⟩
  refine spec_bind (g_spec h) fun b hb => ?_
  step as ⟨c, hc⟩
  refine spec_mono (choose_spec a c (by omega)) fun r hr => ?_
  rw [hr, held_length ρ hi, ha, h.n, show c.val = ρ.N - ρ.T by omega]
theorem groups_spec (h : IsRow x ρ) : family.groups x ⦃ v => AreSets v.val ρ.groups ⦄ := by
  have big := @usize_big
  have hs := h.forall₂
  have l := hs.length_eq
  have hg := h.counted.groups.1
  unfold family.groups family.groups_loop
  refine index_loop _ (fun k (v : alloc.vec.Vec U64) => AreSets v.val ((ρ.sizes.take k).flatMap (ρ.sets ·.k))) _ _ _ _ (by simp)
    (by simp [AreSets]) ?_ ?_
  · intro i it it' v hi e hv
    have hi : i.val < x.sizes.val.length := by simpa using hi
    have hi' : i.val < ρ.sizes.length := l ▸ hi
    have t : ρ.sizes.take (i.val + 1) = ρ.sizes.take i.val ++ [ρ.sizes[i.val]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hi']; rfl
    have b : ((ρ.sizes.take (i.val + 1)).flatMap (ρ.sets ·.k)).length ≤ 43795 :=
      ((List.take_sublist _ _).flatMap _).length_le.trans hg
    unfold family.groups_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨s, es⟩
    refine spec_bind (subsets_spec ρ _ s.k h.n h.counted.N.2) fun w hw => ?_
    have ek : s.k.val = ρ.sizes[i.val].k := by rw [es]; exact (hs.get hi hi').1
    rw [t, List.flatMap_append, List.flatMap_singleton] at b ⊢
    rw [ek] at hw
    have l1 := hv.length_eq; have l2 := hw.length_eq
    rw [List.length_append] at b
    refine spec_bind (extend_spec' _ (fun _ => rfl) _ _ (by simp; omega)) fun u hu => (spec_ok _).2 ?_
    exact ⟨_, rfl, by rw [hu, deref_val]; exact List.rel_append hv hw⟩
  · intro it it' v e hv
    unfold family.groups_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [l])] at hv⟩
theorem pick_spec (v : Slice U64) (at' : Slice Usize) {L} (hv : AreSets v.val L) (h : ∀ m ∈ nats at'.val, m < L.length) :
    family.pick v at' ⦃ r => AreSets r.val ((nats at'.val).map (L[·]!)) ⦄ := by
  have l := hv.length_eq
  have := at'.property
  unfold family.pick family.pick_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec U64) => AreSets r.val (((nats at'.val).take k).map (L[·]!))) _ _ _ _ (by simp)
    (by simp [AreSets, with_capacity_val]) ?_ ?_
  · intro i it it' r hi e hr
    have hi : i.val < at'.val.length := by simpa using hi
    have lr : r.val.length ≤ i.val := by rw [hr.length_eq]; simp
    unfold family.pick_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (slice_index at' i hi) fun m hm => ?_
    have em : (nats at'.val)[i.val]! = m.val := by rw [hm]; simp [nats, getElem!_pos, hi]
    have b : m.val < L.length := h _ (em ▸ get_mem (by simpa using hi))
    refine spec_bind (slice_index v m (by omega)) fun s hs => ?_
    step as ⟨u, hu⟩
    refine ⟨_, rfl, ?_⟩
    rw [hu, take_succ_get _ _ (by simpa using hi), List.map_append, em, hs]
    exact List.rel_append hr (.cons (hv.at b) .nil)
  · intro it it' r e hr
    unfold family.pick_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at hr⟩
omit [rime_earned.Ext] in
theorem holding_pick (L : List Parties) (i : ℕ) : (holding L [i]).map (L[·]!) = L.filter (i ∈ ·) := by
  have e : L = (List.range L.length).map (L[·]!) := List.ext_getElem (by simp) fun j h _ => by simp [h]
  conv_rhs => rw [e, List.filter_map]
  simp [holding, Function.comp_def]
theorem quorums_spec (h : IsRow x ρ) (i : U16) (hi : 1 ≤ i.val ∧ i.val ≤ ρ.N) :
    family.quorums x i ⦃ v => AreSets v.val ((ρ.sets ρ.T).filter (i.val ∈ ·)) ⦄ := by
  have hN := h.counted.N
  unfold family.quorums
  refine spec_bind (subsets_spec ρ _ x.t h.n hN.2) fun all ha => spec_bind (one_spec i (by omega)) fun o ho => ?_
  rw [h.t, ← deref_val] at ha
  refine spec_bind (holding_spec _ ha ho.1) fun v hv => ?_
  rw [← deref_val] at hv
  refine spec_mono (pick_spec _ _ ha fun m hm => (mem_holding.1 (hv ▸ hm)).1) fun r hr => ?_
  rwa [hv, holding_pick] at hr
theorem dealt_spec (hρ : ρ ∈ rows) (v : Slice U64) (hv : AreSets v.val ρ.holders) (i l : U16) (hi : 1 ≤ i.val) :
    family.dealt v i l ⦃ r => nats r.val = ρ.dealt i.val l.val ⦄ := by
  have len := hv.length_eq
  have := v.property
  let P (m : ℕ) : Prop := l.val ≠ i.val ∧ ρ.holders[m]!.headD 0 = i.val ∧ l.val ∈ ρ.holders[m]!
  unfold family.dealt family.dealt_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec Usize) => nats r.val = (List.range k).filter (P ·)) _ _ _ _ (by simp) (by simp [nats]) ?_ ?_
  · intro m it it' r hm e hr
    have hm : m.val < v.val.length := by simpa using hm
    have b : r.val.length ≤ m.val := by
      rw [← nats_length, hr]; exact (List.length_filter_le _ _).trans (by simp)
    have s := hv.at (m := m.val) (by omega)
    have ne : ρ.holders[m.val]! ≠ [] := fun z => by
      have a := (mem_sets.1 (get_mem (l := ρ.holders) (j := m.val) (by omega))).1
      have := (rows_counted ρ hρ).g
      rw [z] at a; simp at a; omega
    have no (c : ¬ P m.val) : (ok (cont (it', r)) : Result (ControlFlow (Span × alloc.vec.Vec Usize) (alloc.vec.Vec Usize)))
        ⦃ z => ∃ s', z = cont (it', s') ∧ nats s'.val = (List.range (m.val + 1)).filter (P ·) ⦄ := (spec_ok _).2 ⟨_, rfl, by
      rw [List.range_succ, List.filter_append, ← hr, List.filter_cons_of_neg (by simpa only [decide_eq_true_eq] using c)]; simp⟩
    unfold family.dealt_loop.body
    simp only [e, bind_tc_ok]
    split_ifs with c1
    · refine spec_bind (slice_index v m hm) fun u hu => spec_bind (least_spec (hu ▸ s) ne) fun a ha => ?_
      split_ifs with c2
      · refine spec_bind (slice_index v m hm) fun u hu => spec_bind (has_spec (hu ▸ s).1 l) fun b hb => ?_
        split_ifs with c3
        · step as ⟨w, hw⟩
          have p : P m.val := ⟨by simpa [UScalar.eq_equiv] using c1, by rw [← ha, c2], hb.1 c3⟩
          exact ⟨_, rfl, by
            rw [List.range_succ, List.filter_append, ← hr, List.filter_cons_of_pos (by simpa only [decide_eq_true_eq] using p)]
            simp [hw, nats]⟩
        · exact no fun p => c3 (hb.2 p.2.2)
      · exact no fun p => c2 (UScalar.eq_of_val_eq (ha.trans p.2.1))
    · exact no fun p => c1 (by simpa [UScalar.eq_equiv] using p.1)
  · intro it it' r e hr
    unfold family.dealt_loop.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hr, Row.dealt, Row.held, holding, List.filter_filter, ← len]
    refine List.filter_congr fun m _ => ?_
    have : ρ.holders[m]!.headD 0 = i.val ↔ ρ.holders[m]!.head? = some i.val := by
      cases ρ.holders[m]! <;> simp; omega
    simp only [P, this, List.cons_subset, List.nil_subset, and_true, ← Bool.decide_and, decide_eq_decide]
    tauto
end Refine.RimeEarned.Pieces
