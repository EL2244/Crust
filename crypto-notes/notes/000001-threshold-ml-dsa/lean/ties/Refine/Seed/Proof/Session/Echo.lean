import Refine.Seed.Proof.Session.Coin

/-! # The step that lists the files and echoes all that counts -/

namespace Refine.Seed.Session.Proof

open Aeneas Aeneas.Std Aeneas.Std.WP varve Refine.Seed Refine.Seed.Session Classical
open Finset Refine.Seed.Proof Rust Result ControlFlow
open _root_.Seed (through hankel)
open _root_.Seed.Session (Member Point Pairs dom members dealers missing nodes runOf)
attribute [local irreducible] rising List.ofFn

open _root_.Seed.Session (share column Whole echoCtx countedCtx File)

theorem range_mul {β : Type} (n h : ℕ) (g : ℕ → ℕ → List β) :
    ((List.range (n * h)).flatMap fun a => g (a / h) (a % h)) = (List.range n).flatMap fun j => (List.range h).flatMap (g j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, List.range_add, List.flatMap_append, ih, List.range_succ, List.flatMap_append, List.flatMap_singleton,
      List.flatMap_map]
    congr 1
    refine List.flatMap_congr fun k hk => ?_
    have := List.mem_range.1 hk
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.mul_add_mod, Nat.div_eq_of_lt this, Nat.mod_eq_of_lt this, Nat.add_zero]

theorem flatMap_getD {α β : Type} (l : List α) (d : α) (g : α → List β) :
    l.flatMap g = (List.range l.length).flatMap fun k => g (l.getD k d) := by
  have e : (List.range l.length).map (l.getD · d) = l := List.ext_getElem (by simp) fun k _ h => by simp [List.getElem?_eq_getElem h]
  conv_lhs => rw [← e, List.flatMap_map]

theorem flatMap_idx {β : Type} {l : List F} (h : l.Nodup) (g : ℕ → List β) :
    (l.flatMap fun j => g (l.idxOf j)) = (List.range l.length).flatMap g := by
  rw [flatMap_getD l 0]
  exact List.flatMap_congr fun k hk => by rw [List.getD_eq_getElem _ _ (List.mem_range.1 hk), h.idxOf_getElem]

theorem take_filter {α : Type} (l : List α) (a : α) (g : α → Bool) (n : ℕ) : ((l ++ [a]).filter g).take n =
    if ((l.filter g).take n).length < n ∧ g a then (l.filter g).take n ++ [a] else (l.filter g).take n := by
  rw [List.filter_append, List.take_append, List.length_take]
  by_cases c : g a
  · rw [List.filter_cons_of_pos c, List.filter_nil]
    split_ifs with d
    · rw [List.take_of_length_le (l := [a]) (by simp; omega)]
    · rw [show n - (l.filter g).length = 0 by simp [c] at d; omega]; simp
  · rw [List.filter_cons_of_neg c, if_neg fun d => c d.2]; simp

/-- The bytes of a file for one missing party, and the values in them. -/
def each (st : setup.Setup) : ℕ := 1568 + packedLen (pairsLen st.plan)
def valuesAt (st : setup.Setup) (b : List ℕ) (k : ℕ) : Option (List F) :=
  unpackF ((b.drop (each st * k + 1568)).take (each st - 1568)) (pairsLen st.plan)
def Filed (st : setup.Setup) (n : ℕ) (b : List ℕ) : Prop := b.length = each st * n ∧ ∀ k < n, (valuesAt st b k).isSome
/-- The file that well-formed bytes hold for the parties of M. -/
def fileIn (st : setup.Setup) (M : Finset F) (b : List ℕ) : File (model st) (types st) := fun j =>
  if j ∈ M then some ((b.drop (each st * (rising M).idxOf j)).take 1568,
    pairsOf st ((valuesAt st b ((rising M).idxOf j)).getD [])) else none

attribute [local irreducible] each

section
variable {st : setup.Setup} (hp : PlanOk st.plan)
include hp

theorem each_le : each st ≤ 2 ^ 28 := by have := pairsLen_le hp; unfold each packedLen; omega

theorem Filed.list {n b} (h : Filed st n b) {k : ℕ} (hk : k < n) :
    pairsList (pairsOf st ((valuesAt st b k).getD [])) = (valuesAt st b k).getD [] ∧ ((∀ x ∈ b, x < 256) →
      packF ((valuesAt st b k).getD []) = (b.drop (each st * k + 1568)).take (each st - 1568)) := by
  obtain ⟨l, e⟩ := Option.isSome_iff_exists.1 (h.2 k hk)
  obtain ⟨-, a2, a3⟩ := unpackF_some e
  rw [e, Option.getD_some, list_pairsOf hp _ a2.ge, List.take_of_length_le a2.le]
  exact ⟨rfl, fun hb => a3 fun x hx => hb x (List.mem_of_mem_drop (List.mem_of_mem_take hx))⟩

theorem fileBytes_in (hn : st.n.val ≤ 128) {M : Finset F} (hM : M ⊆ (model st).committee ()) {b : List ℕ} (h : Filed st #M b)
    (hb : ∀ x ∈ b, x < 256) : fileBytes (fileIn st M b) = b := by
  have e : present (parties st) (fileIn st M b) = (rising M).map fun j => (j, (b.drop (each st * (rising M).idxOf j)).take 1568,
      pairsOf st ((valuesAt st b ((rising M).idxOf j)).getD [])) := by
    rw [← present_total (rising M) (fileIn st M b) _ fun j hj => if_pos (mem_rising.1 hj)]
    exact present_congr (parties_rises hn) (rising_rises M) fun j a => by
      rw [mem_parties hn, mem_rising]
      exact and_congr_left fun c => by
        have : j ∈ M := by by_contra d; rw [fileIn, if_neg d] at c; cases c
        exact iff_of_true (hM this) this
  have := (flatMap_slices b (each st * ·) (fun _ => each st) #M fun _ _ => Nat.mul_succ ..).1
  rw [Nat.mul_zero, List.drop_zero, Nat.sub_zero, List.take_of_length_le h.1.le] at this
  rw [fileBytes, e, List.flatMap_map, flatMap_idx (rising_rises M).nodup fun k => (b.drop (each st * k)).take 1568 ++
    packF (pairsList (pairsOf st ((valuesAt st b k).getD []))), rising_length]
  refine Eq.trans ?_ this
  clear this
  refine List.flatMap_congr fun k hk => ?_
  obtain ⟨a1, a2⟩ := h.list hp (List.mem_range.1 hk)
  rw [a1, a2 hb, ← List.drop_drop]
  exact (List.take_add (i := 1568) (j := each st - 1568)).symm.trans 
    (by rw [show 1568 + (each st - 1568) = each st by unfold each; omega])

theorem read_file_is (big : 2 ^ 63 ≤ Usize.max) (n : Usize) (hn : n.val ≤ 128) (body : Slice U8) :
    session.read_file st n body ⦃ o => match o with
      | none => ¬ Filed st n.val (nats body.val)
      | some v => Filed st n.val (nats body.val) ∧
          Are v.val ((List.range n.val).map fun k => (valuesAt st (nats body.val) k).getD []) ⦄ := by
  have L := pairsLen_le hp
  have E := each_le hp
  have hC := capsule_val
  unfold session.read_file session.read_file_loop
  (try dsimp only); refine spec_bind (pairs_len_call hp) ?_; rintro len hlen
  (try dsimp only); refine spec_bind (packed_len_spec len (by unfold packedLen; omega)) ?_; rintro i hi
  have li : i.val ≤ 2 ^ 28 := by rw [hi]; unfold packedLen; omega
  step as ⟨e, he⟩
  have ee : e.val = each st := by rw [he, hC, hi, hlen, each]
  have : e.val * n.val ≤ 2 ^ 28 * 128 := Nat.mul_le_mul (by omega) hn
  step as ⟨i2, hi2⟩
  split
  · exact ret fun a => by have := a.1; rw [Rust.nats_length, ← ee] at this; scalar_tac
  rename_i c
  have c : body.val.length = each st * n.val := by rw [← ee]; scalar_tac
  refine span_loop stepsSize _ (fun k (v : alloc.vec.Vec (alloc.vec.Vec U16)) => (∀ j < k, (valuesAt st (nats body.val) j).isSome) ∧
    Are v.val ((List.range k).map fun k => (valuesAt st (nats body.val) k).getD [])) _ _ _ _ ⟨by simp, rfl⟩ ?_ ?_
  · rintro j it it' v - hj e' ⟨a1, a2⟩
    have l := a2.len
    rw [List.length_map, List.length_range] at l
    have m1 : e.val * (j.val + 1) ≤ e.val * n.val := Nat.mul_le_mul_left _ hj
    have m2 : e.val * (j.val + 1) = e.val * j.val + e.val := Nat.mul_succ ..
    unfold session.read_file_loop.body
    simp only [e']
    simp only [wraps, bind_tc_ok, uncurry_apply_pair]
    step as ⟨k0, hk0⟩
    step as ⟨k1, hk1⟩
    step as ⟨k2, hk2⟩
    step as ⟨k3, hk3⟩
    have e3 : k3.val = e.val * j.val + e.val := by rw [hk3, hk2, m2]
    rw [← ee] at c
    step as ⟨s, e1, e2⟩
    (try dsimp only); refine spec_bind (unpack_is s len (by unfold packedLen; omega)) ?_; rintro o ho
    rw [e1, nats_slice, hk1, hk0, hC, show k3.val - (e.val * j.val + 1568) = e.val - 1568 by omega, ee, hlen, ← valuesAt] at ho
    cases hv : valuesAt st (nats body.val) j.val with
    | none =>
      rw [hv] at ho; subst ho; simp only [wraps, bind_tc_ok, uncurry_apply_pair]
      exact ret (.inr ⟨_, rfl, fun a => by simpa [hv] using a.2 _ hj⟩)
    | some y =>
      rw [hv] at ho
      obtain ⟨w, rfl, hw⟩ := ho
      simp only [wraps, bind_tc_ok, uncurry_apply_pair]
      step as ⟨v1, e4⟩
      refine .inl ⟨_, rfl, fun k hk => ?_, ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hk with c | rfl
        exacts [a1 k c, by simp [hv]]
      · rw [e4, List.range_succ, List.map_append]; exact a2.concat (by simp only [hv]; exact hw)
  · rintro it it' v e' a
    unfold session.read_file_loop.body
    simp only [e', bind_tc_ok]
    rw [show max (0#usize : Usize).val n.val = n.val by simp] at a
    exact ⟨_, rfl, ⟨by rw [Rust.nats_length]; exact c, a.1⟩, a.2⟩

theorem whole_files_is (big : 2 ^ 63 ≤ Usize.max) (hf : st.f.val ≤ 42) (ms : Slice U16) (n : Usize) (hn : n.val ≤ 128)
    (ps : Slice log.Post) (b : Slice U8) (hw : ∀ p ∈ ps.val, Within b.val p.body) :
    session.whole_files st ms n ps b ⦃ y =>
      let C := (ps.val.filter fun p => p.parts.val = [] ∧ p.sender.val ∈ nats ms.val ∧ Filed st n.val (spanOf b.val p.body)).take
        (2 * st.f.val + 1)
      y.1.val.map (fun i => ps.val[i.val]?) = C.map some ∧ y.2.val.map (·.val.map words) = C.map fun p =>
        ((List.range n.val).map fun k => (valuesAt st (spanOf b.val p.body) k).getD []).map residues ⦄ := by
  unfold session.whole_files session.whole_files_loop
  generalize hg : (fun p : log.Post => decide (p.parts.val = [] ∧ p.sender.val ∈ nats ms.val ∧
    Filed st n.val (spanOf b.val p.body))) = g
  refine index_loop _ (fun k (y : alloc.vec.Vec Usize × alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec U16))) =>
    y.1.val.map (fun i => ps.val[i.val]?) = (((ps.val.take k).filter g).take (2 * st.f.val + 1)).map some ∧
    y.2.val.map (·.val.map words) = (((ps.val.take k).filter g).take (2 * st.f.val + 1)).map fun p =>
      ((List.range n.val).map fun k => (valuesAt st (spanOf b.val p.body) k).getD []).map residues) _ _ _ _ (by simp)
    ⟨rfl, rfl⟩ ?_ ?_
  · rintro k it it' ⟨ch, fs⟩ hk e ⟨a1, a2⟩
    have hk : k.val < ps.val.length := by simpa using hk
    have l1 := congrArg List.length a1
    have l2 := congrArg List.length a2
    simp only [List.length_map] at l1 l2
    have l3 := List.length_take_le (2 * st.f.val + 1) ((ps.val.take k.val).filter g)
    unfold session.whole_files_loop.body session.plain
    simp only [e]
    simp only [wraps, bind_tc_ok, uncurry_apply_pair]
    step as ⟨p, hp1⟩
    step as ⟨p', hp2⟩
    subst hp1 hp2
    rw [take_succ _ hk, take_filter]
    refine spec_bind (Pₘ := fun y : Bool => y = true ↔ ps.val[k.val].parts.val = [] ∧ ps.val[k.val].sender.val ∈ nats ms.val) ?_ ?_
    · split
      · rename_i c
        (try dsimp only); refine spec_bind (place_spec ms _) ?_; rintro o ho
        have := place_none ho
        exact ret (by cases o <;> simp_all)
      · exact ret (by simp_all)
    rintro y hy
    have gd : g ps.val[k.val] = true → _ := fun a => by rw [← hg] at a; exact of_decide_eq_true a
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    split
    · rename_i c
      split
      · rename_i d
        (try dsimp only); refine spec_bind (cut_span b _ (hw _ (List.getElem_mem hk))) ?_; rintro s hs
        (try dsimp only); refine spec_bind (read_file_is hp big n hn s) ?_; rintro o ho
        rw [hs] at ho
        cases o with
        | none => exact ret ⟨_, rfl, by rw [if_neg fun a => ho (gd a.2).2.2]; exact ⟨a1, a2⟩⟩
        | some v =>
          step as ⟨ch1, e1⟩
          step as ⟨fs1, e2⟩
          refine ⟨_, rfl, ?_⟩
          rw [if_pos ⟨by scalar_tac, by rw [← hg]; exact decide_eq_true ⟨(hy.1 d).1, (hy.1 d).2, ho.1⟩⟩]
          simp only [e1, e2, List.map_append, a1, a2, List.map_singleton, List.getElem?_eq_getElem hk, true_and]
          rw [← ho.2]
      · rename_i d
        exact ret ⟨_, rfl, by rw [if_neg fun a => d (hy.2 ⟨(gd a.2).1, (gd a.2).2.1⟩)]; exact ⟨a1, a2⟩⟩
    · exact ret ⟨_, rfl, by rw [if_neg fun a => by have := a.1; scalar_tac]; exact ⟨a1, a2⟩⟩
  · rintro it it' ⟨ch, fs⟩ e a
    unfold session.whole_files_loop.body
    simp only [e, bind_tc_ok]
    rw [List.take_of_length_le (l := ps.val) (by simp)] at a
    exact ⟨_, rfl, a⟩
end

/-- The post at a chosen place. -/
theorem chosen_at {β : Type} {ch : Slice Usize} {ps : Slice log.Post} {C : List log.Post}
    (h : ch.val.map (fun i => ps.val[i.val]?) = C.map some) (k : Usize) (hk : k.val < C.length) (f : log.Post → Result β)
    (P : β → Prop) (hf : f C[k.val] ⦃ P ⦄) :
    (do let i ← Slice.index_usize ch k
        let p ← Slice.index_usize ps i
        f p) ⦃ P ⦄ := by
  have l : ch.val.length = C.length := by simpa using congrArg List.length h
  have := List.getElem_of_eq h (i := k.val) (by simp; omega)
  simp only [List.getElem_map] at this
  obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 this
  step as ⟨i, hi⟩
  subst hi
  step as ⟨p, hp⟩
  rwa [hp, h2]

theorem makers_is (ch : Slice Usize) (ps : Slice log.Post) {C : List log.Post}
    (h : ch.val.map (fun i => ps.val[i.val]?) = C.map some) (hC : C.length ≤ 128) :
    session.makers ch ps ⦃ y => y.1.val = C.map (·.sender) ∧ nats y.2.val = C.flatMap fun p => Log.bytesOf (dig p.id) ⦄ := by
  have big := usize_big
  have l : ch.val.length = C.length := by simpa using congrArg List.length h
  unfold session.makers session.makers_loop
  refine index_loop _ (fun k (y : alloc.vec.Vec U16 × alloc.vec.Vec U8) => y.1.val = (C.take k).map (·.sender) ∧
    nats y.2.val = (C.take k).flatMap (fun p => Log.bytesOf (dig p.id)) ∧ y.2.val.length = 48 * k) _ _ _ _ (by simp)
    ⟨rfl, rfl, rfl⟩ ?_ ?_
  · rintro k it it' ⟨s, d⟩ hk e ⟨a1, a2, a3⟩
    have hk : k.val < C.length := by simpa [l] using hk
    dsimp only at a1 a2 a3
    have : s.val.length ≤ 128 := by rw [a1]; simp; omega
    unfold session.makers_loop.body
    simp only [e]
    simp only [wraps, bind_tc_ok, uncurry_apply_pair]
    refine chosen_at h k hk _ _ ?_
    step as ⟨s1, e1⟩
    refine chosen_at h k hk _ _ ?_
    (try dsimp only); refine spec_bind (extend_spec d _ (by simp; omega)) ?_; rintro d1 e2
    refine ret ⟨_, rfl, ?_⟩
    rw [take_succ _ hk]
    simp only [e1, e2, a1, nats_append, a2, List.map_append, List.flatMap_append, List.map_singleton, List.flatMap_singleton,
      bytesOf_dig, to_slice_val, List.length_append, a3, true_and]
    simp; omega
  · rintro it it' ⟨s, d⟩ e ⟨a1, a2, -⟩
    unfold session.makers_loop.body
    simp only [e, bind_tc_ok]
    rw [List.take_of_length_le (by simp [l])] at a1 a2
    exact ⟨_, rfl, a1, a2⟩

theorem capsules_of_is {st : setup.Setup} (hp : PlanOk st.plan) (big : 2 ^ 63 ≤ Usize.max) (n : Usize) (hn : n.val ≤ 128)
    (ch : Slice Usize) (ps : Slice log.Post) (b : Slice U8) {C : List log.Post}
    (h : ch.val.map (fun i => ps.val[i.val]?) = C.map some) (hC : C.length ≤ 128)
    (hw : ∀ p ∈ C, Within b.val p.body ∧ (spanOf b.val p.body).length = each st * n.val) :
    session.capsules_of st n ch ps b ⦃ y => nats y.val = (List.range n.val).flatMap fun j => C.flatMap fun p =>
      ((spanOf b.val p.body).drop (each st * j)).take 1568 ⦄ := by
  have L := pairsLen_le hp
  have E := each_le hp
  have hC' := capsule_val
  have l : ch.val.length = C.length := by simpa using congrArg List.length h
  unfold session.capsules_of session.capsules_of_loop
  (try dsimp only); refine spec_bind (pairs_len_call hp) ?_; rintro len hlen
  (try dsimp only); refine spec_bind (packed_len_spec len (by unfold packedLen; omega)) ?_; rintro i hi
  have li : i.val ≤ 2 ^ 28 := by rw [hi]; unfold packedLen; omega
  step as ⟨e, he⟩
  have ee : e.val = each st := by rw [he, hC', hi, hlen, each]
  have m0 : n.val * C.length ≤ 128 * 128 := Nat.mul_le_mul hn hC
  step as ⟨t, ht⟩
  have et : t.val = n.val * C.length := by rw [ht]; simp [l]
  let g (j k : ℕ) : List ℕ := ((C.map fun p => ((spanOf b.val p.body).drop (each st * j)).take 1568).getD k [])
  refine index_loop _ (fun a (y : alloc.vec.Vec U8) => y.val.length ≤ 1568 * a ∧
    nats y.val = (List.range a).flatMap fun a => g (a / C.length) (a % C.length)) _ _ _ _ (by simp) ⟨by simp, rfl⟩ ?_ ?_
  · rintro a it it' y ha e' ⟨a1, a2⟩
    have pos : 0 < C.length := Nat.pos_of_ne_zero fun c => by rw [et, c] at ha; omega
    have q1 := Nat.mod_lt a.val pos
    have q2 : a.val / C.length < n.val := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
    unfold session.capsules_of_loop.body
    simp only [e']
    simp only [wraps, bind_tc_ok, uncurry_apply_pair]
    step as ⟨k, hk⟩
    have ek : k.val = a.val % C.length := by rw [hk]; simp [l]
    refine chosen_at h k (by omega) _ _ ?_
    obtain ⟨w, wl⟩ := hw _ (List.getElem_mem (show k.val < C.length by omega))
    have wl' := wl
    rw [span_length w] at wl'
    obtain ⟨w1, w2⟩ := w
    step as ⟨j, hj⟩
    have ej : j.val = a.val / C.length := by rw [hj]; simp [l]
    have m1 : each st * (j.val + 1) ≤ each st * n.val := Nat.mul_le_mul_left _ (by omega)
    have m2 : 1568 ≤ each st := by unfold each; omega
    have := b.property
    rw [Nat.mul_succ, ← ee] at m1
    rw [← ee] at wl' m2
    step as ⟨o, ho⟩
    step as ⟨f, hf⟩
    step as ⟨u, hu⟩
    step as ⟨s, e1, e2⟩
    (try dsimp only); refine spec_bind (extend_spec y s (by scalar_tac)) ?_; rintro y1 e3
    refine ret ⟨_, rfl, by rw [e3, List.length_append]; scalar_tac, ?_⟩
    rw [e3, nats_append, a2, List.range_succ, List.flatMap_append, List.flatMap_singleton, ← ek, ← ej]
    congr 1
    simp only [g]
    rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, e1, ← span_slice, nats_slice, nats_slice, List.drop_take,
      List.take_take, List.drop_drop, hu, hf, ho, ee, hC']
    rw [ee] at ho m1 wl'
    congr 1; omega
  · rintro it it' y e' ⟨-, a⟩
    unfold session.capsules_of_loop.body
    simp only [e', bind_tc_ok]
    refine ⟨_, rfl, ?_⟩
    rw [a, et, range_mul]
    refine List.flatMap_congr fun j _ => ?_
    have := flatMap_getD (C.map fun p => ((spanOf b.val p.body).drop (each st * j)).take 1568) [] id
    rw [List.flatMap_map, List.length_map] at this
    exact this.symm

theorem by_missing_is (fs : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec U16))) (n : Usize) (hn : n.val ≤ 128)
    (hf : fs.val.length ≤ 128) (hl : ∀ v ∈ fs.val, v.val.length = n.val) :
    session.by_missing fs n ⦃ y => y.val.map words = (List.range n.val).flatMap fun j =>
      fs.val.map fun v => (v.val.map words).getD j [] ⦄ := by
  have big := usize_big
  have m0 : n.val * fs.val.length ≤ 128 * 128 := Nat.mul_le_mul hn hf
  unfold session.by_missing session.by_missing_loop
  step as ⟨t, ht⟩
  have et : t.val = n.val * fs.val.length := by rw [ht]; simp
  let cell (x : List (alloc.vec.Vec (alloc.vec.Vec U16))) (j k : ℕ) : List ℕ := ((x.map fun v => (v.val.map words).getD j []).getD k [])
  refine index_loop _ (fun a (y : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec U16)) × alloc.vec.Vec (alloc.vec.Vec U16)) =>
    y.1.val.length = fs.val.length ∧ (∀ v ∈ y.1.val, v.val.length = n.val) ∧
    (∀ j k, k < fs.val.length → a ≤ j * fs.val.length + k → cell y.1.val j k = cell fs.val j k) ∧
    y.2.val.map words = (List.range a).flatMap fun a => [cell fs.val (a / fs.val.length) (a % fs.val.length)]) _ _ _ _ (by simp)
    ⟨rfl, hl, fun _ _ _ _ => rfl, rfl⟩ ?_ ?_
  · rintro a it it' ⟨x, out⟩ ha e' ⟨a1, a2, a3, a4⟩
    dsimp only at a1 a2 a3 a4
    have pos : 0 < fs.val.length := Nat.pos_of_ne_zero fun c => by rw [et, c] at ha; omega
    have q1 := Nat.mod_lt a.val pos
    have q2 : a.val / fs.val.length < n.val := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
    have q3 := Nat.div_add_mod' a.val fs.val.length
    have lo : out.val.length = a.val := by simpa [List.length_flatMap] using congrArg List.length a4
    unfold session.by_missing_loop.body
    simp only [e']
    simp only [wraps, bind_tc_ok, uncurry_apply_pair]
    step as ⟨k, hk⟩
    have ek : k.val = a.val % fs.val.length := by rw [hk]; simp
    step as ⟨v, back, e1, e2⟩
    have lv : v.val.length = n.val := a2 v (e1 ▸ List.getElem_mem _)
    step as ⟨j, hj⟩
    have ej : j.val = a.val / fs.val.length := by rw [hj]; simp
    step as ⟨w, back1, e3, e4⟩
    step as ⟨out1, e5⟩
    have kx : k.val < x.val.length := by omega
    refine ⟨_, rfl, by simp [e2, a1], fun u hu => ?_, fun j' k' c1 c2 => ?_, ?_⟩
    · rw [e2, alloc.vec.Vec.set_val_eq] at hu
      rcases List.mem_or_eq_of_mem_set hu with c | rfl
      · exact a2 u c
      · simp [e4, lv]
    · rw [← a3 j' k' c1 (by omega)]
      simp only [cell, e2, e4, alloc.vec.Vec.set_val_eq, List.map_set, List.getD_eq_getElem?_getD, List.getElem?_set,
        List.length_map]
      by_cases c3 : k.val = k'
      · subst c3
        have : j.val ≠ j' := fun c => by subst c; rw [ej, ek] at c2; omega
        simp [this, List.getElem?_eq_getElem kx, ← e1, kx]
      · simp only [if_neg c3]
    · rw [e5, List.map_append, a4, List.range_succ, List.flatMap_append, List.flatMap_singleton, ← a3 _ _ q1 (by omega), ← ek, ← ej]
      simp [cell, List.getElem?_eq_getElem kx, ← e1, e3, List.getElem?_eq_getElem (show j.val < v.val.length by omega)]
  · rintro it it' ⟨x, out⟩ e' ⟨-, -, -, a⟩
    unfold session.by_missing_loop.body
    simp only [e', bind_tc_ok]
    refine ⟨_, rfl, ?_⟩
    rw [a, et, range_mul _ _ fun j k => [cell fs.val j k]]
    refine List.flatMap_congr fun j _ => ?_
    have := flatMap_getD (fs.val.map fun v => (v.val.map words).getD j []) [] fun y => [y]
    rw [List.flatMap_singleton', List.length_map] at this
    exact this.symm

variable [varve.Ext] {H : Calls} {st : setup.Setup} {π : Process} {id : setup.Identity} {signer : ext.SigningKey}
  {m : Member (model st) (types st)} {r : session.Member} {x : F → Option Log.Message} {b : Slice U8} {ps : Slice log.Post}
omit [varve.Ext] in
theorem others_tableOf (q g y) : others (_root_.Seed.Session.tableOf q (env H st π) m g y) = missing (env H st π) m := by
  ext j; simp only [others, missing, mem_sdiff]; rfl

omit [varve.Ext] in
theorem body_file (hl : m.last = some .file) (j : F) (y : Log.Message) : bodyOf H st π m j y =
    if y.parts = [] ∧ y.body = [] then some (.file fun _ => none, none, none)
    else if y.parts = [] ∧ Filed st #(missing (env H st π) m) y.body then
      some (.file (fileIn st (missing (env H st π) m) y.body), none, none) else none := by
  unfold bodyOf Filed fileIn valuesAt each
  rw [hl]
  dsimp only
  congr

theorem echo_step  (w : World H st π id signer m r) (hl : m.last = some .file)
    (h : Reads H st (dig r.context) 5 r.keys b ps.val x) :
    session.Member.echo r st id ps b ⦃ o => Outcome H st π id signer m r x o ⦄ := by
  obtain ⟨vk, hk⟩ := w.keys
  have big := w.big
  have hH := w.calls
  have hp := w.plan
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := setup_sizes w.ok
  have L := pairsLen_le hp
  have R := rows_le hp
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩ := w.holds
  simp only [hl, number, Nat.reduceLeDiff, Nat.reduceEqDiff, le_refl, reduceIte, false_and, true_and, and_false, and_true, or_self,
    false_or, or_false, true_or, or_true, and_self] at h2 h4 h5 h7 h8 h10 h11 h12 h13 h14 h15 h16 h17 h18
  have n5 : number m.last = 5 := by rw [hl]; rfl
  have h3' : dig r.context = countedCtx (planOf H st π m) (env H st π) m := by rw [h3, _root_.Seed.Session.context, hl]; rfl
  obtain ⟨fr, s, e1, fi⟩ := w.frame (by omega)
  obtain ⟨hd, e3, e4⟩ := Option.map_eq_some_iff.1 h14
  simp only [headOf, Prod.mk.injEq] at e4
  obtain ⟨d1, d2, d3, d4, -, d6, -⟩ := e4
  generalize hM : missing (env H st π) m = M at *
  have sub : M ⊆ (model st).committee () := fun j hj => by
    rw [← hM] at hj; simp only [missing, mem_sdiff] at hj; exact hj.1
  have lM : hd.missing.len.val = #M := by rw [vec_len_val, ← numbers_length, ← d4, words, Rust.nats_length]
  have M128 : #M ≤ 128 := (card_le_card sub).trans ((card_committee a1).le.trans a1)
  have Mpos : 0 < #M := card_pos.2 (nonempty_iff_ne_empty.2 (hM ▸ w.inv.wanting n5))
  have epos : 0 < each st := by unfold each; omega
  let gw (j : F) (y : Log.Message) : Option (File (model st) (types st)) :=
    if j ∈ members (env H st π) m ∧ y.parts = [] ∧ Filed st #M y.body then some (fileIn st M y.body) else none
  obtain ⟨W, Fl, c1, c2, c4, c3⟩ : ∃ W Fl : F → Option (File (model st) (types st)),
      let n := { m with last := some .echo, files := Fl }
      (#(dom (p := model st) () W) < 2 * st.f.val + 1 → next H st π m x = none) ∧
      (¬ #(dom (p := model st) () W) < 2 * st.f.val + 1 → next H st π m x =
        _root_.Seed.Session.plain n (.echoed (echoCtx (planOf H st π n) (env H st π) n)) .echo) ∧
      (∀ j, Fl j = if j ∈ low (2 * st.f.val + 1) (dom (p := model st) () W) then W j else none) ∧ ∀ j, W j = (x j).bind (gw j) := by
    unfold next _root_.Seed.Session.round
    rw [hl]
    refine ⟨_, _, fun c => if_pos c, fun c => if_neg c, fun j => by congr, fun j => ?_⟩
    simp only [inboxOf, hM]
    cases x j with
    | none => rfl
    | some y =>
      simp only [Option.bind_some, gw, body_file hl, hM]
      by_cases k1 : y.parts = [] ∧ y.body = []
      · rw [if_pos k1, if_neg (c := _ ∧ _ ∧ Filed ..) fun a => by
          have := a.2.2.1; rw [k1.2, List.length_nil] at this; have := Nat.mul_pos epos Mpos; omega]
        exact if_neg fun a => by
          obtain ⟨i, hi⟩ := card_pos.1 Mpos
          exact absurd (mem_dom.1 (a.2.symm ▸ hi : i ∈ dom (p := model st) () fun _ => none)).2 Bool.false_ne_true
      · rw [if_neg k1]
        by_cases k2 : y.parts = [] ∧ Filed st #M y.body
        · rw [if_pos k2]
          have : dom (p := model st) () (fileIn st M y.body) = M := by
            ext i; rw [mem_dom, fileIn]; split_ifs with c <;> simp [c, sub.trans Subset.rfl |> fun a => @a i]
          by_cases c : j ∈ members (env H st π) m
          · exact (if_pos ⟨c, this⟩).trans (if_pos ⟨c, k2⟩).symm
          · exact (if_neg fun a => c a.1).trans (if_neg fun a => c a.1).symm
        · rw [if_neg k2, if_neg fun a => k2 a.2]
  obtain rfl : W = _ := funext c3
  obtain rfl : Fl = _ := funext c4
  obtain ⟨G, hG⟩ : ∃ G, G = ps.val.filter fun p => p.parts.val = [] ∧ p.sender.val ∈ nats fr.members.val ∧
    Filed st #M (spanOf b.val p.body) := ⟨_, rfl⟩
  have ok : ∀ p ∈ ps.val, (p.parts.val = [] ∧ p.sender.val ∈ nats fr.members.val ∧ Filed st #M (spanOf b.val p.body)) ↔
      (pt p.sender ∈ members (env H st π) m ∧ (msgOf b.val p).parts = [] ∧ Filed st #M (msgOf b.val p).body) := fun p hp => by
    rw [fi.members, mem_numbers (by have := h.range p hp; omega)]
    simp only [msgOf, List.map_eq_nil_iff]; exact and_left_comm
  have rW : rising (dom (p := model st) () fun j => (x j).bind (gw j)) = G.map fun p => pt p.sender := hG ▸ h.card a1 _ fun j => by
    simp only [mem_dom, Option.isSome_iff_exists, Option.bind_eq_some_iff, h.inbox, gw, Option.ite_none_right_eq_some,
      decide_eq_true_eq]
    exact ⟨fun ⟨_, _, _, ⟨p, hp, e, e'⟩, c, _⟩ => ⟨p, hp, (ok p hp).2 (by rw [e, ← e']; exact c), e⟩,
      fun ⟨p, hp, c, e⟩ => ⟨e ▸ h.party a1 hp, _, _, ⟨p, hp, e, rfl⟩, e ▸ (ok p hp).1 c, rfl⟩⟩
  have cW := rising_length (dom (p := model st) () fun j => (x j).bind (gw j))
  rw [rW, List.length_map] at cW
  unfold session.Member.echo
  rw [e1, e3]
  simp only [wraps, bind_tc_ok, uncurry_apply_pair]
  (try dsimp only); refine spec_bind (whole_files_is hp big a3 fr.members.slice hd.missing.len (by omega) ps b fun p hp => (h.within p hp).1) ?_; rintro ⟨ch, fs⟩ ⟨b1, b2⟩
  simp only [lM, slice_val] at b1 b2
  rw [← hG] at b1 b2
  obtain ⟨C, hC⟩ : ∃ C, C = G.take (2 * st.f.val + 1) := ⟨_, rfl⟩
  rw [← hC] at b1 b2
  have lf : fs.val.length = C.length := by simpa using congrArg List.length b2
  have lC : C.length = min (2 * st.f.val + 1) G.length := by rw [hC, List.length_take]
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  split
  · have := outcome_none (id := id) (signer := signer) (r := r) (c1 (by scalar_tac))
    rw [refusal, n5] at this
    exact ret this
  have en := c2 (by scalar_tac)
  have lC' : C.length = 2 * st.f.val + 1 := by scalar_tac
  have Cg : ∀ p ∈ C, p ∈ ps.val ∧ p.parts.val = [] ∧ p.sender.val ∈ nats fr.members.val ∧ Filed st #M (spanOf b.val p.body) :=
    fun p hp => by
      have := List.mem_of_mem_take (hC ▸ hp)
      rwa [hG, List.mem_filter, decide_eq_true_eq] at this
  obtain ⟨n, hn⟩ : ∃ n : Member (model st) (types st), n = { m with
      last := some .echo
      files := fun j => if j ∈ low (2 * st.f.val + 1) (dom (p := model st) () fun j => (x j).bind (gw j)) then (x j).bind (gw j)
        else none } := ⟨_, rfl⟩
  rw [← hn] at en
  have rL : rising (low (2 * st.f.val + 1) (dom (p := model st) () fun j => (x j).bind (gw j))) = C.map fun p => pt p.sender := by
    rw [rising_low, rW, hC, List.map_take]
  have nf : ∀ p ∈ C, n.files (pt p.sender) = some (fileIn st M (spanOf b.val p.body)) := fun p hp => by
    obtain ⟨q1, q2⟩ := Cg p hp
    simp only [hn]
    rw [if_pos (mem_rising.1 (rL ▸ List.mem_map_of_mem hp)), h.at a1 q1]
    exact if_pos ((ok p q1).1 q2)
  have rn : rising (dom (p := model st) () n.files) = C.map fun p => pt p.sender := by
    refine rising_eq (rL ▸ rising_rises _) fun j => ⟨fun c => ?_, fun c => ?_⟩
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 c
      exact mem_dom.2 ⟨h.party a1 (Cg p hp).1, by rw [nf p hp]; rfl⟩
    · have := (mem_dom.1 c).2
      simp only [hn] at this
      split_ifs at this with a
      exacts [rL ▸ mem_rising.2 a, absurd this Bool.false_ne_true]
  have nM : missing (env H st π) n = M := by rw [← hM, hn]; rfl
  have nn : numbers (dom (p := model st) () n.files) = nats (C.map (·.sender)) := by
    rw [numbers, rn, nats, List.map_map, List.map_map]
    exact List.map_congr_left fun p hp => h.pt_val a1 (Cg p hp).1
  (try dsimp only); refine spec_bind (capsules_of_is hp big _ (by omega) ch.slice ps b b1 (by omega) fun p hp =>
    ⟨(h.within p (Cg p hp).1).1, lM ▸ (Cg p hp).2.2.2.1⟩) ?_; rintro caps hcaps
  have ec : octets caps = capsuleBytes (_root_.Seed.Session.tableOf (planOf H st π n) (env H st π) n 0 0) := by
    rw [octets, hcaps, lM, ← rising_length, ← flatMap_idx (rising_rises M).nodup]
    rw [capsuleBytes, others_tableOf]
    show _ = (rising (missing (env H st π) n)).flatMap fun j => (rising (dom (p := model st) () n.files)).flatMap fun i =>
      (((n.files i).bind (· j)).map (·.1)).getD []
    rw [nM, rn]
    refine List.flatMap_congr fun j hj => ?_
    rw [List.flatMap_map]
    exact List.flatMap_congr fun p hp => by rw [nf p hp, Option.bind_some, fileIn, if_pos (mem_rising.1 hj)]; rfl
  have lv : ∀ v ∈ fs.val, v.val.length = #M := fun v hv => by
    obtain ⟨p, -, e⟩ := List.mem_map.1 (b2 ▸ List.mem_map_of_mem hv : v.val.map words ∈ List.map _ C)
    simpa using (congrArg List.length e).symm
  (try dsimp only); refine spec_bind (by_missing_is fs _ (by omega) (by omega) (lM ▸ lv)) ?_; rintro fl hfl
  have ef : fl.val.map words = (rising (missing (env H st π) n)).flatMap fun j => (rising (dom (p := model st) () n.files)).map
      fun i => residues (pairsList ((((n.files i).bind (· j)).map (·.2)).getD 0)) := by
    rw [hfl, lM, ← rising_length, ← flatMap_idx (rising_rises M).nodup, nM, rn]
    refine List.flatMap_congr fun j hj => ?_
    have lt := List.idxOf_lt_length_of_mem hj
    rw [rising_length] at lt
    have := congrArg (List.map fun y : List (List ℕ) => y.getD ((rising M).idxOf j) []) b2
    rw [List.map_map, List.map_map] at this
    rw [List.map_map]
    refine this.trans ?_
    refine List.map_congr_left fun p hp' => ?_
    simp only [Function.comp]
    rw [nf p hp', Option.bind_some, fileIn, if_pos (mem_rising.1 hj), Option.map_some, Option.getD_some,
      ((Cg p hp').2.2.2.list hp lt).1, List.getD_eq_getElem _ _ (by simpa using lt)]
    simp
  (try dsimp only); refine spec_bind (makers_is ch.slice ps b1 (by omega)) ?_; rintro ⟨hs, ids⟩ ⟨b3, b4⟩
  dsimp only at b3 b4
  (try dsimp only); refine spec_bind (sets.2.2.1 hs.slice fun j hj => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (show j ∈ C.map (·.sender) from b3 ▸ hj)
    have := h.range p (Cg p hp).1; omega) ?_; rintro a ha
  have li : ids.val.length = C.length * 48 := by
    rw [← Rust.nats_length, b4, List.length_flatMap]; simp [bytesOf_length]
  (try dsimp only); refine spec_bind (extend_spec ids _ (by simp; omega)) ?_; rintro ls e5
  (try dsimp only); refine spec_bind ((Refine.Seed.Proof.rows.2.2.2.2.2 H.toDigests (CallsAre.digests_is hH)).2.1 _) ?_; rintro cd hcd
  (try dsimp only); refine spec_bind (CallsAre.listed_is hH _ _) ?_; rintro cx hcx
  have ex : dig cx = echoCtx (planOf H st π n) (env H st π) n := by
    have cc : countedCtx (planOf H st π n) (env H st π) n = dig r.context := by rw [h3', hn]; rfl
    have pr : present (parties st) (fun i => (n.files i).map ((planOf H st π n).fileId (dig r.context) i)) =
        C.map fun p => (pt p.sender, dig p.id) := by
      rw [present_map, ← present_dom a1, rn, present, List.filterMap_map, List.map_filterMap, ← List.filterMap_eq_map]
      refine List.filterMap_congr fun p hp' => ?_
      obtain ⟨q1, q2, -, q4⟩ := Cg p hp'
      have := (h.shape p q1).resolve_right fun a => by simpa [msgOf, q2] using a.1
      simp only [msgOf, q2, List.map_nil, List.length_nil, List.flatMap_nil, List.append_nil] at this
      simp only [Function.comp, nf p hp', Option.map_some, planOf, plan, fileBytes_in hp a1 sub q4 (span_lt _ _), h.pt_val a1 q1,
        this.1]
    rw [echoCtx, cc]
    simp only [planOf, plan] at pr ⊢
    rw [pr, if_neg (by intro c; have := congrArg List.length c; rw [List.length_map, List.length_nil] at this; omega), hcx, slice_val, e5, nats_append, b4,
      to_slice_val, ha, slice_val, b3, List.flatMap_map, List.map_map, nats, List.map_map]
    congr 3
    exact List.map_congr_left fun p hp => (h.pt_val a1 (Cg p hp).1).symm
  have nl : n.last = some .echo := by rw [hn]
  refine spec_mono (w.say en _ .Echo cx _ rfl rfl (fun _ _ => by rw [h8, hk]; rfl) (by rw [nl]; rfl) ex (by rw [no_bytes]; rfl) rfl
    (by rw [no_bytes]; simp)) fun o ⟨b5, b6⟩ => b6 _ ?_
  rw [b5]
  unfold Holds
  simp only [nl, number, Nat.reduceLeDiff, Nat.reduceEqDiff, le_refl, reduceIte, false_and, true_and, and_false, and_true, or_self,
    false_or, or_false, true_or, or_true, and_self]
  refine ⟨h1, rfl, by rw [ex, _root_.Seed.Session.context, nl]; rfl, h4, by rw [hn]; exact h5, by rw [hn]; exact h6, h7, h8, by rw [hn]; exact h9,
    by rw [hn, ← e1]; exact h10, h11, h12, by rw [hn]; exact h13, ?_, ec, ef, h17, ?_, by rw [hn]; exact h19⟩
  · rw [nM, nn, ← b3, ← ec, Option.map_some, headOf, d1, d2, d3, d4, d6, hcd, hn]; rfl
  · rw [hn]
    split_ifs at h18 ⊢
    · obtain ⟨y, e, q⟩ := h18
      exact ⟨y, e, q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2.1, by rw [q.2.2.2.2.2, n5]; rfl⟩
    · exact h18

end Refine.Seed.Session.Proof
