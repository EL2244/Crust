import Refine.RimeOpen.Proof.Face.Base
/-! # link.rs: the list and the handles -/
noncomputable section
namespace Rime.Tie.OpenTie.Face
attribute [local instance] plainForm
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime Rime.Encoding
open Common hiding fixed
open Rime.Tie (Sess.spec_ite)

/-! ## Words as sets -/
section
variable [X : rime.Ext]
theorem alone_spec (j : U16) : link.alone j ⦃ s => ∀ k, s.val.testBit k = true ↔ k + 1 = j.val ∧ k < 16 ⦄ := by
  unfold link.alone
  refine Sess.spec_ite (fun a => Sess.spec_ite (fun b => ?_) fun b => (spec_ok _).2 fun k => ?_) fun a => (spec_ok _).2 fun k => ?_
  · have a : 1 ≤ j.val := by scalar_tac
    have b : j.val ≤ 16 := by scalar_tac
    step as ⟨i, hi⟩
    step as ⟨w, hw⟩
    have ew : w.val = 2 ^ (j.val - 1) := by
      rw [hw, hi, Nat.one_shiftLeft]
      exact Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) (by omega : j.val - 1 < 16)) (by simp [U16.size, U16.numBits]))
    rw [ew, Nat.testBit_two_pow, decide_eq_true_iff]
    omega
  · have b : ¬ j.val ≤ 16 := by scalar_tac
    exact iff_of_false (by simp) (by omega)
  · have a : ¬ 1 ≤ j.val := by scalar_tac
    exact iff_of_false (by simp) (by omega)
theorem set_of_spec (order : Slice U16) (count : Usize) (h : count.val ≤ order.val.length) :
    link.set_of order count ⦃ s => ∀ k, s.val.testBit k = true ↔ k + 1 ∈ (nats order.val).take count.val ∧ k < 16 ⦄ := by
  unfold link.set_of link.set_of_loop
  refine index_loop _ (fun m (s : U16) => ∀ k, s.val.testBit k = true ↔ k + 1 ∈ (nats order.val).take m ∧ k < 16) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' s hi e hs
    unfold link.set_of_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (slice_index order i (by omega)) fun a ha => spec_bind (alone_spec a) fun w hw => ?_
    simp only [lift, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, fun k => ?_⟩
    have hl : i.val < (nats order.val).length := by simp [nats]; omega
    rw [UScalar.val_or, Nat.testBit_or, Bool.or_eq_true, hs, hw, List.take_add_one, List.getElem?_eq_getElem hl, ← getElem!_pos (nats order.val) _ hl, nats_get, ← ha]
    simp only [List.mem_append, Option.toList_some, List.mem_singleton]
    tauto
  · intro it it' s e hs
    unfold link.set_of_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hs⟩
theorem put_part_spec (order : Slice U16) (s : U16) (inside : Bool) (out : alloc.vec.Vec U16) (h : out.val.length + order.val.length ≤ 2 ^ 16) :
    link.put_part order s inside out ⦃ r => nats r.val = nats out.val ++
      (nats order.val).filter fun x => (decide (1 ≤ x) && s.val.testBit (x - 1)) == inside ⦄ := by
  have := usize_big
  unfold link.put_part link.put_part_loop
  refine index_loop _ (fun m (r : alloc.vec.Vec U16) => nats r.val = nats out.val ++
    ((nats order.val).take m).filter fun x => (decide (1 ≤ x) && s.val.testBit (x - 1)) == inside) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' r hi e hr
    have hi : i.val < order.val.length := by simpa using hi
    have hl : i.val < (nats order.val).length := by simpa [nats] using hi
    have len : r.val.length ≤ out.val.length + i.val := by
      have := congrArg List.length hr
      have := List.length_filter_le (fun x => (decide (1 ≤ x) && s.val.testBit (x - 1)) == inside) ((nats order.val).take i.val)
      simp [nats] at *; omega
    unfold link.put_part_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (slice_index order i hi) fun a ha => spec_bind (has_spec s a) fun b hb => ?_
    have step : ((nats order.val).take (i.val + 1)) = (nats order.val).take i.val ++ [a.val] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hl, ← getElem!_pos (nats order.val) _ hl, nats_get, ← ha]; rfl
    refine Sess.spec_ite (fun c => spec_bind (slice_index order i hi) fun a' ha' => ?_) fun c => (spec_ok _).2 ⟨_, rfl, ?_⟩
    · step as ⟨y, hy⟩
      refine ⟨_, rfl, ?_⟩
      rw [step, List.filter_append, List.filter_cons_of_pos (by rw [← hb, c]; simp), hy, nats_append, hr, ha', ← ha, List.append_assoc]; rfl
    · rw [step, List.filter_append, List.filter_cons_of_neg (by rw [← hb]; simpa using c), hr]; simp
  · intro it it' r e hr
    unfold link.put_part_loop.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hr, List.take_of_length_le (by simp [nats])]
theorem slot_spec (i : U16) (h : 1 ≤ i.val) : link.slot i 0#u8 ⦃ r => r.val = 2 * (i.val - 1) ⦄ := by
  have := usize_big
  unfold link.slot
  simp only [lift, bind_tc_ok]
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  simp at ha hc; omega
theorem whole_spec (v : Slice U8) (w : Bool) : link.whole v w ⦃ r => r.val = if w = true ∧ v.val.length = 64 then v.val else [] ⦄ := by
  unfold link.whole
  refine Sess.spec_ite (fun a => Sess.spec_ite (fun b => spec_mono (to_vec_spec v) fun r hr => ?_) fun b => (spec_ok _).2 ?_) fun a => (spec_ok _).2 ?_
  · rw [hr, if_pos ⟨a, by scalar_tac⟩]
  · rw [if_neg fun c => b (by have := c.2; scalar_tac)]; rfl
  · rw [if_neg fun c => a c.1]; rfl
end

variable {φ : Fns} {ℓ : Line} {κ : Caps (rowOf ℓ).n} {O : Oracles φ κ} {g : Group (G φ κ)}
theorem parts_setNo {s : U16} {P : Finset (Fin ℓ.n)} (hs : s.val = setNo P) : parts ℓ s = P := by
  ext j; simp [parts, hs, testBit_setNo]
@[simp] theorem mem_parts {s : U16} {j : Fin ℓ.n} : j ∈ parts ℓ s ↔ s.val.testBit j.val = true := by simp [parts]
theorem parts_or (a b : U16) : parts ℓ (a ||| b) = parts ℓ a ∪ parts ℓ b := by
  ext j; rw [Finset.mem_union, mem_parts, mem_parts, mem_parts, UScalar.val_or, Nat.testBit_or, Bool.or_eq_true]
/-- A word whose bits are the members of a set names it. -/
theorem eq_setNo {s : ℕ} {P : Finset (Fin ℓ.n)} (h : ∀ k, s.testBit k = true ↔ ∃ j ∈ P, j.val = k) : s = setNo P :=
  Nat.eq_of_testBit_eq fun k => by
    rw [Bool.eq_iff_iff, h, testBit_setNo]
    exact ⟨fun ⟨j, a, b⟩ => b ▸ ⟨j.2, a⟩, fun ⟨a, b⟩ => ⟨_, b, rfl⟩⟩
/-- The party at a place of a list of numbers. -/
theorem party_at {l : List U16} {x : List (Fin ℓ.n)} (h : AreParties l x) {m : ℕ} {j} (hj : x[m]? = some j) : m < l.length ∧ (l[m]!).val = j.val + 1 := by
  have hl : l.length = x.length := by simpa [nats] using congrArg List.length h
  obtain ⟨hm, rfl⟩ := List.getElem?_eq_some_iff.1 hj
  refine ⟨by omega, ?_⟩
  rw [← nats_get, show nats l = _ from h, getElem!_pos _ _ (by simpa using hm), List.getElem_map]
/-- The string at a place of a list that holds f. -/
theorem lists_at {u : Table ℓ} {v : List Text} {f} (hv : u.Lists v f) {m : ℕ} {j} (hj : (listOf u.signers)[m]? = some j) :
    m < v.length ∧ bytes (v[m]!).val = f j := by
  have e : owned v = (listOf u.signers).map f := hv
  have hl : v.length = (listOf u.signers).length := by simpa [owned] using congrArg List.length e
  obtain ⟨hm, rfl⟩ := List.getElem?_eq_some_iff.1 hj
  refine ⟨by omega, ?_⟩
  rw [← owned_get, e, getElem!_pos _ _ (by simpa using hm), List.getElem_map]

variable [X : rime.Ext] (hℓ : ℓ ∈ lines) {d : link.Desk} {u : Table ℓ}
include hℓ
theorem signers_card (h : u.order.Perm (List.finRange _)) : u.signers.card = ℓ.t := by
  have := line_sizes hℓ
  rw [Table.signers, List.toFinset_card_of_nodup ((h.nodup_iff.2 (List.nodup_finRange _)).sublist (List.take_sublist ..)), List.length_take,
    h.length_eq, List.length_finRange]
  omega
theorem signers_spec (h : IsDesk O g d u) : link.Desk.signers d ⦃ s => s.val = setNo u.signers ⦄ := by
  have := line_sizes hℓ
  have hl : d.order.val.length = ℓ.n := by simpa [nats, h.perm.length_eq] using congrArg List.length h.order
  unfold link.Desk.signers
  refine spec_mono (set_of_spec _ _ (by rw [deref_val, hl, h.t]; omega)) fun s hs => eq_setNo fun k => ?_
  rw [hs, deref_val, h.order, h.t, ← List.map_take, List.mem_map]
  simp only [Table.signers, List.mem_toFinset]
  exact ⟨fun ⟨⟨j, a, b⟩, _⟩ => ⟨j, a, by omega⟩, fun ⟨j, a, b⟩ => ⟨⟨j, a, by omega⟩, by have := j.2; omega⟩⟩
/-- The signers in rising order. -/
theorem members_desk (h : IsDesk O g d u) {s : U16} (hs : s.val = setNo u.signers) :
    sets.members s ⦃ r => AreParties r.val (listOf u.signers) ∧ r.val.length = ℓ.t ∧ (listOf u.signers).length = ℓ.t ⦄ := by
  refine spec_mono (members_model (line_sizes hℓ).2.2 hs) fun r hr => ?_
  have e : (listOf u.signers).length = ℓ.t := by rw [listOf_length, signers_card hℓ h.perm]
  exact ⟨hr, by rw [← e]; simpa [nats] using congrArg List.length hr, e⟩
theorem member_spec (h : IsDesk O g d u) (m : Usize) {j} (hj : (listOf u.signers)[m.val]? = some j) :
    link.Desk.member d m ⦃ l => l.val = j.val + 1 ⦄ := by
  unfold link.Desk.member
  refine spec_bind (signers_spec hℓ h) fun s hs => spec_bind (members_desk hℓ h hs) fun r hr => ?_
  obtain ⟨a, b⟩ := party_at hr.1 hj
  exact spec_mono (vec_index r m a) fun x hx => by rw [hx, b]
theorem new_spec (y : group.Group) (hg : dig y.gid = g.gid) (ht : y.row.t.val = ℓ.t) (hn : y.row.n.val = ℓ.n) (order : Slice U16) :
    link.Desk.new y order ⦃ r =>
      ((∀ l : List (Fin ℓ.n), l.Perm (List.finRange _) → nats order.val ≠ l.map (·.val + 1)) → r = .Err .Refused) ∧
      ∀ l : List (Fin ℓ.n), l.Perm (List.finRange _) → nats order.val = l.map (·.val + 1) →
        Gives r (IsDesk O g · ⟨l, fun _ => [], ∅, ∅, none, none, (0#u64, 0#u64)⟩) ⦄ := by
  have := line_sizes hℓ
  have := usize_big
  have long (l : List (Fin ℓ.n)) (p : l.Perm (List.finRange _)) (e : nats order.val = l.map (·.val + 1)) : order.val.length = ℓ.n := by
    simpa [nats, p.length_eq] using congrArg List.length e
  have ne (x : Usize) : (x != core.convert.num.FromUsizeU16.from y.row.n) = true ↔ x.val ≠ ℓ.n := by
    rw [bne_iff_ne, ne_eq, UScalar.eq_equiv, ← hn]; simp
  unfold link.Desk.new
  simp only [lift, bind_tc_ok]
  refine Sess.spec_ite (fun c => (spec_ok _).2 ⟨fun _ => rfl, fun l p e => absurd (long l p e) ((ne _).1 c)⟩) fun c => ?_
  have c : order.val.length = ℓ.n := not_not.1 fun z => c ((ne _).2 z)
  refine spec_bind (set_of_spec order _ (by simp)) fun s hs => ?_
  step as ⟨a, ha⟩
  refine spec_bind (Rime.Tie.place_spec s a) fun m hm => ?_
  rw [ha, hn, Nat.add_sub_cancel] at hm
  have all : m.val = ℓ.n ↔ ∀ k < ℓ.n, k + 1 ∈ nats order.val := by
    rw [hm, ones]
    conv_lhs => rhs; rw [← List.length_range (n := ℓ.n)]
    rw [List.length_filter_eq_length_iff]
    refine forall_congr' fun k => ?_
    rw [List.mem_range, hs, List.take_of_length_le (by simp [nats])]
    exact imp_congr_right fun _ => and_iff_left (by omega)
  refine Sess.spec_ite (fun c' => (spec_ok _).2 ⟨fun _ => rfl, fun l p e => absurd (all.2 fun k hk => ?_) ((ne _).1 c')⟩) fun c' => ?_
  · rw [e]; exact List.mem_map.2 ⟨⟨k, hk⟩, p.mem_iff.2 (List.mem_finRange _), rfl⟩
  replace all := all.1 (not_not.1 fun z => c' ((ne _).2 z))
  step as ⟨w, hw⟩
  refine spec_bind (alloc.vec.from_elem_spec _ _ w (vec_clone _)) fun hs hh => ?_
  obtain ⟨v, ev, hv⟩ := spec_imp_exists (alloc.slice.Slice.to_vec_spec core.clone.CloneU16 order fun _ _ => rfl)
  have hv : v.val = order.val := by subst hv; rfl
  rw [ev, bind_tc_ok]
  refine (spec_ok _).2 ⟨fun no => ?_, fun l p e => ⟨_, rfl, hg, by simpa using ht, p, hv ▸ e, ⟨by rw [hh.1]; simp at hw ⊢; omega, fun j => ?_⟩,
    fun _ => .inl rfl, by ext j; simp, by simp [setNo], rfl, fun j _ a => by obtain ⟨-, _, a, -⟩ := a; cases a⟩⟩
  · have sub : ((List.finRange ℓ.n).map (·.val + 1)).Subperm (nats order.val) :=
      List.subperm_of_subset ((List.nodup_finRange _).map fun a b e => Fin.ext (by simpa using e)) fun x hx => by
        obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
        exact all _ j.2
    have p := (sub.perm_of_length_le (by simp [nats, c])).symm
    obtain ⟨l, e, p⟩ : Relation.Comp (· = List.map (fun j : Fin ℓ.n => j.val + 1) ·) List.Perm (nats order.val) (List.finRange _) := by
      rw [List.eq_map_comp_perm]; exact p
    exact absurd e (no l p)
  · have := j.2
    rw [hh.1, getElem!_pos _ _ (by simp at hw ⊢; omega), List.getElem_replicate]; rfl
theorem keep_spec (h : IsDesk O g d u) (v : Slice Text) {f} (hv : u.Lists v.val f) :
    link.Desk.keep d 0#u8 v ⦃ d' => IsDesk O g d' (u.keep f) ⦄ := by
  unfold link.Desk.keep link.Desk.keep_loop
  refine spec_bind (signers_spec hℓ h) fun s hs => spec_bind (members_desk hℓ h hs) fun r ⟨h1, h2, h3⟩ => ?_
  refine index_loop _ (fun m (x : link.Desk) => ∃ w : alloc.vec.Vec Text, x = { d with handles := w } ∧ w.val.length = 2 * ℓ.n ∧
    ∀ j : Fin ℓ.n, bytes (w.val[2 * j.val]!).val = if j ∈ (listOf u.signers).take m then (u.keep f).handle j else u.handle j)
    _ _ _ _ (by simp) ⟨_, rfl, h.handles.1, by simpa using h.handles.2⟩ ?_ ?_
  · rintro i it it' _ hi e ⟨w, rfl, w1, w2⟩
    have hi : i.val < (listOf u.signers).length := by simp at hi; omega
    have hj := List.getElem?_eq_getElem hi
    generalize (listOf u.signers)[i.val] = j at hj
    obtain ⟨a1, a2⟩ := party_at h1 hj
    obtain ⟨b1, b2⟩ := lists_at hv hj
    have := j.2
    unfold link.Desk.keep_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (slice_index v i b1) fun x hx => spec_bind (vec_index r i a1) fun p hp => spec_bind (has_spec _ p) fun b hb =>
      spec_bind (whole_spec _ _) fun z hz => spec_bind (vec_index r i a1) fun p' hp' => spec_bind (slot_spec p' (by rw [hp', a2]; omega)) fun q hq => ?_
    rw [hp', a2, Nat.add_sub_cancel] at hq
    rw [hp, a2, Nat.add_sub_cancel, decide_eq_true (by omega), Bool.true_and] at hb
    step as ⟨_, back, _, hback⟩
    refine ⟨_, rfl, _, rfl, by rw [hback]; simpa using w1, fun k => ?_⟩
    rw [hback, alloc.vec.Vec.set_val_eq, hq, get_set _ _ _ _ (by omega), List.take_add_one, hj]
    simp only [List.mem_append, Option.toList_some, List.mem_singleton]
    by_cases c : k = j
    · subst c
      have mem : k ∈ u.signers := (mem_listOf ..).1 (List.mem_of_getElem? hj)
      have gone : b = true ↔ k ∈ u.gone := by rw [hb, ← h.gone, mem_parts]
      rw [if_pos rfl, if_pos (.inr rfl), hz, deref_val, Table.keep]
      dsimp only
      rw [if_pos mem, ← b2, ← hx, Rust.bytes_length, apply_ite bytes]
      exact if_congr (by simp [← gone]) rfl rfl
    · rw [if_neg fun z => c (Fin.ext (by omega)), w2]
      exact if_congr (by simp [c]) rfl rfl
  · rintro it it' _ e ⟨w, rfl, w1, w2⟩
    unfold link.Desk.keep_loop.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, h.gid, h.t, h.perm, h.order, ⟨w1, fun j => ?_⟩, fun j => ?_, h.gone, h.suspects, h.asked, h.one⟩
    · rw [w2, List.take_of_length_le (i := r.len.val) (h3.trans h2.symm).le]
      split_ifs with c
      · rfl
      · exact (if_neg (by simpa using c)).symm
    · have := h.whole j
      simp only [Table.keep]
      split_ifs with a b
      exacts [.inr b.2, .inl rfl, this]
theorem silent_spec (h : IsDesk O g d u) (v : Slice Text) {f} (hv : u.Lists v.val f) :
    link.Desk.silent d v ⦃ s => s.val = setNo (u.signers.filter fun j => f j = []) ⦄ := by
  have := line_sizes hℓ
  unfold link.Desk.silent link.Desk.silent_loop
  refine spec_bind (signers_spec hℓ h) fun s hs => spec_bind (members_desk hℓ h hs) fun r ⟨h1, h2, h3⟩ => ?_
  refine index_loop _ (fun m (x : U16) => ∀ k, x.val.testBit k = true ↔ ∃ j ∈ (listOf u.signers).take m, f j = [] ∧ j.val = k)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' x hi e hx
    have hi : i.val < (listOf u.signers).length := by simp at hi; omega
    have hj := List.getElem?_eq_getElem hi
    generalize (listOf u.signers)[i.val] = j at hj
    obtain ⟨a1, a2⟩ := party_at h1 hj
    obtain ⟨b1, b2⟩ := lists_at hv hj
    have := j.2
    unfold link.Desk.silent_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (slice_index v i b1) fun z hz => spec_bind (alloc.vec.Vec.is_empty_spec _ z) fun b hb => ?_
    have empty : b = true ↔ f j = [] := by rw [hb, ← b2, ← hz, List.isEmpty_iff, bytes, List.map_eq_nil_iff]
    refine Sess.spec_ite (fun c => spec_bind (vec_index r i a1) fun p hp => spec_bind (alone_spec p) fun w hw => ?_) fun c => (spec_ok _).2 ⟨_, rfl, fun k => ?_⟩
    · simp only [lift, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, fun k => ?_⟩
      rw [UScalar.val_or, Nat.testBit_or, Bool.or_eq_true, hx, hw, hp, a2, List.take_add_one, hj]
      simp only [List.mem_append, Option.toList_some, List.mem_singleton]
      refine ⟨fun a => a.elim (fun ⟨l, p, q⟩ => ⟨l, .inl p, q⟩) fun a => ⟨j, .inr rfl, empty.1 c, by omega⟩, ?_⟩
      rintro ⟨l, p | rfl, q⟩
      exacts [.inl ⟨l, p, q⟩, .inr (by omega)]
    · rw [hx, List.take_add_one, hj]
      simp only [List.mem_append, Option.toList_some, List.mem_singleton]
      refine ⟨fun ⟨l, p, q⟩ => ⟨l, .inl p, q⟩, ?_⟩
      rintro ⟨l, p | rfl, q⟩
      exacts [⟨l, p, q⟩, absurd (empty.2 q.1) c]
  · intro it it' x e hx
    unfold link.Desk.silent_loop.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, eq_setNo fun k => ?_⟩
    rw [hx, List.take_of_length_le (i := r.len.val) (h3.trans h2.symm).le]
    simp only [mem_listOf, Finset.mem_filter, and_assoc]
theorem forget_spec (h : IsDesk O g d u) (s : U16) : link.Desk.forget d s ⦃ d' => IsDesk O g d' (u.forget (parts ℓ s)) ⦄ := by
  have := line_sizes hℓ
  have len := h.handles.1
  unfold link.Desk.forget link.Desk.forget_loop
  simp only [lift, bind_tc_ok]
  refine spec_bind (index_loop _ (fun m (w : alloc.vec.Vec Text) => w.val.length = 2 * ℓ.n ∧
    ∀ a, (w.val[a]!).val = if a < m ∧ s.val.testBit (a / 2) = true then [] else (d.handles.val[a]!).val) (fun w => w.val.length = 2 * ℓ.n ∧
    ∀ a, (w.val[a]!).val = if a < 2 * ℓ.n ∧ s.val.testBit (a / 2) = true then [] else (d.handles.val[a]!).val) _ _ _ (by simp) ⟨len, by simp⟩ ?_ ?_)
    fun w ⟨w1, w2⟩ => (spec_ok _).2 ⟨h.gid, h.t, h.perm, h.order, ⟨w1, fun j => ?_⟩, fun j => ?_, ?_, h.suspects, h.asked, h.one⟩
  · rintro i it it' w hi e ⟨w1, w2⟩
    have hi : i.val < 2 * ℓ.n := by simp at hi; omega
    unfold link.Desk.forget_loop.body
    simp only [e, lift, bind_tc_ok]
    step as ⟨a, ha⟩
    have ea : (UScalar.cast .U16 a).val = i.val / 2 := by
      rw [UScalar.cast_val_eq, ha]; exact Nat.mod_eq_of_lt (by simp; omega)
    step as ⟨p, hp⟩
    refine spec_bind (has_spec s p) fun b hb => ?_
    rw [hp, ea, Nat.add_sub_cancel, decide_eq_true (by omega), Bool.true_and] at hb
    refine Sess.spec_ite (fun c => ?_) fun c => (spec_ok _).2 ⟨_, rfl, w1, fun k => ?_⟩
    · step as ⟨_, back, _, hback⟩
      refine ⟨_, rfl, by rw [hback]; simpa using w1, fun k => ?_⟩
      rw [hback, alloc.vec.Vec.set_val_eq, get_set _ _ _ _ (by omega)]
      by_cases z : k = i.val
      · rw [if_pos z, if_pos ⟨by omega, by rw [z, ← hb, c]⟩]; rfl
      · rw [if_neg z, w2]; exact if_congr (and_congr_left fun _ => by omega) rfl rfl
    · rw [w2]
      refine if_congr (and_congr_left fun a => ⟨by omega, fun q => ?_⟩) rfl rfl
      by_contra z
      exact c (by rw [hb, show i.val = k by omega, a])
  · rintro it it' w e ⟨w1, w2⟩
    unfold link.Desk.forget_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, w1, by simpa [len] using w2⟩
  · have := j.2
    rw [w2, Table.forget, apply_ite bytes, h.handles.2, Nat.mul_div_cancel_left _ two_pos]
    exact if_congr (by rw [mem_parts]; exact and_iff_right (by omega)) rfl rfl
  · have := h.whole j
    simp only [Table.forget]
    split_ifs
    exacts [.inl rfl, this]
  · exact (parts_or _ _).trans (by rw [h.gone]; rfl)
theorem end_spec (h : IsDesk O g d u) (c s : U16) {P} (hs : s.val = setNo P) :
    link.Desk.end d c s ⦃ d' => IsDesk O g d' (u.ended (parts ℓ c) P) ⦄ := by
  have := line_sizes hℓ
  have hl : d.order.val.length = ℓ.n := by simpa [nats, h.perm.length_eq] using congrArg List.length h.order
  have named : parts ℓ (c ||| s) = parts ℓ c ∪ P := by rw [parts_or, parts_setNo hs]
  have part (inside : Bool) : ((nats d.order.val).filter fun x => (decide (1 ≤ x) && (c ||| s).val.testBit (x - 1)) == inside) =
      (u.order.filter fun j => decide (j ∈ parts ℓ c ∪ P) == inside).map (·.val + 1) := by
    rw [h.order, List.filter_map]
    congr 1
    refine List.filter_congr fun j _ => ?_
    rw [← named]
    simp [Function.comp]
  unfold link.Desk.end
  simp only [lift, bind_tc_ok]
  refine spec_bind (put_part_spec _ _ _ _ (by simp; omega)) fun o ho => ?_
  rw [deref_val, part] at ho
  have lo : o.val.length ≤ ℓ.n := by
    have := congrArg List.length ho
    have := List.length_filter_le (fun j => decide (j ∈ parts ℓ c ∪ P) == false) u.order
    have := h.perm.length_eq
    simp [nats] at *; omega
  refine spec_bind (put_part_spec _ _ _ _ (by simp; omega)) fun o' ho' => spec_bind (forget_spec hℓ h _) fun d' h' => (spec_ok _).2 ?_
  rw [deref_val, part, ho] at ho'
  rw [named] at h'
  refine ⟨h'.gid, h'.t, ?_, ?_, h'.handles, h'.whole, h'.gone, hs, rfl, fun j _ a => by obtain ⟨-, _, a, -⟩ := a; cases a⟩
  · refine List.Perm.trans ?_ h.perm
    refine List.perm_append_comm.trans (List.Perm.trans ?_ (List.filter_append_perm (fun j => decide (j ∈ parts ℓ c ∪ P)) u.order))
    refine List.Perm.of_eq ?_
    congr 1
    exact List.filter_congr fun j _ => by simp
  · rw [ho', Table.ended]
    dsimp only
    rw [List.map_append]
    show [] ++ _ ++ _ = _
    rw [List.nil_append]
    congr 2 <;> exact List.filter_congr fun j _ => by simp
theorem fail_spec (h : IsDesk O g d u) (e : rime.Abort) (s : U16) {P} (hs : s.val = setNo P) :
    link.Desk.fail d e s ⦃ b d' => IsDesk O g d' (u.failed e P) ∧ (b = true ↔ (e matches .Party _ ∨ e = .Nobody)) ∧ (b = false → d' = d) ⦄ := by
  have := line_sizes hℓ
  unfold link.Desk.fail
  cases e with
  | Party j =>
    refine spec_bind (alone_spec j) fun w hw => spec_bind (end_spec hℓ h w _ (P := ∅) (by simp [setNo])) fun d' h' => (spec_ok _).2 ⟨?_, by simp, by simp⟩
    have : parts ℓ w = Finset.univ.filter fun i => i.val + 1 = j.val := by
      ext i
      have := i.2
      rw [mem_parts, hw, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
      exact and_iff_left (by omega)
    rwa [this] at h'
  | Nobody =>
    refine spec_bind (end_spec hℓ h _ s hs) fun d' h' => (spec_ok _).2 ⟨?_, by simp, by simp⟩
    have : parts ℓ 0#u16 = ∅ := by ext i; simp
    rwa [this] at h'
  | _ => exact (spec_ok _).2 ⟨h, by simp, fun _ => rfl⟩
end Rime.Tie.OpenTie.Face
