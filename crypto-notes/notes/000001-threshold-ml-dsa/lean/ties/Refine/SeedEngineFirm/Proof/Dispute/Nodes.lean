import Refine.SeedEngineFirm.Proof.Dispute.Keeps
/-! # Sides, places of Open and nodes that do not fit -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
open seed_engine.firm.dispute
open Common (Bytes)
variable {R T : Type} [CommRing R] {C : Dead R T} {I : field.Whole T} {u : sums.View} {v : View R} {b : Seen} {cache : sums.Cache}
variable {a : walk.Walk T} {W : Walk R} {O : Type} {J : Outer O} {o : O}

/-- X, Y and Z of each slot, as the search tests them. -/
def sidesOf (v : View R) (left c : List (List R)) : List (ℕ × ℕ × List R) := let lasts := v.t.lasts.val.zipIdx
  lasts.map (fun a => (0, a.1.slot.val, left.getD a.2 [])) ++ lasts.map (fun a => (1, a.1.slot.val, column c a.2)) ++
    (List.range v.P.terms.slots.val).map fun s => (2, s, column c (v.t.lasts.val.length + s))
theorem sidesOf_length (left c : List (List R)) : (sidesOf v left c).length = 2 * v.t.lasts.val.length + v.P.terms.slots.val := by simp [sidesOf]; omega
theorem named_three : asks.LEFT.val = 0 ∧ asks.RIGHT.val = 1 ∧ asks.Z.val = 2 := by unfold asks.LEFT asks.RIGHT asks.Z; simp
variable {l : alloc.vec.Vec (alloc.vec.Vec T)} {left : List (List R)} {s : Slice (alloc.vec.Vec (sums.Value T))} {c : List (List R)}
theorem row_at (hl : AllAre C l left) (k : Usize) (hk : k.val < left.length) : Slice.index_usize l.deref k ⦃ w => C.Are w.val (left.getD k.val []) ⦄ := by
  have e := List.Forall₂.length_eq hl
  refine spec_mono (Slice.index_usize_spec _ k (by simpa [e] using hk)) fun w ew => ?_
  simp only [deref_val] at ew
  exact ew ▸ hl.at _
theorem row_rank {P : Plan} (hr : ∀ y ∈ left, ByRank P y) {k : ℕ} (hk : k < left.length) : ByRank P (left.getD k []) :=
  hr _ (by rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem _)
theorem side_at (h : OnTest C I u v) (hl : AllAre C l left) (ll : left.length = v.t.lasts.val.length) (hr : ∀ y ∈ left, ByRank v.P y)
    (hs : AreClaims C (.replicate (nodeAt v v.t.levels.val.length 0) True) s.val c) (hc : ByRank v.P c) (k : Usize) (hk : k.val < (sidesOf v left c).length) :
    walk.levels.side I v.t l.deref s k ⦃ n p => let e := (sidesOf v left c)[k.val]; nats n.val = [e.1, e.2.1, 0] ∧ C.Are p.val e.2.2 ∧ ByRank v.P e.2.2 ⦄ := by
  have um := umax h.words
  have n1 := nodeAt_le (v := v) (Nat.zero_le _) h.test.test.2.1.levels.1.le
  have n0 : nodeAt v 0 0 = v.t.lasts.val.length + v.P.terms.slots.val + 1 := by simp [nodeAt]
  have l32 := h.test.test.2.1.lasts_le
  have lk := (sidesOf_length left c) ▸ hk
  have col : ∀ j, ByRank v.P (column c j) := fun j => (column_length c j).trans hc
  obtain ⟨a0, a1, a2⟩ := named_three
  unfold walk.levels.side
  dsimp only
  split
  · next lt =>
    have lt : k.val < v.t.lasts.val.length := by scalar_tac
    have e : (sidesOf v left c)[k.val] = (0, v.t.lasts.val[k.val].slot.val, left.getD k.val []) := by
      simp only [sidesOf]; rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simpa using lt)]; simp
    step as ⟨z, ez⟩
    refine spec_bind (row_at hl k (by omega)) fun w hw => ?_
    rw [vecClone_eq _ h.laws.whole.clone, bind_tc_ok]
    exact (spec_ok _).2 (by rw [e]; exact ⟨by simp [nats, a0, ez], hw, row_rank hr (by omega)⟩)
  next lt =>
  have ge : v.t.lasts.val.length ≤ k.val := by scalar_tac
  obtain ⟨i, qi, ei⟩ := spec_imp_exists (mul_ok h.words 2#usize v.t.lasts.len (by simp; omega))
  obtain ⟨j, qj, ej, -⟩ := spec_imp_exists (Usize.sub_spec (x := k) (y := v.t.lasts.len) (by simpa using ge))
  simp only [vec_len_val] at ei ej
  simp only [qi, qj, bind_tc_ok]
  split
  · next lt =>
    have lt : k.val < 2 * v.t.lasts.val.length := by scalar_tac
    have e : (sidesOf v left c)[k.val] = (1, v.t.lasts.val[j.val].slot.val, column c j.val) := by
      simp only [sidesOf]; rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simpa using ge)]; simp [ej]
    step as ⟨z, ez⟩
    exact spec_bind (column_spec hs j (by simp; omega)) fun p hp => (spec_ok _).2 (by rw [e]; exact ⟨by simp [nats, a1, ez], hp, col _⟩)
  · next lt =>
    have ge2 : 2 * v.t.lasts.val.length ≤ k.val := by scalar_tac
    step as ⟨q, eq⟩
    have e : (sidesOf v left c)[k.val] = (2, q.val, column c j.val) := by
      simp only [sidesOf]; rw [List.getElem_append_right (by simp; omega)]
      simp only [List.getElem_map, List.getElem_range, List.length_append, List.length_map, List.length_zipIdx]
      rw [show k.val - (v.t.lasts.val.length + v.t.lasts.val.length) = q.val by scalar_tac, show v.t.lasts.val.length + q.val = j.val by scalar_tac]
    exact spec_bind (column_spec hs j (by simp; omega)) fun p hp => (spec_ok _).2 (by rw [e]; exact ⟨by simp [nats, a2], hp, col _⟩)
theorem unfit_side_spec (h : OnTest C I u v) (ha : Idle C a v W) (hl : AllAre C l left) (ll : left.length = v.t.lasts.val.length) (hr : ∀ y ∈ left, ByRank v.P y)
    (hs : AreClaims C (.replicate (nodeAt v v.t.levels.val.length 0) True) s.val c) (hc : ByRank v.P c) (n : Usize) (hn : n.val = (sidesOf v left c).length) :
    walk.levels.Walk.unfit_side I a v.t l.deref s n ⦃ r => ((sidesOf v left c).find? fun e => ¬ Fits C v e.2.2).elim (r = none) fun e =>
      ∃ k, r = some k ∧ ∃ hk : k.val < (sidesOf v left c).length, (sidesOf v left c)[k.val] = e ⦄ := by
  unfold walk.levels.Walk.unfit_side walk.levels.Walk.unfit_side_loop
  refine seek _ _ _ _ _ n hn ?_ ?_
  · intro k it it' hk e
    simp only [walk.levels.Walk.unfit_side_loop.body, e, bind_tc_ok]
    refine spec_bind (side_at h hl ll hr hs hc k hk) ?_
    rintro ⟨_, p⟩ ⟨-, hp, rk⟩
    refine spec_bind (fits_spec h ha (x := p.deref) (by rw [deref_val]; exact hp) rk) fun b hb => ?_
    split
    · next t => exact (spec_ok _).2 (.inr ⟨by simpa using hb.1 t, rfl⟩)
    · next t => exact (spec_ok _).2 (.inl ⟨by simpa using mt hb.2 t, _, rfl, k, rfl, hk, rfl⟩)
  · intro it it' e
    simp [walk.levels.Walk.unfit_side_loop.body, e]
theorem curve_at (h : OnTest C I u v) (ha : Idle C a v W) {p : alloc.vec.Vec T} {z} (hp : C.Are p.val z) (hz : ByRank v.P z) (k : Usize)
    (hk : k.val < v.P.terms.slots.val) : field.Curve.value I a.curve p.deref k ⦃ r => C.Is r (valueAt C v z k.val) ⦄ :=
  curve_value h.laws h.valid ha.1.2.1 h.staffed (by rw [deref_val]; exact hp) hz k hk
theorem false_open_spec (h : OnTest C I u v) (ha : Idle C a v W) (hl : AllAre C l left) (ll : left.length = v.t.lasts.val.length) (hr : ∀ y ∈ left, ByRank v.P y) :
    walk.levels.Walk.false_open I a u v.t.lasts.deref l.deref ⦃ r => (v.t.lasts.val.zipIdx.find? fun e =>
      valueAt C v (left.getD e.2 []) e.1.slot.val ≠ Slots.opened C.toField v.P v.x e.1).elim (r = none) fun e =>
        ∃ k, r = some k ∧ ∃ hk : k.val < v.t.lasts.val.length, (v.t.lasts.val[k.val], k.val) = e ⦄ := by
  unfold walk.levels.Walk.false_open walk.levels.Walk.false_open_loop
  rw [h.plan]
  refine seek _ _ _ _ _ _ (by simp) ?_ ?_
  · intro k it it' hk e
    have hk' : k.val < v.t.lasts.val.length := by simpa using hk
    have m := List.getElem_mem hk'
    simp only [walk.levels.Walk.false_open_loop.body, e, bind_tc_ok, List.getElem_zipIdx, zero_add]
    refine spec_bind (row_at hl k (by omega)) fun w hw => ?_
    have q : Slice.index_usize v.t.lasts.deref k = ok v.t.lasts.val[k.val] := by
      obtain ⟨z, e, ez⟩ := spec_imp_exists (Slice.index_usize_spec v.t.lasts.deref k (by simpa using hk'))
      rw [e, ez]; simp only [deref_val]
    simp only [q, bind_tc_ok]
    refine spec_bind (curve_at h ha hw (row_rank hr (by omega)) _ (h.test.test.2.1.lasts.2.2.2 _ m).1) fun t ht => ?_
    refine spec_bind (opened_spec h m) fun t1 h1 => spec_bind (h.laws.same _ _ ht.1 h1.1) fun b hb => ?_
    rw [ht.2, h1.2] at hb
    split
    · next q => exact (spec_ok _).2 (.inr ⟨by simpa using hb.1 q, rfl⟩)
    · next q => exact (spec_ok _).2 (.inl ⟨by simpa using mt hb.2 q, _, rfl, k, rfl, hk', rfl⟩)
  · intro it it' e
    simp [walk.levels.Walk.false_open_loop.body, e]
theorem open_terms_spec (h : OnTest C I u v) (ha : Idle C a v W) (U : U32) (hU : U.val < 2 ^ v.P.terms.n.val) (k : Usize) (hk : k.val < v.P.terms.slots.val)
    {p : alloc.vec.Vec T} {z} (hp : C.Are p.val z) (hz : ByRank v.P z) : walk.levels.Walk.open_terms I a v.P.terms U k p.deref ⦃ r =>
      List.Forall₂ (IsValue C True) r.val ((listed (preparers v.P)).mapIdx fun j e => C.weight v.P.terms U.val e k.val * z.getD j 0) ⦄ := by
  have few := h.few
  have l32 := listed_le (preparers v.P)
  have la : a.all.val.length = (listed (preparers v.P)).length := by rw [← ha.all]; simp
  unfold ByRank at hz
  unfold walk.levels.Walk.open_terms walk.levels.Walk.open_terms_loop
  simp only [h.laws.rings.1, bind_tc_ok]
  refine spec_bind (h.plan ▸ h.base) fun base hb => ?_
  have S := h.laws.smalls h.valid _ hb
  refine spec_mono (SeedEngineFirm.Proof.push_loop (·.val) _ (fun j r => IsValue C True r
    (C.weight v.P.terms U.val (listed (preparers v.P))[j]! k.val * z.getD j 0)) (fun _ _ => True) _ _ _ (by simp) trivial ?_ ?_) ?_
  · intro j it it' out _ hj e lo _
    have hj : j.val < (listed (preparers v.P)).length := by simpa [la] using hj
    simp only [walk.levels.Walk.open_terms_loop.body, e, bind_tc_ok]
    refine spec_bind (listed_at ha.all j hj) fun i ei => spec_bind (S.slot k hk) fun t ht => ?_
    refine spec_bind (S.weight U i t _ hU (ei ▸ h.member (List.getElem_mem hj)) (S.near _ _ ht)) fun w hw => ?_
    refine spec_bind (h.laws.small _ _ _ hb (S.near _ _ hw).1) fun t1 h1 => ?_
    refine spec_bind (slice_is (show Are C.good C.el p.deref.val z by rw [deref_val]; exact hp) j (by rw [deref_val, Are.length hp]; omega)) fun t2 h2 => ?_
    refine spec_bind (h.laws.whole.times' h1 h2) fun t3 h3 => spec_bind (value_whole h.laws h3) fun q hq => ?_
    step as ⟨out', eo⟩
    exact ⟨out', _, rfl, eo, by rwa [h.laws.weight, getElem!_pos (listed (preparers v.P)) _ hj, ← ei]⟩
  · intro it it' out e
    simp [walk.levels.Walk.open_terms_loop.body, e]
  rintro r ⟨-, t, e, ht⟩
  rw [e]
  refine List.forall₂_iff_get.2 ⟨by simpa [la] using ht.length_eq, fun j h1 h2 => ?_⟩
  have h3 : j < (listed (preparers v.P)).length := by simpa using h2
  simpa [List.getElem?_eq_getElem h3] using (List.forall₂_iff_get.1 ht).2 j (by simpa using h1) (by simpa [la] using h3)

/-- The node a is false, and the code has found it. -/
def Off (C : Dead R T) (v : View R) (c : List (List R)) (a : ℕ × ℕ × ℕ) : Bool := ¬ Fits C v (column c a.2.2) ∨
  (column c (a.2.2 + 1)).sum ≠ valueAt C v (column c a.2.2) 0 + (replyTo C v a.1).getD a.2.1 0
def Found (C : Dead R T) (v : View R) (c : List (List R)) (a : ℕ × ℕ × ℕ) (r : Option walk.levels.Node) : Prop := ∃ n, r = some n ∧
  (n.place.val, n.m.val, n.at.val) = a ∧ n.mask = (if Fits C v (column c a.2.2) then none else (step v.P a.1).mask) ∧
  a.2.2 + 1 < nodeAt v v.t.levels.val.length 0 ∧ IsPlace v.P a.1 .Kept C.whole (step v.P a.1).count.val ∧ a.2.1 < (step v.P a.1).count.val ∧
  ∃ w ∈ (step v.P a.1).mask, IsWire v.P w.val C.whole (step v.P a.1).count.val
def nodesOf (v : View R) (p : Place × ℕ) : List (ℕ × ℕ × ℕ) := (List.range (2 * Slots.blocks v.t p.2 - 2)).map fun m => (p.1.val, m, nodeAt v p.2 m)
theorem false_in_spec (h : OnTest C I u v) (ha : Idle C a v W) (hs : AreClaims C (.replicate (nodeAt v v.t.levels.val.length 0) True) s.val c)
    (hc : ByRank v.P c) (k : Usize) (hk : k.val < v.t.levels.val.length) (i : Usize) (hi : i.val = nodeAt v k.val 0) :
    walk.levels.Walk.false_in I a u v.t.levels.val[k.val] s i ⦃ r =>
      ((nodesOf v (v.t.levels.val[k.val], k.val)).find? (Off C v c)).elim (r = none) (Found C v c · r) ⦄ := by
  have um := umax h.words
  obtain ⟨-, k0, k1, ⟨w, ew, hw⟩, k3⟩ := level_facts h k hk
  have ht := h.test.test.2.1
  obtain ⟨b2, b8⟩ := ht.at k0
  have n1 := nodeAt_succ (v := v) k0
  have n2 := nodeAt_le (v := v) (show k.val + 1 ≤ _ from hk) ht.levels.1.le
  have n3 := nodeAt_lt h _ k0.le
  have lb := ht.counts.1
  have col : ∀ j, ByRank v.P (column c j) := fun j => (column_length c j).trans hc
  unfold walk.levels.Walk.false_in walk.levels.Walk.false_in_loop
  rw [h.plan]
  refine spec_bind (reply_spec h.toOn _ k1.1 k3) fun rep hr => spec_bind (step_at _ k1.1) ?_
  rintro _ rfl
  refine seek _ _ _ _ _ _ (by simp [nodesOf, hr.2]) ?_ ?_
  · intro m it it' hm e
    have hm' : m.val < 2 * Slots.blocks v.t k.val - 2 := by simpa [nodesOf] using hm
    simp only [walk.levels.Walk.false_in_loop.body, e, bind_tc_ok, nodesOf, List.getElem_map, List.getElem_range, Off, Option.mem_def.1 ew]
    refine spec_bind (mul_ok h.words _ m (by simp; omega)) fun j ej => spec_bind (Usize.add_spec (by simp at ej; omega)) fun t et => ?_
    have et : t.val = nodeAt v k.val m.val := by rw [← nodeAt_add]; simp at ej; omega
    have n4 := nodeAt_lt h _ ht.levels.1.le
    have n5 := ht.levels.1
    have lt : nodeAt v k.val m.val + 1 < nodeAt v v.t.levels.val.length 0 := by rw [← nodeAt_add]; omega
    have fin : ∀ (z : Option Wire), z = (if Fits C v (column c (nodeAt v k.val m.val)) then none else some w) →
        Found C v c ((v.t.levels.val[k.val]).val, m.val, nodeAt v k.val m.val) (some ⟨v.t.levels.val[k.val], m, t, z⟩) := fun z ez =>
      ⟨_, rfl, by rw [et], by rw [ez, Option.mem_def.1 ew], lt, k1.2.2.2 ▸ k1, k1.2.2.2 ▸ hm', w, ew, k1.2.2.2 ▸ hw⟩
    refine spec_bind (column_spec hs t (by simp; omega)) fun masks hm => ?_
    rw [et] at hm
    refine spec_bind (fits_spec h ha (x := masks.deref) (by rw [deref_val]; exact hm) (col _)) fun b hb => ?_
    split
    · next q =>
      have q : ¬ Fits C v (column c (nodeAt v k.val m.val)) := by simpa [← hb] using q
      exact (spec_ok _).2 (.inl ⟨by simp [q], _, rfl, fin _ (if_neg q).symm⟩)
    next q =>
    have q : Fits C v (column c (nodeAt v k.val m.val)) := by simpa [← hb] using q
    refine spec_bind (Usize.add_spec (by simp; omega)) fun t1 e1 => ?_
    have e1 : t1.val = nodeAt v k.val m.val + 1 := by simpa [et] using e1
    refine spec_bind (column_spec hs t1 (by simp; omega)) fun z hz => spec_bind (total_spec h.laws (x := z.deref) (by rw [deref_val]; exact hz)) fun g hg => ?_
    refine spec_bind (curve_at h ha hm (col _) 0#usize h.valid.2.2.2.2.1) fun g1 h1 => spec_bind (slice_is hr.1 m (by omega)) fun g2 h2 => ?_
    refine spec_bind (h.laws.whole.plus' h1 h2) fun g3 h3 => spec_bind (h.laws.same _ _ hg.1 h3.1) fun b2 hb2 => ?_
    rw [hg.2, h3.2, e1] at hb2
    split
    · next r => exact (spec_ok _).2 (.inr ⟨by simpa [q] using hb2.1 r, rfl⟩)
    · next r => exact (spec_ok _).2 (.inl ⟨by simpa [q] using mt hb2.2 r, _, rfl, fin _ (if_pos q).symm⟩)
  · intro it it' e
    simp [walk.levels.Walk.false_in_loop.body, e]
theorem false_node_spec (h : OnTest C I u v) (ha : Idle C a v W) (hs : AreClaims C (.replicate (nodeAt v v.t.levels.val.length 0) True) s.val c)
    (hc : ByRank v.P c) (i : Usize) (hi : i.val = nodeAt v 0 0) : walk.levels.Walk.false_node I a u v.t s i ⦃ r =>
      ((v.t.levels.val.zipIdx.flatMap (nodesOf v)).find? (Off C v c)).elim (r = none) (Found C v c · r) ⦄ := by
  have um := umax h.words
  have lb := h.test.test.2.1.counts.1
  unfold walk.levels.Walk.false_node walk.levels.Walk.false_node_loop
  refine span_loop stepsSize _ (fun k (j : Usize) => j.val = nodeAt v k 0 ∧ ((v.t.levels.val.zipIdx.take k).flatMap (nodesOf v)).find? (Off C v c) = none)
    _ _ _ _ ⟨hi, rfl⟩ ?_ ?_
  · rintro k it it' j _ hk e ⟨ej, no⟩
    have hk : k.val < v.t.levels.val.length := by simpa using hk
    obtain ⟨-, k0, k1, -, k3⟩ := level_facts h k hk
    have n3 := nodeAt_lt h _ k0.le
    obtain ⟨b2, b8⟩ := h.test.test.2.1.at k0
    have tk := zipIdx_take _ hk
    simp only [walk.levels.Walk.false_node_loop.body, e, bind_tc_ok]
    step as ⟨p, ep⟩
    subst ep
    refine spec_bind (false_in_spec h ha hs hc k hk j ej) fun r hr => ?_
    cases f : (nodesOf v (v.t.levels.val[k.val], k.val)).find? (Off C v c) with
    | some z =>
      rw [f] at hr
      obtain ⟨n, rfl, g⟩ := hr
      refine (spec_ok _).2 (.inr ⟨_, rfl, ?_⟩)
      rw [← List.take_append_drop (k.val + 1) v.t.levels.val.zipIdx, tk, List.flatMap_append, List.flatMap_append, List.find?_append, List.find?_append,
        no, List.flatMap_singleton, f]
      exact ⟨n, rfl, g⟩
    | none =>
      rw [f] at hr
      obtain rfl : r = none := hr
      simp only [Option.isSome_none, Bool.false_eq_true, if_false]
      step as ⟨p, ep⟩
      subst ep
      refine spec_bind (h.plan ▸ reply_spec h.toOn _ k1.1 k3) fun rep hr => spec_bind (mul_ok h.words _ _ (by simp [hr.2]; omega)) fun i2 e2 => ?_
      simp only [Slice.len_val, hr.2] at e2
      refine spec_bind (Usize.add_spec (by simp at e2; omega)) fun i3 e3 => (spec_ok _).2 (.inl ⟨_, rfl, by rw [nodeAt_succ k0]; simp at e2; omega, ?_⟩)
      rw [tk, List.flatMap_append, List.find?_append, no, List.flatMap_singleton, f]; rfl
  · rintro it it' j e ⟨-, no⟩
    simp only [walk.levels.Walk.false_node_loop.body, e, bind_tc_ok]
    rw [List.take_of_length_le (by simp)] at no
    exact (spec_ok _).2 ⟨_, rfl, by rw [no]; rfl⟩
theorem node_terms_spec (h : OnTest C I u v) (ha : Idle C a v W) {n} (hs : AreClaims C (.replicate n True) s.val c) (hc : ByRank v.P c) (i : Usize)
    (hi : i.val + 1 < n) (hn : n < 2 ^ 32) : walk.levels.Walk.node_terms I a s i ⦃ r =>
      List.Forall₂ (IsValue C True) r.val (c.mapIdx fun j z => z.getD (i.val + 1) 0 - cell W.factors j 0 * z.getD i.val 0) ⦄ := by
  have um := umax h.words
  have ls : s.val.length = (members (preparers v.P)).card := hs.length_eq.trans hc
  have l32 := members_le (preparers v.P)
  unfold walk.levels.Walk.node_terms walk.levels.Walk.node_terms_loop
  refine spec_mono (SeedEngineFirm.Proof.push_loop (·.val) _ (fun j r => IsValue C True r
    (cell c j (i.val + 1) - cell W.factors j 0 * cell c j i.val)) (fun _ _ => True) _ _ _ (by simp) trivial ?_ ?_) ?_
  · intro j it it' out _ hj e lo _
    have hj : j.val < s.val.length := by simpa using hj
    have hw := hs.wholeRow hj
    have lw := hw.1
    simp only [walk.levels.Walk.node_terms_loop.body, e, bind_tc_ok]
    refine spec_bind (rank_factors ha j (by omega)) fun f ⟨hf, lf⟩ => spec_bind (vec_is hf 0#usize (by
      rw [Are.length hf, lf]; exact h.valid.2.2.2.2.1)) fun t ht => ?_
    step as ⟨z, ez⟩
    subst ez
    step as ⟨z1, e1⟩
    refine spec_bind (h.laws.whole.times' ht (e1 ▸ hw.2 _ _ (by omega))) fun m hm => ?_
    step as ⟨z, ez⟩
    subst ez
    step as ⟨i1, ei⟩
    step as ⟨z2, e2⟩
    refine spec_bind (h.laws.whole.minus' (e2 ▸ hw.2 _ _ (by omega)) hm) fun t1 h1 => spec_bind (value_whole h.laws h1) fun q hq => ?_
    step as ⟨out', eo⟩
    exact ⟨out', _, rfl, eo, by rwa [← ei]⟩
  · intro it it' out e
    simp [walk.levels.Walk.node_terms_loop.body, e]
  rintro r ⟨-, t, e, ht⟩
  rw [e]
  refine List.forall₂_iff_get.2 ⟨by simpa [hs.length_eq] using ht.length_eq, fun j h1 h2 => ?_⟩
  have h3 : j < c.length := by simpa using h2
  simpa [cell, List.getElem?_eq_getElem h3] using (List.forall₂_iff_get.1 ht).2 j (by simpa using h1) (by simpa [hs.length_eq] using h3)

end Refine.SeedEngineFirm.Dispute
