import Refine.SeedEngineFirm.Proof.Dispute.Blinds
import Refine.SeedEngineFirm.Proof.Dispute.Moves
/-! # The calls of step 1 on the claims of one party and on columns -/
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
variable {l : Slice walk.start.Blind}

theorem copy_vec (inst : core.clone.Clone T) (hc : ∀ x, inst.clone x = ok x) (w : alloc.vec.Vec T) : alloc.vec.CloneVec.clone inst w = ok w := by
  obtain ⟨s, e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := inst.clone) (s := w.slice) fun x _ => hc x)
  simp only [alloc.vec.CloneVec.clone, e, ← h, bind_tc_ok]
/-- The whole forms of the values a are y. -/
def Wholes (C : Dead R T) (a : List (sums.Value T)) (y : List R) (n : ℕ) : Prop :=
  a.length = n ∧ ∀ k (h : k < a.length), C.Is a[k].whole (y.getD k 0)
theorem Wholes.read {a : Slice (sums.Value T)} {y n} (h : Wholes C a.val y n) (k : Usize) (hk : k.val < n) :
    Slice.index_usize a k ⦃ z => C.Is z.whole (y.getD k.val 0) ⦄ :=
  spec_mono (Slice.index_usize_spec a k (by have := h.1; scalar_tac)) fun _ e => e ▸ h.2 _ _
theorem AreClaims.wholes {n u y} (h : AreClaims C (.replicate n True) u y) {j : ℕ} (hj : j < u.length) : Wholes C u[j].val (y.getD j []) n :=
  ⟨by simpa using (AreClaims.at h hj).1, fun k hk => ((AreClaims.at h hj).2.2 k hk).1⟩
theorem blind_at {t} (hl : l.val.map blindOf = blinds t) (k : Usize) (hk : k.val < l.val.length) :
    ∃ h : k.val < (blinds t).length, blindOf l.val[k.val] = (blinds t)[k.val] :=
  ⟨by simpa [← hl] using hk, by simp [← hl]⟩
theorem find_take {α : Type} {p : α → Bool} {s : List α} {k : ℕ} (hk : k < s.length) :
    (s.take (k + 1)).find? p = ((s.take k).find? p).or (if p s[k] then some s[k] else none) := by
  rw [List.take_succ_eq_append_getElem hk, List.find?_append, List.find?_singleton]
/-- No blind before number k has its tested wire and its slot. -/
theorem find_fresh (t : Test) {k : ℕ} (hk : k < (blinds t).length) : ((blinds t).take k).find?
    (fun b => decide (b.tested = (blinds t)[k].tested ∧ b.slot = (blinds t)[k].slot)) = none :=
  List.find?_eq_none.2 fun b m => by
    obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.1 m
    simpa using List.pairwise_iff_getElem.1 (blinds_apart t) j k (by omega) hk (by omega)

theorem less_x_spec (h : OnTest C I u v) (i : Usize) {a y} (ha : C.Is a y) :
    walk.start.less_x I u v.t i a ⦃ r => C.Is r (y - v.t.lasts.val[i.val]?.elim 0 (Slots.opened C.toField v.P v.x)) ⦄ := by
  unfold walk.start.less_x
  dsimp only
  split
  · next k =>
    have k : i.val < v.t.lasts.val.length := by scalar_tac
    step as ⟨z, ez⟩
    rw [h.plan, List.getElem?_eq_getElem k, ← ez]
    exact spec_bind (opened_spec h (ez ▸ List.getElem_mem k)) fun r hr => h.laws.whole.minus' ha hr
  · next k => rw [List.getElem?_eq_none (by scalar_tac)]; exact (spec_ok _).2 (by simpa using ha)
theorem terms_of_spec (h : OnTest C I u v) (hl : l.val.map blindOf = blinds v.t) {f : Slice T} {g} (hf : C.Are f.val g)
    (lg : g.length = v.P.terms.slots.val) {a : Slice (sums.Value T)} {y} (ha : Wholes C a.val y (claimsOf v.t)) :
    walk.start.terms_of I u v.t l f a ⦃ r => Tally C.good C.el r.val (tested v.t) (termOf C v g y) ⦄ := by
  have L := h.laws.whole
  have ht := h.test.test.2.1
  obtain ⟨z, hz, zero⟩ := L.zero
  unfold walk.start.terms_of walk.start.terms_of_loop
  simp only [hz, bind_tc_ok]
  refine spec_bind (tested_spec h.words ht) fun n en => spec_bind (fromElem_spec _ z (L.clone z) n) fun r er => ?_
  refine index_loop _ (fun k (r : alloc.vec.Vec T) => Tally C.good C.el r.val (tested v.t) fun i => ((((blinds v.t).take k).filter (·.tested = i)).map
    fun b => b.part.elim 0 fun k => g.getD b.slot 0 * y.getD b.place 0 * (y.getD k 0 - v.t.lasts.val[i]?.elim 0 (Slots.opened C.toField v.P v.x))).sum)
    _ _ _ _ (by simp) ⟨by simp [er, en], er ▸ (are_replicate zero _).1, fun m hm => by simp [er, en, zero.2, hm]⟩ ?_ ?_
  · intro k it it' s hk e hs
    obtain ⟨kb, eb⟩ := blind_at hl k (by simpa using hk)
    obtain ⟨b1, b2, b3, b4, -⟩ := blinds_ok ht (List.getElem_mem kb)
    have ls := hs.1
    simp only [walk.start.terms_of_loop.body, e, bind_tc_ok]
    step as ⟨q, eq⟩
    rw [← eq] at eb
    rw [List.take_succ_eq_append_getElem kb]
    rw [← eb] at b1 b2 b3 b4 ⊢
    cases ep : q.part with
    | none => exact (spec_ok _).2 ⟨_, rfl, hs.congr fun i _ => by by_cases c : q.tested.val = i <;> simp [List.filter_append, blindOf, ep, c]⟩
    | some p =>
      refine spec_bind (ha.read p (b2 _ (by simp [blindOf, ep]))) fun z1 h1 => spec_bind (less_x_spec h q.tested h1) fun z2 h2 => ?_
      have b3 : q.tested.val < s.val.length := ls ▸ b3
      step as ⟨z3, e3⟩
      refine spec_bind (slice_is hf q.slot (by rw [Are.length hf, lg]; exact b4)) fun z4 h4 => spec_bind (ha.read q.at b1) fun z5 h5 => ?_
      refine spec_bind (L.times' h4 h5) fun z6 h6 => spec_bind (L.times' h6 h2) fun z7 h7 => spec_bind (L.plus' (e3 ▸ hs.get _) h7) fun z8 h8 => ?_
      step as ⟨_, back, _, e9⟩
      refine ⟨_, rfl, ?_⟩
      rw [e9, alloc.vec.Vec.set_val_eq]
      exact (hs.set h8).congr fun i _ => by by_cases c : q.tested.val = i <;> simp [List.filter_append, blindOf, ep, c]
  · intro it it' s e hs
    simp only [walk.start.terms_of_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, hs.congr fun i _ => ?_⟩
    rw [List.take_of_length_le (by simp [← hl])]; rfl
theorem sums_to_spec {P} (L : Laws C P I) {a : Slice (sums.Value T)} {y n} (ha : Wholes C a.val y n) (hy : n ≤ y.length) (x : Slice U8)
    (hx : x.val.length = C.size True) : walk.start.sums_to I a x ⦃ r => (r = true ↔ C.take True (bytes x.val) = some (y.take n).sum) ⦄ := by
  obtain ⟨z, hz, zero⟩ := L.whole.zero
  unfold walk.start.sums_to walk.start.sums_to_loop
  simp only [hz, bind_tc_ok]
  refine spec_bind (index_loop _ (fun k s => C.Is s (y.take k).sum) (fun s => C.Is s (y.take n).sum) _ _ _ (by simp) zero ?_ ?_) fun s hs => ?_
  · intro k it it' s hk e hs
    have hk : k.val < n := by simpa [ha.1] using hk
    simp only [walk.start.sums_to_loop.body, e, bind_tc_ok]
    refine spec_bind (ha.read k hk) fun q hq => spec_bind (L.whole.plus' hs hq) fun s' h' => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rwa [List.take_succ_eq_append_getElem (by omega), List.sum_append, List.sum_singleton, ← List.getD_eq_getElem _ 0 (by omega)]
  · intro it it' s e hs
    simp only [walk.start.sums_to_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [ha.1] using hs⟩
  refine spec_bind (L.take x hx) fun o ho => ?_
  generalize C.take True (bytes x.val) = w at ho ⊢
  cases ho with
  | none => exact (spec_ok _).2 (by simp)
  | some hq =>
    refine spec_bind (L.same _ _ hq.1 hs.1) fun r hr => ?_
    rw [hq.2, hs.2] at hr
    split <;> exact (spec_ok _).2 (by simp_all)
theorem same_terms_spec (W : Words64) {P} (L : Laws C P I) (t : Test) {s : Slice T} {n g} (hs : Tally C.good C.el s.val n g) {a : Slice (sums.Value T)} {y m}
    (ha : Wholes C a.val y m) (hm : n < m) (hn : n < 100) : walk.start.same_terms I t s a ⦃ r =>
      (r = true ↔ ∀ i < n, (t.levels.val = [] ∧ t.rows.val ≠ [] ∧ i = 0) ∨ g i = y.getD (1 + i) 0) ⦄ := by
  have := umax W
  unfold walk.start.same_terms walk.start.same_terms_loop
  simp only [alloc.vec.Vec.is_empty, bind_tc_ok]
  refine index_loop _ (fun k (r : Bool) => r = true ↔ ∀ i < k, (t.levels.val = [] ∧ t.rows.val ≠ [] ∧ i = 0) ∨ g i = y.getD (1 + i) 0)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro k it it' r hk e hr
    have hk : k.val < n := by simpa [hs.1] using hk
    simp only [walk.start.same_terms_loop.body, e, bind_tc_ok]
    refine spec_bind (hs.read k hk) fun z hz => ?_
    step as ⟨j, ej⟩
    refine spec_bind (ha.read j (by omega)) fun q hq => spec_bind (L.same _ _ hz.1 hq.1) fun c hc => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hz.2, hq.2, ej] at hc
    rw [Nat.forall_lt_succ_right, ← hr, ← hc]
    simp [UScalar.eq_equiv, and_assoc]
  · intro it it' r e hr
    simp only [walk.start.same_terms_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [hs.1] using hr⟩

variable {c : Slice (alloc.vec.Vec (sums.Value T))} {y : List (List R)} {m : ℕ}
theorem first_open_spec (W : Words64) {P} (L : Laws C P I) (hc : AreClaims C (.replicate m True) c.val y) (n : Usize) (hn : n.val < m) (h : n.val < 100) :
    walk.start.first_open I c n ⦃ r => r.val = (firstOf n.val fun i => (column y (1 + i)).sum ≠ 0).getD n.val ⦄ := by
  have := umax W
  unfold walk.start.first_open walk.start.first_open_loop
  refine loop.spec_decr_nat (fun it : Span => n.val - it.start.val) (fun it => it.end = n ∧ it.start.val ≤ n.val ∧
    ∀ i < it.start.val, (column y (1 + i)).sum = 0) _ _ _ ?_ ⟨rfl, by simp, by simp⟩
  rintro it ⟨h1, h2, h3⟩
  unfold walk.start.first_open_loop.body
  obtain ⟨⟨o, it'⟩, e, e1, e2⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_spec it)
  rw [h1] at e1 e2
  simp only [e, bind_tc_ok, uncurry_apply_pair]
  split at e1
  · next k =>
    obtain ⟨rfl, e1⟩ := e1
    step as ⟨j, ej⟩
    refine spec_bind (column_spec hc j (by simp; scalar_tac)) fun q hq => spec_bind (total_spec L (x := q.deref) (by simpa using hq)) fun s hs => ?_
    refine spec_bind (L.is_zero _ hs.1) fun z hz => ?_
    rw [hs.2, ej] at hz
    split
    · next t => exact (spec_ok _).2 ⟨e2, by scalar_tac, fun i hi => by
        by_cases c : i = it.start.val
        exacts [c ▸ hz.1 t, h3 i (by scalar_tac)], by scalar_tac⟩
    · next t =>
      refine (spec_ok _).2 ?_
      rw [firstOf, List.find?_range_eq_some.2 ⟨by simpa using mt hz.2 t, by simpa using k, fun i hi => by simpa using h3 i hi⟩]; rfl
  · next k =>
    obtain ⟨rfl, -⟩ := e1
    refine (spec_ok _).2 ?_
    rw [firstOf, List.find?_eq_none.2 fun i hi => by simpa using h3 i (by simp at hi; scalar_tac)]; rfl
theorem words_spec {P} (L : Laws C P I) (hc : AreClaims C (.replicate m True) c.val y) (h0 : 0 < m) (hy : y.length ≤ 32) :
    walk.start.words I c ⦃ r => List.Forall₂ (C.IsLane (deg P) C.whole) r.val (column y 0) ⦄ := by
  have lc := hc.length_eq
  unfold walk.start.words walk.start.words_loop
  refine spec_mono (SeedEngineFirm.Proof.push_loop (·.val) _ (fun j d => C.IsLane (deg P) C.whole d (cell y j 0)) (fun _ _ => True) _ _ _
    (by simp) trivial ?_ ?_) ?_
  · intro j it it' out _ hj e lo _
    have hj : j.val < c.val.length := by simpa using hj
    obtain ⟨l1, hv⟩ := AreClaims.wholes hc hj
    simp only [walk.start.words_loop.body, e, bind_tc_ok, lift]
    step as ⟨q, eq⟩
    subst eq
    step as ⟨w, ew⟩
    refine spec_bind (Slots.wrap_holds L.toLevels (y := [cell y j.val 0]) (by
      simpa [alloc.slice.Slice.into_vec, ew, cell] using are_nil.push (hv 0 (by omega)))) fun d hd => ?_
    step as ⟨out', eo⟩
    refine ⟨out', d, rfl, eo, ?_⟩
    simp only [Dead.IsLane, if_pos L.shape.2.2.2.2.2.2.2.1]
    exact hd
  · intro it it' out e
    simp [walk.start.words_loop.body, e]
  rintro r ⟨-, s, e, hs⟩
  rw [e, column_eq, List.forall₂_map_right_iff, ← lc]
  simpa [List.range_eq_range'] using hs
theorem lefts_spec {P t} (ht : Slots.TestOk C.toField P t) (hl : l.val.map blindOf = blinds t) (hc : AreClaims C (.replicate (claimsOf t) True) c.val y) :
    walk.start.lefts I t l c ⦃ r => AllAre C r ((List.range t.lasts.val.length).map fun k => column y (1 + tested t + 2 * k)) ⦄ := by
  have ll : l.val.length = (blinds t).length := by simp [← hl]
  unfold walk.start.lefts walk.start.lefts_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec (alloc.vec.Vec T)) => r.val.length ≤ k ∧ AllAre C r ((((blinds t).take k).flatMap fun b =>
    if b.tested < t.lasts.val.length then b.part.toList else []).map (column y))) _ _ _ _ (by simp) ⟨by simp, .nil⟩ ?_ ?_
  · rintro k it it' s hk e ⟨ls, hs⟩
    have hk : k.val < l.val.length := by simpa using hk
    obtain ⟨kb, eb⟩ := blind_at hl k hk
    obtain ⟨-, b2, -⟩ := blinds_ok ht (List.getElem_mem kb)
    simp only [walk.start.lefts_loop.body, e, bind_tc_ok]
    step as ⟨q, eq⟩
    step as ⟨q', eq'⟩
    rw [← eq] at eb eq'
    subst eq'
    rw [List.take_succ_eq_append_getElem kb, List.flatMap_append, List.map_append]
    rw [← eb] at b2 ⊢
    cases ep : q'.part with
    | none => exact (spec_ok _).2 ⟨_, rfl, by omega, by simpa [blindOf, ep] using hs⟩
    | some p =>
      dsimp only
      split
      · next g =>
        refine spec_bind (column_spec hc p (by simpa using b2 _ (by simp [blindOf, ep]))) fun w hw => ?_
        step as ⟨s', es⟩
        refine ⟨_, rfl, by simp [es]; omega, ?_⟩
        rw [AllAre, es]
        exact List.rel_append hs (by simpa [blindOf, ep, show q'.tested.val < t.lasts.val.length by scalar_tac] using hw)
      · next g => exact (spec_ok _).2 ⟨_, rfl, by omega, by simpa [blindOf, show ¬ q'.tested.val < t.lasts.val.length by scalar_tac] using hs⟩
  · rintro it it' s e ⟨-, hs⟩
    simp only [walk.start.lefts_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rwa [List.take_of_length_le (by simp [ll]), lefts_eq, List.map_map] at hs
theorem by_slot_spec (h : OnTest C I u v) (hl : l.val.map blindOf = blinds v.t) (hc : AreClaims C (.replicate (claimsOf v.t) True) c.val y) (i : Usize) :
    walk.start.by_slot I v.P.terms.slots l c i ⦃ r => AllAre C r (bySlot v y i.val) ⦄ := by
  have L := h.laws.whole
  have ht := h.test.test.2.1
  have ll : l.val.length = (blinds v.t).length := by simp [← hl]
  obtain ⟨z, hz, zero⟩ := L.zero
  let F (k s : ℕ) : List R := ((((blinds v.t).take k).find? fun b => b.tested = i.val ∧ b.slot = s).bind (·.part)).elim (y.map fun _ => 0) (column y)
  unfold walk.start.by_slot walk.start.by_slot_loop
  simp only [hz, bind_tc_ok]
  refine spec_bind (fromElem_spec _ z (L.clone z) _) fun w ew => spec_bind (fromElem_spec _ w (copy_vec _ L.clone w) _) fun r er => ?_
  refine index_loop _ (fun k (r : alloc.vec.Vec (alloc.vec.Vec T)) => r.val.length = v.P.terms.slots.val ∧ ∀ s (hs : s < r.val.length), C.Are r.val[s].val (F k s))
    _ _ _ _ (by simp) ⟨by simp [er], fun s hs => by simp [er, ew, F, hc.length_eq]; exact are_replicate zero _⟩ ?_ ?_
  · rintro k it it' s hk e ⟨ls, hs⟩
    have hk : k.val < l.val.length := by simpa using hk
    obtain ⟨kb, eb⟩ := blind_at hl k hk
    obtain ⟨-, b2, -, b4, -⟩ := blinds_ok ht (List.getElem_mem kb)
    have fresh := find_fresh v.t kb
    have same : ∀ j, ¬ ((blinds v.t)[k.val].tested = i.val ∧ (blinds v.t)[k.val].slot = j ∧ (blinds v.t)[k.val].part ≠ none) → F (k.val + 1) j = F k.val j :=
      fun j n => by
        simp only [F, find_take kb]
        cases ((blinds v.t).take k.val).find? fun b => decide (b.tested = i.val ∧ b.slot = j) with
        | some _ => rfl
        | none => split <;> simp_all
    simp only [walk.start.by_slot_loop.body, e, bind_tc_ok]
    step as ⟨q, eq⟩
    step as ⟨q', eq'⟩
    rw [← eq] at eb eq'
    subst eq'
    rw [← eb] at b2 b4 fresh same
    cases ep : q'.part with
    | none => exact (spec_ok _).2 ⟨_, rfl, ls, fun j hj => same j (by simp [blindOf, ep]) ▸ hs j hj⟩
    | some p =>
      dsimp only
      split
      swap
      · next g => exact (spec_ok _).2 ⟨_, rfl, ls, fun j hj => same j (fun n => g (UScalar.eq_of_val_eq n.1)) ▸ hs j hj⟩
      next g =>
      subst g
      refine spec_bind (column_spec hc p (by simpa using b2 _ (by simp [blindOf, ep]))) fun w hw => ?_
      step as ⟨q2, e2⟩
      rw [← eq] at e2
      subst e2
      have b4 : q2.slot.val < s.val.length := ls ▸ b4
      step as ⟨_, back, _, e9⟩
      refine ⟨_, rfl, by simp [e9, ls], fun j hj => ?_⟩
      simp only [e9, alloc.vec.Vec.set_val_eq, List.getElem_set]
      split
      · next ej =>
        subst ej
        simp only [F, find_take kb, ← eb]
        rw [show (((blinds v.t).take k.val).find? fun b => decide (b.tested = q2.tested.val ∧ b.slot = q2.slot.val)) = none from fresh]
        simpa [blindOf, ep] using hw
      · next ej => exact same j (fun n => ej n.2.1) ▸ hs j _
  · rintro it it' s e ⟨ls, hs⟩
    simp only [walk.start.by_slot_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, List.forall₂_iff_get.2 ⟨by simp [bySlot, ls], fun j h1 h2 => ?_⟩⟩
    simpa [bySlot, F, ll] using hs j h1
theorem with_blinds_spec (h : OnTest C I u v) (hl : l.val.map blindOf = blinds v.t) (i : Usize) {f : Slice T} {g} (hf : C.Are f.val g)
    (lg : g.length = v.P.terms.slots.val) {a : Slice (sums.Value T)} {z} (ha : Wholes C a.val z (claimsOf v.t)) :
    walk.start.with_blinds I l i f a ⦃ r => C.Are r.val (g.mapIdx fun s x =>
      ((blinds v.t).find? fun b => b.tested = i.val ∧ b.slot = s).elim 0 fun b => x * z.getD b.place 0) ⦄ := by
  have L := h.laws.whole
  have ht := h.test.test.2.1
  have ll : l.val.length = (blinds v.t).length := by simp [← hl]
  have lf : f.val.length = v.P.terms.slots.val := (Are.length hf).trans lg
  obtain ⟨o, ho, zero⟩ := L.zero
  let F (k s : ℕ) : R := (((blinds v.t).take k).find? fun b => b.tested = i.val ∧ b.slot = s).elim 0 fun b => g.getD s 0 * z.getD b.place 0
  unfold walk.start.with_blinds walk.start.with_blinds_loop
  simp only [ho, bind_tc_ok]
  refine spec_bind (fromElem_spec _ o (L.clone o) _) fun r er => ?_
  refine index_loop _ (fun k (r : alloc.vec.Vec T) => Tally C.good C.el r.val v.P.terms.slots.val (F k)) _ _ _ _ (by simp)
    ⟨by simp [er, lf], er ▸ (are_replicate zero _).1, fun m hm => by simp [er, lf, zero.2, hm, F]⟩ ?_ ?_
  · intro k it it' s hk e hs
    obtain ⟨kb, eb⟩ := blind_at hl k (by simpa using hk)
    obtain ⟨b1, -, -, b4, -⟩ := blinds_ok ht (List.getElem_mem kb)
    have fresh := find_fresh v.t kb
    have same : ∀ j, ¬ ((blinds v.t)[k.val].tested = i.val ∧ (blinds v.t)[k.val].slot = j) → F (k.val + 1) j = F k.val j := fun j n => by
      simp only [F, find_take kb, decide_eq_true_eq, if_neg n, Option.or_none]
    have ls := hs.1
    simp only [walk.start.with_blinds_loop.body, e, bind_tc_ok]
    step as ⟨q, eq⟩
    rw [← eq] at eb
    rw [← eb] at b1 b4 fresh same
    split
    swap
    · next g => exact (spec_ok _).2 ⟨_, rfl, hs.congr fun j _ => (same j fun n => g (UScalar.eq_of_val_eq n.1)).symm⟩
    next g =>
    subst g
    have b4 : q.slot.val < v.P.terms.slots.val := b4
    refine spec_bind (slice_is hf q.slot (by omega)) fun z1 h1 => spec_bind (ha.read q.at b1) fun z2 h2 => spec_bind (L.times' h1 h2) fun z3 h3 => ?_
    step as ⟨_, back, _, e9⟩
    refine ⟨_, rfl, ?_⟩
    rw [e9, alloc.vec.Vec.set_val_eq]
    have f0 : (((blinds v.t).take k.val).find? fun b => decide (b.tested = q.tested.val ∧ b.slot = q.slot.val)) = none := fresh
    refine (hs.set (z := g.getD q.slot.val 0 * z.getD q.at.val 0) (by simpa only [F, f0, Option.elim_none, zero_add] using h3)).congr fun j _ => ?_
    split
    · next ej => subst ej; simp only [F, find_take kb, f0, ← eb]; simp [blindOf]
    · next ej => rw [add_zero, same j fun n => ej n.2]
  · intro it it' s e hs
    simp only [walk.start.with_blinds_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, hs.2.1, ext_getD (by simp [hs.1, lg]) fun j hj => ?_⟩
    have hj : j < g.length := by simpa [hs.1, lg] using hj
    rw [hs.2.2 j (lg ▸ hj), List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_mapIdx, ← List.getD_eq_getElem _ 0 hj]
    simp only [F, List.take_of_length_le (show (blinds v.t).length ≤ l.len.val by simp [ll])]

end Refine.SeedEngineFirm.Dispute
