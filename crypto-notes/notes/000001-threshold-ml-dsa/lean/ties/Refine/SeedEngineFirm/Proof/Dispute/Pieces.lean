import Refine.SeedEngineFirm.Proof.Dispute.Scans
import Refine.SeedEngine.Proof.Wire.Put
/-! # The small calls on the answers to a cut -/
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
variable {a : walk.Walk T} {W : Walk R}

/-- The forms, the factors and the lanes of some claims. -/
def IsForm (C : Dead R T) (f : walk.parts.Form T) (forms : List Prop) (factors : List R) (lanes : List At) : Prop :=
  List.Forall₂ (fun (c : Bool) p => c = true ↔ p) f.whole.val forms ∧ C.Are f.factors.val factors ∧ f.reads.val.map atOf = lanes
theorem lanes_spec (h : On C I u b) {s S} (hs : IsSum C s S) (ok : S.Ok C b) (x z : Usize) (hx : x.val ≤ z.val) (hz : z.val ≤ S.terms.length) :
    walk.parts.lanes I b.P s x z ⦃ f => let l := range' S.terms x.val z.val; IsForm C f (l.map (WholeAt b.P ·.1)) (l.map (·.2)) (l.map (·.1)) ⦄ := by
  have um := umax h.words
  have := ok.1
  unfold walk.parts.lanes walk.parts.lanes_loop
  refine spec_bind (index_loop _ (fun k (r : alloc.vec.Vec Bool × alloc.vec.Vec T × alloc.vec.Vec Read) => x.val ≤ k ∧
    let l := range' S.terms x.val k; IsForm C ⟨r.1, r.2.1, r.2.2⟩ (l.map (WholeAt b.P ·.1)) (l.map (·.2)) (l.map (·.1)))
    (fun r => let l := range' S.terms x.val z.val; IsForm C ⟨r.1, r.2.1, r.2.2⟩ (l.map (WholeAt b.P ·.1)) (l.map (·.2)) (l.map (·.1))) _ _ _ hx
    ⟨le_rfl, by rw [range'_nil _ le_rfl]; exact ⟨.nil, are_nil, rfl⟩⟩ ?_ ?_) fun ⟨_, _, _⟩ hr => (spec_ok _).2 hr
  · rintro k it it' ⟨p, q, r⟩ hk e ⟨k0, h1, h2, h3⟩
    have hk' : k.val < S.terms.length := by omega
    have ll := range'_length S.terms (a := x.val) hk'.le
    have l1 : p.val.length = k.val - x.val := by simpa [ll] using h1.length_eq
    have l2 : q.val.length = k.val - x.val := by simpa [ll] using Are.length h2
    have l3 : r.val.length = k.val - x.val := by simpa [ll] using congrArg List.length h3
    simp only [walk.parts.lanes_loop.body, e, bind_tc_ok]
    refine spec_bind (sum_term h.words h.laws hs ok k hk') ?_
    rintro ⟨rd, c⟩ ⟨e1, e2⟩
    have nm := ok.2 _ (List.getElem_mem hk')
    refine spec_bind (Pₘ := fun g : Bool => g = true ↔ WholeAt b.P S.terms[k.val].1) ?_ fun g hg => ?_
    · rw [← e1] at nm ⊢
      unfold walk.parts.is_whole
      cases rd with
      | Carried n => exact (spec_ok _).2 (by simp [atOf, WholeAt])
      | Lane w i =>
        refine spec_bind (node_at w nm.1) ?_
        rintro _ rfl
        refine spec_bind (ring_whole _) fun g hg => ?_
        cases g <;> exact (spec_ok _).2 hg
    step as ⟨p', ep⟩
    step as ⟨q', eq⟩
    step as ⟨r', er⟩
    refine ⟨_, rfl, by omega, ?_⟩
    rw [range'_succ _ k0 hk']
    simp only [IsForm, List.map_append, ep, eq, er]
    exact ⟨List.rel_append h1 (.cons hg .nil), Are.push h2 e2, congrArg₂ _ h3 (by simp [e1])⟩
  · rintro it it' ⟨p, q, r⟩ e h
    simp only [walk.parts.lanes_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h.2⟩
theorem dot_spec {P} (L : Laws C P I) {f : Slice T} {y} (hf : C.Are f.val y) {c : Slice (sums.Value T)} {z : List R}
    (hc : ∀ k (h : k < c.val.length), C.Is c.val[k].whole (z.getD k 0)) (hl : y.length = c.val.length) :
    walk.parts.weighed I f c ⦃ r => C.Is r (dot y z) ⦄ := by
  obtain ⟨o, ho, zero⟩ := L.whole.zero
  unfold walk.parts.weighed walk.parts.weighed_loop
  simp only [ho, bind_tc_ok]
  refine index_loop _ (fun k r => C.Is r (∑ i ∈ range k, y.getD i 0 * z.getD i 0)) _ _ _ _ (by simp) zero ?_ ?_
  · intro k it it' r hk e hr
    have hk : k.val < c.val.length := by simpa using hk
    simp only [walk.parts.weighed_loop.body, e, bind_tc_ok]
    refine spec_bind (slice_is hf k (by rw [Are.length hf]; omega)) fun t ht => ?_
    step as ⟨x, ex⟩
    refine spec_bind (L.whole.times' ht (ex ▸ hc _ hk)) fun t1 h1 => spec_bind (L.whole.plus' hr h1) fun t2 h2 => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rwa [sum_range_succ]
  · intro it it' r e hr
    simp only [walk.parts.weighed_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [dot_getD y z (n := c.val.length) (hl ▸ min_le_left ..)]; simpa using hr⟩
theorem false_sums_spec {P} (L : Laws C P I) (U : U32) {f : Slice T} {y} (hf : C.Are f.val y) {forms} {c : Slice (alloc.vec.Vec (sums.Value T))} {z}
    (hc : AreClaims C forms c.val z) (hl : y.length = forms.length) (lz : z.length = (members U.val).card) {p : Slice T} {before}
    (hp : C.Are p.val before) (lp : before.length = z.length) :
    walk.parts.false_sums I U f c p ⦃ r => r.val = names U.val fun j => dot y (z.getD j []) ≠ before.getD j 0 ⦄ := by
  have lc := hc.length_eq
  have ll := listed_length U.val
  unfold walk.parts.false_sums walk.parts.false_sums_loop
  refine spec_bind (members_spec U) fun l el => names_loop _ _ _ _ (by simp; omega) ?_ fun it it' s e => by simp [walk.parts.false_sums_loop.body, e]
  intro j it it' s hj e hs
  obtain ⟨l1, -, hv⟩ := hc.at (j := j.val) (by omega)
  simp only [walk.parts.false_sums_loop.body, e, bind_tc_ok, lift]
  step as ⟨x, ex⟩
  subst ex
  refine spec_bind (dot_spec L hf (z := z.getD j.val []) (fun k hk => by simpa [cell] using (hv k (by simpa using hk)).1) (by simpa [hl] using l1.symm)) fun t ht => ?_
  refine spec_bind (slice_is hp j (by rw [Are.length hp]; omega)) fun t1 h1 => spec_bind (L.same _ _ ht.1 h1.1) fun g hg => ?_
  exact mark_rank el j hj g (by rw [hg, ht.2, h1.2, not_not]) s hs it'
theorem open_part_spec {P} (L : Laws C P I) {forms} {c : Slice (alloc.vec.Vec (sums.Value T))} {z} (hc : AreClaims C forms c.val z) (n : Usize)
    (hn : n.val ≤ forms.length) : walk.parts.open_part I c n ⦃ r => r.map (·.val) = firstOf n.val fun k => (column z k).sum ≠ 0 ⦄ := by
  unfold walk.parts.open_part walk.parts.open_part_loop
  refine first_scan _ _ _ (fun k it it' hk e => ?_) fun it it' e => by simp [walk.parts.open_part_loop.body, e]
  simp only [walk.parts.open_part_loop.body, e, bind_tc_ok]
  refine spec_bind (column_spec hc k (by omega)) fun q hq => spec_bind (total_spec L (x := q.deref) (by simpa using hq)) fun t ht => ?_
  refine spec_bind (L.is_zero _ ht.1) fun g hg => ?_
  rw [ht.2] at hg
  split
  · next p => exact (spec_ok _).2 (.inr ⟨rfl, not_not.2 (hg.1 p)⟩)
  · next p => exact (spec_ok _).2 (.inl ⟨rfl, mt hg.2 p⟩)
theorem split_part_spec {P} (L : Laws C P I) {forms} {c : Slice (alloc.vec.Vec (sums.Value T))} {z} (hc : AreClaims C forms c.val z) (h2 : z.length = 2)
    (n : Usize) (hn : n.val ≤ forms.length) : walk.parts.split_part I c n ⦃ r => r.map (·.val) = firstOf n.val fun k => cell z 0 k ≠ cell z 1 k ⦄ := by
  have lc := hc.length_eq
  obtain ⟨l0, -, h0⟩ := hc.at (j := 0) (by omega)
  obtain ⟨l1, -, h1⟩ := hc.at (j := 1) (by omega)
  unfold walk.parts.split_part walk.parts.split_part_loop
  refine first_scan _ _ _ (fun k it it' hk e => ?_) fun it it' e => by simp [walk.parts.split_part_loop.body, e]
  simp only [walk.parts.split_part_loop.body, e, bind_tc_ok]
  step as ⟨x, ex⟩
  subst ex
  step as ⟨x0, e0⟩
  step as ⟨y, ey⟩
  subst ey
  step as ⟨x1, e1⟩
  have a0 := (e0 ▸ h0 k.val (by omega) : IsValue C _ x0 _).1
  have a1 := (e1 ▸ h1 k.val (by omega) : IsValue C _ x1 _).1
  refine spec_bind (L.same _ _ a0.1 a1.1) fun g hg => ?_
  rw [a0.2, a1.2] at hg
  split
  · next p => exact (spec_ok _).2 (.inr ⟨rfl, not_not.2 (hg.1 p)⟩)
  · next p => exact (spec_ok _).2 (.inl ⟨rfl, mt hg.2 p⟩)
/-- The first claims that do not fit, where a missing lane counts as the carried point 0. -/
theorem unfit_part_spec (h : OnTest C I u v) (ha : Idle C a v W) (reads : Slice Read) {lanes : List At} (hr : reads.val.map atOf = lanes)
    (hn : ∀ k ∈ lanes, Named C v.toSeen k) {forms} {c : Slice (alloc.vec.Vec (sums.Value T))} {z} (hc : AreClaims C forms c.val z) (hz : ByRank v.P z)
    (n : Usize) (le : n.val ≤ forms.length) : walk.parts.Walk.unfit_part I a v.P reads c n ⦃ r =>
      r.map (·.val) = firstOf n.val fun k => ¬ FitsAt C v (lanes.getD k (.carried 0)) (column z k) ⦄ := by
  unfold walk.parts.Walk.unfit_part walk.parts.Walk.unfit_part_loop
  refine first_scan _ _ _ (fun k it it' hk e => ?_) fun it it' e => by simp [walk.parts.Walk.unfit_part_loop.body, e]
  simp only [walk.parts.Walk.unfit_part_loop.body, e, bind_tc_ok]
  refine spec_bind (Pₘ := fun o : Option Wire => ∀ {x : Slice T}, C.Are x.val (column z k.val) →
    walk.Walk.fit I a v.P o x ⦃ r => (r = true ↔ FitsAt C v (lanes.getD k.val (.carried 0)) (column z k.val)) ⦄) ?_ fun o ho => ?_
  · have cl : ByRank v.P (column z k.val) := by simpa [ByRank, column_length] using hz
    unfold walk.parts.wire_of
    subst hr
    simp only [core.slice.Slice.get, core.slice.index.Usize.get, bind_tc_ok, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases e : reads.val[k.val]? with
    | none => exact (spec_ok _).2 fun hx => fit_spec h ha _ (.carried 0) nofun rfl hx cl
    | some r =>
      have nm := hn _ (List.mem_map_of_mem (List.mem_of_getElem? e))
      cases r <;> exact (spec_ok _).2 fun hx => fit_spec h ha _ _ (fun _ _ _ => nm) rfl hx cl
  refine spec_bind (column_spec hc k (by omega)) fun q hq => spec_bind (ho (x := q.deref) (by simpa using hq)) fun g hg => ?_
  split
  · next p => exact (spec_ok _).2 (.inr ⟨rfl, not_not.2 (hg.1 p)⟩)
  · next p => exact (spec_ok _).2 (.inl ⟨rfl, mt hg.2 p⟩)
theorem residue_spec {P} (W : Words64) (L : Laws C P I) (hF : C.whole = .F) {x y} (h : C.IsPt x y) :
    walk.parts.residue x ⦃ r => bytes r.val = pack 23 (C.coords y) ∧ r.val.length < 2 ^ 56 ⦄ := by
  have cls : C.cls = 1 := by rw [Dead.cls, hF]; rfl
  obtain ⟨l, hl, e⟩ := h
  have one : C.parts = 1 := by rw [L.sizes.2.2.1, if_neg (by rw [Dead.Wide, cls]; decide)]
  have top : C.top = SeedEngine.q := by rw [L.sizes.2.1, cls]; rfl
  obtain ⟨n, rfl⟩ := List.length_eq_one_iff.1 (hl.1.trans one)
  have hn : n < 2 ^ 23 := (top ▸ hl.2.1 n (by simp)).trans (by decide)
  unfold walk.parts.residue
  step as ⟨i, ei⟩
  have : i.val = n := by
    have := congrArg (·[0]?) e
    simpa [nats, ei, List.getElem?_eq_getElem (show 0 < x.val.length by simp)] using this
  have e1 : (UScalar.cast .U32 i).val = n := by rw [UScalar.cast_val_eq, this]; simp; omega
  simp only [lift, bind_tc_ok]
  refine spec_mono (put_values_spec W _ _ _ (by simp) (by simp) (by simp) (by simpa [e1] using hn)) fun r hr => ?_
  have er : bytes r.val = pack 23 [n] := by simpa [nats, e1, bytes] using hr
  exact ⟨by rw [L.coords _ _ hl, er], by rw [← show (bytes r.val).length = r.val.length by simp [bytes], er]; simp [pack]⟩
theorem blocks_get (f : ℕ → ℕ) : ∀ (l : List ℕ) (k i : ℕ) (h : k < l.length), i < f l[k] →
    (l.flatMap fun a => (List.range (f a)).map (a, ·))[((l.take k).map f).sum + i]? = some (l[k], i)
  | a :: l, 0, i, _, hi => by simp [List.getElem?_append_left, show i < f a from hi]
  | a :: l, k + 1, i, h, hi => by
    have := blocks_get f l k i (by simpa using h) hi
    simp only [List.flatMap_cons, List.take_succ_cons, List.map_cons, List.sum_cons]
    rw [List.getElem?_append_right (by simp; omega)]
    simpa [add_assoc] using this
theorem shared_lane_spec (W : Words64) {len} (h : Facts b len) (pair : U32) (i : Usize) (hi : i.val < (shared b.P pair.val).length) :
    walk.parts.shared_lane b.P pair i ⦃ p l => let x := (shared b.P pair.val)[i.val]!
      p.val = (summed b.P)[x.1]!.place.val ∧ l.val = x.2 ∧ p.val < 2 ^ 32 ∧ l.val < 2 ^ 32 ⦄ := by
  have um := umax W
  have hc := cap_eq
  unfold walk.parts.shared_lane
  refine spec_bind (shared_spec W h pair) ?_
  rintro ⟨places, starts⟩ ⟨⟨e1, e2⟩, e3, e4⟩
  have lp : places.val.length = (sharedPlaces b.P pair.val).length := by rw [← e1]; simp
  have sub : (sharedPlaces b.P pair.val).Sublist (List.range (summed b.P).length) := by rw [sharedPlaces_eq]; exact List.filter_sublist
  have few := sub.length_le
  have top := h.sums.1
  let S (k : ℕ) := (((sharedPlaces b.P pair.val).take k).map (sumLanes b.P)).sum
  have at' : ∀ k : Usize, k.val ≤ places.val.length → starts.index_usize k ⦃ x => x.val = S k.val ⦄ := fun k hk =>
    spec_mono (nats_at e2 k (by simp; omega)) fun x e => by
      rw [e, List.getElem_map, List.getElem_range]; rfl
  have last : S places.val.length = (shared b.P pair.val).length := by simp only [S, shared_length, lp, List.take_length]
  simp only [List.length_range] at few
  refine spec_bind (Pₘ := fun k : Usize => k.val < places.val.length ∧ S k.val ≤ i.val ∧ i.val < S (k.val + 1)) ?_ ?_
  · unfold walk.parts.shared_lane_loop
    refine loop.spec_decr_nat (fun k : Usize => places.val.length - k.val) (fun k => k.val < places.val.length ∧ S k.val ≤ i.val) _ _ _ ?_
      ⟨by by_contra c; rw [← last, show places.val.length = 0 by simpa using c] at hi; simp [S] at hi, by simp [S]⟩
    rintro k ⟨k1, k2⟩
    simp only [walk.parts.shared_lane_loop.body, alloc.vec.Vec.index_slice_index]
    step as ⟨j, ej⟩
    refine spec_bind (at' j (by omega)) fun x ex => ?_
    rw [ej] at ex
    split
    · next c =>
      have c : S (k.val + 1) ≤ i.val := by rw [← ex]; scalar_tac
      have : k.val + 1 < places.val.length := by
        by_contra d
        rw [show k.val + 1 = places.val.length by omega, last] at c; omega
      step as ⟨j', ej'⟩
      exact ⟨by omega, ej' ▸ c, by omega⟩
    · next c => exact (spec_ok _).2 ⟨k1, k2, by rw [← ex]; scalar_tac⟩
  rintro k ⟨k1, k2, k3⟩
  have k' : k.val < (sharedPlaces b.P pair.val).length := lp ▸ k1
  have s1 : S (k.val + 1) = S k.val + sumLanes b.P (sharedPlaces b.P pair.val)[k.val] := by
    simp only [S, List.take_succ_eq_append_getElem k', List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
  have got := blocks_get (sumLanes b.P) _ k.val (i.val - S k.val) k' (by omega)
  rw [← shared_eq, show _ + (i.val - S k.val) = i.val by simp only [S] at *; omega] at got
  have got : (shared b.P pair.val)[i.val]! = ((sharedPlaces b.P pair.val)[k.val], i.val - S k.val) := by simp [List.getElem!_eq_getElem?_getD, got]
  have lt : (sharedPlaces b.P pair.val)[k.val] < (summed b.P).length := List.mem_range.1 (sub.subset (List.getElem_mem k'))
  refine spec_bind (summed_spec _) fun s es => spec_bind (nats_at e1 k k') fun j ej => ?_
  refine spec_bind (Slice.index_usize_spec s j (by rw [Slice.length, es, ej]; exact lt)) fun one eo => spec_bind (at' k k1.le) fun x ex => ?_
  have eo : one = (summed b.P)[(sharedPlaces b.P pair.val)[k.val]]! := by rw [getElem!_pos (summed b.P) _ lt, eo]; simp [es, ej]
  have pl := (h.sums.2 one (by rw [eo, getElem!_pos (summed b.P) _ lt]; exact List.getElem_mem lt)).2.1
  have := h.plan.1.lengths.2.1
  step as ⟨d, ed⟩
  rw [got]
  exact ⟨by rw [eo], by omega, by omega, by omega⟩

end Refine.SeedEngineFirm.Dispute
