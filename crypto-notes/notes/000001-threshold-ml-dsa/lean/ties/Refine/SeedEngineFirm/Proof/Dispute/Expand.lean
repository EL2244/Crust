import Refine.SeedEngineFirm.Proof.Dispute.Unfold
import Refine.SeedEngineFirm.Proof.Trace.Last
/-! # A lane as a sum -/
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

theorem summed_list (P : Plan) : asks.summed P ⦃ r => r.val = summed P ⦄ := by
  unfold asks.summed summed
  cases P.firm
  exacts [empty_spec _, by simp]
theorem shown_at (hc : IsCache cache b) (w : Wire) (hw : w.val < b.P.nodes.val.length) :
    cache.shown.index_usize w ⦃ o => o.map (fun a => (a.1.val, a.2.val)) = shownOf b.P w.val ⦄ := by
  have l : cache.shown.val.length = b.P.nodes.val.length := by simpa using congrArg List.length hc.1
  refine spec_mono (vec_get _ w (by omega)) fun o e => ?_
  have := congrArg (·[w.val]?) hc.1
  simpa [e, hw, l] using this
/-- A number as an element. -/
theorem On.small (h : On C I u b) {base} (hb : IsBase C b.P base) (a : U32) (ha : a.val < [2, SeedEngine.q, 1021, 2 ^ 32].getD C.cls 0) {β} {k : T → Result β}
    {post} (hk : ∀ t, C.Is t (small C a.val) → k t ⦃ post ⦄) : (do let x ← field.pt a; let t ← I.small base x; k t) ⦃ post ⦄ := by
  refine spec_bind ((h.laws.smalls h.framed.terms _ hb).pt a ?_) fun x hx => spec_bind (h.laws.small _ _ _ hb hx.1.1) hk
  have c4 := h.laws.shape.2.2.2.2.2.2.1
  have : 2 ≤ 2 ^ deg b.P := by rcases (degree_of h.framed.terms).1 with k | k | k <;> rw [deg, k] <;> norm_num
  rw [h.laws.sizes.2.1, Dead.Wide]
  generalize C.cls = c at *
  interval_cases c <;> simp at ha ⊢ <;> omega

/-! ## Wires of the link -/
variable {P : Plan}
theorem from_k_spec (L : Laws C P I) (hK : C.whole = .K) (x : Slice k.K) :
    sums.from_k I x ⦃ r => C.Are r.val (C.values (.k (elsK x.val))) ∧ r.val.length = x.val.length ⦄ := by
  unfold sums.from_k
  refine spec_bind (toVec_spec _ (fun _ => rfl) x) fun y ey => ?_
  refine spec_bind (L.whole.of 2 1 x.val.length (.K y) (.k (elsK x.val)) ⟨hK, by rw [ey], by rw [ey]⟩ (by simp [Vec.There])) fun s hs => ?_
  exact spec_mono (toVec_spec _ L.whole.clone s) fun r e => e ▸ hs
/-- The parts of a spread name wires of bits and of K with all their lanes. -/
def SpreadOk (P : Plan) (l : List (ℕ × List K)) : Prop := (l.map (·.2.length)).sum < 2 ^ 50 ∧
  ∀ a ∈ l, a.1 < P.nodes.val.length ∧ a.2.length = (node P a.1).count.val ∧ classOf (node P a.1).ring = 0
theorem from_link_spec (W : Words64) (L : Laws C b.P I) (hP : Framed b.P) (hK : C.whole = .K) {r z} (h : Trace.IsSpread r z) (ok : SpreadOk b.P z.1) :
    let S : Sum R := ⟨z.1.flatMap fun a => (C.values (.k a.2)).mapIdx fun k f => (.lane a.1 k, f), (C.values (.k [z.2])).getD 0 0⟩
    sums.from_link I r.1.deref r.2 ⦃ s => IsSum C s S ∧ S.Ok C b ⦄ := by
  obtain ⟨z1, z2⟩ := z
  obtain ⟨rfl, rfl⟩ : r.1.val.map (fun a => (a.1.val, elsK a.2.val)) = z1 ∧ elK r.2 = z2 := h
  let G (a : ℕ × List K) : List (At × R) := (C.values (.k a.2)).mapIdx fun k f => (.lane a.1 k, f)
  unfold sums.from_link sums.from_link_loop
  refine spec_bind (sum_new W L) fun out ho => ?_
  refine spec_bind (list_loop r.1.val _ (fun m x => let t := (m.map fun a => (a.1.val, elsK a.2.val)).flatMap G
    Growing C x ⟨t, 0⟩ [] ∧ x.table.val.length = t.length ∧ t.length = (m.map (·.2.val.length)).sum ∧ ∀ a ∈ t, Named C b a.1)
    (fun x => let t := (r.1.val.map fun a => (a.1.val, elsK a.2.val)).flatMap G
      Growing C x ⟨t, 0⟩ [] ∧ t.length = (r.1.val.map (·.2.val.length)).sum ∧ ∀ a ∈ t, Named C b a.1) _ _ (by simp)
    ⟨ho.1, by simp [ho.2], by simp, by simp⟩ ?_ ?_) ?_
  · intro i it it' x hi e ⟨h1, h2, h3, h4⟩ sub
    obtain ⟨_, ek, rfl⟩ := spec_imp_exists (Slice.index_usize_spec r.1.deref i (by simpa using hi))
    simp only [sums.from_link_loop.body, e, bind_tc_ok, uncurry_apply_pair, ek, deref_val]
    have big := (sub.map (·.2.val.length)).sum_le_sum (by simp)
    have ok1 := ok.1
    obtain ⟨o1, o2, o3⟩ := ok.2 _ (List.mem_map_of_mem (List.getElem_mem hi))
    simp only [List.map_map, Function.comp_def, elsK, List.length_map, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton] at ok1 big o1 o2 o3
    generalize r.1.val[i.val] = a at *
    obtain ⟨w, f⟩ := a
    refine spec_bind (from_k_spec L hK f.deref) fun y ⟨hy, ly⟩ => ?_
    rw [deref_val] at hy ly
    have lv : (C.values (.k (elsK f.val))).length = f.val.length := by rw [← Are.length hy, ly]
    have pos := (hP.nodes _ o1).2.1
    dsimp only at *
    refine spec_bind (sum_wire W L h1 w (a := y.deref) (x := C.values (.k (elsK f.val))) (by simpa using hy) (List.ne_nil_of_length_pos (by omega)) (by dsimp only; omega) (by omega))
      fun x' ⟨g1, g2⟩ => (spec_ok _).2 ⟨_, rfl, ?_⟩
    simp only [List.map_append, List.flatMap_append, List.map_singleton, List.flatMap_singleton, List.length_append, List.sum_append,
      List.sum_singleton, G, List.length_mapIdx] at h2 h3 ⊢
    refine ⟨g1, by omega, by omega, fun a ha => (List.mem_append.1 ha).elim (h4 a) fun ha => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_mapIdx.1 ha
    exact ⟨o1, by omega, by rw [o3, Dead.cls, hK]; rfl⟩
  · intro it it' x e ⟨h1, _, h3⟩
    simp only [sums.from_link_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1, h3⟩
  intro x ⟨h1, h2, h3⟩
  simp only [lift, bind_tc_ok, alloc.vec.Vec.index_slice_index]
  refine spec_bind (from_k_spec L hK _) fun y ⟨hy, ly⟩ => spec_bind (vec_is hy 0#usize (by rw [ly]; simp [Array.make])) fun t ht => ?_
  refine (spec_ok _).2 ⟨(h1.constant ⟨ht.1, by simpa [Array.make, elsK] using ht.2⟩).1, ?_, h3⟩
  have := ok.1
  simp only [List.map_map, Function.comp_def, elsK, List.length_map] at this
  exact h2.trans_lt (by omega)
theorem list_wire (h : Framed P) {d} (hd : DealerOk P d) : IsWire P (listWire P d) .K (d.depth.val * (d.depth.val + 1)) := by
  obtain ⟨p1, p2, p3, p4⟩ := hd.list
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, k, -, -, -, -, m⟩ := h.steps _ p1
  simp only [p2] at m
  obtain ⟨a, o, -, -, e, -⟩ := m.2.2.2
  rw [listWire, e, ← p3, ← p4]
  exact k o e
theorem lane_facts (h : Framed P) (hl : LinkOk P) {y g χ x w i z} (e : Trace.lane P y g χ x w i = some z) : (node P w).ring = .K ∧ SpreadOk P z.1 := by
  obtain ⟨d, e1, rfl⟩ := Option.map_eq_some_iff.1 e
  have hd := hl.dealers d (List.mem_of_find?_eq_some e1)
  have hw : w ∈ nats [d.left, d.right, d.claims, d.last] := by simpa only [decide_eq_true_eq] using List.find?_some e1
  obtain ⟨l1, l2, l3⟩ := list_wire h hd
  obtain ⟨-, d2, -, d4, -⟩ := Link.depth_facts hl hd
  have d5 : d.depth.val * (d.depth.val + 1) ≤ 48 * 49 := Nat.mul_le_mul d2 (by omega)
  have one : ∀ c : List K, c.length = d.depth.val * (d.depth.val + 1) → SpreadOk P [(listWire P d, c)] := fun c k =>
    ⟨by simp; omega, by simp [l1, l2, l3, k, classOf]⟩
  refine ⟨?_, ?_⟩
  · obtain ⟨r1, r2, r3, r4⟩ := hd.rows
    simp only [nats, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    exacts [r1.1.2.1, r2.1.2.1, r3.1.2.1, r4.1.2.1]
  split
  · exact one _ (by simp)
  split
  · exact one _ (by simp [Trace.claimAt, Trace.affine])
  have wires : (runs P y χ d).map (·.1) = leafWires P d := by
    simp [runs, leafWires, numberWires, List.map_flatMap, Function.comp_def]
  have bits : ∀ a ∈ leafWires P d, a < P.nodes.val.length ∧ (node P a).ring = .Bit := fun a ha => by
    rcases List.mem_append.1 ha with ha | ha
    · obtain ⟨l, k, ha⟩ := List.mem_flatMap.1 ha
      obtain ⟨c, k', rfl⟩ := List.mem_map.1 ha
      have := (Link.numbersOk hl (Link.nats_lt hd k)).2.2.2.1 c k'
      exact ⟨this.1, this.2.1⟩
    · obtain ⟨s, k, ha⟩ := List.mem_flatMap.1 ha
      obtain ⟨-, -, s1, s2, -⟩ := hd.sums s k
      rcases List.mem_pair.1 ha with rfl | rfl
      exacts [⟨s1.1, s1.2.1⟩, ⟨s2.1, s2.2.1⟩]
  have all : ((leafWires P d).map fun a => (node P a).count.val).sum ≤ 2 ^ 48 := by
    refine le_trans ?_ (d4.trans (Nat.pow_le_pow_right (by norm_num) d2))
    rw [leafWords, ← List.sum_map_mul_left]
    exact List.sum_le_sum fun a _ => by omega
  have leaves : ∀ (p : (ℕ × (ℕ → Expo)) × ℕ → Bool) (f : (ℕ × (ℕ → Expo)) × ℕ → ℕ → K),
      let l := ((runs P y χ d).zipIdx.filter p).map fun r => (r.1.1, (List.range (node P r.1.1).count.val).map (f r))
      (l.map (·.2.length)).sum ≤ 2 ^ 48 ∧
        ∀ a ∈ l, a.1 < P.nodes.val.length ∧ a.2.length = (node P a.1).count.val ∧ classOf (node P a.1).ring = 0 := fun p f => by
    refine ⟨le_trans ?_ all, fun a ha => ?_⟩
    · rw [← wires, ← List.zipIdx_map_fst 0 (runs P y χ d)]
      simp only [List.map_map, Function.comp_def, List.length_map, List.length_range]
      rw [List.zipIdx_map_fst]
      exact (List.filter_sublist.map _).sum_le_sum (by simp)
    · obtain ⟨r, k, rfl⟩ := List.mem_map.1 ha
      obtain ⟨b1, b2⟩ := bits r.1.1 (wires ▸ List.mem_map_of_mem (List.fst_mem_of_mem_zipIdx (List.mem_of_mem_filter k)))
      exact ⟨b1, by simp, by rw [b2]; rfl⟩
  unfold Trace.last
  dsimp only
  split
  · obtain ⟨k1, k2⟩ := leaves _ _
    obtain ⟨-, k3⟩ := one (Trace.claimAt P g χ x d (parts d.depth.val)).1 (by simp [Trace.claimAt, Trace.affine])
    refine ⟨?_, fun a ha => (List.mem_append.1 ha).elim (k2 a) (k3 a)⟩
    rw [List.map_append, List.sum_append]
    refine lt_of_le_of_lt (Nat.add_le_add k1 (show _ ≤ 48 * 49 by simpa [Trace.claimAt, Trace.affine] using d5)) (by norm_num)
  · exact ⟨(leaves _ _).1.trans_lt (by norm_num), (leaves _ _).2⟩
theorem linked_spec [X : Ext] {aes} (A : Aes X aes) (h : On C I u b) (hc : IsCache cache b) (w : Wire) (i : Usize) (hw : w.val < b.P.nodes.val.length)
    (hi : i.val < (node b.P w.val).count.val) (hr : classOf (node b.P w.val).ring = C.cls) :
    let y : Option (Sum R) := b.link.bind fun y => b.P.link.bind fun L => (Trace.lane b.P y.1 (b.views (L.after.val + 3)) y.2 b.x w.val i.val).map fun s =>
      ⟨s.1.flatMap fun a => (C.values (.k a.2)).mapIdx fun k f => (.lane a.1 k, f), (C.values (.k [s.2])).getD 0 0⟩
    sums.linked I u cache w i ⦃ r c => IsCache c b ∧ Option.Rel (IsSum C) r y ∧ ∀ S ∈ y, S.Ok C b ⦄ := by
  unfold sums.linked
  refine spec_bind (link_spec A h.words h.sees h.facts hc) ?_
  rintro ⟨_ | t, c⟩ ⟨h1, h2, h3⟩
  · have : b.link = none := by simpa using h2
    simp only [uncurry_apply_pair, branch_none, bind_tc_ok, from_residual_eq, this, Option.bind_none]
    exact (spec_ok _).2 ⟨h1, .none, by simp⟩
  obtain ⟨y, ey, L, eL, ht⟩ := h3 t rfl
  have rd : Trace.Reads b.P b.x := by have := h.facts.link; rw [show b.P.link = some L from eL] at this; exact this.1
  simp only [uncurry_apply_pair, branch_some, bind_tc_ok, show b.link = some y from ey, show b.P.link = some L from eL, Option.bind_some, h.sees.1]
  refine spec_bind (((traces X aes A h.words _ u.store _ rd h.sees.2.2.2).2 t _ _ _ ht).2 w i hi) fun r hr' => ?_
  generalize e : Trace.lane b.P y.1 (b.views (L.after.val + 3)) y.2 b.x w.val i.val = z at hr'
  cases hr' with
  | none => simp only [branch_none, bind_tc_ok, from_residual_eq]; exact (spec_ok _).2 ⟨h1, .none, by simp⟩
  | @some r z hz =>
    obtain ⟨f1, f2⟩ := lane_facts h.framed rd.link.2.1 e
    have hK : C.whole = .K := f1 ▸ ((h.laws.classes _ (h.facts.wires.2.2.2 _ (node_mem hw)) hr).1 (by rw [f1]; trivial)).symm
    simp only [branch_some, bind_tc_ok]
    exact spec_bind (from_link_spec h.words h.laws h.framed hK hz f2) fun s hs => (spec_ok _).2 ⟨h1, .some hs.1, by simpa using hs.2⟩

/-! ## Wires of the signing layer -/
theorem side_of_spec {len} (h : Facts b len) (w : Wire) :
    sums.side_of b.P w ⦃ r => r = (summed b.P).find? fun a => (sides b.P a.tie.val).head? = some w.val ⦄ := by
  unfold sums.side_of sums.side_of_loop
  refine spec_bind (summed_list _) fun l el => ?_
  refine span_scan stepsSize _ (fun k => ∀ a ∈ l.val.take k, (sides b.P a.tie.val).head? ≠ some w.val) _ _ _ (by simp) ?_ ?_
  · intro k it it' _ hk e h0
    have hk : k.val < l.val.length := by simpa using hk
    obtain ⟨_, ek, rfl⟩ := spec_imp_exists (Slice.index_usize_spec l k hk)
    obtain ⟨t1, -, -, -, -, c, t2, -⟩ := h.sums.2 l.val[k.val] (by rw [← el]; exact List.getElem_mem hk)
    simp only [sums.side_of_loop.body, e, bind_tc_ok, uncurry_apply_pair, ek, alloc.vec.Vec.index_slice_index]
    refine spec_bind (sides_at _ _ t1) fun x ex => spec_bind (nats_at (ex.trans t2) 0#usize (by simp)) fun w1 e1 => ?_
    have e1 : w1.val = c := by simpa using e1
    simp only [wireEq_eq, bind_tc_ok, decide_eq_true_eq]
    split
    · next k' =>
      refine (spec_ok _).2 (.inr ⟨_, rfl, (List.find?_eq_some_iff_append.2 ⟨by simp [t2, ← e1, k'], l.val.take k.val, l.val.drop (k.val + 1), ?_,
        by simpa using h0⟩).symm⟩)
      rw [← el, ← List.drop_eq_getElem_cons, List.take_append_drop]
    · next k' =>
      refine (spec_ok _).2 (.inl ⟨rfl, fun a ha => ?_⟩)
      rw [List.take_succ_eq_append_getElem hk] at ha
      refine (List.mem_append.1 ha).elim (h0 a) fun ha k'' => k' (UScalar.eq_of_val_eq ?_)
      rw [List.mem_singleton.1 ha, t2] at k''
      exact e1.trans (Option.some.inj k'')
  · intro it it' e h0
    simp only [sums.side_of_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, (List.find?_eq_none.2 (by simpa [← el] using h0)).symm⟩
def far (a : At × ℕ) : Bool := match a.1 with | .carried _ => true | _ => false
theorem given_spec {O} {J : Outer O} {o} (h : On C I u b) (ho : IsOuter J o b) {base} (hb : IsBase C b.P base) (w : Wire) (i : Usize)
    (hw : w.val < b.P.own_wires.val) (hi : i.val < (node b.P w.val).count.val) (hg : (node b.P w.val).op = .Given)
    (hn : ¬ IsWhole (node b.P w.val).ring) (hr : classOf (node b.P w.val).ring = C.cls) :
    let l := (b.reads w.val i.val).1
    let S : Sum R := ⟨(l.filter (!far ·) ++ l.filter far).map fun a => (a.1, small C a.2), small C (b.reads w.val i.val).2⟩
    sums.given I J base o w i ⦃ s => IsSum C s S ∧ S.Ok C b ⦄ := by
  obtain ⟨r1, r2⟩ := h.facts.reads _ hw _ hi hg hn
  have := cap_eq
  unfold sums.given sums.given_loop
  refine spec_bind (ho w i hw hi hg hn) ?_
  rintro ⟨l, c⟩ e
  have e : (l.val.map fun a => (atOf a.1, a.2.val), c.val) = b.reads w.val i.val := e
  rw [← e] at r1 r2 ⊢
  simp only [ReadOk, hr, List.mem_cons, forall_eq_or_imp, List.length_map] at r1 r2
  let G (m : List (Read × U32)) (p : At × ℕ → Bool) : List (At × R) := ((m.map fun a => (atOf a.1, a.2.val)).filter p).map fun a => (a.1, small C a.2)
  have gl : ∀ m p, (G m p).length ≤ m.length := fun m p => by simpa [G] using (List.length_filter_le p _).trans (List.length_map _).le
  refine spec_bind (sum_new h.words h.laws) fun out ⟨g0, _⟩ => ?_
  refine spec_bind (list_loop l.val _ (fun m x => IsSum C x ⟨G m (!far ·) ++ G m far, 0⟩ ∧ (G m far).length = x.carried.val.length ∧
    x.blocks.val.length ≤ m.length) (fun x => IsSum C x ⟨G l.val (!far ·) ++ G l.val far, 0⟩) _ _ (by simp)
    ⟨g0.1, by simp [G, g0.2.1], g0.2.2.2.1⟩ ?_ ?_) ?_
  · intro k it it' x hk e ⟨h1, h2, h3⟩ _
    obtain ⟨_, ek, rfl⟩ := spec_imp_exists (vec_get l k hk)
    have ok := (r2.2 _ (List.mem_map_of_mem (List.getElem_mem hk))).1
    have := gl (l.val.take k.val) (!far ·)
    have := gl (l.val.take k.val) far
    have lk : (l.val.take k.val).length = k.val := by simp [hk.le]
    simp only [sums.given_loop.body, e, bind_tc_ok, uncurry_apply_pair, alloc.vec.Vec.index_slice_index, ek]
    generalize l.val[k.val] = a at ok ⊢
    rcases a with ⟨⟨x', j⟩ | n, f⟩ <;> simp only [uncurry_apply_pair] <;> refine h.small hb f ok fun t ht => ?_
    · unfold sums.Sum.lane
      refine spec_bind (push_any h.words h1 h2 _ ht.1 (by simp) (by omega) (by simp; omega)) fun x1 ⟨p1, _, p3, p4⟩ => (spec_ok _).2 ⟨_, rfl, ?_, ?_, ?_⟩
      · simpa [G, far, atOf, blockTerms, ht.2] using p1
      · simpa [G, far, atOf, p3] using h2
      · simp only [List.length_append, List.length_singleton]; omega
    · refine spec_bind (alloc.vec.Vec.push_spec _ _ (by have := umax h.words; omega)) fun x1 e1 => (spec_ok _).2 ⟨_, rfl, ⟨?_, h1.2.1, h1.2.2.1, h1.2.2.2.1, ?_⟩, ?_, ?_⟩
      · intro a ha
        simp only [e1, List.map_append, List.mem_append, List.map_singleton, List.mem_singleton] at ha
        rcases ha with ha | ha | rfl
        exacts [h1.1 a (List.mem_append_left _ (List.mem_append.2 ha)), h1.1 a (List.mem_append_right _ ha), ht.1]
      · have := h1.2.2.2.2
        simp only [e1, List.map_append, ← List.append_assoc, ← this]
        simp [G, List.filter_cons, far, atOf, ht.2]
      · simpa [G, List.filter_cons, far, atOf, e1] using h2
      · simp only [List.length_append, List.length_singleton]; omega
  · intro it it' x e h1
    simp only [sums.given_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1.1⟩
  intro x hx
  refine h.small hb c r2.1.1 fun t ht => (spec_ok _).2 ⟨⟨hx.1, hx.2.1, hx.2.2.1, ht, by rw [← hx.2.2.2.2, List.map_append]⟩, ?_, fun a ha => ?_⟩
  · have := gl l.val (!far ·)
    have := gl l.val far
    simp only [G, List.length_map, List.length_append] at *; omega
  · obtain ⟨f, hf, rfl⟩ := List.mem_map.1 ha
    have m := (List.mem_append.1 hf).elim List.mem_of_mem_filter List.mem_of_mem_filter
    have := (r2.2 f m).2
    obtain ⟨_ | _, _⟩ := f
    exacts [this, ⟨this, _, _, hr, _, e ▸ m, rfl⟩]
/-- A residue of a reply, as a lane. -/
theorem residue_lane (L : Laws C P I) (hc : C.cls = 1) {m count d x} (h : IsVec m 1 .Residue count d x) (t : x.There) {i : ℕ} (hi : i < count) :
    ∃ k : i < (residuesIn d).length, (residuesIn d)[i].val < SeedEngine.q ∧ small C (residuesIn d)[i].val = C.lane .Residue x i := by
  obtain ⟨l, rfl, l1, l2, rfl⟩ : ∃ l, d = .Residues l ∧ l.val.length = count ∧ Red l.val ∧ x = .q (l.val.map res) := by
    cases d <;> cases x <;> simp_all [IsVec, Vec.There]
  refine ⟨l1 ▸ hi, l2 _ (List.getElem_mem _), ?_⟩
  have kn := L.known
  clear L
  cases kn <;> try cases hc
  simp [Dead.lane, IsWhole, small, deadF, fieldF, checkF, Vec.qs, residuesIn, List.getD_eq_getElem?_getD, l1, hi, res, inF]

theorem expand_spec [X : Ext] {aes} (A : Aes X aes) {O} {J : Outer O} {o} (h : On C I u v.toSeen) (hc : IsCache cache v.toSeen)
    (ho : IsOuter J o v.toSeen) (w : Wire) (i : Usize) (hw : w.val < v.P.nodes.val.length) (hi : i.val < (node v.P w.val).count.val)
    (hr : classOf (node v.P w.val).ring = C.cls) : sums.expand I J u cache o w i ⦃ r c => IsCache c v.toSeen ∧
      Option.Rel (IsSum C) r (expand C v w.val i.val) ∧ ∀ S ∈ expand C v w.val i.val, S.Ok C v.toSeen ⦄ := by
  have none' : expand C v w.val i.val = none → (ok (none, cache) : Result (Option (sums.Sum T) × sums.Cache)) ⦃ r c => IsCache c v.toSeen ∧
      Option.Rel (IsSum C) r (expand C v w.val i.val) ∧ ∀ S ∈ expand C v w.val i.val, S.Ok C v.toSeen ⦄ := fun e => (spec_ok _).2 ⟨hc, e ▸ .none, by simp [e]⟩
  have some' : ∀ {s S}, expand C v w.val i.val = some S → IsSum C s S ∧ S.Ok C v.toSeen → (ok (some s, cache) : Result (Option (sums.Sum T) × sums.Cache)) ⦃ r c =>
      IsCache c v.toSeen ∧ Option.Rel (IsSum C) r (expand C v w.val i.val) ∧ ∀ S ∈ expand C v w.val i.val, S.Ok C v.toSeen ⦄ :=
    fun e k => (spec_ok _).2 ⟨hc, e ▸ .some k.1, by simpa [e] using k.2⟩
  unfold sums.expand
  simp only [alloc.vec.Vec.index_slice_index, h.laws.rings.1, bind_tc_ok]
  refine spec_bind (h.sees.1 ▸ node_at _ hw) fun n en => spec_bind h.base fun base hb => ?_
  simp only [h.sees.1] at en ⊢
  subst en
  refine spec_bind (Pₘ := fun g => g = true ↔ (node v.P w.val).op = .Given) (by cases (node v.P w.val).op <;> simp [sums.is_given]) fun g eg => ?_
  split
  swap
  · next c =>
    have c : (node v.P w.val).op ≠ .Given := fun k => c (eg.2 k)
    simp only [ringEq_eq, bind_tc_ok, decide_eq_true_eq]
    split
    swap
    · next c1 => exact none' (by simp [expand, c, c1])
    next c1 =>
    refine spec_bind (shown_at hc w hw) fun s es => ?_
    cases s with
    | none => exact spec_bind (unfold_spec h w i hw hi c1 (by rw [← hr, c1]; rfl)) fun s hs => some' (by simp [expand, c, c1, ← es]) hs
    | some s => exact none' (by simp [expand, c, ← es])
  next c =>
  have c := eg.1 c
  split
  · next c1 =>
    have c1 : v.P.own_wires.val ≤ w.val := c1
    have := linked_spec A h hc w i hw hi hr
    simp only [expand, c, ne_eq, not_true, if_false, if_pos c1]
    exact this
  next c1 =>
  have c1 : ¬ v.P.own_wires.val ≤ w.val := c1
  refine spec_bind (ring_whole _) fun g eg => ?_
  split
  · next c2 => exact none' (by simp [expand, c, c1, eg.1 c2])
  next c2 =>
  have c2 : ¬ IsWhole (node v.P w.val).ring := fun k => c2 (eg.2 k)
  refine spec_bind (side_of_spec h.facts w) fun s es => ?_
  cases s with
  | none =>
    refine spec_bind (given_spec h ho hb w i (not_le.1 c1) hi c c2 hr) fun s hs => some' ?_ hs
    simp only [expand, c, ne_eq, not_true, if_false, if_neg c1, if_neg c2, ← es]; rfl
  | some a =>
    obtain ⟨t1, t2, t3, -, t5, w', t6, t7⟩ := h.facts.sums.2 a (List.mem_of_find?_eq_some es.symm)
    obtain rfl : w' = w.val := by simpa [t6] using List.find?_some es.symm
    have cls : C.cls = 1 := by rw [← hr, t7.2.1]; rfl
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, k, -, -, -, m⟩ := h.framed.steps _ t2
    simp only [t3] at m
    obtain ⟨p, ep⟩ := Option.isSome_iff_exists.1 m.2.2.2.2
    have sh := (k p ep).1
    rw [m.1] at sh
    refine spec_bind (sum_new h.words h.laws) fun out g0 => spec_bind h.laws.one fun t ht => ?_
    refine spec_bind (sum_lane h.words h.laws g0.1 a.mu i ht (by simp)) fun out1 g1 => spec_bind (step_at _ t2) fun s es' => ?_
    simp only [es', ep, branch_some, bind_tc_ok]
    refine spec_bind (shown_is h.sees p sh) fun d hd => spec_bind (residues_spec d) fun l el => ?_
    obtain ⟨q1, q2, q3⟩ := residue_lane h.laws cls hd (h.facts.shown _ sh.1) (t7.2.2 ▸ hi)
    refine spec_bind (Slice.index_usize_spec l i (show _ < l.val.length from el ▸ q1)) fun x ex => ?_
    simp only [el] at ex
    refine h.small hb x (by rw [cls, ex]; exact q2) fun t1 h1 => some' (S := ⟨[(.lane a.mu.val i.val, 1)], small C x.val⟩) ?_
      ⟨(g1.1.constant h1).1, by simp, by simpa using ⟨t5.1, by rw [t5.2.2, ← t7.2.2]; exact hi, by rw [t5.2.1, cls]; rfl⟩⟩
    simp only [expand, c, ne_eq, not_true, if_false, if_neg c1, if_neg c2, ← es, shownAt, ep, Option.elim, ex, q3]

end Refine.SeedEngineFirm.Dispute
