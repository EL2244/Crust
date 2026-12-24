import Refine.SeedEngineFirm.Proof.Dispute.AnswerStart
import Refine.SeedEngineFirm.Proof.Dispute.Lists
/-! # A preparer's answers on rows and levels -/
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
variable {a : answer.Own T} {o : Own R} {known : asks.Public T} {H : Type} {J : Held H} {held : H}

theorem rows_under_cap (h : OnTest C I u v) : (rows v).length < cap := by rw [rows_length, rowsTo, List.take_length]; exact order_count h
theorem Mine.terms (h : Mine C I u v a o) (hk : IsPublic C known v) (cuts : Slice Usize) {f : Slice T} (hf : C.Are f.val (factors C v o))
    (h0 : cuts.val ≠ []) (hc : (nats cuts.val).Pairwise (· ≤ ·)) (he : ∀ n ∈ nats cuts.val, n ≤ (rows v).length) :
    rows.Rows.terms I known.rows u cuts f ⦃ r => C.Are r.val ((between (nats cuts.val)).map (term C v o)) ⦄ :=
  rows_terms h.toOnTest h.stored h.kept hk cuts hf (by simp [factors]) h0 hc he
theorem cuts_le {x z : ℕ} (h : x < z) : ∀ n ∈ cuts x z, n ≤ z := by
  obtain ⟨c1, c2, -, c4, -⟩ := cuts_facts h
  intro n m
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m
  rw [getElem!_pos (cuts x z) _ (by omega)] at c4
  refine le_of_le_of_eq ?_ c4
  rcases Nat.lt_or_ge i (min 81 (z - x)) with k | k
  · exact (List.pairwise_iff_getElem.1 c1 _ _ _ _ k).le
  · exact le_of_eq (by congr 1; omega)
theorem terms_spec (h : Mine C I u v a o) (hk : IsPublic C known v) (x z : Usize) (hx : x.val < z.val) (hz : z.val ≤ (rows v).length) :
    answer.Own.terms I a u known v.t x z ⦃ r => bytes r.val = ((between (cuts x.val z.val)).map (term C v o)).flatMap (C.put True) ⦄ := by
  have := rows_under_cap h.toOnTest
  rw [cap_eq] at this
  obtain ⟨c1, c2, -⟩ := cuts_facts hx
  unfold answer.Own.terms
  refine spec_bind (cuts_spec h.words x z hx (by omega)) fun c hc => spec_bind (factors_spec h) fun f hf => ?_
  refine spec_bind (h.terms hk c.deref (f := f.deref) (by simpa using hf) (by intro e; simp at e; simp [← hc, e] at c2)
    (by rw [deref_val, hc]; exact c1.imp le_of_lt) (by rw [deref_val, hc]; exact fun n m => (cuts_le hx n m).trans hz)) fun t ht => ?_
  rw [deref_val, hc] at ht
  exact spec_mono (put_new.all h.laws (by simp) (c := t.deref) (by simpa using ht) (by simp [between]; omega)) fun r g => by simpa using g.1

theorem own_level_spec (h : Mine C I u v a o) (hc : IsCache cache v.toSeen) (l : Usize) (hl : l.val < v.t.levels.val.length) {w x} (hw : C.Is w x) {r y}
    (hr : Put C r y) (hy : y.length < 2 ^ 39) : let s := step v.P (v.t.levels.val[l.val]).val
    answer.Own.level I a (u, cache) s l w r ⦃ r' => s.count.val ≤ 14 ∧ Put C r' (y ++ (List.range s.count.val).flatMap fun m =>
      (s.mask.toList.map fun a => point C v.toSeen a.val m) ++ [(o.replay.levels.getD l.val []).getD m 0 * x]) ⦄ := by
  intro s
  have L := h.laws
  have ht := h.test.test.2.1
  obtain ⟨p, -, -, ⟨m, em, hm⟩, -⟩ := h.test.places.1 _ hl
  rw [nats_get hl] at p em
  have b8 := (ht.at (ht.levels.1 ▸ hl)).2
  have cnt : s.count.val = 2 * Slots.blocks v.t l.val - 2 := p.2.2.2
  have vl := h.own.values.1.2.2.2.1
  have sh := h.own.shape.2.2
  have n1 : o.replay.levels.length = v.t.levels.val.length := by simpa [ht.levels.1] using congrArg List.length sh
  have n2 : (o.replay.levels.getD l.val []).length = s.count.val := by
    have := congrArg (·[l.val]?) sh
    simpa [List.getElem?_eq_getElem (n1 ▸ hl), List.getElem?_eq_getElem (ht.levels.1 ▸ hl), nats, cnt, Slots.blocks, ht.levels.1 ▸ hl] using this
  have em : s.mask = some m := em
  simp only [answer.Own.level, uncurry_apply_pair, em]
  refine index_loop _ (fun k r => Put C r (y ++ (List.range k).flatMap fun j => [point C v.toSeen m.val j] ++
    [(o.replay.levels.getD l.val []).getD j 0 * x])) _ _ _ r (by simp) (by simpa using hr) ?_ ?_
  · intro j it it' r hj e g
    have le := flat_most (List.range j.val) (fun j => [point C v.toSeen m.val j] ++ [(o.replay.levels.getD l.val []).getD j 0 * x]) (n := 2) (by simp)
    rw [List.length_range] at le
    simp only [answer.Own.level_loop.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index, bind_assoc]
    refine spec_bind (point_spec h.toOn h.stored hc m j hm.1 (by rw [hm.2.2]; omega) (by rw [hm.2.1]; rfl)) fun z hz => ?_
    refine spec_bind (g.one L (by rw [List.length_append]; omega) hz.1) fun r1 g1 => ?_
    have hl' : l.val < a.replay.levels.val.length := by rw [vl.length_eq, n1]; exact hl
    refine spec_bind (vec_get _ l hl') ?_
    rintro _ rfl
    have hd := (List.forall₂_iff_get.1 vl).2 l.val hl' (n1 ▸ hl)
    refine spec_bind (Slots.holds_of L.toLevels (.inl hd)) fun c k => ?_
    simp only [List.get_eq_getElem, ← List.getD_eq_getElem _ [] (n1 ▸ hl)] at k
    refine spec_bind (slice_is k j (by rw [k.length, n2]; exact hj)) fun t g2 => spec_bind (L.whole.times' g2 hw) fun t1 g3 => ?_
    refine spec_bind (g1.one L (by simp only [List.length_append, List.length_singleton]; omega) g3) fun r2 g4 => (spec_ok _).2 ⟨_, rfl, ?_⟩
    simpa [List.range_succ] using g4
  · intro it it' r e g
    simp only [answer.Own.level_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by omega, g⟩
theorem levels_spec (h : Mine C I u v a o) (hc : IsCache cache v.toSeen) (hk : IsPublic C known v) (_ : v.t.levels.val ≠ []) :
    answer.Own.levels I a u cache known ⦃ r => bytes r.val = (onLevels C v o).flatMap (C.put True) ⦄ := by
  have L := h.laws
  have ht := h.test.test.2.1
  have pl : u.plan = v.P := h.sees.1
  obtain ⟨⟨vf, -, vy, -⟩, -⟩ := h.own.values
  have sh := h.own.shape.1
  have ll := ht.lasts_le
  have sb := h.framed.slots_bounds
  have lv : v.t.levels.val.length ≤ 64 := ht.levels.1 ▸ ht.counts.1
  unfold answer.Own.levels
  rw [pl]
  refine spec_bind (tests_spec h.facts) fun _ e => spec_bind (slice_at e _ (hk.1 ▸ h.test.test.1)) fun t e => ?_
  obtain rfl : t = v.t := by rw [e, hk.1]; rfl
  refine spec_bind (factors_spec h) fun f hf => ?_
  refine spec_bind (Batch.Proof.list_loop v.t.lasts.val _ (fun m r => Put C r (m.map (o.replay.y.getD ·.slot.val 0)))
    (fun x => x.1 = a.replay ∧ Put C x.2 (v.t.lasts.val.map (o.replay.y.getD ·.slot.val 0))) _ _ (by simp) put_new ?_ ?_) ?_
  · intro i it it' r hi e g _
    simp only [answer.Own.levels_loop.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index]
    refine spec_bind (Slots.holds_of L.toLevels (.inl vy)) fun s hs => spec_bind (vec_get _ i hi) ?_
    rintro _ rfl
    refine spec_bind (slice_is hs _ (by rw [hs.length, sh _ (by simp)]; exact (ht.lasts.2.2.2 _ (List.getElem_mem hi)).1)) fun t g1 => ?_
    exact spec_bind (g.one L (by simp; omega) g1) fun r1 g2 => (spec_ok _).2 ⟨_, rfl, by rw [List.map_append]; exact g2⟩
  · intro it it' r e g
    simp only [answer.Own.levels_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, g⟩
  rintro ⟨_, r0⟩ ⟨rfl, g0⟩
  have lf := sh o.replay.first (by simp)
  refine spec_bind (Slots.holds_of L.toLevels (.inl vf)) fun s hs => ?_
  have := hs.length
  step as ⟨s2, e2, _⟩
  have e2 : s2.val = s.val := by rw [e2, List.slice_zero_j, List.take_of_length_le (by omega)]
  refine spec_bind (g0.all L (by simp; omega) (e2 ▸ hs) (by omega)) fun r1 g1 => spec_bind (rows_len h.toOnTest hk) fun n hn => ?_
  simp only [lift, bind_tc_ok]
  refine spec_bind (h.terms hk _ (f := f.deref) (by simpa using hf) (by simp) (by simp [nats]) (by simp [nats, hn])) fun t g => ?_
  have g : C.Are t.val [term C v o (0, (rows v).length)] := by simpa [nats, between, hn] using g
  refine spec_bind (vec_is g _ (by simp [Are.length g])) fun t0 g2 => spec_bind (g1.one L (by simp; omega) g2) fun r2 g3 => ?_
  refine spec_bind (vec_is hf _ (by simp [Are.length hf, factors]; omega)) fun w hw => ?_
  simp only [answer.Own.nodes, uncurry_apply_pair]
  refine index_loop _ (fun k r => ∃ y, y.length ≤ 28 * k ∧ y = ((v.t.levels.val.take k).zipIdx.flatMap fun p =>
    (List.range (step v.P p.1.val).count.val).flatMap fun m => ((step v.P p.1.val).mask.toList.map fun a => point C v.toSeen a.val m) ++
      [(o.replay.levels.getD p.2 []).getD m 0 * (factors C v o).getD 0 0]) ∧ Put C r (v.t.lasts.val.map (o.replay.y.getD ·.slot.val 0) ++
      o.replay.first ++ [term C v o (0, (rows v).length)] ++ y)) _ _ _ r2 (by simp) ⟨[], le_rfl, rfl, by simpa using g3⟩ ?_ ?_
  · rintro l it it' r hl e ⟨y, y1, y2, g⟩
    have hl : l.val < v.t.levels.val.length := by simpa using hl
    simp only [answer.Own.nodes_loop.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index]
    refine spec_bind (Slice.index_usize_spec _ l (by simpa using hl)) fun p ep => ?_
    obtain rfl : p = v.t.levels.val[l.val] := by simpa using ep
    refine spec_bind (step_at _ (pl ▸ nats_get hl ▸ (ht.levels.2 _ (ht.levels.1 ▸ hl)).1)) fun s es => ?_
    obtain rfl : s = step v.P (v.t.levels.val[l.val]).val := pl ▸ es
    refine spec_bind (own_level_spec h hc l hl hw g (by simp; omega)) fun r' ⟨c, k⟩ => (spec_ok _).2 ⟨_, rfl, _, ?_, ?_, by rwa [List.append_assoc] at k⟩
    · have := flat_most (List.range (step v.P (v.t.levels.val[l.val]).val).count.val) (fun m => ((step v.P (v.t.levels.val[l.val]).val).mask.toList.map
        fun a => point C v.toSeen a.val m) ++ [(o.replay.levels.getD l.val []).getD m 0 * (factors C v o).getD 0 0]) (n := 2) fun m _ => by
          cases (step v.P (v.t.levels.val[l.val]).val).mask <;> simp
      rw [List.length_range] at this
      rw [List.length_append]
      exact (Nat.add_le_add y1 this).trans (by omega)
    · rw [List.take_succ_eq_append_getElem hl, List.zipIdx_append, List.flatMap_append, ← y2]
      simp [Nat.min_eq_left hl.le]
  · rintro it it' r e ⟨y, -, rfl, g⟩
    simp only [answer.Own.nodes_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g.1.trans (by simp [onLevels])⟩

theorem IsValue.near {P : Plan} (L : Laws C P I) (hP : Valid P.terms) {base} (hb : IsBase C P base) {w x y} (h : IsValue C w x y) : NearValue C w x y := by
  refine ⟨h.1, ?_⟩
  have := h.2
  by_cases c : w
  · rwa [if_pos c] at this ⊢
  · rw [if_neg c] at this ⊢; exact (L.smalls hP base hb).near _ _ this
theorem row_spec (h : Mine C I u v a o) (hc : IsCache cache v.toSeen) {k} (hk : k ∈ Slots.order v.t) (i : Usize) (hi : i.val < (line v.P k).count.val) :
    answer.row I u cache (line v.P k) i ⦃ r => bytes r.val =
      (reads v.P (line v.P k) i.val).flatMap fun x => C.put (IsWhole (line v.P k).ring) (point C v.toSeen x.1 x.2) ⦄ := by
  have L := h.laws
  obtain ⟨k1, k2⟩ := order_line h.toOnTest hk
  have sz := size_le L (IsWhole (line v.P k).ring)
  unfold answer.row
  simp only [L.rings.1, bind_tc_ok]
  refine spec_bind h.toOn.base fun base hb => ?_
  rw [show u.plan = v.P from h.sees.1]
  refine spec_bind (reads_spec h.words h.facts k1 i hi) fun r ⟨r1, r2, r3⟩ => ?_
  refine spec_bind (points_spec h.toOn h.stored hc k2 r r1.1 r3) fun c g => ?_
  have len : c.val.length = (reads v.P (line v.P k) i.val).length := by simpa using g.length_eq
  refine index_loop _ (fun j r => bytes r.val = (((reads v.P (line v.P k) i.val).take j).flatMap fun x =>
    C.put (IsWhole (line v.P k).ring) (point C v.toSeen x.1 x.2)) ∧ r.val.length ≤ 1312 * j) _ _ _ _ (by simp) ⟨rfl, le_rfl⟩ ?_ ?_
  · rintro j it it' r hj e ⟨g1, g2⟩
    have hj : j.val < c.val.length := by simpa using hj
    simp only [answer.row_loop.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index, whole_eq]
    refine spec_bind (vec_get _ j hj) ?_
    rintro _ rfl
    have z := value_at g hj
    rw [List.getD_eq_getElem _ _ (by simpa [← len] using hj), List.getElem_map] at z
    refine spec_bind (value_put L h.framed.terms hb (z.near L h.framed.terms hb) _ (by simp) r (by omega)) fun r' ⟨e1, e2⟩ => (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
    · rw [e1, g1, List.take_succ_eq_append_getElem (len ▸ hj), List.flatMap_append, List.flatMap_singleton]
    · rw [← bytes_length, e1, List.length_append, e2, bytes_length]; omega
  · rintro it it' r e ⟨g1, -⟩
    simp only [answer.row_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [len] using g1⟩

end Refine.SeedEngineFirm.Dispute
