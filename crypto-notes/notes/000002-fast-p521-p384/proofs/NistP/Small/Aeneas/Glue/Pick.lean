import NistP.Small.Aeneas.Glue.Runs
/-! # comb::pick -/
namespace NistP.Small.Aeneas
variable [Routines]
open _root_.Aeneas _root_.Aeneas.Std Result WP fastp NistP.SmallBase
open Isa (W)
variable {C : Curve} {K : Kit C} {L : Usize}

/-- The element to which a cell belongs. -/
def own (F : Form) (c : ℕ) : ℕ := if F.unit = 1 then (c - 504) % 600 else (c - 504) / F.unit

def finePick (D : Dump) : Bool :=
  let c := D.comb 0
  Seam.words D 2 ≤ 704 && 2 * D.points < 256 && c.at'.getD c.shape.count 0 + D.form.entry ≤ Seam.words D 0 && c.shape.count ≤ 16 && c.shape.columns ≤ 256 && 0 < D.form.entry && (List.range 600).all (fun e => (D.form.element e).all fun a => own D.form a == e) &&
  (List.range c.shape.count).all fun k => let z := Seam.size D 0 k
    c.at'.getD k 0 ≤ c.at'.getD (k + 1) 0 && c.at'.getD k 0 + D.form.entry * z ≤ Seam.words D 0 && 0 < z && 2 ^ 14 % z == 0 && z == 2 ^ (c.shape.first (k + 1) - c.shape.first k - 1)

structure Picky (D : Dump) : Prop where
  once : Seam.words D 2 ≤ 704
  points : 2 * D.points < 256
  start : (D.comb 0).at'.getD (D.comb 0).shape.count 0 + D.form.entry ≤ Seam.words D 0
  count : (D.comb 0).shape.count ≤ 16
  columns : (D.comb 0).shape.columns ≤ 256
  entry : 0 < D.form.entry
  own : ∀ e < 600, ∀ a ∈ D.form.element e, own D.form a = e
  table : ∀ k < (D.comb 0).shape.count, (D.comb 0).at'.getD k 0 ≤ (D.comb 0).at'.getD (k + 1) 0 ∧ (D.comb 0).at'.getD k 0 + D.form.entry * Seam.size D 0 k ≤ Seam.words D 0 ∧
    0 < Seam.size D 0 k ∧ Seam.size D 0 k ∣ 2 ^ 14 ∧ Seam.size D 0 k = 2 ^ ((D.comb 0).shape.first (k + 1) - (D.comb 0).shape.first k - 1)

theorem Picky.of {D} (h : finePick D) : Picky D := by
  simp only [finePick, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨o, a⟩, s⟩, b⟩, c⟩, d⟩, e⟩, t⟩ := h
  exact ⟨o, a, s, b, c, d, e, fun k hk => let ⟨⟨⟨⟨u, v⟩, w⟩, x⟩, y⟩ := t k hk; ⟨u, v, w, Nat.dvd_of_mod_eq_zero x, y⟩⟩

/-- for i in lo..hi, without state. -/
theorem range_each {body : Range → Result (ControlFlow Range Unit)} {lo hi : Usize} (le : lo.val ≤ hi.val)
    (more : ∀ (i : Usize) r, i.val < hi.val → next ⟨i, hi⟩ = ok (some i, r) → body ⟨i, hi⟩ ⦃ x => x = .cont r ⦄)
    (last : ∀ r, next ⟨hi, hi⟩ = ok (none, r) → body ⟨hi, hi⟩ ⦃ x => x = .done () ⦄) : loop body ⟨lo, hi⟩ ⦃ _ => True ⦄ := by
  apply loop.spec_decr_nat (fun x => hi.val - x.start.val) (fun x => x.end = hi ∧ x.start.val ≤ hi.val)
  · rintro ⟨i, e⟩ ⟨rfl, h2⟩
    by_cases c : i.val < e.val
    · obtain ⟨⟨o, r⟩, n, rfl, n1, n2⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_some_spec ⟨i, e⟩ c)
      apply spec_mono (more i r c n)
      rintro _ rfl
      simp only at n1 n2 h2 ⊢
      exact ⟨⟨n2, by omega⟩, by omega⟩
    · obtain rfl : i = e := UScalar.eq_of_val_eq (by simp only at h2; omega)
      obtain ⟨⟨o, r⟩, n, rfl, -⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_none_spec ⟨i, i⟩ (le_refl _))
      apply spec_mono (last r n)
      rintro _ rfl; trivial
  · exact ⟨rfl, le⟩

variable {n : ℕ} {s : comb.Shape}

theorem pick_row_spec (f : Fine K) (jn : (K.D.comb 0).shape.join = 0) (p : Picky K.D) (hs : Shaped K.D 0 n s) (pos : 0 < s.count.val) (s1 s2 : Slice U64) (l1 : Seam.words K.D 0 ≤ s1.length) (l2 : Seam.words K.D 0 ≤ s2.length) (i : Usize) :
    comb.Field.row K.f s (s1, s2) i ⦃ y => y.1.val = (if i.val < s.count.val then s1 else s2).val.drop ((K.D.comb 0).at'.getD (i.val % s.count.val) 0) ∧
      y.2.val = Seam.size K.D 0 (i.val % s.count.val) ⦄ := by
  unfold comb.Field.row
  have lt := Nat.mod_lt i.val pos
  have := p.count
  have := hs.count
  obtain ⟨a, b, -⟩ := p.table (i.val % s.count.val) (by omega)
  have e : (if i < s.count then ok s1 else ok s2 : Result _) = ok (if i.val < s.count.val then s1 else s2) := by
    split <;> split <;> first | rfl | scalar_tac
  have l : Seam.words K.D 0 ≤ (if i.val < s.count.val then s1 else s2).length := by split <;> assumption
  refine spec_bind (Pₘ := (· = if i.val < s.count.val then s1 else s2)) (e ▸ (spec_ok _).2 rfl) ?_
  rintro _ rfl
  generalize (if i.val < s.count.val then s1 else s2) = s3 at *
  step as ⟨i1, h1⟩
  rw [← h1] at a b lt ⊢
  refine spec_bind (hs.at_spec jn i1 (by omega)) fun o ho => ?_
  step as ⟨t, ht⟩
  exact spec_bind (entries_spec f hs jn p.entry i1 (by omega) a) fun z hz => (spec_ok _).2 ⟨ho ▸ ht, hz⟩

/-- The cells below the points are as they were, but for elements a and a + 1. -/
def Below (K : Kit C) (a : ℕ) (m m' : machine.Memory) : Prop := ∀ c, c < 504 ∨ own K.D.form c < 16 ∧ own K.D.form c ≠ a ∧ own K.D.form c ≠ a + 1 → m'.val[c]? = m.val[c]?

theorem cell_eq {m m' : machine.Memory} {t c} (l : c < 7704) (h : (wl m'.val).getD c 0 = (wl m.val ++ t).getD c 0) : m'.val[c]? = m.val[c]? := by
  have a : c < m.val.length := by scalar_tac
  have b : c < m'.val.length := by scalar_tac
  rw [List.getD_append _ _ _ _ (by simpa [wl])] at h
  simp only [wl, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem a, List.getElem?_eq_getElem b, Option.map_some, Option.getD_some] at h ⊢
  exact congrArg some (UScalar.eq_of_val_eq (congrArg BitVec.toNat h))

theorem picks_frame (p : Picky K.D) {m m' : machine.Memory} {t x n k z d} (h : Seam.Picks K.X K.D [x, n, k, z, d] (wl m.val ++ t) (wl m'.val)) (hx : x + k ≤ 600) (hn : n + k ≤ 600) {c}
    (o : c < 504 ∨ ∀ j < k, own K.D.form c ≠ x + j ∧ own K.D.form c ≠ n + j) : m'.val[c]? = m.val[c]? := by
  by_cases l : c < 7704
  · refine cell_eq l (h.2 c l fun q hq hc => ?_)
    simp only [Seam.written, List.mem_flatMap, List.mem_range, List.getD_cons_succ, List.getD_cons_zero, List.mem_cons, List.not_mem_nil, or_false] at hq
    obtain ⟨j, hj, rfl | rfl⟩ := hq <;> exact o.elim (fun a => not_le.2 a (element_ge _ _ c hc)) fun a => by
      have := p.own _ (by simp; omega) c hc; have := a j hj; simp_all
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

theorem picks_entry {m m' : machine.Memory} {tb : List U64} {t x n k z d q} (hq : q < (K.D.comb 0).at'.length - 1) (b : Tabled C K.D K.X K.split 0 tb t) (dv : z ∣ 2 ^ 14) (sz : (t.getD q []).length = z)
    (h : Seam.Picks K.X K.D [x, n, k, z, d] (wl m.val ++ wl (tb.drop ((K.D.comb 0).at'.getD q 0))) (wl m'.val)) {j} (hj : j < k) (l : d + j < 256) (hd : dig m (d + j) / 2 < z) :
    El K m' 0 (x + j) ((ops C).entry (t.getD q []) (dig m (d + j))).1 ∧ El K m' 1 (n + j) ((ops C).entry (t.getD q []) (dig m (d + j))).2 := by
  have lt : dig m (d + j) / 2 < (t.getD q []).length := sz ▸ hd
  have lm : (wl m.val).length = 7704 := by simp [wl]
  have e : Seam.digit (wl m.val ++ wl (tb.drop ((K.D.comb 0).at'.getD q 0))) (d + j) % 2 ^ 15 = dig m (d + j) := by
    have c : 250 + (d + j) / 4 < m.val.length := by scalar_tac
    rw [Seam.digit, List.getD_append _ _ _ _ (by rw [lm]; simp [digitsAt]; omega), Nat.mod_mod_of_dvd _ (by decide)]
    simp [dig, wl, digitsAt, List.getElem?_eq_getElem c]
  have w1 (u) (e : u % 2 ^ 15 = dig m (d + j)) : u / 2 % z = dig m (d + j) / 2 ∧ u % 2 = dig m (d + j) % 2 :=
    ⟨by rw [← Nat.mod_mod_of_dvd _ dv, show u / 2 % 2 ^ 14 = dig m (d + j) / 2 by omega, Nat.mod_eq_of_lt hd], by omega⟩
  have en (y) : words (wl m.val ++ wl (tb.drop ((K.D.comb 0).at'.getD q 0))) (List.range' (memoryWords + K.D.form.entry * (dig m (d + j) / 2) + y * K.D.form.limbs) K.D.form.limbs) =
      Seam.entry K.D K.split 0 (wl tb) (q, dig m (d + j) / 2, y) := by
    simp only [Seam.entry, Seam.cells, ne_eq, not_true, and_false, if_false, if_true, words, List.range'_eq_map_range, List.map_map]
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp]
    rw [List.getD_append_right _ _ _ _ (by rw [lm]; simp [memoryWords]; omega), lm]
    simp only [wl, List.map_drop, List.getD_eq_getElem?_getD, List.getElem?_drop, memoryWords]
    exact congrArg (fun k => (List.map _ tb)[k]?.getD 0) (by omega)
  have h0 := h.1 (j, 0) (by simp [Seam.written, hj])
  have h1 := h.1 (j, 1) (by simp [Seam.written, hj])
  simp only [List.getD_cons_succ, List.getD_cons_zero, (w1 _ e).1, (w1 _ e).2, en] at h0 h1
  have x0 := h0 _ (b.2 q hq _ lt).1
  have x1 := h1 _ (b.2 q hq _ lt).2
  simp only [Ops.entry, List.getD_eq_getElem?_getD (l := t.getD q []), List.getElem?_eq_getElem lt, Option.getD_some]
  split <;> rename_i c
  · exact ⟨by simpa [Ops.neg, El] using x0, by simpa [c, Ops.neg, ops, ringOps, El] using x1⟩
  · exact ⟨by simpa [El] using x0, by simpa [c, El] using x1⟩

theorem pick_spec (g : K.Good) (f : Fine K) (p : Picky K.D) (hs : Shaped K.D 0 n s) (hn : n = 1 ∨ n = 2) (m : machine.Memory) (s1 s2 : Slice U64) {t1 t2} {P1 P2 : C.Point}
    (a1 : Begun 1 (K.D.comb 0).shape P1 t1) (a2 : Scaled 1 (K.D.comb 0).shape P2 t2) (b1 : Tabled C K.D K.X K.split 0 s1.val t1) (b2 : Tabled C K.D K.X K.split 0 s2.val t2) {u u'}
    (hd : ∀ j < n * K.D.points, dig m j = (K.D.comb 0).shape.mark (if j / s.columns.val < s.count.val then u else u') (j / s.columns.val % s.count.val) (j % s.columns.val))
    {top : Bool} (hj : s.join = comb.FROM_START ↔ top = false) (tp : top = (decide (n = 2) && K.D.top)) (h0 : top = false → dig m (n * K.D.points) = 0) :
    comb.pick K.f m s (s1, s2) ⦃ m' => Below K (10 - 4 * n) m m' ∧ Points K m' ((ops C).rows (K.D.comb 0).shape n t1 t2 u u') ∧ (top = false → Start K m' (10 - 4 * n) (startOf (K.D.comb 0).shape t1)) ⦄ := by
  have ft := ((g.ok.of false).fits 0 (by decide)).1.1
  have j0 : (K.D.comb 0).shape.join = 0 := (g.ok.of false).joins.1
  have c := hs.columns
  have cn := hs.count
  have sd := hs.sides
  have pos : 0 < s.count.val := cn ▸ ft.count.1
  have tabs : (K.D.comb 0).at'.length - 1 = s.count.val + 1 := by rw [cn, f.tables (by decide), if_neg (by simp [j0])]
  have eN : n * K.D.points = s.count.val * n * s.columns.val := by rw [Dump.points, c, cn]; ring
  have pts : n * K.D.points < 256 := by have := p.points; rcases hn with rfl | rfl <;> omega
  have := p.count
  have := p.columns
  have n2 : s.count.val * n ≤ 32 := by rcases hn with rfl | rfl <;> omega
  have R : comb.Shape.rows s ⦃ r => r.val = s.count.val * n ⦄ := by unfold comb.Shape.rows; rw [← sd] at n2 ⊢; step*
  have row := pick_row_spec f j0 p hs pos s1 s2 b1.1 b2.1
  have P16 := POINTS_val
  unfold comb.pick comb.pick_loop0 comb.pick_loop1
  step as ⟨rows, hr⟩
  have : s.columns.val * rows.val < 256 := by rw [hr, Nat.mul_comm, ← eN]; exact pts
  step as ⟨all, ha⟩
  have al : all.val = n * K.D.points := by rw [ha, hr, eN, Nat.mul_comm]
  have col (i) (hi : i < s.count.val * n) : i * s.columns.val + s.columns.val ≤ n * K.D.points := by
    rw [← Nat.succ_mul, eN]; exact Nat.mul_le_mul_right _ hi
  have md (i) : i % s.count.val < (K.D.comb 0).shape.count := cn ▸ Nat.mod_lt _ pos
  have room (i : Usize) {t : Slice U64} (e : t.val = (if i.val < s.count.val then s1 else s2).val.drop ((K.D.comb 0).at'.getD (i.val % s.count.val) 0)) :
      K.D.form.entry * Seam.size K.D 0 (i.val % s.count.val) ≤ t.length := by
    have := (p.table _ (md i.val)).2.1
    have := b1.1; have := b2.1
    rw [Slice.length, e, List.length_drop]; split <;> omega
  apply spec_bind (Pₘ := fun _ => True)
  · apply range_each (by simp)
    · intro i r hi e
      simp only [comb.pick_loop0.body, e, bind_tc_ok]
      apply spec_bind (row i); rintro ⟨t, z⟩ ⟨ht, hz⟩
      simp only at ht hz
      have lt := room i ht
      have := col i.val (by omega)
      have z0 := (p.table _ (md i.val)).2.2.1
      apply spec_bind (Pₘ := fun _ => True) ?_ (by simp)
      apply range_each (by simp)
      · intro j r hj e
        simp only [comb.pick_loop0_loop0.body, e, bind_tc_ok]
        rw [← hz, ← f.entry] at lt
        have := p.entry; have := f.entry
        step as ⟨_, _⟩; step as ⟨_, _⟩; step as ⟨_, _⟩; step as ⟨_, _⟩; step as ⟨u, _⟩; step as ⟨v, hv⟩; step as ⟨w, hw⟩
        have : K.f.entry.val * w.val + K.f.entry.val ≤ t.length := by
          rw [← Nat.mul_succ]; refine (Nat.mul_le_mul_left _ ?_).trans lt
          have : w.val ≤ v.val := by rw [hw, UScalar.val_and]; exact Nat.and_le_right
          omega
        step*
        omega
      · intro r e; simp [comb.pick_loop0_loop0.body, e]
    · intro r e; simp [comb.pick_loop0.body, e]
  intro _ _
  step as ⟨rows', hr'⟩
  generalize hN : n * K.D.points = N at *
  apply spec_bind (Pₘ := fun m' => Below K 16 m m' ∧ ∀ j < N, let q := (ops C).entry ((if j / s.columns.val < s.count.val then t1 else t2).getD (j / s.columns.val % s.count.val) []) (dig m j)
    El K m' 0 (16 + j) q.1 ∧ El K m' 1 (16 + (N + j)) q.2)
  · apply range_loop (fun i m' => Below K 16 m m' ∧ ∀ j < i * s.columns.val, let q := (ops C).entry ((if j / s.columns.val < s.count.val then t1 else t2).getD (j / s.columns.val % s.count.val) []) (dig m j)
      El K m' 0 (16 + j) q.1 ∧ El K m' 1 (16 + (N + j)) q.2) (by simp) ⟨fun _ _ => rfl, by simp⟩
    · intro i r m0 _ hi e ⟨bl, inv⟩
      simp only [comb.pick_loop1.body, e, bind_tc_ok, comb.run]
      apply spec_bind (row i); rintro ⟨t, z⟩ ⟨ht, hz⟩
      have := col i.val (by omega)
      step as ⟨d, hd'⟩; step as ⟨x, hx⟩; step as ⟨y, hy⟩; step as ⟨w, hw⟩
      apply spec_bind (g.lays.pick ⟨x, s.columns⟩ ⟨w, s.columns⟩ z d m0 t ?_ rfl (hz ▸ room i ht))
      · intro m1 h
        simp only at ht hz h
        rw [hz, ht] at h
        have fr := @picks_frame _ _ _ p _ _ _ _ _ _ _ _ h (by omega) (by omega)
        simp only [spec_ok]
        refine ⟨_, rfl, fun c hc => (fr (hc.imp_right fun _ _ _ => by omega)).trans (bl c hc), fun j hj => ?_⟩
        by_cases c : j < i.val * s.columns.val
        · exact ⟨Same.el (fun a ha => fr (.inr fun _ _ => by rw [p.own _ (by omega) a ha]; omega)) (fun _ h => h) (inv j c).1,
            Same.el (fun a ha => fr (.inr fun _ _ => by rw [p.own _ (by omega) a ha]; omega)) (fun _ h => h) (inv j c).2⟩
        · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt c)
          have lj : j < s.columns.val := by rw [Nat.succ_mul] at hj; omega
          have q : (i.val * s.columns.val + j) / s.columns.val = i.val := by rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt lj, Nat.add_zero]
          have dg : dig m0 (d.val + j) = dig m (i.val * s.columns.val + j) := by
            simp only [dig, hd', List.getElem!_eq_getElem?_getD]; rw [bl _ (.inl (by omega))]
          obtain ⟨-, -, -, dv, sz⟩ := p.table _ (md i.val)
          have k : dig m0 (d.val + j) / 2 < Seam.size K.D 0 (i.val % s.count.val) := by rw [dg, hd _ (by omega), q, sz]; exact Shape.mark_lt ft ..
          rw [q, ← dg, show 16 + (i.val * s.columns.val + j) = x.val + j by omega, show 16 + (N + (i.val * s.columns.val + j)) = w.val + j by omega]
          have lt := Nat.mod_lt i.val pos
          split at h <;> rename_i c2 <;> simp only [c2, if_true, if_false]
          · exact picks_entry (by omega) b1 dv ((a1.1 _ (md _)).1.trans sz.symm) h lj (by omega) k
          · exact picks_entry (by omega) b2 dv ((a2 _ (md _)).1.trans sz.symm) h lj (by omega) k
      · simp only [Seam.picks, List.mem_flatMap, List.mem_append, List.mem_map, List.mem_range]
        refine ⟨n, by rcases hn with rfl | rfl <;> simp, .inl ⟨i.val, by rw [← cn, Nat.mul_comm]; omega, ?_⟩⟩
        simp only at hz
        rw [hz, hw, hy, hx, hd', al, eN, P16, c, cn, Nat.mul_comm n]
    · intro r m0 e inv
      simp only [comb.pick_loop1.body, e, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, inv.1, fun j hj => inv.2 j (by rw [hr', ← eN]; exact hj)⟩
  rintro m1 ⟨bl, inv⟩
  refine spec_bind (Pₘ := fun r : machine.Run => r.at.val = 10 - 4 * n) ?_ fun r hr => ?_
  · unfold comb.RESULT comb.SECOND comb.run
    split <;> simp only [spec_ok] <;> rcases hn with rfl | rfl <;> first | rfl | scalar_tac
  have len : ((ops C).rows (K.D.comb 0).shape n t1 t2 u u').length = N := by simp only [Ops.rows, List.length_map, List.length_range]; rw [eN, c, cn, Nat.mul_comm n]
  have pts1 : Points K m1 ((ops C).rows (K.D.comb 0).shape n t1 t2 u u') := fun j hj => by
    rw [len] at hj ⊢
    have := inv j hj
    rw [hd j hj, c, cn] at this
    simpa only [Ops.rows, List.getElem_map, List.getElem_range] using this
  split <;> rename_i jn; swap
  · exact (spec_ok _).2 ⟨fun c hc => bl c (hc.imp_right fun _ => by omega), pts1, fun z => absurd (hj.2 z) jn⟩
  replace h0 := h0 (hj.1 jn)
  have st := p.start
  have l1 : Seam.words K.D 0 ≤ s1.length := b1.1
  unfold comb.Run.elem comb.run comb.Shape.last
  simp only [bind_assoc, bind_tc_ok]
  have : r.at.val ≤ 10 := by omega
  step as ⟨x, hx⟩; step as ⟨y, hy⟩
  step with Shaped.at_spec hs j0 as ⟨o, ho⟩
  rw [cn] at ho
  step as ⟨t, ht⟩; step as ⟨z, hz⟩
  have ez : s.columns.val * z.val = N := by rw [hz, eN, Nat.mul_comm]
  step as ⟨d, hd'⟩
  rw [ez] at hd'
  refine spec_mono (g.lays.pick ⟨x, 1#usize⟩ ⟨y, 1#usize⟩ 1#usize d m1 t ?_ rfl (by have : t.length = s1.length - o.val := ‹_›; show _ * 1 ≤ _; omega)) fun m2 h => ?_
  · simp only [Seam.picks, List.mem_flatMap, List.mem_append, List.mem_singleton]
    refine ⟨n, by rcases hn with rfl | rfl <;> simp, .inr ?_⟩
    rw [← tp, hj.1 jn, if_neg nofun, List.mem_singleton, hx, hy, hr, hd', eN, c, cn, Nat.mul_comm n]
    rcases hn with rfl | rfl <;> rfl
  simp only [ht, ho] at h
  have fr := @picks_frame _ _ _ p _ _ _ _ _ _ _ _ h (by simp; omega) (by simp; omega)
  have keep {c e v} (h1 : 16 ≤ e) (h2 : e < 600) (x : El K m1 c e v) : El K m2 c e v :=
    Same.el (fun a ha => fr (.inr fun _ _ => by rw [p.own _ h2 a ha]; simp at *; omega)) (fun _ h => h) x
  refine ⟨fun c hc => (fr (hc.imp_right fun _ _ _ => by simp at *; omega)).trans (bl c (hc.imp_right fun _ => by omega)), fun j hj => ?_, ?_⟩
  · have := pts1 j hj
    rw [len] at hj this ⊢
    exact ⟨keep (by omega) (by omega) this.1, keep (by omega) (by omega) this.2⟩
  · intro _
    have dg : dig m1 (d.val + 0) = 0 := by
      refine .trans ?_ h0; simp only [dig, hd', List.getElem!_eq_getElem?_getD, Nat.add_zero]; rw [bl _ (.inl (by omega))]
    have := picks_entry (j := 0) (by omega) b1 (one_dvd _) a1.2.1 h one_pos (by omega) (by rw [dg]; decide)
    rw [dg, hx, hy, hr] at this
    obtain ⟨q, eq⟩ := List.length_eq_one_iff.1 a1.2.1
    rw [Start, startOf, eq]; rw [eq] at this; exact ⟨K.X.rep_mono f.rise this.1, this.2⟩

end NistP.Small.Aeneas
