import Refine.Gyre.Proof.DecodeSolve
import Refine.Gyre.Proof.Parts
/-! # poly.rs: the places of false values in one coordinate -/
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common gyre Rust Finset Polynomial Classical
open _root_.Gyre.Party (weight)

theorem evaluate_spec {s : Slice U32} {n : ℕ} {a : ℕ → Fq} {x : U32} {v : Fq} (h : Has s.val n a) (hx : Is x v) :
    poly.evaluate s x ⦃ r => Is r (∑ j ∈ range n, a j * v ^ j) ⦄ := by
  unfold poly.evaluate poly.evaluate_loop
  have l : (Slice.len s).val = n := h.1
  refine index_loop _ (fun k (r : U32) => Is r (∑ j ∈ range k, a (n - k + j) * v ^ j)) _ _ _ _ (by simp) is_zero ?_ ?_
  · rintro j it it' r hj e hr
    simp only [poly.evaluate_loop.body, e, bind_tc_ok]
    refine spec_bind (mul_is hr hx) fun y hy => ?_
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    refine spec_bind (read_slice h.reads (k := n - (j.val + 1)) (by omega) (by omega)) fun c hc => spec_bind (add_is hy hc) fun z hz =>
      (spec_ok _).2 ⟨_, rfl, hz.of_eq ?_⟩
    rw [sum_range_succ', sum_mul, pow_zero, mul_one, add_zero]
    congr 1
    exact sum_congr rfl fun i _ => by rw [show n - (j.val + 1) + (i + 1) = n - j.val + i by omega, pow_succ, mul_assoc]
  · rintro it it' r e hr
    simp only [poly.evaluate_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [l, h.1] using hr⟩
theorem push_has' {s : alloc.vec.Vec U32} {l : List U32} {n : ℕ} {f : ℕ → Fq} {x : U32} (h : ∃ t, s.val = l ++ t ∧ Has t n f)
    (hx : Is x (f n)) (hn : l.length + n < 2 ^ 31) : alloc.vec.Vec.push s x ⦃ r => ∃ t, r.val = l ++ t ∧ Has t (n + 1) f ⦄ := by
  obtain ⟨t, e, h⟩ := h
  have : s.val.length = l.length + n := by rw [e, List.length_append, h.1]
  have := @usize_big
  step as ⟨r, hr⟩
  exact ⟨t ++ [x], by rw [hr, e, List.append_assoc], h.push hx⟩
theorem Grid.row {l t : List U32} {m w : ℕ} {A : ℕ → ℕ → Fq} (h : Grid l m w A) (ht : Has t w (A m)) : Grid (l ++ t) (m + 1) w A := by
  refine ⟨by rw [List.length_append, h.1, ht.1, Nat.succ_mul], fun i hi k hk => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 hi with c | rfl
  · have := h.2 i c k hk
    rwa [List.getElem!_eq_getElem?_getD, List.getElem?_append_left (h.1 ▸ cell_lt c hk), ← List.getElem!_eq_getElem?_getD]
  · have := ht.2 k hk
    rwa [List.getElem!_eq_getElem?_getD, List.getElem?_append_right (by rw [h.1]; omega), h.1, Nat.add_sub_cancel_left,
      ← List.getElem!_eq_getElem?_getD]
variable {P Y : Slice U32} {m : ℕ} {p y : ℕ → Fq}
/-- The rows of the system. -/
theorem welch_rows {f e n : Usize} (hP : Reads P.val m p) (hY : Reads Y.val m y) (hn : n.val = m) (hm : m ≤ 256)
    (he : 2 * e.val + f.val + 1 ≤ 256) : poly.suspects_loop0 ⟨0#usize, n⟩ P Y f e (alloc.vec.Vec.new U32) ⦃ r =>
      Grid r.val m (2 * e.val + f.val + 1 + 1) (welch p y e.val f.val) ⦄ := by
  unfold poly.suspects_loop0
  refine index_loop _ (fun k (r : alloc.vec.Vec U32) => Grid r.val k (2 * e.val + f.val + 1 + 1) (welch p y e.val f.val)) _ _ _ _ (by simp)
    ⟨by simp, by simp⟩ ?_ ?_
  · rintro i it it' r hi g hr
    simp only [poly.suspects_loop0.body, g, bind_tc_ok]
    have hi : i.val < m := hn ▸ hi
    have lr : r.val.length ≤ 256 * 257 := hr.1 ▸ Nat.mul_le_mul (by omega) (by omega)
    step as ⟨a, ea⟩
    step as ⟨b, eb⟩
    unfold poly.suspects_loop0_loop0 poly.suspects_loop0_loop1
    refine spec_bind (index_loop _ (fun k (s : alloc.vec.Vec U32 × U32) =>
        (∃ t, s.1.val = r.val ++ t ∧ Has t k (welch p y e.val f.val i.val)) ∧ Is s.2 (p i.val ^ k))
      (fun s => ∃ t, s.val = r.val ++ t ∧ Has t (e.val + f.val + 1) (welch p y e.val f.val i.val)) _ _ _ (by simp)
      ⟨⟨[], by simp, has_nil⟩, by simpa using is_one⟩ ?_ ?_) fun s hs => ?_
    · rintro k jt jt' ⟨s, w⟩ hk g ⟨h1, h2⟩
      simp only [poly.suspects_loop0_loop0.body, g, bind_tc_ok]
      refine spec_bind (push_has' h1 (h2.of_eq (by rw [welch, if_pos (by omega)])) (by omega)) fun s' h' =>
        spec_bind (read_slice hP rfl hi) fun z hz => spec_bind (mul_is h2 hz) fun w' hw =>
        (spec_ok _).2 ⟨_, rfl, h', hw.of_eq (pow_succ _ _).symm⟩
    · rintro jt jt' ⟨s, w⟩ g ⟨h1, -⟩
      simp only [poly.suspects_loop0_loop0.body, g, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rwa [show b.val = e.val + f.val + 1 by omega] at h1⟩
    refine spec_bind (index_loop _ (fun k (s : alloc.vec.Vec U32 × U32) =>
        (∃ t, s.1.val = r.val ++ t ∧ Has t (e.val + f.val + 1 + k) (welch p y e.val f.val i.val)) ∧ Is s.2 (p i.val ^ k))
      (fun s => (∃ t, s.1.val = r.val ++ t ∧ Has t (e.val + f.val + 1 + e.val) (welch p y e.val f.val i.val)) ∧ Is s.2 (p i.val ^ e.val))
      _ _ _ (by simp) ⟨hs, by simpa using is_one⟩ ?_ ?_) ?_
    · rintro k jt jt' ⟨s, w⟩ hk g ⟨h1, h2⟩
      simp only [poly.suspects_loop0_loop1.body, g, bind_tc_ok]
      refine spec_bind (read_slice hY rfl hi) fun v hv => spec_bind (mul_is hv h2) fun c hc => spec_bind (sub_is is_zero hc) fun d hd =>
        spec_bind (push_has' h1 (hd.of_eq (by rw [welch, if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left, zero_sub]))
          (by omega)) fun s' h' => spec_bind (read_slice hP rfl hi) fun z hz => spec_bind (mul_is h2 hz) fun w' hw =>
        (spec_ok _).2 ⟨_, rfl, h', hw.of_eq (pow_succ _ _).symm⟩
    · rintro jt jt' ⟨s, w⟩ g h
      simp only [poly.suspects_loop0_loop1.body, g, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h⟩
    rintro ⟨s, w⟩ ⟨h1, h2⟩
    refine spec_bind (read_slice hY rfl hi) fun v hv => spec_bind (mul_is hv h2) fun c hc =>
      spec_bind (push_has' h1 (hc.of_eq (by rw [welch, if_neg (by omega), if_neg (by omega)])) (by omega)) ?_
    rintro s' ⟨t, e1, e2⟩
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [e1]
    exact hr.row (by rwa [show 2 * e.val + f.val + 1 + 1 = e.val + f.val + 1 + e.val + 1 by omega])
  · rintro it it' r g hr
    simp only [poly.suspects_loop0.body, g, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hn ▸ hr⟩
/-- The first `f + 1` places below `k` at which `L` is not zero, or all of them. -/
structure Picked (L : ℕ → Fq) (f k : ℕ) (I : List ℕ) : Prop where
  (rising : I.Pairwise (· < ·)) (off : ∀ i ∈ I, i < k ∧ L i ≠ 0) (few : I.length ≤ f + 1) (all : I.length ≤ f → ∀ i < k, L i ≠ 0 → i ∈ I)
theorem pick_points {f n : Usize} {loc : alloc.vec.Vec U32} {d : ℕ} {a : ℕ → Fq} (hP : Reads P.val m p) (hY : Reads Y.val m y)
    (hn : n.val = m) (hf : f.val ≤ 256) (hl : Has loc.val d a) :
    poly.suspects_loop1 ⟨0#usize, n⟩ P Y f loc (alloc.vec.Vec.new U32) (alloc.vec.Vec.new U32) ⦃ r =>
      ∃ I, Picked (fun i => ∑ j ∈ range d, a j * p i ^ j) f.val m I ∧ r.1.val = I.map (P.val[·]!) ∧ Holds r.2.val (I.map y) ⦄ := by
  unfold poly.suspects_loop1
  have := @usize_big
  refine index_loop _ (fun k (r : alloc.vec.Vec U32 × alloc.vec.Vec U32) =>
    ∃ I, Picked (fun i => ∑ j ∈ range d, a j * p i ^ j) f.val k I ∧ r.1.val = I.map (P.val[·]!) ∧ Holds r.2.val (I.map y)) _ _ _ _ (by simp)
    ⟨[], ⟨by simp, by simp, by simp, by simp⟩, rfl, holds_nil⟩ ?_ ?_
  · rintro i it it' ⟨xs, ys⟩ hi g ⟨I, h1, h2, h3⟩
    dsimp only at h2 h3
    simp only [poly.suspects_loop1.body, g, bind_tc_ok]
    have hi : i.val < m := hn ▸ hi
    have l1 : xs.val.length = I.length := by simp [h2]
    have l2 : ys.val.length = I.length := by simp [h3.length]
    have few := h1.few; have lP := hP.1
    show (if alloc.vec.Vec.len xs ≤ f then _ else _) ⦃ _ ⦄
    split
    · have lo : I.length ≤ f.val := by scalar_tac
      refine spec_bind (read_slice hP rfl hi) fun z hz => spec_bind (evaluate_spec hl.deref hz) fun v hv => ?_
      split
      · rename_i c
        step as ⟨u, eu⟩
        step as ⟨xs', ex⟩
        refine spec_bind (read_slice hY rfl hi) fun w hw => ?_
        step as ⟨ys', ey⟩
        refine ⟨_, rfl, I ++ [i.val], ⟨?_, fun j hj => ?_, by simp; omega, fun _ j hj hL => ?_⟩, ?_, ?_⟩
        · simpa [List.pairwise_append, h1.rising] using fun j hj => (h1.off j hj).1
        · rcases List.mem_append.1 hj with hj | hj
          · exact ⟨(h1.off j hj).1.trans (by omega), (h1.off j hj).2⟩
          · rw [List.mem_singleton.1 hj]; exact ⟨by omega, fun z => by simp [(hv.eq_iff is_zero).2 z] at c⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with l | rfl
          · exact List.mem_append_left _ (h1.all lo j l hL)
          · simp
        · show xs'.val = _
          rw [ex, h2, eu, List.map_append, List.map_singleton, getElem!_pos P.val i.val (by omega)]
        · show Holds ys'.val _
          rw [ey, List.map_append]; exact h3.push hw
      · rename_i c
        refine (spec_ok _).2 ⟨_, rfl, I, ⟨h1.rising, fun j hj => ⟨(h1.off j hj).1.trans (by omega), (h1.off j hj).2⟩, few,
          fun _ j hj hL => ?_⟩, h2, h3⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with l | rfl
        exacts [h1.all lo j l hL, absurd ((hv.eq_iff is_zero).1 (UScalar.eq_of_val_eq (by simpa using c))) hL]
    · exact (spec_ok _).2 ⟨_, rfl, I, ⟨h1.rising, fun j hj => ⟨(h1.off j hj).1.trans (by omega), (h1.off j hj).2⟩, few,
        fun lo => by scalar_tac⟩, h2, h3⟩
  · rintro it it' ⟨xs, ys⟩ g h
    simp only [poly.suspects_loop1.body, g, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hn ▸ h⟩
theorem mark_false {n : Usize} {xs ys : alloc.vec.Vec U32} {v : ℕ → Fq} (hq : ∀ x ∈ nats P.val, x < q) (hY : Reads Y.val m y)
    (hn : n.val = m) (lP : P.val.length = m) (hm : m ≤ 256) (hd : (nats xs.val).Nodup) (hx : ∀ x ∈ nats xs.val, x < q)
    (hl : xs.val.length ≤ 257) (hv : Reads ys.val xs.val.length v) :
    poly.suspects_loop2 ⟨0#usize, n⟩ P Y xs ys (alloc.vec.Vec.new Bool) ⦃ r => r.val.length = m ∧ ∀ i < m, (r.val[i]! = true ↔
      ∑ j ∈ range xs.val.length, weight (nats xs.val) ((nats P.val).getD i 0) ((nats xs.val).getD j 0) * v j ≠ y i) ⦄ := by
  unfold poly.suspects_loop2
  have := @usize_big
  refine index_loop _ (fun k (r : alloc.vec.Vec Bool) => r.val.length = k ∧ ∀ i < k, (r.val[i]! = true ↔
      ∑ j ∈ range xs.val.length, weight (nats xs.val) ((nats P.val).getD i 0) ((nats xs.val).getD j 0) * v j ≠ y i)) _ _ _ _ (by simp)
    ⟨rfl, by simp⟩ ?_ ?_
  · rintro i it it' r hi g ⟨h1, h2⟩
    simp only [poly.suspects_loop2.body, g, bind_tc_ok]
    have hi : i.val < m := hn ▸ hi
    step as ⟨z, ez⟩
    have ez : z.val = (nats P.val).getD i.val 0 := by simp [ez, nats, List.getD_eq_getElem?_getD, lP, hi]
    have hz : z.val < q := hq _ (by rw [ez, List.getD_eq_getElem _ _ (by simpa [lP] using hi)]; exact List.getElem_mem _)
    refine spec_bind (weights_spec _ z (by rwa [deref_val]) (by rwa [deref_val]) hz (by rw [deref_val]; omega)) fun w hw => ?_
    rw [deref_val, ez] at hw
    have hw : Reads w.val xs.val.length fun j => weight (nats xs.val) ((nats P.val).getD i.val 0) ((nats xs.val).getD j 0) := by
      have := hw.reads
      rw [List.length_map, nats_length] at this
      exact this.congr fun j hj => by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show j < (nats xs.val).length by simpa using hj)]
    unfold poly.suspects_loop2_loop0
    refine spec_bind (index_loop _ (fun k (s : U32) => Is s (∑ j ∈ range k,
        weight (nats xs.val) ((nats P.val).getD i.val 0) ((nats xs.val).getD j 0) * v j))
      (fun s => Is s (∑ j ∈ range xs.val.length, weight (nats xs.val) ((nats P.val).getD i.val 0) ((nats xs.val).getD j 0) * v j))
      _ _ _ (by simp) is_zero ?_ ?_) fun s hs => spec_bind (read_slice hY rfl hi) fun t ht => ?_
    · rintro j jt jt' s hj g hs
      simp only [poly.suspects_loop2_loop0.body, g, bind_tc_ok]
      exact spec_bind (read_vec hw rfl hj) fun a ha => spec_bind (read_vec hv rfl hj) fun b hb => spec_bind (mul_is ha hb) fun c hc =>
        spec_bind (add_is hs hc) fun d hd => (spec_ok _).2 ⟨_, rfl, hd.of_eq (sum_range_succ _ _).symm⟩
    · rintro jt jt' s g hs
      simp only [poly.suspects_loop2_loop0.body, g, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hs⟩
    step as ⟨r', er⟩
    refine ⟨_, rfl, by simp [er, h1], fun a ha => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 ha with l | rfl
    · rw [← h2 a l, er, List.getElem!_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getElem!_eq_getElem?_getD]
    · rw [er, List.getElem!_eq_getElem?_getD, ← h1, List.getElem?_concat_length, h1, ne_eq, ← hs.eq_iff ht]; simp
  · rintro it it' r g h
    simp only [poly.suspects_loop2.body, g, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hn ▸ h⟩
/-- If the values leave a polynomial of degree `f` at no more than `(m - f - 1)/2` places, these places are marked. -/
theorem suspects_spec {f : Usize} (hd : (nats P.val).Nodup) (hq : ∀ x ∈ nats P.val, x < q) (lP : P.val.length = m) (hY : Reads Y.val m y)
    (hm : m ≤ 256) (hf : f.val < m) : poly.suspects P Y f ⦃ r => r.val.length = m ∧ ∀ Q : Fq[X], Q.natDegree ≤ f.val →
      #{i ∈ range m | Q.eval ((nats P.val).getD i 0 : Fq) ≠ y i} ≤ (m - f.val - 1) / 2 →
      ∀ i < m, (r.val[i]! = true ↔ Q.eval ((nats P.val).getD i 0 : Fq) ≠ y i) ⦄ := by
  unfold poly.suspects
  have hP := lP ▸ reads_nats hq
  have ln : (Slice.len P).val = m := lP
  have := @usize_big
  step as ⟨a, ea⟩
  step as ⟨b, eb⟩
  step as ⟨e, ee⟩
  have ee : e.val = (m - f.val - 1) / 2 := by omega
  refine spec_bind (welch_rows hP hY ln hm (by omega)) fun rows hr => ?_
  step as ⟨c, ec⟩
  step as ⟨d, ed⟩
  step as ⟨u, eu⟩
  have eu : u.val = 2 * e.val + f.val + 1 := by omega
  refine spec_bind (solve_spec (eu ▸ hr) (by have := Nat.mul_le_mul hm (show u.val + 1 ≤ 257 by omega); omega) (by omega)) ?_
  rintro v ⟨x, hx, sol⟩
  have := hx.1
  step as ⟨g, eg⟩
  step as ⟨h, eh⟩
  step as ⟨s, es⟩
  step as ⟨loc, el⟩
  have hs : Has loc.val e.val fun j => if j < e.val then x (e.val + f.val + 1 + j) else 1 := by
    have := hx.reads.drop h.val
    have l : loc.val = v.val.drop h.val := by rw [← es, el]; rfl
    rw [l]
    exact ⟨by simp; omega, fun j hj => (this.2 j (by omega)).of_eq (by simp only [if_pos hj]; congr 1; omega)⟩
  refine spec_bind (push_has hs (is_one.of_eq (by simp)) (by omega)) fun loc' hl => spec_bind (pick_points hP hY ln (by omega) hl) ?_
  rintro ⟨xs, ys⟩ ⟨I, hI, ex, hy⟩
  dsimp only at ex hy
  have lx : xs.val.length = I.length := by simp [ex]
  have nx : nats xs.val = I.map ((nats P.val).getD · 0) := by
    rw [ex, nats, List.map_map]
    exact List.map_congr_left fun i hi => by simp [nats, List.getD_eq_getElem?_getD, lP, (hI.off i hi).1]
  have inj := points_inj hd hq
  rw [nats_length, lP] at inj
  have dx : (nats xs.val).Nodup := nx ▸ List.Nodup.map_on (fun i hi j hj e =>
    inj (by simpa using (hI.off i hi).1) (by simpa using (hI.off j hj).1) (congrArg Nat.cast e)) (hI.rising.imp Nat.ne_of_lt)
  have qx : ∀ z ∈ nats xs.val, z < q := fun z hz => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 (nx ▸ hz)
    rw [List.getD_eq_getElem _ _ (by simpa [lP] using (hI.off i hi).1)]; exact hq _ (List.getElem_mem _)
  have few := hI.few
  refine spec_mono (mark_false hq hY ln lP hm dx qx (by omega) (by simpa [lx] using hy.reads)) fun r hr => ⟨hr.1, fun Q dQ cnt i hi => ?_⟩
  rw [hr.2 i hi]
  rw [← ee] at cnt
  obtain ⟨good, many⟩ := welch_sound inj (by omega) dQ cnt (eu ▸ sol (eu ▸ welch_exists dQ cnt))
  have L (i : ℕ) : ∑ j ∈ range (e.val + 1), (if j < e.val then x (e.val + f.val + 1 + j) else 1) * ((nats P.val).getD i 0 : Fq) ^ j =
      ∑ j ∈ range e.val, x (e.val + f.val + 1 + j) * ((nats P.val).getD i 0 : Fq) ^ j + ((nats P.val).getD i 0 : Fq) ^ e.val := by
    rw [sum_range_succ, if_neg (lt_irrefl _), one_mul, sum_congr rfl fun j hj => by rw [if_pos (mem_range.1 hj)]]
  have full : f.val + 1 ≤ I.length := by
    by_contra c
    refine absurd (many.trans ((card_le_card fun j hj => ?_).trans I.toFinset_card_le)) c
    exact List.mem_toFinset.2 (hI.all (by omega) j (mem_range.1 (mem_filter.1 hj).1) (by simpa only [L] using (mem_filter.1 hj).2))
  obtain ⟨T, -, t1, -, t2⟩ := interp dx qx fun j => (I.map y).getD j 0
  rw [nats_length] at t1 t2
  rw [t2 Q (degree_le_natDegree.trans_lt (by exact_mod_cast (by omega : Q.natDegree < xs.val.length))) fun k hk => ?_, ← t1]
  · simp [lx]
  have hk : k < I.length := lx ▸ hk
  have o := hI.off _ (List.getElem_mem hk)
  rw [nx, List.getD_eq_getElem _ _ (by simpa using hk), List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map, List.getElem_map]
  exact good _ o.1 (by simpa only [L] using o.2)
end Refine.Gyre
