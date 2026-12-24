import Refine.MoulinMajorityFull.Proof.BatchNew
open Moulin MoulinMajority moulin_majority_full.program
noncomputable section
namespace Refine.MoulinMajorityFull.Batch
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full Moulin.Proof MoulinMajority Refine.MoulinMajorityFull.Prog Refine.MoulinMajorityFull.Circ Classical
open moulin_majority_full.program (Program)

theorem fine_spend {pts : Bool → ℕ → Fp} {m : Prog} (f : m.Fine pts) (v : Wv)
    (hv : ∀ i < v.len, ∀ b k, m.taken b ≤ k → k < m.dealt b → v.get m.lists i ≠ m.first b + k) : (m.spend v).Fine pts := by
  refine { f with unused := fun b k h1 h2 hw => ?_ }
  simp only [spend, Finset.mem_union, Finset.mem_image, Finset.mem_range] at hw
  rcases hw with a | ⟨i, hi, e⟩
  · exact f.unused b k h1 h2 a
  · exact hv i hi b k h1 h2 e

theorem blockAt_spend {m : Prog} {b : circuit.Block} {e : ℕ → Fp} (h : BlockAt m b e) (v : Wv) : BlockAt (m.spend v) b e :=
  ⟨⟨h.sg.plain, h.sg.has.spend v, h.sg.ready⟩, ⟨h.la.plain, h.la.has.spend v, h.la.ready⟩,
    ⟨h.lb.plain, h.lb.has.spend v, h.lb.ready⟩, ⟨h.lc.plain, h.lc.has.spend v, h.lc.ready⟩⟩

theorem grows_spends {M m1 m2 : Prog} {A B C : Wv} {n k : ℕ} (g1 : (M.spend A).Grows m1 n) (g2 : (m1.spend B).Grows m2 k)
    (hC : ∀ w, w ∈ (M.spend C).used ↔ w ∈ (M.spend A).used ∨ ∃ i < B.len, B.get m1.lists i = w) :
    (M.spend C).Grows m2 (n + k) := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := g1.same
  obtain ⟨b1, b2, b3, b4, b5⟩ := g2.same
  have w1 := g1.wires; have w2 := g2.wires; have l1 := g1.lists.2; have l2 := g2.lists.2
  refine ⟨⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5⟩, ⟨w1.1.trans w2.1, ?_⟩, fun w hw => ?_,
    ⟨g1.lists.1.trans g2.lists.1, ?_⟩, g1.kept.trans g2.kept, fun b => (g1.taken b).trans (g2.taken b), fun w hw => ?_,
    g1.claims.trans g2.claims⟩
  · simp only [spend] at *; omega
  · have x1 := g1.old w hw; have x2 := g2.old w (by simp only [spend] at *; omega)
    exact ⟨x2.1.trans x1.1, fun ys => (x2.2 ys).trans (x1.2 ys)⟩
  · simp only [spend] at *; omega
  · rcases g2.used w hw with a | ⟨b, j, j1, j2, e⟩
    · simp only [spend, Finset.mem_union, Finset.mem_image, Finset.mem_range] at a
      rcases a with a | ⟨i, hi, e⟩
      · rcases g1.used w a with c | ⟨b, j, j1, j2, e⟩
        · exact .inl ((hC w).2 (.inl c))
        · exact .inr ⟨b, j, j1, j2.trans_le (g2.taken b), e⟩
      · exact .inl ((hC w).2 (.inr ⟨i, hi, e⟩))
    · refine .inr ⟨b, j, (g1.taken b).trans j1, j2, ?_⟩
      rw [e]; show m1.first b + j = M.first b + j; rw [g1.first b]; rfl

theorem holds_spend {m : Prog} {w : program.Wires} {n : ℕ} {f : Ys → ℕ → Fp} (h : Holds m w n f) (v : Wv) : Holds (m.spend v) w n f :=
  ⟨h.plain, h.has.spend v, h.ready⟩

theorem spend_grows_self (m : Prog) (S : Wv) : (m.spend S).Grows m 0 := by
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, ⟨le_rfl, by simp [spend]⟩, fun _ _ => ⟨rfl, fun _ => rfl⟩, ⟨List.prefix_rfl, by simp [spend]⟩,
    List.prefix_rfl, fun _ => le_rfl, fun w hw => .inl ?_, List.prefix_rfl⟩
  simp [spend, hw]

theorem spend_slice' {m : Prog} {v : Wv} (a n : ℕ) (l : List ℕ) (hl : ∀ i < n, v.get l (a + i) = v.get m.lists (a + i))
    (w : ℕ) : w ∈ (m.spend (v.slice 0 (a + n))).used ↔
      w ∈ (m.spend (v.slice 0 a)).used ∨ ∃ i < n, (v.slice a (a + n)).get l i = w := by
  have lenC : (v.slice 0 (a + n)).len = a + n := by simp [Wv.slice]
  have lenA : (v.slice 0 a).len = a := by simp [Wv.slice]
  simp only [spend, Finset.mem_union, Finset.mem_image, Finset.mem_range, lenC, lenA, get_slice, zero_add]
  constructor
  · rintro (h | ⟨i, hi, e⟩)
    · exact .inl (.inl h)
    · by_cases hia : i < a
      · exact .inl (.inr ⟨i, hia, e⟩)
      · refine .inr ⟨i - a, by omega, ?_⟩
        rw [hl _ (by omega), ← e]; congr 1; omega
  · rintro ((h | ⟨i, hi, e⟩) | ⟨i, hi, e⟩)
    · exact .inl h
    · exact .inr ⟨i, by omega, e⟩
    · exact .inr ⟨a + i, by omega, by rw [← e, hl i hi]⟩

theorem nonces_loop_spec {pts : Bool → ℕ → Fp} {c : program.Program} {m : Prog} (h : Is c m) (f : m.Fine pts)
    (bl : alloc.vec.Vec circuit.Block) (E : ℕ → ℕ → Fp) (made : ℕ → Ys → ℕ → Fp)
    (hb : ∀ b (hb : b < bl.val.length), BlockAt m bl.val[b] (E b) ∧ Holds m bl.val[b].product 11264 (made b))
    {live : program.Wires} {vl : Wv} {gl : Ys → ℕ → Fp} (hlw : IsW c live vl) (hlh : m.Has vl (11264 * bl.val.length) gl)
    (_hlr : ¬ m.Waits vl)
    (hd : ∀ i < 11264 * bl.val.length, vl.get m.lists i < m.one ∧ vl.get m.lists i ∉ m.used ∧
      ∀ b k, m.taken b ≤ k → k < m.dealt b → vl.get m.lists i ≠ m.first b + k)
    (once : ∀ i < 11264 * bl.val.length, ∀ j < 11264 * bl.val.length, vl.get m.lists i = vl.get m.lists j → i = j)
    (fit : m.Fits (33792 * bl.val.length)) (hc : m.Spare (11264 * bl.val.length)) (cap : Usize) :
    batch.Circuit.run_loop0 ⟨0#usize, alloc.vec.Vec.len bl⟩ bl c live
      (alloc.vec.Vec.with_capacity ((core.ops.range.Range Usize) × program.Wires) cap) ⦃ z => ∃ m',
      Is z.1 m' ∧ Ext c z.1 ∧ m'.Fine pts ∧ (m.spend vl).Grows m' (33792 * bl.val.length) ∧ m'.taken = m.taken ∧
      m'.count = m.count + 11264 * bl.val.length ∧ m'.products = m.products + 11264 * bl.val.length ∧
      z.2.val.length = bl.val.length ∧
      (∀ b (hb : b < z.2.val.length), Places z.2.val[b].1 (m.count + 11264 * b, m.count + 11264 * b + 11264) ∧
        ∃ x, wv z.2.val[b].2 = Wv.run x 11264 ∧
          m'.Has (wv z.2.val[b].2) 11264 (fun ys i => gl ys (11264 * b + i) + ys (m.count + 11264 * b + i))) ∧
      ∀ ys, Boards pts ys m m' (((List.range bl.val.length).map fun b =>
        (blockEnd (E b) (made b ys) (fun i => gl ys (11264 * b + i)) : MoulinMajority.Program Fp (ℕ → Fp))).flatMap Program.first) ⦄ := by
  have hlen := hlh.len
  unfold batch.Circuit.run_loop0
  refine Fips.range_loop _ bl.val.length (fun k (z : program.Program × alloc.vec.Vec ((core.ops.range.Range Usize) × program.Wires)) =>
      ∃ m', Is z.1 m' ∧ Ext c z.1 ∧ m'.Fine pts ∧ (m.spend (vl.slice 0 (11264 * k))).Grows m' (33792 * k) ∧
      m'.taken = m.taken ∧ m'.count = m.count + 11264 * k ∧ m'.products = m.products + 11264 * k ∧ z.2.val.length = k ∧
      (∀ b (hb : b < z.2.val.length), Places z.2.val[b].1 (m.count + 11264 * b, m.count + 11264 * b + 11264) ∧
        ∃ x, wv z.2.val[b].2 = Wv.run x 11264 ∧
          m'.Has (wv z.2.val[b].2) 11264 (fun ys i => gl ys (11264 * b + i) + ys (m.count + 11264 * b + i))) ∧
      ∀ ys, Boards pts ys m m' (((List.range k).map fun b =>
        (blockEnd (E b) (made b ys) (fun i => gl ys (11264 * b + i)) : MoulinMajority.Program Fp (ℕ → Fp))).flatMap Program.first)) _ _ _
    (by simp) (by simp) ⟨m, h, .refl c, f, by simpa using spend_grows_self m _, rfl, by simp, by simp,
      by simp [alloc.vec.Vec.with_capacity], fun b hb => absurd hb (by simp [alloc.vec.Vec.with_capacity]), fun ys => by simpa using (Quiet.refl m).boards f (.refl m 0)⟩ ?_ ?_
  · rintro k it it' ⟨c1, ns⟩ hk e ⟨m1, i1, x1, f1, g1, t1, n1, p1, l1, d1, bd1⟩
    dsimp only at i1 x1 l1 d1
    unfold batch.Circuit.run_loop0.body
    simp only [e, bind_tc_ok]
    step as ⟨blk, hblk⟩
    step as ⟨i, hi⟩
    step as ⟨j1, hj1⟩
    step as ⟨j2, hj2⟩
    step as ⟨i3, hi3⟩
    step as ⟨j4, hj4⟩
    simp only [hi, hi3] at *
    have hk' : k.val < bl.val.length := hk
    have e1 : m1.one = m.one := by rw [g1.one]; rfl
    have hbase : (if vl.listed ≠ 0 then vl.base + 11264 * k.val else vl.base + vl.step * (11264 * k.val)) < 2 ^ 32 := by
      split_ifs with hls
      · have a1 := hlh.listed hls; have a2 := fit.2
        omega
      · have h0 : vl.listed = 0 := by simpa using hls
        have a1 := (hd (11264 * k.val) (by omega)).1
        simp only [Wv.get, h0, if_true] at a1
        have a2 := f1.one; have a3 := lt_missing i1 a2
        omega
    step with Wires.slice_spec (hlw.ext x1) ⟨j1, j4⟩ (by simp; omega) (by simp; rw [hlen]; nlinarith)
      (by simp only; rw [hj1]; exact hbase) as ⟨w, hw⟩
    simp only [hj1, hj4] at hw
    have hv := hw.1
    set v := vl.slice (11264 * k.val) (11264 * (k.val + 1)) with hvdef
    have hvlen : v.len = 11264 := by simp [v, Wv.slice]; ring_nf; omega
    have hvget : ∀ n < 11264, v.get m1.lists n = vl.get m.lists (11264 * k.val + n) := fun n hn => by
      rw [hvdef, get_slice]
      exact (hlh.spend (vl.slice 0 (11264 * k.val))).get_grows g1 (by omega)
    clear_value v
    have hblk' : blk = bl.val[k.val] := by simpa using hblk
    have hat : BlockAt m1 blk (E k.val) := hblk' ▸ (blockAt_spend (hb k.val hk').1 _).grows g1
    have hpr : Holds m1 blk.product 11264 (made k.val) := hblk' ▸ (holds_spend (hb k.val hk').2 _).grows g1
    have hg : m1.Has v 11264 (fun ys i => gl ys (11264 * k.val + i)) := by
      have := ((hlh.spend (vl.slice 0 (11264 * k.val))).grows g1).slice (a := 11264 * k.val) (b := 11264 * (k.val + 1))
        (by omega) (by omega)
      rw [show 11264 * (k.val + 1) - 11264 * k.val = 11264 by ring_nf; omega] at this
      rw [hvdef]; exact this.congr fun _ _ _ => rfl
    have hSk : ∀ i' < (vl.slice 0 (11264 * k.val)).len, (vl.slice 0 (11264 * k.val)).get m.lists i' =
        vl.get m.lists i' ∧ i' < 11264 * k.val := fun i' hi' => ⟨by rw [get_slice, zero_add], by simpa [Wv.slice] using hi'⟩
    have hdealt : ∀ i < 11264, v.get m1.lists i < m1.one ∧ v.get m1.lists i ∉ m1.used := by
      intro i hi
      have hn : 11264 * k.val + i < 11264 * bl.val.length := by omega
      obtain ⟨d1', d2', -⟩ := hd _ hn
      refine ⟨by rw [hvget i hi, e1]; exact d1', fun hm => ?_⟩
      rw [hvget i hi] at hm
      rcases g1.used _ hm with a | ⟨b, j, j1, j2, -⟩
      · simp only [spend, Finset.mem_union, Finset.mem_image, Finset.mem_range] at a
        rcases a with a | ⟨i', hi', ee⟩
        · exact d2' a
        · obtain ⟨ee', hi''⟩ := hSk i' hi'
          rw [ee'] at ee
          have := once i' (by omega) _ hn ee
          omega
      · have tt : (m.spend (vl.slice 0 (11264 * k.val))).taken = m.taken := by simp only [spend]
        rw [tt, ← t1] at j1; exact absurd j2 (by omega)
    have honce : ∀ i < 11264, ∀ j < 11264, v.get m1.lists i = v.get m1.lists j → i = j := by
      intro i hi j hj ee
      rw [hvget i hi, hvget j hj] at ee
      have := once _ (by omega) _ (by omega) ee
      omega
    have hfs : (m1.spend v).Fine pts := fine_spend f1 v fun i hi b j h1 h2 => by
      rw [hvlen] at hi
      have hn : 11264 * k.val + i < 11264 * bl.val.length := by omega
      have dd : m1.dealt = m.dealt := g1.same.2.2.1
      have ff : m1.first b = m.first b := by rw [g1.first b]; rfl
      rw [hvget i hi, ff]
      exact (hd _ hn).2.2 b j (by rw [← t1]; exact h1) (by rw [← dd]; exact h2)
    have hfit : m1.Fits 33792 := Fits.after (n := 33792 * k.val)
      (show (m.spend (vl.slice 0 (11264 * k.val))).Fits (33792 * k.val + 33792) from fit.mono (by omega)) g1
    have hsp : m1.Spare 11264 := ⟨by rw [n1]; have := hc.1; nlinarith, by rw [p1]; have := hc.2; nlinarith⟩
    have hwv : IsW c1 w v := by rw [hvdef]; rw [hj2] at hw; exact hw
    refine spec_bind (nonces_spec i1 f1 hat hpr hwv hg hdealt honce hfs hfit hsp) fun z hz => ?_
    obtain ⟨r, c2⟩ := z
    obtain ⟨m2, x, w2, t2, n2, p2, pl2, hx2, hh2, hs2⟩ := hz
    step as ⟨ns', hns⟩
    have hA : ∀ u, u ∈ (m.spend (vl.slice 0 (11264 * (k.val + 1)))).used ↔
        u ∈ (m.spend (vl.slice 0 (11264 * k.val))).used ∨ ∃ i < v.len, v.get m1.lists i = u := by
      intro u
      rw [show 11264 * (k.val + 1) = 11264 * k.val + 11264 by ring, spend_slice' (m := m) (11264 * k.val) 11264 m1.lists
        (fun i hi => (hlh.spend (vl.slice 0 (11264 * k.val))).get_grows g1 (by omega)) u, hvdef,
        show 11264 * (k.val + 1) = 11264 * k.val + 11264 by ring]
      simp [Wv.slice]
    refine ⟨_, rfl, m2, w2.is, x1.trans w2.ext, w2.fine,
      (grows_spends g1 w2.grows hA).mono (by ring_nf; omega), by rw [t2, t1], by rw [n2, n1]; ring, by rw [p2, p1]; ring,
      by simp [hns, l1], ?_, ?_⟩
    · intro b hb
      simp only [hns, List.getElem_append] at hb ⊢
      split
      · obtain ⟨q1, y, q2, q3⟩ := d1 b (by omega)
        exact ⟨q1, y, q2, (q3.spend v).grows w2.grows⟩
      · have : b = k.val := by simp at hb; omega
        subst this
        simp only [List.getElem_singleton]
        refine ⟨by rw [n1] at pl2; exact pl2, x, hx2, hh2.congr fun ys i hi => ?_⟩
        rw [n1, add_assoc]
    · intro ys
      have b2 := (steps_one.1 (hs2 ys)).2.1
      rw [List.range_succ, List.map_append, List.flatMap_append]
      simpa using (bd1 ys).trans b2
  · rintro it ⟨c1, ns⟩ e ⟨m1, i1, x1, f1, g1, t1, n1, p1, l1, d1, bd1⟩
    unfold batch.Circuit.run_loop0.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, m1, i1, x1, f1, ?_, t1, n1, p1, l1, d1, bd1⟩
    have e1 : vl.slice 0 (11264 * bl.val.length) = vl := by
      simp only [Wv.slice, Nat.sub_zero, add_zero, mul_zero, ite_self]
      rw [← hlen]
    rw [e1] at g1; exact g1

end Refine.MoulinMajorityFull.Batch
