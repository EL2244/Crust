import Refine.MoulinMajorityFull.Proof.CircuitAt
import Refine.MoulinMajorityFull.Proof.CircuitStart
import Refine.MoulinMajorityFull.Proof.PortRevalue
import Refine.MoulinMajorityFull.Proof.Program
import Rust.MoulinMajorityFull.Funs.Key
open Moulin MoulinMajority
open moulin_majority_full.params
noncomputable section
namespace Refine.MoulinMajorityFull.Key
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full Moulin.Proof MoulinMajority Refine.MoulinMajorityFull.Prog Refine.MoulinMajorityFull.Circ Classical
open moulin_majority_full.program (Program)
variable {pts : Bool → ℕ → Fp} {c : program.Program} {m : Prog}

theorem fps_more {l : List U64} {n : ℕ} {f : ℕ → Fp} {x : U64} (h : Fps l n f) (hx : Fp1 x (f n)) : Fps (l ++ [x]) (n + 1) f := by
  refine ⟨by simp [h.1], fun i hi => ?_⟩
  by_cases h' : i < n
  · have := h.2 i h'
    simpa [List.getElem!_eq_getElem?_getD, List.getElem?_append_left (h.1 ▸ h')] using this
  · obtain rfl : i = n := by omega
    simpa [List.getElem!_eq_getElem?_getD, ← h.1] using hx
theorem fps_map {l : List U64} {n : ℕ} {f : ℕ → Fp} (h : Fps l n f) : (∀ x ∈ l, FpOk x) ∧ l.map fpOf = (List.range n).map f := by
  have at' (i : ℕ) (hi : i < l.length) : Fp1 l[i] (f i) := by have := h.2 i (h.1 ▸ hi); rwa [getElem!_pos l i hi] at this
  refine ⟨fun x hx => ?_, List.ext_getElem (by simp [h.1]) fun i h1 _ => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx; exact (at' i hi).1
  · simpa [fpOf] using (at' i (by simpa using h1)).2

theorem none_zero_spec (v : Slice U64) (n : ℕ) (f : ℕ → Fp) (h : Fps v.val n f) :
    key.none_zero v ⦃ r => r = true ↔ ∀ i < n, f i ≠ 0 ⦄ := by
  unfold key.none_zero key.none_zero_loop
  have hn : v.len.val = n := by simpa using h.1
  refine span_loop _ (fun k (b : Bool) => b = true ↔ ∀ i < k, f i ≠ 0) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' b _ hi e hb
    have hl : i.val < n := by simpa [hn] using hi
    have hl' : i.val < v.val.length := by simpa using hi
    unfold key.none_zero_loop.body
    simp only [e, bind_tc_ok]
    split
    · next q =>
      step as ⟨u, hu⟩
      have fu : Fp1 u (f i.val) := by rw [hu]; simpa [getElem!_pos v.val i.val hl'] using h.2 i.val hl
      step with ne_spec fu zero_fp as ⟨r, hr⟩
      refine ⟨_, rfl, hr.trans ⟨fun z j hj => if q' : j = i.val then q' ▸ z else hb.1 q j (by omega), fun z => z _ (by omega)⟩⟩
    · next q =>
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      simp only [Bool.false_eq_true, false_iff]
      exact fun z => q (hb.2 fun j hj => z j (by omega))
  · intro it it' b e hb
    unfold key.none_zero_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hn ▸ hb⟩

theorem over_root_spec : circuit.OVER_ROOT ⦃ r => r.val = Moulin.P - 1 - 3661460056747 ⦄ := by
  unfold circuit.OVER_ROOT
  have : Moulin.P = 16476570255361 := rfl
  step as ⟨p, hp⟩
  step as ⟨q, hq⟩
  step as ⟨r, hr⟩
  rw [hr, hq, hp]
theorem over_gap_spec : circuit.OVER_GAP ⦃ r => Fp1 r 573881758233 ⦄ := by
  unfold circuit.OVER_GAP
  exact spec_mono (from_i64_spec _) fun r h => by simpa using h

theorem over_roots_spec (v : Slice U64) {y : ℕ → Fp} (h : Fps v.val 5632 y) (h0 : ∀ i < 5632, y i ≠ 0) (first : Usize)
    (hf : first.val ≤ 1) : circuit.over_roots v first ⦃ a b => Fps a.val 2816 (fun i => (cubeRoot (y (2 * i + first.val)))⁻¹) ∧
      Fps b.val 2816 fun i => (cubeRoot (y (2 * i + first.val)))⁻¹ * (cubeRoot (y (2 * i + first.val)))⁻¹ ⦄ := by
  unfold circuit.over_roots circuit.over_roots_loop
  have hn : v.len.val = 5632 := by simpa using h.1
  have := big
  step as ⟨i1, h1⟩
  step as ⟨i3, h3⟩
  step as ⟨i5, h5⟩
  have h5' : i5.val = 2816 := by rw [h5, hn]
  refine span_loop _ (fun k (s : alloc.vec.Vec U64 × alloc.vec.Vec U64) =>
    Fps s.1.val k (fun i => (cubeRoot (y (2 * i + first.val)))⁻¹) ∧
      Fps s.2.val k fun i => (cubeRoot (y (2 * i + first.val)))⁻¹ * (cubeRoot (y (2 * i + first.val)))⁻¹) _ _ _ _ (by simp)
    ⟨⟨rfl, fun _ q => absurd q (Nat.not_lt_zero _)⟩, ⟨rfl, fun _ q => absurd q (Nat.not_lt_zero _)⟩⟩ ?_ ?_
  · rintro i it it' ⟨a, b⟩ _ hi e ⟨ha, hb⟩
    rw [h5'] at hi
    have la : a.val.length = i.val := ha.1
    have lb : b.val.length = i.val := hb.1
    have lv : v.val.length = 5632 := h.1
    unfold circuit.over_roots_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨j1, e1⟩
    step as ⟨j2, e2⟩
    step as ⟨u, hu⟩
    have j2' : j2.val = 2 * i.val + first.val := by rw [e2, e1]
    have fu : Fp1 u (y (2 * i.val + first.val)) := by
      rw [hu, ← j2']; simpa [getElem!_pos v.val j2.val (by omega)] using h.2 j2.val (by omega)
    step with over_root_spec as ⟨E, hE⟩
    step with fp_pow_spec u E fu.1 as ⟨o, ho1, ho2⟩
    have fo : Fp1 o (cubeRoot (y (2 * i.val + first.val)))⁻¹ :=
      ⟨ho1, ho2.trans (by rw [hE, show fpOf u = _ from fu.2, over_root (h0 _ (by omega))])⟩
    step as ⟨a', ha'⟩
    step with mul_spec o o _ _ fo fo as ⟨o2, fo2⟩
    step as ⟨b', hb'⟩
    exact ⟨_, rfl, ha' ▸ fps_more ha fo, hb' ▸ fps_more hb fo2⟩
  · rintro it it' ⟨a, b⟩ e hs
    unfold circuit.over_roots_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h5' ▸ hs⟩

theorem neg_fp (x : U64) (a : Fp) (hx : Fp1 x a) : field.Fp.Insts.CoreOpsArithNegFp.neg x ⦃ r => Fp1 r (-a) ⦄ := by
  obtain ⟨hx, rfl⟩ := hx; exact fp_neg_spec x hx
theorem keep_len (m : Prog) (l : List Fp) : (m.keep l).2.kept.length ≤ m.kept.length + l.length ∧
    (m.follows = false → (m.keep l).2.kept = m.kept ++ l) ∧ (m.keep l).2.follows = m.follows ∧ (m.keep l).2.wires = m.wires := by
  unfold Prog.keep; split <;> simp_all

theorem mid_getD {P L Q K : List Fp} {n j k : ℕ} {f : ℕ → Fp} (e : L = (List.range n).map f) (hj : j < n) (hK : K = P ++ L ++ Q)
    (hk : k = P.length) : K.getD (k + j) 0 = f j := by
  subst e hK hk
  rw [List.getD_append _ _ _ _ (by simp; omega), List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left]
  simp [List.getD_eq_getElem?_getD, hj]

set_option maxHeartbeats 1000000 in
theorem key_of_spec (h : Is c m) (f : m.Fine pts) {a sq : program.Wires} {B B' : ℕ} {A : ℕ → Fp} {S : Ys → ℕ → Fp}
    (wa : wv a = Wv.run B 5632) (ws : wv sq = Wv.run B' 5632) (ha : Holds m a 5632 fun _ => A) (hs : Holds m sq 5632 S)
    (v : Slice U64) {y : ℕ → Fp} (hy : Fps v.val 5632 y) (h0 : ∀ i < 5632, y i ≠ 0)
    (hk : m.kept.length + 11264 < 2 ^ 31) (fit : m.Fits 2816) :
    circuit.key_of c a sq v ⦃ w c' => ∃ m', Added pts c m c' m' 2816 ∧ Holds m' w 2816 (fun ys => MoulinMajority.keyOf A (S ys) y) ∧
      m'.kept.length ≤ m.kept.length + 11264 ⦄ := by
  unfold circuit.key_of
  have kt : KEY_TRITS.val = 5632 := by simp [KEY_TRITS]
  have lt {x : program.Wires} {D : ℕ} {g} (wx : wv x = Wv.run D 5632) (hx : Holds m x 5632 g) : D + 5632 < 2 ^ 32 := by
    have := (hx.has.val 5631 (by omega)).1
    rw [wx, get_run] at this
    have := h.room.1.1; omega
  step with Wires.len_spec (isW_run c wa) as ⟨i, hi⟩
  have hi : i = KEY_TRITS := UScalar.eq_of_val_eq (hi.trans kt.symm)
  have hi1 : Slice.len v = KEY_TRITS := UScalar.eq_of_val_eq (by rw [kt]; simpa using hy.1)
  simp only [massert, hi, hi1, if_true, bind_tc_ok]
  step with over_roots_spec v hy h0 0#usize (by simp) as ⟨pa, hp1, hp2⟩
  step with over_roots_spec v hy h0 1#usize (by simp) as ⟨pb, hp3, hp4⟩
  obtain ⟨p1, p2⟩ := pa
  obtain ⟨p3, p4⟩ := pb
  dsimp only at hp1 hp2 hp3 hp4 ⊢
  obtain ⟨o1, e1⟩ := fps_map hp1
  obtain ⟨o2, e2⟩ := fps_map hp2
  obtain ⟨o3, e3⟩ := fps_map hp3
  obtain ⟨o4, e4⟩ := fps_map hp4
  obtain ⟨u, hu⟩ : ∃ u : ℕ → Fp, ∀ n, (cubeRoot (y n))⁻¹ = u n := ⟨_, fun _ => rfl⟩
  simp only [hu] at e1 e2 e3 e4
  generalize hL1 : p1.val.map fpOf = L1 at e1
  generalize hL2 : p2.val.map fpOf = L2 at e2
  generalize hL3 : p3.val.map fpOf = L3 at e3
  generalize hL4 : p4.val.map fpOf = L4 at e4
  have n1 : L1.length = 2816 := by simp [e1]
  have n2 : L2.length = 2816 := by simp [e2]
  have n3 : L3.length = 2816 := by simp [e3]
  have n4 : L4.length = 2816 := by simp [e4]
  obtain ⟨a1, b1, f1, g1⟩ := keep_len m L1
  obtain ⟨a2, b2, f2, g2⟩ := keep_len (m.keep L1).2 L2
  obtain ⟨a3, b3, f3, g3⟩ := keep_len ((m.keep L1).2.keep L2).2 L3
  obtain ⟨a4, b4, f4, g4⟩ := keep_len (((m.keep L1).2.keep L2).2.keep L3).2 L4
  step with keep_spec h p1.deref (by rw [deref_val]; exact o1) (by rw [deref_val, hL1]; unfold PreKeep; omega) as ⟨k1, c1, i1, q1, x1⟩
  rw [deref_val, hL1] at i1 q1
  step with keep_spec i1 p2.deref (by rw [deref_val]; exact o2) (by rw [deref_val, hL2]; unfold PreKeep; omega) as ⟨k2, c2, i2, q2, x2⟩
  rw [deref_val, hL2] at i2 q2
  step with keep_spec i2 p3.deref (by rw [deref_val]; exact o3) (by rw [deref_val, hL3]; unfold PreKeep; omega) as ⟨k3, c3, i3, q3, x3⟩
  rw [deref_val, hL3] at i3 q3
  step with keep_spec i3 p4.deref (by rw [deref_val]; exact o4) (by rw [deref_val, hL4]; unfold PreKeep; omega) as ⟨k4, c4, i4, q4, x4⟩
  rw [deref_val, hL4] at i4 q4
  replace q1 : k1.val = m.kept.length := q1
  replace q2 : k2.val = (m.keep L1).2.kept.length := q2
  replace q3 : k3.val = ((m.keep L1).2.keep L2).2.kept.length := q3
  replace q4 : k4.val = (((m.keep L1).2.keep L2).2.keep L3).2.kept.length := q4
  have A1 := Prog.keep_adds f L1
  have A2 := Prog.keep_adds A1.fine L2
  have A3 := Prog.keep_adds A2.fine L3
  have A4 := ((A1.trans A2).trans A3).trans (Prog.keep_adds A3.fine L4)
  have dk : ((((m.keep L1).2.keep L2).2.keep L3).2.keep L4).2.follows = false →
      ((((m.keep L1).2.keep L2).2.keep L3).2.keep L4).2.kept = m.kept ++ L1 ++ L2 ++ L3 ++ L4 ∧ k2.val = k1.val + 2816 ∧
        k3.val = k1.val + 5632 ∧ k4.val = k1.val + 8448 := fun d => by
    have d3 := f4.symm.trans d; have d2 := f3.symm.trans d3; have d1 := f2.symm.trans d2; have d0 := f1.symm.trans d1
    rw [q4, q3, q2, q1, b4 d3, b3 d2, b2 d1, b1 d0]
    simp [n1, n2, n3]
  generalize ((((m.keep L1).2.keep L2).2.keep L3).2.keep L4).2 = M at *
  step with from_i64_spec as ⟨three, h3⟩
  replace h3 : Fp1 three 3 := by simpa using h3
  step with over_gap_spec as ⟨G1, hG1⟩
  step with mul_spec three G1 _ _ h3 hG1 as ⟨thrice, hT⟩
  step with Wires.every_spec (isW_run c4 wa) rfl 2#usize (by simp) (by simp) (by simp [Wv.run]) as ⟨w, hw⟩
  step with kept_spec thrice _ k1 hT (by omega) as ⟨y0, hy0⟩
  step with Wires.every_spec (isW_run c4 ws) rfl 2#usize (by simp) (by simp) (by simp [Wv.run]) as ⟨w1, hw1⟩
  step with neg_fp thrice _ hT as ⟨nT, hnT⟩
  step with kept_spec nT _ k2 hnT (by omega) as ⟨y1, hy1⟩
  step with Wires.slice_spec (isW_run c4 wa) ⟨1#usize, KEY_TRITS⟩ (by simp [kt]) (by simp [kt, Wv.run])
    (by have := lt wa ha; simp [Wv.run]; omega) as ⟨w2, hw2⟩
  step with Wires.every_spec hw2 rfl 2#usize (by simp) (by simp) (by simp [Wv.run, Wv.slice]) as ⟨w3, hw3⟩
  step with over_gap_spec as ⟨G2, hG2⟩
  step with kept_spec G2 _ k3 hG2 (by omega) as ⟨y2, hy2⟩
  step with Wires.slice_spec (isW_run c4 ws) ⟨1#usize, KEY_TRITS⟩ (by simp [kt]) (by simp [kt, Wv.run])
    (by have := lt ws hs; simp [Wv.run]; omega) as ⟨w4, hw4⟩
  step with Wires.every_spec hw4 rfl 2#usize (by simp) (by simp) (by simp [Wv.run, Wv.slice]) as ⟨w5, hw5⟩
  step with over_gap_spec as ⟨G3, hG3⟩
  step with neg_fp G3 _ hG3 as ⟨nG, hnG⟩
  step with kept_spec nG _ k4 hnG (by omega) as ⟨y3, hy3⟩
  step as ⟨s4, hs4⟩
  simp only [kt, show (2#usize).val = 2 from rfl, show (1#usize).val = 1 from rfl] at hw hw1 hw3 hw5
  have ha' := ha.grows A4.grows
  have hs' := hs.grows A4.grows
  have u0 := (wa ▸ ha'.has).every rfl two_pos
  have u1 := (ws ▸ hs'.has).every rfl two_pos
  have u2 := ((wa ▸ ha'.has).slice (a := 1) (b := 5632) (by omega) le_rfl).every rfl two_pos
  have u3 := ((ws ▸ hs'.has).slice (a := 1) (b := 5632) (by omega) le_rfl).every rfl two_pos
  have r0 := ready_every (wa ▸ ha'.ready) rfl two_pos
  have r1 := ready_every (ws ▸ hs'.ready) rfl two_pos
  have r2 := ready_every (ready_slice (a := 1) (b := 5632) (wa ▸ ha'.ready) le_rfl) rfl two_pos
  have r3 := ready_every (ready_slice (a := 1) (b := 5632) (ws ▸ hs'.ready) le_rfl) rfl two_pos
  set l : List (Wv × By) := [((Wv.run B 5632).every 2, .kept (3 * 573881758233) k1.val),
    ((Wv.run B' 5632).every 2, .kept (-(3 * 573881758233)) k2.val),
    (((Wv.run B 5632).slice 1 5632).every 2, .kept 573881758233 k3.val),
    (((Wv.run B' 5632).slice 1 5632).every 2, .kept (-573881758233) k4.val)] with hl
  have hl1 : (l.headD (⟨0, 0, 0, 0⟩, .one)).1.len = 2816 := u0.len
  have wM : M.wires = m.wires := by rw [g4, g3, g2, g1]
  have each : ∀ z ∈ l, z.1.len = 2816 ∧ M.Made z.1 ∧ ¬ M.Waits z.1 ∧ ∀ n, z.2.reads n = none := by
    simp only [hl, List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl | rfl | rfl)
    exacts [⟨u0.len, u0.made, r0, fun _ => rfl⟩, ⟨u1.len, u1.made, r1, fun _ => rfl⟩, ⟨u2.len, u2.made, r2, fun _ => rfl⟩,
      ⟨u3.len, u3.made, r3, fun _ => rfl⟩]
  refine spec_mono (lanes_spec i4 s4 (by simp [hs4]) l
    (by rw [hs4]; exact .cons ⟨hw, hy0⟩ (.cons ⟨hw1, hy1⟩ (.cons ⟨hw3, hy2⟩ (.cons ⟨hw5, hy3⟩ .nil))))
    ⟨by simp [hl], by rw [hl1]; have := fit.1; unfold PreNode; omega,
      fun z hz => ⟨hl1 ▸ (each z hz).1, (each z hz).2.1, by simp [(each z hz).2.2.2]⟩⟩ fun z hz s k e d => ?_) ?_
  · obtain ⟨d1, d2, d3, d4⟩ := dk d
    rw [(each z hz).1, d1]
    simp only [List.length_append, n1, n2, n3, n4]
    simp only [hl, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> (obtain ⟨-, rfl⟩ := By.kept.inj e; omega)
  · rintro ⟨x, c5⟩ ⟨i5, w5', x5⟩
    let g : Ys → ℕ → Fp := fun ys => MoulinMajority.keyOf A (S ys) y
    replace i5 := Prog.Is.relane (g := g) i5 hl1 (fun z hz => ⟨(each z hz).2.2.2, (each z hz).2.2.1⟩) fun d v' j hj => by
      obtain ⟨d1, d2, d3, d4⟩ := dk d
      have t1 := mid_getD (P := m.kept) (Q := L2 ++ L3 ++ L4) (K := M.kept) (k := k1.val) e1 hj (by simp only [d1, List.append_assoc]) q1
      have t2 := mid_getD (P := m.kept ++ L1) (Q := L3 ++ L4) (K := M.kept) (k := k2.val) e2 hj (by simp only [d1, List.append_assoc])
        (by rw [List.length_append]; omega)
      have t3 := mid_getD (P := m.kept ++ L1 ++ L2) (Q := L4) (K := M.kept) (k := k3.val) e3 hj d1
        (by simp only [List.length_append]; omega)
      have t4 := mid_getD (P := m.kept ++ L1 ++ L2 ++ L3) (Q := []) (K := M.kept) (k := k4.val) e4 hj (by rw [d1, List.append_nil])
        (by simp only [List.length_append]; omega)
      simp only [hl, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, By.lane, t1, t2, t3, t4,
        (u0.val j hj).2, (u1.val j hj).2, (u2.val j hj).2, (u3.val j hj).2, after, add_comm 1]
      exact (key_eq A (S _) y u hj fun n _ => (hu n).symm).symm
    have ew : wv x = (M.node 2816 g false).1 := by rw [← w5'.1]; simp only [Prog.lanes, Prog.node, hl1]
    exact ⟨_, ⟨i5, (((x1.trans x2).trans x3).trans x4).trans x5, (A4.trans (node_adds A4.fine _ _ _)).mono (by omega)⟩,
      ⟨by rw [ew]; rfl, ew ▸ node_has M 2816 g false, ew ▸ node_ready _ _ _ rfl⟩, by show M.kept.length ≤ _; omega⟩

end Refine.MoulinMajorityFull.Key
