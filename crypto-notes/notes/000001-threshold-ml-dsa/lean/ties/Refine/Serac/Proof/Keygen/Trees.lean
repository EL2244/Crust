import Refine.Serac.Proof.Keygen.Grid
/-! # The calls on trees -/
noncomputable section
namespace Refine.Serac.Proof.Keygen
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Refine.SeedEngine.Proof Classical
open seed_engine (Abort run.Run store.Data keys.Keys)
open seed_engine.program (Wire Public)
open Refine.Serac.Keygen Turn
open serac.keygen (compare.Nodes compare.Tree)

/-- The code holds the nodes x. -/
def IsNodes (n : compare.Nodes) (x : Nodes) : Prop :=
  n.count.val = x.length ∧ HoldsP n.below.val.val (x.flatten.map (·.1)) ∧ HoldsP n.equal.val.val (x.flatten.map (·.2))
theorem zmut {Z : Type} (i : zeroize.Zeroize Z) (x : zeroize.Zeroizing Z) :
    zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut i x = ok (x.val, fun y => ⟨y⟩) := rfl
theorem zread {Z : Type} (i : zeroize.Zeroize Z) (x : zeroize.Zeroizing Z) : zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref i x = ok x.val := rfl
theorem znew {Z : Type} (i : zeroize.Zeroize Z) (x : Z) : zeroize.Zeroizing.new i x = ok ⟨x⟩ := rfl
theorem slice_at {T : Type} (s : Slice T) (i : Usize) (h : i.val < s.val.length) : Slice.index_usize s i = ok s.val[i.val] := by
  obtain ⟨v, e, hv⟩ := spec_imp_exists (show Slice.index_usize s i ⦃ v => v = s.val[i.val] ⦄ by step*)
  rw [e, hv]
theorem vec_at {T : Type} (s : alloc.vec.Vec T) (i : Usize) (h : i.val < s.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) s i = ok s.val[i.val] := cell_eq (List.getElem?_eq_getElem h)
theorem vec_at' {T : Type} [Inhabited T] (s : alloc.vec.Vec T) (i : Usize) {k : ℕ} (e : i.val = k) (h : k < s.val.length) :
    s.index_usize i = ok s.val[k]! := by
  subst e
  obtain ⟨v, e, hv⟩ := spec_imp_exists (show s.index_usize i ⦃ v => v = s.val[i.val] ⦄ by step*)
  rw [e, hv, getElem!_pos s.val _ h]
theorem arr_at {T : Type} [Inhabited T] {n : Usize} (b : Array T n) (i : Usize) (k : ℕ) (e : i.val = k) (hi : k < n.val) :
    Array.index_usize b i = ok b.val[k]! := by
  subst e
  obtain ⟨v, e, hv⟩ := spec_imp_exists (show Array.index_usize b i ⦃ v => v = b.val[i.val]'(by rw [b.property]; exact hi) ⦄ by step*)
  rw [e, hv, getElem!_pos b.val _ (by rw [b.property]; exact hi)]
theorem zeros_spec (n : Usize) : alloc.vec.from_elem core.clone.CloneU64 0#u64 n ⦃ v => v.val = List.replicate n.val 0#u64 ⦄ :=
  spec_mono (alloc.vec.from_elem_spec _ _ n rfl) fun _ h => h.1
theorem zero_get (n i : ℕ) : (List.replicate n 0#u64)[i]! = 0#u64 := by
  by_cases c : i < n
  · rw [getElem!_pos _ i (by simpa using c)]; simp
  · rw [getElem!_neg _ i (by simpa using c)]; rfl
theorem slice_get {α : Type} [Inhabited α] {l s : List α} {a : ℕ} (h : a + s.length ≤ l.length) :
    (l.setSlice! a s).length = l.length ∧ ∀ j, (l.setSlice! a s)[j]! = if a ≤ j ∧ j < a + s.length then s[j - a]! else l[j]! := by
  have m : min s.length (l.length - a) = s.length := by omega
  refine ⟨by simp, fun j => ?_⟩
  simp only [List.setSlice!, m, List.take_length, List.getElem!_eq_getElem?_getD]
  by_cases c : j < a
  · rw [if_neg (by omega), List.append_assoc, List.getElem?_append_left (by simp; omega), List.getElem?_take_of_lt c]
  · by_cases d : j < a + s.length
    · rw [if_pos (by omega), List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp; omega)]
      congr 2; simp; omega
    · rw [if_neg (by omega), List.getElem?_append_right (by simp; omega), List.getElem?_drop]
      congr 2; simp; omega
theorem cut_get {α : Type} [Inhabited α] (l : List α) {a b j : ℕ} (h : j < b - a) : (l.slice a b)[j]! = l[a + j]! := by
  simp [List.slice, List.getElem!_eq_getElem?_getD, h]

theorem leaves_spec (bits bounds : Slice U64) {x : List Fp} {n : ℕ} (hx : HoldsP bits.val x) (h0 : 0 < bounds.val.length)
    (h : bits.val.length = bounds.val.length * n) (hn : n ≤ 64) :
    compare.Nodes.leaves bits bounds ⦃ r => IsNodes r (leaves x (nats bounds.val)) ⦄ := by
  have lx := hx.length
  obtain ⟨w, g⟩ := leaves_facts (bits := x) (bounds := nats bounds.val) (n := n) (by simpa using h0) (by simpa [← lx] using h)
  have lf : (leaves x (nats bounds.val)).flatten.length = x.length := by rw [(flat_get w.2).1, w.1, ← lx, h, nats_length]
  unfold compare.Nodes.leaves
  step as ⟨wd, hw⟩
  have hw : wd.val = n := by rw [hw]; simp [h, Nat.mul_div_cancel_left _ h0]
  refine spec_bind (zeros_spec _) fun v hv => ?_
  rw [znew, bind_tc_ok]
  refine spec_bind (to_vec' _ (fun _ => rfl) _) fun v1 hv1 => ?_
  rw [znew, bind_tc_ok]
  refine spec_bind (Pₘ := fun r => HoldsP r.1.val.val ((leaves x (nats bounds.val)).flatten.map (·.1)) ∧
    HoldsP r.2.val.val ((leaves x (nats bounds.val)).flatten.map (·.2))) ?_ fun ⟨a, b⟩ hab => (spec_ok _).2 ⟨by simp [w.1], hab⟩
  unfold compare.Nodes.leaves_loop
  refine index_loop _ (fun k (s : zeroize.Zeroizing (alloc.vec.Vec U64) × zeroize.Zeroizing (alloc.vec.Vec U64)) =>
    s.1.val.val.length = x.length ∧ s.2.val.val.length = x.length ∧ ∀ i < x.length,
      IsP s.1.val.val[i]! (if i < k then (leaves x (nats bounds.val)).flatten[i]!.1 else 0) ∧
      IsP s.2.val.val[i]! (if i < k then (leaves x (nats bounds.val)).flatten[i]!.2 else x[i]!)) _ _ _ _ (by simp)
    ⟨by simp [hv, lx], by simp [hv1, lx], fun i _ => ⟨by rw [hv, zero_get]; simpa using isP_zero, by rw [hv1]; simpa using hx.get i⟩⟩ ?_ ?_
  · rintro i it it' ⟨a, b⟩ hi e ⟨I1, I2, I3⟩
    have hi : i.val < bits.val.length := by simpa using hi
    obtain ⟨d1, d2, d3⟩ := div_lt_of (h ▸ hi)
    dsimp only at I1 I2 I3
    simp only [compare.Nodes.leaves_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, zmut]
    step as ⟨i1, h1⟩
    rw [hw] at h1
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    rw [hw] at h3
    step as ⟨i4, h4⟩
    step as ⟨i5, h5⟩
    have bit : i5 = 1#u64 ↔ (nats bounds.val)[i.val / n]!.testBit (i.val % n) := by
      have : (nats bounds.val)[i.val / n]! = i2.val := by rw [nats, map_get _ d1, getElem!_pos bounds.val _ d1, h2]; simp [h1]
      rw [this, UScalar.eq_equiv, h5, UScalar.val_and, h4, h3, Nat.testBit]
      simp [Nat.and_one_is_mod, Nat.one_and_eq_mod_two]
    have gi := g i.val (lx ▸ hi)
    split <;> rename_i c <;> step as ⟨i6, h6⟩ <;> refine spec_bind (subP' isP_one (h6 ▸ hx.at hi)) fun i7 h7 => ?_ <;>
      step as ⟨_, back, _, hb⟩ <;> refine ⟨_, rfl, by simp [hb, I1], by simp [hb, I2], fun j hj => ?_⟩ <;> dsimp only <;>
      rw [hb, alloc.vec.Vec.set_val_eq, get_set _ _ _ _ (by omega)] <;> have J := I3 j hj <;> by_cases d : j = i.val
    · subst d; rw [bit.1 c] at gi; simpa [gi, leaf] using And.intro h7 J.2
    · simpa [d, show j < i.val + 1 ↔ j < i.val by omega] using J
    · subst d; rw [Bool.eq_false_iff.2 (mt bit.2 c)] at gi; simpa [gi, leaf] using And.intro J.1 h7
    · simpa [d, show j < i.val + 1 ↔ j < i.val by omega] using J
  · rintro it it' ⟨a, b⟩ e ⟨I1, I2, I3⟩
    simp only [compare.Nodes.leaves_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, holdsP_of (by rw [List.length_map, lf]; exact I1) fun i hi => ?_, holdsP_of (by rw [List.length_map, lf]; exact I2) fun i hi => ?_⟩ <;>
      rw [List.length_map] at hi <;> rw [map_get _ hi] <;> have := I3 i (lf ▸ hi) <;>
      rw [if_pos (by simpa [lx, ← lf] using hi), if_pos (by simpa [lx, ← lf] using hi)] at this
    · exact this.1
    · exact this.2

variable {n : compare.Nodes} {x : Nodes} {a w : ℕ}
theorem IsNodes.sizes (h : IsNodes n x) (u : Wide x a w) : n.count.val = a ∧ n.below.val.val.length = a * w ∧ n.equal.val.val.length = a * w ∧
    ∀ i (_ : i < n.below.val.val.length) (_ : i < n.equal.val.val.length),
      IsP n.below.val.val[i] x.flatten[i]!.1 ∧ IsP n.equal.val.val[i] x.flatten[i]!.2 := by
  have l := (flat_get u.2).1
  have l1 := h.2.1.length
  have l2 := h.2.2.length
  rw [List.length_map] at l1 l2
  refine ⟨h.1.trans u.1, by rw [l1, l, u.1], by rw [l2, l, u.1], fun i h1 h2 => ⟨?_, ?_⟩⟩
  · have := h.2.1.at h1; rwa [map_get _ (l1 ▸ h1)] at this
  · have := h.2.2.at h2; rwa [map_get _ (l2 ▸ h2)] at this
theorem two_get {α : Type} [Inhabited α] {l l' : List α} {m : ℕ} (h : l.length = m) (i : ℕ) : (l ++ l')[i]! = if i < m then l[i]! else l'[i - m]! := by
  subst h
  simp only [List.getElem!_eq_getElem?_getD]
  split
  · rw [List.getElem?_append_left ‹_›]
  · rw [List.getElem?_append_right (by omega)]

theorem pairs_spec (h : IsNodes n x) (u : Wide x a w) (h0 : 0 < a) (ha : a ≤ 16) (hw : w ≤ 64) : compare.Nodes.pairs n ⦃ l r t =>
    HoldsP l.val ((couples x).map (·.2.2) ++ (couples x).map (·.2.2)) ∧ HoldsP r.val ((couples x).map (·.1.1) ++ (couples x).map (·.1.2)) ∧
      HoldsP t.val ((couples x).map (·.2.1) ++ (couples x).map fun _ => 0) ⦄ := by
  obtain ⟨s1, s2, s3, s4⟩ := h.sizes u
  obtain ⟨c1, c2⟩ := couples_facts u
  have big := @usize_big
  have hb : a * (w / 2) ≤ 512 := by have : w / 2 ≤ 32 := by omega
                                    nlinarith
  have hb' : a * w ≤ 1024 := by nlinarith
  unfold compare.Nodes.pairs
  simp only [zread, bind_tc_ok]
  step as ⟨wd, e1⟩
  have e1 : wd.val = w := by rw [e1]; simp [s2, s1, Nat.mul_div_cancel_left _ h0]
  step as ⟨i2, e2⟩
  have e2 : i2.val = w := by rw [e2]; simp [s2, s1, Nat.mul_div_cancel_left _ h0]
  step as ⟨i3, e3⟩
  have : n.count.val * i3.val ≤ 512 := by rw [s1, e3, e2]; exact hb
  step as ⟨m, em⟩
  rw [s1, e3, e2] at em
  step as ⟨i4, e4⟩
  refine spec_bind (zeros_spec _) fun v1 z1 => ?_
  step as ⟨i5, e5⟩
  refine spec_bind (zeros_spec _) fun v2 z2 => ?_
  step as ⟨i6, e6⟩
  refine spec_bind (zeros_spec _) fun v3 z3 => ?_
  unfold compare.Nodes.pairs_loop
  refine index_loop _ (fun k (s : alloc.vec.Vec U64 × alloc.vec.Vec U64 × alloc.vec.Vec U64) =>
    s.1.val.length = 2 * m.val ∧ s.2.1.val.length = 2 * m.val ∧ s.2.2.val.length = 2 * m.val ∧ (∀ i < k,
      IsP s.1.val[i]! (couples x)[i]!.2.2 ∧ IsP s.1.val[m.val + i]! (couples x)[i]!.2.2 ∧ IsP s.2.1.val[i]! (couples x)[i]!.1.1 ∧
      IsP s.2.1.val[m.val + i]! (couples x)[i]!.1.2 ∧ IsP s.2.2.val[i]! (couples x)[i]!.2.1) ∧ ∀ i, m.val ≤ i → s.2.2.val[i]! = 0#u64)
    _ _ _ _ (by simp) ⟨by simp [z1, e4], by simp [z2, e5], by simp [z3, e6], by simp, fun i _ => by rw [z3, zero_get]⟩ ?_ ?_
  · rintro i it it' ⟨l, r, t⟩ hi e ⟨I1, I2, I3, I4, I5⟩
    obtain ⟨d1, d2, d3⟩ := div_lt_of (em ▸ hi)
    have p := place_lt (w := w) (j := 2 * (i.val % (w / 2)) + 1) d1 (by omega)
    dsimp only at I1 I2 I3 I4 I5
    simp only [compare.Nodes.pairs_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, zread]
    step as ⟨j1, f1⟩
    rw [e1] at f1
    step as ⟨j2, f2⟩
    rw [f1] at f2
    have : j2.val * wd.val ≤ 1024 := by rw [f2, e1]; omega
    step as ⟨j3, f3⟩
    step as ⟨j4, f4⟩
    rw [e1] at f4
    step as ⟨j5, f5⟩
    rw [f4] at f5
    rw [f2, e1] at f3
    step as ⟨j6, f6⟩
    step as ⟨low, fl⟩
    rw [f3, f6, f5] at fl
    have ci := c2 i.val (em ▸ hi)
    rw [← fl] at ci
    have q0 := s4 low.val (by omega) (by omega)
    have q1 := s4 (low.val + 1) (by omega) (by omega)
    step as ⟨j7, f7⟩
    step as ⟨y8, g8⟩
    step as ⟨y9, g9⟩
    step as ⟨j10, f10⟩
    step as ⟨y11, g11⟩
    step as ⟨_, b0, _, k0⟩
    step as ⟨_, b1, _, k1⟩
    step as ⟨_, b2, _, k2⟩
    step as ⟨j12, f12⟩
    step as ⟨y13, g13⟩
    step as ⟨y14, g14⟩
    step as ⟨j15, f15⟩
    subst k0 k1 k2
    step as ⟨_, b3, _, k3⟩
    step as ⟨j16, f16⟩
    step as ⟨_, b4, _, k4⟩
    subst k3 k4
    simp only [f7] at g8; simp only [f10] at g11; simp only [f12] at g13
    rw [← g8] at g13
    rw [← g9, ← g14] at q0; rw [← g11, ← g8] at q1
    refine ⟨_, rfl, by simp [I1], by simp [I2], by simp [I3], fun j hj => ?_, fun j hj => ?_⟩ <;> simp only [alloc.vec.Vec.set_val_eq]
    · have L (y z : U64) (j : ℕ) := get_set (l.val.set i.val y) (m.val + i.val) j z (by simp; omega)
      have R (y z : U64) (j : ℕ) := get_set (r.val.set i.val y) (m.val + i.val) j z (by simp; omega)
      simp only [f15, f16, L, R, get_set l.val _ _ _ (show i.val < _ by omega), get_set r.val _ _ _ (show i.val < _ by omega),
        get_set t.val _ _ _ (show i.val < _ by omega)]
      by_cases d : j = i.val
      · subst d
        simp only [if_true, if_neg (show ¬ i.val = m.val + i.val by omega), ci, g13]
        exact ⟨q1.2, q1.2, q0.1, q0.2, q1.1⟩
      · simp only [if_neg d, if_neg (show ¬ j = m.val + i.val by omega), if_neg (show ¬ m.val + j = m.val + i.val by omega),
          if_neg (show ¬ m.val + j = i.val by omega)]
        exact I4 j (by omega)
    · rw [get_set t.val _ _ _ (show i.val < _ by omega), if_neg (by omega), I5 j hj]
  · rintro it it' ⟨l, r, t⟩ e ⟨I1, I2, I3, I4, I5⟩
    simp only [compare.Nodes.pairs_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    rw [← em] at c1
    dsimp only at I1 I2 I3 I4 I5
    refine ⟨_, rfl, holdsP_of (by simp [c1]; omega) fun i hi => ?_, holdsP_of (by simp [c1]; omega) fun i hi => ?_,
      holdsP_of (by simp [c1]; omega) fun i hi => ?_⟩ <;> simp only [List.length_append, List.length_map, c1] at hi <;>
      rw [two_get (m := m.val) (by simp [c1])] <;> split <;> rw [map_get _ (by omega)]
    · exact (I4 i ‹_›).1
    · have := (I4 (i - m.val) (by omega)).2.1; rwa [show m.val + (i - m.val) = i by omega] at this
    · exact (I4 i ‹_›).2.2.1
    · have := (I4 (i - m.val) (by omega)).2.2.2.1; rwa [show m.val + (i - m.val) = i by omega] at this
    · exact (I4 i ‹_›).2.2.2.2
    · rw [I5 i (by omega)]; exact isP_zero

end Refine.Serac.Proof.Keygen
