import Refine.SeedEngine.Proof.Relay.Base
import Refine.SeedEngine.Proof.Bundle.Lay
import Refine.SeedEngine.Proof.Bundle.FieldS
import Refine.SeedEngine.Proof.Relay.ShortSums
/-! # The coordinator: weighted sums of bundles -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Relay
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof.Codes
open Common (Bytes)

/-- Each of κ slots holds n points e of E, n' residues f modulo q and n'' residues g modulo p. -/
structure Has (κ m n n' n'' : ℕ) (x : bundle.Slots) (e : ℕ → ℕ → K) (f : ℕ → ℕ → Fq) (g : ℕ → ℕ → Fs) : Prop where
  lengths : x.bits.val.length = κ ∧ x.residues.val.length = κ ∧ x.short.val.length = κ
  bits : ∀ s < κ, (x.bits.val[s]!).val.length = m * ((n + 63) / 64) ∧ ∀ i < n, lane m ((n + 63) / 64) (x.bits.val[s]!).val i = e s i
  residues : ∀ s < κ, (x.residues.val[s]!).val.length = n' ∧ Red (x.residues.val[s]!).val ∧ ∀ i, res (x.residues.val[s]!).val[i]! = f s i
  short : ∀ s < κ, (x.short.val[s]!).val.length = n'' ∧ RedS (x.short.val[s]!).val ∧ ∀ i, resS (x.short.val[s]!).val[i]! = g s i
theorem Has.congr {κ m n n' n'' x e f g e' f' g'} (h : Has κ m n n' n'' x e f g) (h1 : ∀ s < κ, ∀ i < n, e s i = e' s i)
    (h2 : ∀ s < κ, ∀ i, f s i = f' s i) (h3 : ∀ s < κ, ∀ i, g s i = g' s i) : Has κ m n n' n'' x e' f' g' :=
  ⟨h.lengths, fun s hs => ⟨(h.bits s hs).1, fun i hi => ((h.bits s hs).2 i hi).trans (h1 s hs i hi)⟩,
    fun s hs => ⟨(h.residues s hs).1, (h.residues s hs).2.1, fun i => ((h.residues s hs).2.2 i).trans (h2 s hs i)⟩,
    fun s hs => ⟨(h.short s hs).1, (h.short s hs).2.1, fun i => ((h.short s hs).2.2 i).trans (h3 s hs i)⟩⟩
theorem get_set {T : Type} [Inhabited T] (l : List T) {s : ℕ} (h : s < l.length) (a : T) (t : ℕ) : (l.set s a)[t]! = if t = s then a else l[t]! := by
  split
  · subst t; simp [h]
  · rename_i c; simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c)]
theorem index_mut_spec {T : Type} [Inhabited T] (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index_mut_usize v i ⦃ x back => x = v.val[i.val]! ∧ ∀ y, (back y).val = v.val.set i.val y ⦄ := by
  step as ⟨x, back, h1, h2⟩
  exact ⟨by rw [h1, getElem!_pos], fun y => by simp [h2]⟩

theorem slots_spec {P : Plan} (h : Framed P) (j w : Usize) (x : bundle.Slots) (sm : small.Small) (values others : alloc.vec.Vec U32)
    (planes : alloc.vec.Vec U64) {n n' n'' : ℕ} {e f g} (hj : j.val < P.terms.n.val) (hs : IsSmall sm (deg P)) (hw : w.val = (n + 63) / 64)
    (hx : Has P.terms.slots.val (deg P) n n' n'' x e f g) (hv : Red values.val) (lv : values.val.length = n')
    (ho : RedS others.val) (lo : others.val.length = n'')
    (lp : planes.val.length = deg P * w.val) :
    bundle.add_bundle_loop P ⟨0#usize, P.terms.slots⟩ j x P.terms.n P.terms.f P.terms.holders P.terms.long P.terms.slots sm.m sm.low w
      values others planes ⦃ r => Has P.terms.slots.val (deg P) n n' n'' r
        (fun s i => e s i + weight (pointE (deg P)) (slotE P.terms s) (preparers P) j.val * lane (deg P) w.val planes.val i)
        (fun s i => f s i + weight pointQ (slotQ s) (preparers P) j.val * res values.val[i]!)
        (fun s i => g s i + weight pointS (slotS s) (preparers P) j.val * resS others.val[i]!) ⦄ := by
  have n31 := h.n_le
  have k16 := h.slots_bounds
  have big : P.terms.n.val < 2 ^ deg P := by have := (degree_of h.terms).2; unfold deg; omega
  unfold bundle.add_bundle_loop
  refine index_loop _ (fun k r => Has P.terms.slots.val (deg P) n n' n'' r
    (fun s i => e s i + if s < k then weight (pointE (deg P)) (slotE P.terms s) (preparers P) j.val * lane (deg P) w.val planes.val i else 0)
    (fun s i => f s i + if s < k then weight pointQ (slotQ s) (preparers P) j.val * res values.val[i]! else 0)
    (fun s i => g s i + if s < k then weight pointS (slotS s) (preparers P) j.val * resS others.val[i]! else 0)) _ _ _ _ (by simp)
    (by simpa using hx) ?_ ?_
  · rintro s it it' y hs' nx ⟨⟨l1, l2, l3⟩, g1, g2, g3⟩
    obtain ⟨a1, a2⟩ := g1 s.val hs'
    obtain ⟨b1, b2, b3⟩ := g2 s.val hs'
    obtain ⟨d1, d2, d3⟩ := g3 s.val hs'
    simp only [bundle.add_bundle_loop.body, nx, bind_tc_ok, lift, alloc.vec.Vec.deref_mut]
    step with index_mut_spec y.bits s (by omega) as ⟨v, back, ev, hb⟩
    step with slot_spec P.terms s h.terms hs' as ⟨a, ha⟩
    step with lagrange_atE_spec P.terms.n.val sm P.parties.preparers j a hs ha big h.preparers_lt hj (by omega) as ⟨c, hc⟩
    step with add_scaled_spec sm v.slice (alloc.vec.Vec.deref planes) w c hs hc (by show v.val.length = _; rw [ev, a1, hw]) (by simpa using lp)
      as ⟨u, u1, u2⟩
    step with index_mut_spec y.residues s (by omega) as ⟨v1, back1, ev1, hb1⟩
    step with lagrange_atQ_spec P.parties.preparers j s (by omega) (by omega) as ⟨c1, hc1⟩
    step with field_scaled_spec v1.slice (alloc.vec.Vec.deref values) c1 hc1 (by show Red v1.val; rw [ev1]; exact b2) (by simpa using hv)
      (by show (alloc.vec.Vec.deref values).val.length ≤ v1.val.length; rw [ev1, b1, deref_val, lv]) as ⟨z, z1, z2, z3⟩
    step with index_mut_spec y.short s (by omega) as ⟨v2, back2, ev2, hb2⟩
    step with fp.lagrange_at_spec P.parties.preparers j s (by omega) (by omega) as ⟨c2, hc2⟩
    step with field_scaledS_spec v2.slice (alloc.vec.Vec.deref others) c2 hc2 (by show RedS v2.val; rw [ev2]; exact d2) (by simpa using ho)
      (by show (alloc.vec.Vec.deref others).val.length ≤ v2.val.length; rw [ev2, d1, deref_val, lo]) as ⟨z', y1, y2, y3⟩
    refine ⟨_, rfl, ⟨by simp [hb, l1], by simp [hb1, l2], by simp [hb2, l3]⟩, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
    · simp only [hb]
      rw [get_set _ (by omega)]
      split
      · subst t
        refine ⟨by rw [← hw]; exact u1, fun i hi => ?_⟩
        have := u2 i (by omega)
        have e2 := a2 i hi
        rw [← hw, ← ev] at e2
        rw [if_neg (lt_irrefl _), add_zero] at e2
        rw [← hw, if_pos (by omega), ← e2]
        rw [deref_val] at this
        exact this
      · rename_i c
        refine ⟨(g1 t ht).1, fun i hi => ((g1 t ht).2 i hi).trans ?_⟩
        simp [show t < s.val + 1 ↔ t < s.val by omega]
    · simp only [hb1]
      rw [get_set _ (by omega)]
      split
      · subst t
        refine ⟨z1.trans (by show v1.val.length = _; rw [ev1, b1]), z2, fun i => ?_⟩
        have := z3 i
        have e2 := b3 i
        rw [← ev1, if_neg (lt_irrefl _), add_zero] at e2
        rw [if_pos (by omega), ← e2]
        rw [deref_val] at this
        exact this
      · rename_i c
        refine ⟨(g2 t ht).1, (g2 t ht).2.1, fun i => ((g2 t ht).2.2 i).trans ?_⟩
        simp [show t < s.val + 1 ↔ t < s.val by omega]
    · simp only [hb2]
      rw [get_set _ (by omega)]
      split
      · subst t
        refine ⟨y1.trans (by show v2.val.length = _; rw [ev2, d1]), y2, fun i => ?_⟩
        have := y3 i
        have e2 := d3 i
        rw [← ev2, if_neg (lt_irrefl _), add_zero] at e2
        rw [if_pos (by omega), ← e2]
        rw [deref_val] at this
        exact this
      · rename_i c
        refine ⟨(g3 t ht).1, (g3 t ht).2.1, fun i => ((g3 t ht).2.2 i).trans ?_⟩
        simp [show t < s.val + 1 ↔ t < s.val by omega]
  · rintro it it' y nx k
    simp only [bundle.add_bundle_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨y, rfl, k.congr (fun s hs i _ => by rw [if_pos hs]) (fun s hs i => by rw [if_pos hs]) fun s hs i => by rw [if_pos hs]⟩

theorem planePoint_take {m n i : ℕ} (h8 : 8 ∣ n) (hi : i < n) (b : Bytes) : planePoint m n (b.take (m * n / 8)) i = planePoint m n b i := by
  refine Finset.sum_congr rfl fun c hc => ?_
  have : (c + 1) * n ≤ m * n := Nat.mul_le_mul_right _ (Finset.mem_range.1 hc)
  have d : 8 ∣ m * n := h8.mul_left m
  rw [Nat.add_mul, one_mul] at this
  have e : ∀ k : ℕ, 256 ^ k = 2 ^ (8 * k) := fun k => by rw [pow_mul]; norm_num
  rw [Take.number_take, e, Nat.testBit_mod_two_pow, decide_eq_true (by omega), Bool.true_and]

/-- The bundles of residues in a message are well formed. -/
def Formed (P : Plan) (r : ℕ) (b : Bytes) : Prop := (residuePoints P r b).isSome ∧ (shortPoints P r b).isSome
variable (W : Words64) {P : Plan} (h : Framed P) {r : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ rounds P) (sizes : Array Usize 3#usize)
  (hz : nats sizes.val = [bundle P r .Bit, bundle P r .Residue, bundle P r .Short])
include W h h1 h2 hz
theorem add_bundle_spec (j : Usize) (b : Slice U8) (x : bundle.Slots) {e f g} (hj : j.val < P.terms.n.val) (hb : bundled P r ≤ b.val.length)
    (hx : Has P.terms.slots.val (deg P) (bundle P r .Bit) (bundle P r .Residue) (bundle P r .Short) x e f g) :
    bundle.add_bundle P j b sizes x ⦃ out y => (out = .Err .Malformed ∧ ¬ Formed P r (bytes b.val)) ∨
      (out = .Ok () ∧ Formed P r (bytes b.val) ∧ Has P.terms.slots.val (deg P) (bundle P r .Bit) (bundle P r .Residue) (bundle P r .Short) y
        (fun s i => e s i + weight (pointE (deg P)) (slotE P.terms s) (preparers P) j.val * planePoint (deg P) (bundle P r .Bit) (bytes b.val) i)
        (fun s i => f s i + weight pointQ (slotQ s) (preparers P) j.val * (((residuePoints P r (bytes b.val)).getD [])[i]! : ℕ))
        (fun s i => g s i + weight pointS (slotS s) (preparers P) j.val * (((shortPoints P r (bytes b.val)).getD [])[i]! : ℕ))) ⦄ := by
  have M := umax W
  have C := cap_eq
  have c1 := h.bundle_lt h1 h2 .Bit
  have c2 := h.bundle_lt h1 h2 .Residue
  have c6 := h.bundle_lt h1 h2 .Short
  have c7 : ringBytes .Short (bundle P r .Short) = (bundle P r .Short * 10 + 7) / 8 := rfl
  have d8 := h.deg_bounds.2
  have c3 : deg P * bundle P r .Bit ≤ 8 * bundle P r .Bit := Nat.mul_le_mul_right _ d8
  have c4 : deg P * ((bundle P r .Bit + 63) / 64) ≤ 8 * ((bundle P r .Bit + 63) / 64) := Nat.mul_le_mul_right _ d8
  have c5 := plainBytes_le (ring := .Residue) (.inr (.inl rfl)) (bundle P r .Residue)
  have at' (i : Usize) (hi : i.val < 3) : Array.index_usize sizes i ⦃ y => y.val = [bundle P r .Bit, bundle P r .Residue, bundle P r .Short][i.val]! ⦄ :=
    spec_mono (Residue.at_spec sizes i hi) fun _ e => by rw [e, ← hz, Residue.nats_get]
  unfold bundled bundledFirst at hb
  unfold bundle.add_bundle
  step with small_spec P.terms h.terms as ⟨sm, hs⟩
  have hm : sm.m.val = deg P := hs.2.1
  step with at' 0#usize (by simp) as ⟨i, e0⟩
  have e0 : i.val = bundle P r .Bit := e0
  have : sm.m.val * i.val = deg P * bundle P r .Bit := by rw [hm, e0]
  step as ⟨i1, f1⟩
  step as ⟨first, ef⟩
  have ef : first.val = deg P * bundle P r .Bit / 8 := by omega
  step with at' 0#usize (by simp) as ⟨i2, e2⟩
  have e2 : i2.val = bundle P r .Bit := e2
  step as ⟨w, hw⟩
  have hw : w.val = (bundle P r .Bit + 63) / 64 := by rw [hw, e2]; rfl
  step with at' 1#usize (by simp) as ⟨i3, e3⟩
  have e3 : i3.val = bundle P r .Residue := e3
  step with ringBytes_spec W .Residue i3 okQ (by omega) as ⟨i4, e4⟩
  rw [e3] at e4
  step as ⟨second, es⟩
  step as ⟨s, s1, s2⟩
  step with at' 1#usize (by simp) as ⟨i5, e5⟩
  have e5 : i5.val = bundle P r .Residue := e5
  step with take_residues_spec W s i5 (by omega) as ⟨o, ho⟩
  have er : unpackQ i5.val (bytes s.val) = residuePoints P r (bytes b.val) := by
    rw [s1, List.slice, bytes_take, bytes_drop, e5, es, Nat.add_sub_cancel_left, ef, e4]; rfl
  rw [er] at ho
  rcases Take.cases ho with ⟨rfl, e'⟩ | ⟨v, l, rfl, e', hv⟩
  · simp only [branch_err, bind_tc_ok, passed_on]
    exact (spec_ok _).2 (.inl ⟨rfl, fun c => by simp [Formed, e'] at c⟩)
  simp only [branch_ok, bind_tc_ok]
  have hv : nats v.val = l := hv
  obtain ⟨-, q1, q2, -⟩ := unpackQ_some (er.trans e')
  step with at' 2#usize (by simp) as ⟨i6, e6⟩
  have e6 : i6.val = bundle P r .Short := e6
  step with ringBytes_spec W .Short i6 okS (by omega) as ⟨i7, e7⟩
  rw [e6] at e7
  step as ⟨i8, e8⟩
  step as ⟨t, t1, t2⟩
  step with at' 2#usize (by simp) as ⟨i9, e9⟩
  have e9 : i9.val = bundle P r .Short := e9
  step with fp.take_spec W t i9 (by omega) as ⟨o', ho'⟩
  have et : unpackS i9.val (bytes t.val) = shortPoints P r (bytes b.val) := by
    rw [t1, List.slice, bytes_take, bytes_drop, e9, e8, Nat.add_sub_cancel_left, es, ef, e4, e7]; rfl
  rw [et] at ho'
  rcases Take.cases ho' with ⟨rfl, f'⟩ | ⟨others, l', rfl, f', hv'⟩
  · simp only [branch_err, bind_tc_ok, passed_on]
    exact (spec_ok _).2 (.inl ⟨rfl, fun c => by simp [Formed, f'] at c⟩)
  have hv' : nats others.val = l' := hv'
  obtain ⟨p1, p2⟩ := unpackS_facts (et.trans f')
  simp only [branch_ok, bind_tc_ok]
  have : sm.m.val * w.val = deg P * ((bundle P r .Bit + 63) / 64) := by rw [hm, hw]
  step as ⟨i10, e10⟩
  step with fromElem_spec core.clone.CloneU64 0#u64 rfl i10 as ⟨planes, hp⟩
  step as ⟨u, u1, u2⟩
  step with at' 0#usize (by simp) as ⟨i11, e11⟩
  have e11 : i11.val = bundle P r .Bit := e11
  simp only [lift, alloc.vec.Vec.deref_mut, bind_tc_ok]
  step with readPlanes_spec (m := deg P) W u i11 planes.slice (e11 ▸ Framed.eight_dvd) d8 (by omega)
    (by have : u.val.length = first.val := u2
        rw [e11]; omega) (by show planes.val.length = _; rw [hp, e11]; simp; omega) as ⟨z, z1, z2⟩
  rw [e11, ← hw] at z1 z2
  step with slots_spec h j w x sm v others ⟨z⟩ hj hs hw hx (fun y hy => q2 _ (hv ▸ List.mem_map_of_mem hy))
    (by rw [← nats_length, hv, q1, e5]) (redS_nats.2 (hv' ▸ p2)) (by rw [← nats_length, hv', p1, e9]) z1 as ⟨y, hy⟩
  refine .inr ⟨by simp [Formed, e', f'], hy.congr (fun s _ i hi => ?_) (fun s _ i => ?_) fun s _ i => ?_⟩
  · have := z2 i (by omega)
    rw [if_pos hi] at this
    rw [vec_mk_val, this, u1, ← planePoint_take Framed.eight_dvd hi (bytes b.val), ← ef, ← bytes_take]
    rfl
  · rw [e', Option.getD_some, ← hv, Residue.nats_get, res]
  · rw [f', Option.getD_some, ← hv', Residue.nats_get, resS]

theorem add_bundles_spec (m : Messages) (x : bundle.Slots) (hm : m.val.length ≤ P.terms.n.val) (hb : ∀ b ∈ m.val, bundled P r ≤ b.val.length)
    (hx : Has P.terms.slots.val (deg P) (bundle P r .Bit) (bundle P r .Residue) (bundle P r .Short) x (fun _ _ => 0) (fun _ _ => 0) fun _ _ => 0) :
    bundle.add_bundles P m sizes x ⦃ out y => (out = .Err .Malformed ∧ ¬ ∀ b ∈ owned m.val, Formed P r b) ∨
      (out = .Ok () ∧ (∀ b ∈ owned m.val, Formed P r b) ∧
        Has P.terms.slots.val (deg P) (bundle P r .Bit) (bundle P r .Residue) (bundle P r .Short) y
        (fun s i => ∑ j ∈ Finset.range m.val.length,
          weight (pointE (deg P)) (slotE P.terms s) (preparers P) j * planePoint (deg P) (bundle P r .Bit) (owned m.val)[j]! i)
        (fun s i => ∑ j ∈ Finset.range m.val.length,
          weight pointQ (slotQ s) (preparers P) j * (((residuePoints P r (owned m.val)[j]!).getD [])[i]! : ℕ))
        (fun s i => ∑ j ∈ Finset.range m.val.length,
          weight pointS (slotS s) (preparers P) j * (((shortPoints P r (owned m.val)[j]!).getD [])[i]! : ℕ))) ⦄ := by
  unfold bundle.add_bundles bundle.add_bundles_loop
  refine span_loop stepsSize _ (fun k y => (∀ j < k, Formed P r (owned m.val)[j]!) ∧
    Has P.terms.slots.val (deg P) (bundle P r .Bit) (bundle P r .Residue) (bundle P r .Short) y
      (fun s i => ∑ j ∈ Finset.range k,
        weight (pointE (deg P)) (slotE P.terms s) (preparers P) j * planePoint (deg P) (bundle P r .Bit) (owned m.val)[j]! i)
      (fun s i => ∑ j ∈ Finset.range k,
        weight pointQ (slotQ s) (preparers P) j * (((residuePoints P r (owned m.val)[j]!).getD [])[i]! : ℕ))
      (fun s i => ∑ j ∈ Finset.range k,
        weight pointS (slotS s) (preparers P) j * (((shortPoints P r (owned m.val)[j]!).getD [])[i]! : ℕ))) _ _ _ _
    ⟨by simp, by simpa using hx⟩ ?_ ?_
  · rintro j it it' y - hj nx ⟨g1, g2⟩
    have hj : j.val < m.val.length := by simpa using hj
    simp only [bundle.add_bundles_loop.body, nx, bind_tc_ok]
    step as ⟨v, hv⟩
    have ev : bytes (alloc.vec.Vec.deref v).val = (owned m.val)[j.val]! := by rw [owned_at hj, hv, deref_val]
    step with add_bundle_spec W h h1 h2 sizes hz j (alloc.vec.Vec.deref v) y (by omega)
      (by rw [deref_val, hv]; exact hb _ (List.getElem_mem hj)) g2 as ⟨o, z, ho⟩
    rw [ev] at ho
    rcases ho with ⟨rfl, e⟩ | ⟨rfl, e, g⟩
    · simp only [branch_err, bind_tc_ok, passed_on]
      refine (spec_ok _).2 (.inr ⟨_, rfl, .inl ⟨rfl, fun c => ?_⟩⟩)
      exact e (c (owned m.val)[j.val]! (by rw [getElem!_pos _ _ (by simpa using hj)]; exact List.getElem_mem _))
    · simp only [branch_ok, bind_tc_ok]
      refine (spec_ok _).2 (.inl ⟨_, rfl, fun i hi => ?_, by simpa only [Finset.sum_range_succ] using g⟩)
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with c | rfl
      exacts [g1 i c, e]
  · rintro it it' y nx ⟨g1, g2⟩
    simp only [bundle.add_bundles_loop.body, nx, bind_tc_ok]
    rw [show max (0#usize).val m.len.val = m.val.length by simp] at g1 g2
    refine (spec_ok _).2 ⟨_, rfl, .inr ⟨rfl, fun b hb => ?_, g2⟩⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
    have := g1 i (by simpa using hi)
    rwa [getElem!_pos (owned m.val) i hi] at this

end Refine.SeedEngine.Batch.Proof.Relay
