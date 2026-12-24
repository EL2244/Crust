import Refine.GlazeSamples.Proof.Tags.Base
/-! # The sums of a column test -/
noncomputable section
namespace Refine.GlazeSamples.Tags
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_lasting_samples Classical Finset
set_option maxRecDepth 4000
set_option exponentiation.threshold 400

theorem All.forall₂ {α β : Type} {R : α → β → Prop} {l : List α} {n : ℕ} {f : ℕ → β} (h : All l n fun i a => R a (f i)) :
    List.Forall₂ R l ((List.range n).map f) :=
  List.forall₂_iff_get.2 ⟨by simp [h.1], fun i h1 h2 => by simpa using h.2 i h1⟩
theorem sec_push {T : Type} (i : zeroize.DefaultIsZeroes T) (v : alloc.vec.Vec T) (a : T) (h : v.val.length < Usize.max) :
    moulin_core.secret.SecretVec.push i v a ⦃ r => r.val = v.val ++ [a] ⦄ := by
  unfold moulin_core.secret.SecretVec.push
  rw [show moulin_core.secret.SecretVec.room i v 1#usize = ok v from rfl, bind_tc_ok]
  exact spec_bind (alloc.vec.Vec.push_spec v a h) fun r hr => (spec_ok _).2 hr
variable {M : Type} {I : wide.Modulus M} {k : Kind} {Is : M → ZMod k.p → Prop} (L : Modulus.Laws I k Is)
include L

theorem column_sums {t n f m w} (l : Slice (alloc.vec.Vec M)) (hn : n ≤ 2 ^ 20) (hm : m ≤ 2 ^ 16) (ht : IsTable Is t n f) (hl : Lanes Is l.val m n w)
    (c : Usize) (hc : c.val < 20) (o : alloc.vec.Vec M) (ho : All o.val (c.val * m) fun i a => Is a (laneSum n (w (i % m)) f (i / m))) :
    samples.Table.sums_loop0_loop0 I ⟨0#usize, l.len⟩ t l o c ⦃ r => r.1 = t ∧ All r.2.val ((c.val + 1) * m) fun i a => Is a (laneSum n (w (i % m)) f (i / m)) ⦄ := by
  have ll : l.val.length = m := hl.1
  have := room
  have tc := ht.1
  have td : t.data.val.length = 20 * n := ht.2.1
  have b1 : c.val * n ≤ 20 * n := Nat.mul_le_mul_right _ (by omega)
  have b2 : (c.val + 1) * n ≤ 20 * n := Nat.mul_le_mul_right _ (by omega)
  have b3 : (c.val + 1) * n = c.val * n + n := Nat.succ_mul ..
  have b4 : c.val * m ≤ 20 * m := Nat.mul_le_mul_right _ (by omega)
  unfold samples.Table.sums_loop0_loop0
  refine index_loop _ (fun j (o : alloc.vec.Vec M) => All o.val (c.val * m + j) fun i a => Is a (laneSum n (w (i % m)) f (i / m))) _ _ _ _ (by simp) (by simpa using ho) ?_ ?_
  · intro j it it' o hj en ho
    have hj : j.val < m := by simpa [ll] using hj
    have lo := ho.1
    unfold samples.Table.sums_loop0_loop0.body
    simp only [en, bind_tc_ok, sec_deref]
    step as ⟨v, ev⟩
    have hv : Holds Is v.val n (w j.val) := ev ▸ hl.2 _ _
    refine spec_bind (Usize.mul_spec (by rw [tc]; omega)) fun i hi => spec_bind (Usize.add_spec (by simp; omega)) fun i1 h1 =>
      spec_bind (Usize.mul_spec (by rw [tc, h1]; simp; omega)) fun i2 h2 => ?_
    have hi : i.val = c.val * n := by rw [hi, tc]
    have h2 : i2.val = c.val * n + n := by rw [h2, h1, tc, ← b3]; rfl
    unfold alloc.vec.Vec.index
    refine spec_bind (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec ⟨i, i2⟩ t.data.slice (by show i.val ≤ i2.val; omega) (by show i2.val ≤ t.data.val.length; omega)) fun s ⟨s1, s2⟩ => ?_
    have hs : All s.val n fun v a => Is a (f (c.val * n + v)) := by
      have := All.slice (P := fun i a => Is a (f i)) ht.2 (a := i.val) (b := i2.val) (by omega)
      rw [s1]; rw [show i2.val - i.val = n by omega, hi] at this; rw [hi]; exact this
    have lv : v.val.length = n := hv.1
    have dv : v.deref.val = v.val := by simp [alloc.vec.Vec.deref]
    have lv : v.deref.length = n := by show v.deref.val.length = n; rw [dv, lv]
    refine spec_bind (L.dot v.deref s (All.forall₂ (n := n) (f := w j.val) (by rw [dv]; exact hv)) (All.forall₂ hs) (by rw [lv]; exact hs.1.symm) (by omega)) fun z hz => ?_
    refine spec_bind (sec_push _ o z (by omega)) fun o' e => ?_
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [e, ← Nat.add_assoc]
    refine ho.push ?_
    rw [(cell_div_mod hj).1, (cell_div_mod hj).2]
    convert hz using 1
    rw [lv, laneSum]
    exact sum_congr rfl fun x hx => by simp [List.getD_eq_getElem?_getD, mem_range.1 hx]
  · intro it it' o en ho
    unfold samples.Table.sums_loop0_loop0.body
    simp only [en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, by rw [Nat.succ_mul]; simpa [ll] using ho⟩
theorem sums_spec : ∀ {t n f m w} (l : Slice (alloc.vec.Vec M)), n ≤ 2 ^ 20 → m ≤ 2 ^ 16 → IsTable Is t n f → Lanes Is l.val m n w →
    samples.Table.sums I t l ⦃ r => Holds Is r.val (20 * m) fun i => laneSum n (w (i % m)) f (i / m) ⦄ := by
  intro t n f m w l hn hm ht hl
  have ll : l.val.length = m := hl.1
  have := room
  unfold samples.Table.sums
  rw [columns_eq]
  refine spec_bind (Usize.mul_spec (by simp; omega)) fun i _ => ?_
  simp only [sec_new, bind_tc_ok]
  unfold samples.Table.sums_loop0
  refine index_loop _ (fun c (x : samples.Table M × alloc.vec.Vec M) => x.1 = t ∧ All x.2.val (c * m) fun i a => Is a (laneSum n (w (i % m)) f (i / m))) _ _ _ _ (by simp)
    ⟨rfl, by simp [alloc.vec.Vec.with_capacity], fun i hi => by simp [alloc.vec.Vec.with_capacity] at hi⟩ ?_ ?_
  · rintro c it it' ⟨u, o⟩ hc en ⟨rfl, ho⟩
    unfold samples.Table.sums_loop0.body
    simp only [en, bind_tc_ok]
    refine spec_bind (column_sums L l hn hm ht hl c (by simpa using hc) o ho) fun ⟨u', o'⟩ h => ?_
    exact (spec_ok _).2 ⟨_, rfl, h⟩
  · rintro it it' ⟨u, o⟩ en ⟨-, ho⟩
    unfold samples.Table.sums_loop0.body
    simp only [en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, ho⟩
theorem expected_spec : ∀ {t n f m w d u} (l : Slice (alloc.vec.Vec M)) (g : Slice I32) (o : Slice M), n ≤ 2 ^ 20 → m ≤ 2 ^ 16 → IsTable Is t n f → Lanes Is l.val m n w →
    Smalls g.val d (2 ^ 31) → Holds Is o.val m u →
    samples.Table.expected I t l g o ⦃ r => Holds Is r.val (20 * m) fun i => laneSum n (w (i % m)) f (i / m) - d (i / m) * u (i % m) ⦄ := by
  intro t n f m w d u l g o hn hm ht hl hg ho
  have ll : l.val.length = m := hl.1
  have lg : g.val.length = 20 := hg.1.1
  have lo : o.val.length = m := ho.1
  unfold samples.Table.expected
  refine spec_bind (sums_spec L l hn hm ht hl) fun s hs => ?_
  simp only [sec_deref, bind_tc_ok]
  have ls : s.val.length = 20 * m := hs.1
  unfold samples.Table.expected_loop
  refine index_loop _ (fun j (x : alloc.vec.Vec M) => All x.val (20 * m) fun i a =>
    Is a (if i < j then laneSum n (w (i % m)) f (i / m) - d (i / m) * u (i % m) else laneSum n (w (i % m)) f (i / m))) _ _ _ _ (by simp)
    (All.mono (P := fun i a => Is a (laneSum n (w (i % m)) f (i / m))) hs fun i _ y hy => by simpa using hy) ?_ ?_
  · intro j it it' x hj en hx
    have hj : j.val < 20 * m := by simpa [ls] using hj
    have lx := hx.1
    have m0 : 0 < m := by omega
    have q1 : j.val / m < 20 := Nat.div_lt_of_lt_mul (by omega)
    have q2 : j.val % m < m := Nat.mod_lt _ m0
    unfold samples.Table.expected_loop.body
    simp only [en, bind_tc_ok, sec_deref, sec_mut, lift, alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index]
    refine spec_bind (alloc.vec.Vec.index_usize_spec x j (by show _ < x.val.length; omega)) fun a ea => ?_
    have ha := hx.2 j.val (by omega)
    rw [← ea] at ha
    simp only [lt_irrefl, if_false] at ha
    refine spec_bind (Usize.div_spec j (y := l.len) (by show l.val.length ≠ 0; omega)) fun i hi => ?_
    have hi : i.val = j.val / m := by rw [hi]; show _ / l.val.length = _; rw [ll]
    refine spec_bind (Slice.index_usize_spec g i (by show _ < g.val.length; omega)) fun y ey => ?_
    have hy : y.val = d (j.val / m) := by rw [← hi, ey]; exact hg.1.2 _ _
    have by' := hg.2 _ q1
    have cy : (IScalar.cast .I64 y).val = d (j.val / m) := by rw [← hy]; scalar_tac
    refine spec_bind (L.small _ (by rw [cy]; omega)) fun z hz => ?_
    refine spec_bind (Usize.rem_spec j (y := l.len) (by show l.val.length ≠ 0; omega)) fun i5 h5 => ?_
    have h5 : i5.val = j.val % m := by rw [h5]; show _ % l.val.length = _; rw [ll]
    refine spec_bind (Slice.index_usize_spec o i5 (by show _ < o.val.length; omega)) fun p ep => ?_
    have hp : Is p (u (j.val % m)) := by rw [← h5, ep]; exact ho.2 _ _
    refine spec_bind (L.mul hz hp) fun q hq => spec_bind (L.sub ha hq) fun r hr => ?_
    refine spec_bind (alloc.vec.Vec.index_mut_usize_spec x j (by show _ < x.val.length; omega)) fun ⟨_, back⟩ ⟨_, eb⟩ => ?_
    have eb : back = x.set j := eb
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    simp only [eb, alloc.vec.Vec.set_val_eq]
    refine hx.set (by simpa [cy] using hr) fun i _ ne y hy => ?_
    simpa only [show i < j.val + 1 ↔ i < j.val by omega] using hy
  · intro it it' x en hx
    unfold samples.Table.expected_loop.body
    simp only [en, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, hx.1, fun i hi => ?_⟩
    have hy := hx.2 i hi
    beta_reduce at hy ⊢
    rwa [if_pos (by have := hx.1; show i < s.val.length; omega)] at hy

end Refine.GlazeSamples.Tags
