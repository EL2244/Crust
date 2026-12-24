import Refine.GlazeSamples.Proof.Tags.Least
/-! # Counters and tags, by column -/
noncomputable section
namespace Refine.GlazeSamples.Tags
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_lasting_samples Classical
open MoulinUnaided.Ring
open moulin_mpc.ring.int192 (I192)
set_option exponentiation.threshold 400
set_option maxRecDepth 20000
variable {M : Type} {I : wide.Modulus M} {k : Kind} {Is : M → ZMod k.p → Prop} (L : Modulus.Laws I k Is) [W : Wide.Laws]
include L

omit W in
theorem rest_range (x : ℤ) : 0 ≤ x % Q2 % k.cell ∧ x % Q2 % k.cell < k.cell := by
  have c := (cells L.kind).2.1
  exact ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
theorem split_spec {n x} (a : Slice I192) (g : Slice M) (ha : Bigs a.val n x) (hx : ∀ v < n, |x v| < 2 ^ 190) (hg : g.val.length = n) :
    samples.column_loop0 I ⟨0#usize, a.len⟩ a g ⦃ r => Bigs r.1.val n (fun v => x v % Q2 % k.cell) ∧ Holds Is r.2.val n fun v => (x v % Q2 / k.cell : ℤ) ⦄ := by
  have la : a.val.length = n := ha.1
  unfold samples.column_loop0
  refine index_loop _ (fun j (s : Slice I192 × Slice M) => All s.1.val n (fun v y => big y = if v < j then x v % Q2 % k.cell else x v) ∧
    All s.2.val n fun v y => v < j → Is y (x v % Q2 / k.cell : ℤ)) _ _ _ _ (by simp) ⟨ha.all.mono fun _ _ _ h => by simpa using h, hg, by simp⟩ ?_ ?_
  · rintro v it it' ⟨a', g'⟩ hv en ⟨h1, h2⟩
    have hv : v.val < n := by simpa [la] using hv
    have l1 : a'.val.length = n := h1.1
    have l2 : g'.val.length = n := h2.1
    unfold samples.column_loop0.body
    simp only [en, bind_tc_ok]
    step as ⟨y, ey⟩
    have ey : big y = x v := by simpa [ey] using h1.2 v (l1 ▸ hv)
    have q : (0 : ℤ) < Q2 := by rw [q2_val]; norm_num
    refine spec_bind (W.reduce y (ey ▸ hx v hv)) fun z hz => ?_
    refine spec_bind (L.split z (hz ▸ Int.emod_nonneg _ q.ne') (hz ▸ Int.emod_lt_of_pos _ q)) fun tu htu => ?_
    obtain ⟨t, u⟩ := tu
    obtain ⟨ht, hu⟩ : Is t (big z / k.cell : ℤ) ∧ big u = big z % k.cell := htu
    rw [hz, ey] at ht hu
    step as ⟨s, es⟩
    step as ⟨s1, es1⟩
    refine ⟨_, rfl, ?_, ?_⟩
    · simp only [es1, Slice.set_val_eq]
      exact h1.set (by simpa using hu) fun i _ ne y hy => by simpa only [show i < v.val + 1 ↔ i < v.val by omega] using hy
    · simp only [es, Slice.set_val_eq]
      exact h2.set (fun _ => ht) fun i _ ne y hy lt => hy (by omega)
  · rintro it it' ⟨a', g'⟩ en ⟨h1, h2⟩
    unfold samples.column_loop0.body
    simp only [en, bind_tc_ok, spec_ok]
    have e : a.len.val = n := la
    rw [e] at h1 h2
    exact ⟨_, rfl, bigs_of (h1.mono fun i hi y hy => by simpa [hi] using hy), holds_of (h2.mono fun i hi y hy => hy hi)⟩
omit W in
theorem carry_spec {n} {x : ℕ → ℤ} {f : ℕ → ZMod k.p} (a : Slice I192) (g : Slice M) (ha : Bigs a.val n fun v => x v % Q2 % k.cell) (lo hi : Usize) (h : lo.val ≤ hi.val) (hn : hi.val ≤ n)
    (hg : Holds Is g.val n fun v => if v < lo.val then f v else (x v % Q2 / k.cell : ℤ)) (t : ℕ) (y : I192) (hy : big y = shift k t)
    (hf : ∀ v, lo.val ≤ v → v < hi.val → f v = tag k (x v) t) :
    samples.column_loop1_loop0 I ⟨lo, hi⟩ a g y ⦃ r => Holds Is r.val n fun v => if v < hi.val then f v else (x v % Q2 / k.cell : ℤ) ⦄ := by
  have la : a.val.length = n := ha.1
  unfold samples.column_loop1_loop0
  refine index_loop _ (fun j (s : Slice M) => lo.val ≤ j ∧ Holds Is s.val n fun v => if v < j then f v else (x v % Q2 / k.cell : ℤ)) _ _ _ _ h ⟨le_rfl, hg⟩ ?_ ?_
  · rintro v it it' g' hv en ⟨h1, h2⟩
    have l2 : g'.val.length = n := h2.1
    unfold samples.column_loop1_loop0.body
    simp only [en, bind_tc_ok, lift]
    step as ⟨u, eu⟩
    have hu : Is u (x v % Q2 / k.cell : ℤ) := by simpa [eu] using h2.2 v (by omega)
    step as ⟨z, ez⟩
    have ez : big z = x v % Q2 % k.cell := ez ▸ ha.2 _ _
    refine spec_bind (moved_spec L z y (ez ▸ rest_range L _) (hy ▸ shift_lt L.kind t)) fun zw hzw => ?_
    obtain ⟨_, w⟩ := zw
    have hw : Mask w (¬ big z + big y < k.cell) := hzw.2
    clear hzw
    simp only [ez, hy] at hw ⊢
    have e : (UScalar.hcast .I64 (w &&& 1#u64)).val = if x v % Q2 % k.cell + shift k t < k.cell then 0 else 1 := by
      split
      · rw [show w = 0#u64 from hw.eq_zero.2 (by omega)]; decide
      · rw [show w = 18446744073709551615#u64 from UScalar.eq_of_val_eq (hw.1 (by omega))]; decide
    refine spec_bind (L.small _ (by rw [e]; split <;> norm_num)) fun p hp => spec_bind (L.add hu hp) fun q hq => ?_
    rw [e, ← (carry L.kind (x v) t).2, ← hf v h1 hv] at hq
    step as ⟨s, es⟩
    refine ⟨_, rfl, by omega, ?_⟩
    simp only [es, Slice.set_val_eq]
    exact holds_of (h2.all.set (by simpa using hq) fun i _ ne y hy => by simpa only [show i < v.val + 1 ↔ i < v.val by omega] using hy)
  · rintro it it' g' en ⟨-, h2⟩
    unfold samples.column_loop1_loop0.body
    simp only [en, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, h2⟩
omit W in
theorem keeps_iff (x rs : ℤ) (t : ℕ) : Keeps k (x % Q2 % k.cell) (margin rs) t ↔ Clear k x rs t := by
  simp only [Keeps, Clear, after, (carry L.kind x t).1]
theorem column_spec {n x rs} (a b : Slice I192) (c : alloc.vec.Vec U8) (g : Slice M) (hn : n ≤ 2 ^ 20) (ha : Bigs a.val n x) (hx : ∀ v < n, |x v| < 2 ^ 190)
    (hb : Bigs b.val n fun v => margin (rs v)) (hr : ∀ v < n, |rs v| < 2 ^ 150) (hc : c.val.length ≤ 2 ^ 25) (hg : g.val.length = n) :
    samples.column I a b c g ⦃ r => Bigs r.1.val n (fun v => x v % Q2 % k.cell) ∧ nats r.2.1.val = nats c.val ++ (List.range ((n + 27) / 28)).map (counter k n x rs) ∧
      Holds Is r.2.2.val n fun v => tag k (x v) (counter k n x rs (v / 28)) ⦄ := by
  have := room
  have lb : b.val.length = n := hb.1
  unfold samples.column
  refine spec_bind (split_spec L a g ha hx hg) fun ag hag => ?_
  obtain ⟨a1, g1⟩ := ag
  obtain ⟨h1, h2⟩ := hag
  have l1 : a1.val.length = n := h1.1
  simp only [chunk_eq]
  step as ⟨m, hm⟩
  have hm : m.val = (n + 27) / 28 := by rw [hm]; simp [l1]
  refine spec_bind (Pₘ := fun r => nats r.1.val = nats c.val ++ (List.range ((n + 27) / 28)).map (counter k n x rs) ∧
      Holds Is r.2.val n fun v => tag k (x v) (counter k n x rs (v / 28))) ?_ fun ⟨c1, g2⟩ h => (spec_ok _).2 ⟨h1, h⟩
  unfold samples.column_loop1
  refine index_loop _ (fun j (s : alloc.vec.Vec U8 × Slice M) => nats s.1.val = nats c.val ++ (List.range j).map (counter k n x rs) ∧
    Holds Is s.2.val n fun v => if v < 28 * j then tag k (x v) (counter k n x rs (v / 28)) else (x v % Q2 / k.cell : ℤ)) _ _ _ _ (by simp)
    ⟨by simp, holds_of (h2.all.mono fun _ _ _ h => by simpa using h)⟩ ?_ ?_
  · rintro j it it' ⟨c', g'⟩ hj en ⟨e1, e2⟩
    have lc : c'.val.length = c.val.length + j.val := by simpa [nats] using congrArg List.length e1
    unfold samples.column_loop1.body
    simp only [en, bind_tc_ok, chunk_eq]
    step as ⟨i1, q1⟩
    step as ⟨i2, q2⟩
    refine spec_bind (Pₘ := fun e : Usize => e.val = min n (28 * (j.val + 1))) ?_ fun e he => ?_
    · split
      · rw [spec_ok]; scalar_tac
      · step as ⟨i3, q3⟩
        step as ⟨i4, q4⟩
        scalar_tac
    step as ⟨i3, q3⟩
    step as ⟨s, es, _⟩
    step as ⟨i4, q4⟩
    step as ⟨s1, es1, _⟩
    have u1 := All.slice h1.all (a := i3.val) (b := e.val) (by omega)
    have u2 := All.slice hb.all (a := i4.val) (b := e.val) (by omega)
    rw [← es] at u1; rw [← es1, q4, ← q3] at u2
    refine spec_bind (least_spec L s s1 (bigs_of u1) (bigs_of u2) (fun v _ => rest_range L _) fun v hv => ?_) fun t ht => ?_
    · have := hr (i3.val + v) (by omega); have := abs_nonneg (rs (i3.val + v)); simp only [margin]; omega
    have ht : t.val = counter k n x rs j := by
      rw [ht, counter]; congr 2; funext t
      simp only [keeps_iff L, decide_eq_decide]
      exact ⟨fun h v hv ev => by have := h (v - i3.val) (by omega); rwa [show i3.val + (v - i3.val) = v by omega] at this, fun h v hv => h _ (by omega) (by omega)⟩
    refine spec_bind (shift_spec L t) fun y hy => ?_
    step as ⟨i5, q5⟩
    refine spec_bind (carry_spec L (f := fun v => tag k (x v) (counter k n x rs (v / 28))) a1 g' h1 i5 e (by omega) (by omega) (q5 ▸ e2) t.val y hy
      fun v h h' => by rw [ht, show v / 28 = j.val by omega]) fun g2 h3 => ?_
    step as ⟨c2, ec⟩
    refine ⟨_, rfl, ?_, holds_of (h3.all.mono fun i hi y hy => by simpa only [show i < 28 * (j.val + 1) ↔ i < e.val by omega] using hy)⟩
    simp only [nats] at e1 ⊢
    simp [ec, e1, ht, List.range_succ]
  · rintro it it' ⟨c', g'⟩ en ⟨e1, e2⟩
    unfold samples.column_loop1.body
    simp only [en, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, hm ▸ e1, holds_of (e2.all.mono fun i hi y hy => by simpa only [if_pos (show i < 28 * m.val by omega)] using hy)⟩

theorem rounded_spec {n x rs} (a b : Slice I192) (hn : n ≤ 2 ^ 20) (ha : Bigs a.val (20 * n) x) (hb : Bigs b.val n rs) (hx : ∀ i < 20 * n, |x i| < 2 ^ 190)
    (hr : ∀ v < n, |rs v| < 2 ^ 150) : samples.rounded I a b ⦃ r => nats r.1.1.val = counters k n x rs ∧
      IsTable Is r.1.2 n (fun i => tag k (x i) (counter k n (fun v => x (i / n * n + v)) rs (i % n / 28))) ∧ Bigs r.2.val (20 * n) fun i => x i % Q2 % k.cell ⦄ := by
  have := room
  have lb : b.len.val = n := hb.1
  unfold samples.rounded
  simp only [chunk_eq, columns_eq]
  refine spec_bind (margins_spec b hb hr) fun mg hmg => ?_
  step as ⟨i, hi⟩
  step as ⟨i1, h1⟩
  refine spec_bind L.zero fun z _ => ?_
  step as ⟨i2, h2⟩
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ (L.clone z)) fun d ⟨_, ld⟩ => ?_
  simp only [sec_new, bind_tc_ok]
  refine spec_bind (Pₘ := fun r => Bigs r.1.val (20 * n) (fun i => x i % Q2 % k.cell) ∧ nats r.2.1.val = counters k n x rs ∧
    Holds Is r.2.2.val (20 * n) fun i => tag k (x i) (counter k n (fun v => x (i / n * n + v)) rs (i % n / 28))) ?_ fun ⟨_, _, _⟩ h => (spec_ok _).2 ⟨h.2.1, ⟨lb, h.2.2⟩, h.1⟩
  unfold samples.rounded_loop
  refine index_loop _ (fun j (s : Slice I192 × alloc.vec.Vec U8 × alloc.vec.Vec M) => All s.1.val (20 * n) (fun i y => big y = if i < j * n then x i % Q2 % k.cell else x i) ∧
    nats s.2.1.val = ((List.range j).flatMap fun c => (List.range ((n + 27) / 28)).map (counter k n (fun v => x (c * n + v)) rs)) ∧
    All s.2.2.val (20 * n) fun i y => i < j * n → Is y (tag k (x i) (counter k n (fun v => x (i / n * n + v)) rs (i % n / 28)))) _ _ _ _ (by simp)
    ⟨ha.all.mono fun _ _ _ h => by simpa using h, by simp [nats, alloc.vec.Vec.with_capacity], by scalar_tac, by simp⟩ ?_ ?_
  · rintro c it it' ⟨a', c', d'⟩ hc en ⟨e1, e2, e3⟩
    have hc : c.val < 20 := hc
    have top : c.val * n + n ≤ 20 * n := by nlinarith
    have l1 : a'.val.length = 20 * n := e1.1
    have l3 : d'.val.length = 20 * n := e3.1
    have lc : c'.val.length = c.val * ((n + 27) / 28) := by simpa [nats] using congrArg List.length e2
    unfold samples.rounded_loop.body
    simp only [en, bind_tc_ok, sec_deref, sec_mut]
    step as ⟨p, hp⟩
    rw [lb] at hp
    step as ⟨q, hq⟩
    rw [lb] at hq
    step as ⟨s, back, es, _, eb⟩
    step as ⟨q', hq'⟩
    rw [lb] at hq'
    step as ⟨s2, back2, _, ls2, eb2⟩
    have u1 := All.slice e1 (a := p.val) (b := q.val) (by omega)
    rw [← es, show q.val - p.val = n by omega] at u1
    refine spec_bind (column_spec L (x := fun v => x (c.val * n + v)) s mg.deref c' s2 hn (bigs_of (u1.mono fun i _ y h => by rwa [if_neg (by omega), hp] at h))
      (fun v hv => hx _ (by omega)) (rs := rs) (by simpa [alloc.vec.Vec.deref] using hmg) hr (by nlinarith [show (n + 27) / 28 ≤ 2 ^ 20 by omega]) (by scalar_tac)) fun r hr => ?_
    obtain ⟨s3, c2, s4⟩ := r
    obtain ⟨g1, g2, g3⟩ := hr
    refine (spec_ok _).2 ⟨_, rfl, ?_, ?_, ?_⟩
    · simp only [eb, Slice.setSlice!_val]
      exact e1.write (m := n) (g1.all.mono fun i hi y h => by rw [if_pos (by nlinarith), hp]; exact h) (by omega)
        fun i _ o y h => by simpa only [show i < (c.val + 1) * n ↔ i < c.val * n by rw [Nat.succ_mul]; omega] using h
    · rw [g2, e2, List.range_succ, List.flatMap_append]; simp
    · show All (back2 s4).val _ _
      rw [eb2, show (d'.setSlice! p.val s4.val).val = d'.val.setSlice! p.val s4.val from Slice.setSlice!_val ..]
      exact e3.write (m := n) (g3.all.mono fun i hi y h _ => by rw [hp, (cell_div_mod hi).1, (cell_div_mod hi).2]; exact h) (by omega)
        fun i _ o y h lt => h (by rw [Nat.succ_mul] at lt; omega)
  · rintro it it' ⟨a', c', d'⟩ en ⟨e1, e2, e3⟩
    unfold samples.rounded_loop.body
    simp only [en, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, bigs_of (e1.mono fun i hi y h => by rwa [if_pos (by simpa using hi)] at h), e2, holds_of (e3.mono fun i hi y h => h (by simpa using hi))⟩

end Refine.GlazeSamples.Tags
