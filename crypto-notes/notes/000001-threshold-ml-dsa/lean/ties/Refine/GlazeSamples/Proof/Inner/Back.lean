import Refine.GlazeSamples.Proof.Inner.Sums
import Refine.GlazeSamples.Proof.Inner.Pieces
import Refine.GlazeSamples.Proof.Inner.Joined
/-! # From the sums to the values at the places -/
noncomputable section
namespace Refine.GlazeSamples.Inner.Outer
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_samples Finset Own
open MoulinUnaided.Ring (big)

theorem ntt_scale (a : W) (f : ℕ → W) (i : ℕ) : ntt (fun t => a * f t) i = a * ntt f i := by
  simp only [ntt, GlazeLasting.Ring.level, GlazeLasting.Ring.fold, mul_sum]; exact sum_congr rfl fun _ _ => by ring
theorem back_spec {n} {g : ℕ → ℕ → W} (sums : Slice inner.primes.Totals) (four : Slice inner.primes.Batch) (hs : sums.val.length = 256) (hf : four.val.length = 256)
    (h : ∀ i < 256, Tot sums.val[i]! n fun c => ntt (g c) i) : inner.back sums four ⦃ r => r.1.val.length = 256 ∧ (∀ i < 256, Tot r.1.val[i]! 0 0) ∧
      Batches r.2.val 2 fun c i => scale * 256 * g c i ⦄ := by
  have nD := degree_val
  unfold inner.back inner.back_loop
  refine spec_bind (index_loop _ (fun k (s : Slice inner.primes.Totals × Slice inner.primes.Batch) => s.1.val.length = 256 ∧ s.2.val.length = 256 ∧ ∀ i < 256,
    if i < k then Tot s.1.val[i]! 0 0 ∧ ∀ c < 4, Eight 2 (s.2.val[i]!).val[c]! (scale * ntt (g c) i) else Tot s.1.val[i]! n fun c => ntt (g c) i)
    (fun s => s.1.val.length = 256 ∧ (∀ i < 256, Tot s.1.val[i]! 0 0) ∧ Batches s.2.val 2 fun c => ntt fun t => scale * g c t) _ _ _ (by simp)
    ⟨hs, hf, by simpa using h⟩ ?_ ?_) ?_
  · rintro i it it' ⟨s, f⟩ hi e ⟨I, J, K⟩
    dsimp only at I J K
    rw [nD] at hi
    simp only [inner.back_loop.body, e, bind_tc_ok]
    step as ⟨t, back, pt, pback⟩
    have old := K i.val hi
    rw [if_neg (by omega), getElem!_pos s.val _ (by omega), ← pt] at old
    refine spec_bind (totals_take old) fun ⟨b, t'⟩ ⟨r1, r2⟩ => ?_
    step as ⟨f', hf'⟩
    refine ⟨_, rfl, by rw [pback]; simpa using I, by rw [hf']; simpa using J, fun j hj => ?_⟩
    dsimp only
    rw [pback, hf', Slice.set_val_eq, Slice.set_val_eq, get_set, get_set]
    by_cases c : j = i.val
    · rw [if_pos (by omega), if_pos (by omega), if_pos (by omega), c]; exact ⟨r2, r1⟩
    · rw [if_neg (c := _ ∧ _) (by omega), if_neg (c := _ ∧ _) (by omega)]
      exact (if_congr (by omega) rfl rfl).mp (K j hj)
  · rintro it it' ⟨s, f⟩ e ⟨I, J, K⟩
    simp only [inner.back_loop.body, e, bind_tc_ok]
    simp only [nD] at K
    exact (spec_ok _).2 ⟨_, rfl, I, fun i hi => ((if_pos hi).mp (K i hi)).1, J, fun i hi c hc => by beta_reduce; rw [ntt_scale]; exact ((if_pos hi).mp (K i hi)).2 c hc⟩
  · rintro ⟨s, f⟩ ⟨I, J, K⟩
    refine spec_bind (backward_spec f K) fun f' h' => (spec_ok _).2 ⟨I, J, h'.1, fun i hi c hc => ?_⟩
    have := h'.2 i hi c hc
    beta_reduce at this
    rwa [show (256 : W) * (scale * g c i) = scale * 256 * g c i by ring] at this

/-- The first k places hold their values for each of count vectors. -/
def Filled (out : List moulin_mpc.ring.int192.I192) (len places count k : ℕ) (y : ℕ → ℕ → ℤ) : Prop :=
  out.length = len ∧ ∀ a < k, ∀ c < count, big out[a + places * c]! = y a c
variable [Wide.Laws]
theorem row_spec (w : Long) {len} {z : ℕ → ℕ → ℤ} {y} (a b count places k : Usize) (four : Slice inner.primes.Batch) (out : Slice moulin_mpc.ring.int192.I192)
    (hab : a.val ≤ b.val) (hb : b.val ≤ 256) (hc : count.val ≤ 4) (hp : places.val ≤ 2 ^ 20) (fit : places.val * count.val ≤ len)
    (hk : k.val + (b.val - a.val) ≤ places.val) (hf : Batches four.val 2 fun c i => scale * 256 * (z c i : W)) (hz : ∀ c i, |z c i| < 2 ^ 214)
    (hy : ∀ j < b.val - a.val, ∀ c, y (k.val + j) c = z c (a.val + j) % Q2) (h : Filled out.val len places.val count.val k.val y) :
    inner.joined_loop0_loop0 ⟨a, b⟩ count places four out k ⦃ r => r.2.val = k.val + (b.val - a.val) ∧ Filled r.1.val len places.val count.val r.2.val y ⦄ := by
  have big' := w
  unfold inner.joined_loop0_loop0
  refine index_loop _ (fun i (s : Slice moulin_mpc.ring.int192.I192 × Usize) => a.val ≤ i ∧ s.2.val = k.val + (i - a.val) ∧
    Filled s.1.val len places.val count.val s.2.val y) _ _ _ _ hab ⟨le_rfl, by simp, h⟩ ?_ ?_
  · rintro i it it' ⟨o, x⟩ hi e ⟨I, J, K⟩
    dsimp only at I J K
    simp only [inner.joined_loop0_loop0.body, e, bind_tc_ok]
    unfold inner.joined_loop0_loop0_loop0
    refine spec_bind (index_loop _ (fun d (o : Slice moulin_mpc.ring.int192.I192) => o.val.length = len ∧ ∀ u ≤ x.val, ∀ c < count.val, u < x.val ∨ c < d →
      big o.val[u + places.val * c]! = y u c) (fun o => Filled o.val len places.val count.val (x.val + 1) y) _ _ _ (by simp)
      ⟨K.1, fun u _ c hc d => K.2 u (by simpa using d) c hc⟩ ?_ ?_) fun o' ho => ?_
    · intro c jt jt' o hc' q ⟨K1, K2⟩
      simp only [inner.joined_loop0_loop0_loop0.body, q, bind_tc_ok]
      refine spec_bind (at_spec four i (by rw [hf.1]; omega)) fun u eu => spec_bind (array_at u c (by simp; omega)) fun v ev => ?_
      refine spec_bind (joined_spec (by rw [ev, eu]; exact hf.2 i.val (by omega) c.val (by omega)) (hz _ _)) fun r hr => ?_
      have : places.val * (c.val + 1) ≤ places.val * count.val := Nat.mul_le_mul_left _ hc'
      have : places.val * count.val ≤ 2 ^ 20 * 4 := Nat.mul_le_mul hp hc
      rw [Nat.mul_add] at *
      step as ⟨i2, q2⟩; step as ⟨i3, q3⟩; step as ⟨s, hs⟩
      refine ⟨_, rfl, by rw [hs]; simpa using K1, fun u hu d hd o => ?_⟩
      rw [hs, Slice.set_val_eq, get_set]
      split
      · next m =>
        obtain ⟨rfl, rfl⟩ := place_inj (k := places.val) (i := d) (u := u) (i' := c.val) (u' := x.val) (by omega) (by omega) (by omega)
        rw [hr, J, hy _ (by omega), show a.val + (i.val - a.val) = i.val by omega]
      · next m => exact K2 u hu d hd (by by_contra no; exact m ⟨by rw [show u = x.val by omega, show d = c.val by omega]; omega, by omega⟩)
    · intro jt jt' o q ⟨K1, K2⟩
      simp only [inner.joined_loop0_loop0_loop0.body, q, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, K1, fun u hu c hc => K2 u (by omega) c hc (.inr hc)⟩
    · step as ⟨x', hx⟩
      exact ⟨_, rfl, by omega, by dsimp only; omega, by dsimp only; rwa [hx]⟩
  · rintro it it' ⟨o, x⟩ e ⟨-, J, K⟩
    simp only [inner.joined_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, J, K⟩

omit [Wide.Laws] in
theorem cells_take {ps : List inner.Piece} {p : ℕ} (h : p < ps.length) : cells (ps.take (p + 1)) =
    cells (ps.take p) ++ (List.range' ps[p]!.from.val (ps[p]!.to.val - ps[p]!.from.val)).map (ps[p]!.vector.val, ·) := by
  rw [List.take_succ_eq_append_getElem h, getElem!_pos ps p h, cells, List.flatMap_append, List.flatMap_singleton]; rfl
omit [Wide.Laws] in
theorem cells_prefix (ps : List inner.Piece) (p : ℕ) : cells (ps.take p) <+: cells ps := by
  conv_rhs => rw [← List.take_append_drop p ps, cells, List.flatMap_append]
  exact List.prefix_append _ _
/-- The sums of the vectors below cur are taken. -/
def Taken (s : List inner.primes.Totals) (r n cur : ℕ) (z : ℕ → ℕ → ℕ → ℤ) : Prop := s.length = 256 * r ∧ ∀ e < r, ∀ i < 256,
  if e < cur then Tot s[256 * e + i]! 0 0 else Tot s[256 * e + i]! n fun c => ntt (fun t => (z e c t : W)) i
omit [Wide.Laws] in
theorem take_spec {r n z} {β : Type} (e a b : Usize) (s : Slice inner.primes.Totals) (f : Slice inner.primes.Batch) (he : e.val < r) (ha : a.val = 256 * e.val)
    (hb : b.val = 256 * (e.val + 1)) (hf : f.val.length = 256) (h : Taken s.val r n e.val z)
    (k : Slice inner.primes.Totals × (Slice inner.primes.Totals → Slice inner.primes.Totals) → Slice inner.primes.Totals × Slice inner.primes.Batch → Result β) (post : β → Prop)
    (hk : ∀ x y, Taken (x.2 y.1).val r n (e.val + 1) z → Batches y.2.val 2 (fun c i => scale * 256 * (z e.val c i : W)) → k x y ⦃ post ⦄) :
    (do let x ← core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice inner.primes.Totals) s ⟨a, b⟩
        let y ← inner.back x.1 f
        k x y) ⦃ post ⦄ := by
  refine spec_bind (range_mut s a b (by omega) (by rw [h.1]; omega)) fun ⟨x, back⟩ ⟨⟨c1, c2⟩, c3⟩ => ?_
  rw [show b.val - a.val = 256 by omega] at c1 c2 c3
  refine spec_bind (back_spec (g := fun c t => (z e.val c t : W)) x f c1 hf fun i hi => by rw [c2 i hi, ha]; exact (if_neg (lt_irrefl _)).mp (h.2 _ he i hi)) fun ⟨y, f'⟩ ⟨d1, d2, d3⟩ => ?_
  obtain ⟨p, p'⟩ := c3 y d1
  refine hk _ _ ⟨p.trans h.1, fun j hj i hi => ?_⟩ d3
  dsimp only
  rw [p']
  by_cases c : j = e.val
  · rw [if_pos (by omega), if_pos (by omega), show 256 * j + i - a.val = i by omega]; exact d2 i hi
  · rw [if_neg (c := _ ∧ _) (by omega)]; exact (if_congr (by omega) rfl rfl).mp (h.2 j hj i hi)

theorem joined_all (w : Long) {r n len} {z : ℕ → ℕ → ℕ → ℤ} (ps : Slice inner.Piece) (count places : Usize) (sums : Slice inner.primes.Totals)
    (four : Slice inner.primes.Batch) (out : Slice moulin_mpc.ring.int192.I192) (C : Chained ps.val r) (few : r ≤ 2 ^ 20) (hc : count.val ≤ 4)
    (hp : places.val ≤ 2 ^ 20) (lp : places.val = (cells ps.val).length) (fit : places.val * count.val ≤ len) (lo : out.val.length = len) (hf : four.val.length = 256)
    (hz : ∀ e < r, ∀ c i, |z e c i| < 2 ^ 214) (h : Sum sums.val r n fun e i c => ntt (fun t => (z e c t : W)) i) :
    inner.joined ps count places sums four out ⦃ s => Sum s.1.val r 0 0 ∧ s.2.1.val.length = 256 ∧
      Filled s.2.2.val len places.val count.val places.val fun a c => z (cells ps.val)[a]!.1 c (cells ps.val)[a]!.2 % Q2 ⦄ := by
  have nD := degree_val; have big' := w
  unfold inner.joined inner.joined_loop0
  refine index_loop _ (fun p (s : Slice inner.primes.Totals × Slice inner.primes.Batch × Slice moulin_mpc.ring.int192.I192 × Usize) =>
    Taken s.1.val r n (if p = 0 then 0 else ps.val[p - 1]!.vector.val + 1) z ∧ s.2.1.val.length = 256 ∧
    (0 < p → Batches s.2.1.val 2 fun c i => scale * 256 * (z ps.val[p - 1]!.vector.val c i : W)) ∧ s.2.2.2.val = (cells (ps.val.take p)).length ∧
    Filled s.2.2.1.val len places.val count.val s.2.2.2.val fun a c => z (cells ps.val)[a]!.1 c (cells ps.val)[a]!.2 % Q2) _ _ _ _ (by simp)
    ⟨⟨h.1, by simpa using h.2⟩, hf, by simp, by simp [cells], lo, by simp⟩ ?_ ?_
  · rintro p it it' ⟨s, f, o, k⟩ hp' e ⟨I, J, K, L, M⟩
    have hp' : p.val < ps.val.length := by simpa using hp'
    dsimp only at I J K L M
    have R := C.range ps.val[p.val]! (by rw [getElem!_pos ps.val _ hp']; exact List.getElem_mem hp')
    have pre := cells_prefix ps.val (p.val + 1)
    rw [cells_take hp'] at pre ⊢
    simp only [inner.joined_loop0.body, e, bind_tc_ok]
    refine spec_bind (at_spec ps p hp') fun q eq => ?_
    rw [← eq] at R pre
    refine spec_bind (Pₘ := fun x : Slice inner.primes.Totals × Slice inner.primes.Batch × Span => Taken x.1.val r n (q.vector.val + 1) z ∧
      Batches x.2.1.val 2 (fun c i => scale * 256 * (z q.vector.val c i : W)) ∧ x.2.2 = it') ?_ ?_
    · split
      · next c =>
        have c : p.val = 0 := by simp [c]
        have v0 : q.vector.val = 0 := by rw [eq, c]; exact C.first (by omega)
        step as ⟨i, q0⟩; step as ⟨i1, q1⟩; step as ⟨i2, q2⟩
        rw [nD] at q0 q2
        rw [if_pos c, ← v0] at I
        exact take_spec q.vector i i2 s f R.2.2 q0 (by omega) J I (fun x y => ok (x.2 y.1, y.2, it')) _ fun x y a b => (spec_ok _).2 ⟨a, b, rfl⟩
      · next c =>
        have c : p.val ≠ 0 := fun z => c (UScalar.eq_of_val_eq z)
        step as ⟨i, q0⟩
        refine spec_bind (at_spec ps i (by omega)) fun q' eq' => ?_
        have nx := C.next i.val (by omega)
        rw [if_neg c] at I
        have K := K (by omega)
        rw [show i.val + 1 = p.val by omega, ← eq, ← eq'] at nx
        rw [show p.val - 1 = i.val by omega, ← eq'] at I K
        refine spec_bind (Pₘ := fun x : Slice inner.primes.Totals × Slice inner.primes.Batch => Taken x.1.val r n (q.vector.val + 1) z ∧
          Batches x.2.val 2 (fun c i => scale * 256 * (z q.vector.val c i : W))) ?_ fun ⟨_, _⟩ a => (spec_ok _).2 ⟨a.1, a.2, rfl⟩
        split
        · next d =>
          have d : q.vector.val ≠ q'.vector.val := by simpa using d
          step as ⟨i1, q1⟩; step as ⟨i2, q2⟩; step as ⟨i3, q3⟩
          rw [nD] at q1 q3
          rw [show q'.vector.val + 1 = q.vector.val by omega] at I
          exact take_spec q.vector i1 i3 s f R.2.2 q1 (by omega) J I (fun x y => ok (x.2 y.1, y.2)) _ fun x y a b => (spec_ok _).2 ⟨a, b⟩
        · next d =>
          have d : q.vector.val = q'.vector.val := by simpa using d
          exact (spec_ok _).2 (by rw [d]; exact ⟨I, K⟩)
    · rintro ⟨s', f', _⟩ ⟨I', K', rfl⟩
      have le := pre.length_le
      rw [List.length_append, List.length_map, List.length_range'] at le
      refine spec_bind (at_spec ps p hp') fun q2 e2 => spec_bind (at_spec ps p hp') fun q3 e3 => ?_
      rw [e2, e3, ← eq]
      refine spec_bind (row_spec w q.from q.to count places k f' o R.1 R.2.1 hc hp fit (by omega) K' (hz _ R.2.2) (fun j hj c => ?_) M) fun ⟨o', k'⟩ ⟨a, b⟩ =>
        (spec_ok _).2 ⟨_, rfl, by simpa [← eq] using I', K'.1, fun _ => by simpa [← eq] using K', by simpa [L] using a, b⟩
      obtain ⟨t, ht⟩ := pre
      have : (cells ps.val)[k.val + j]! = (q.vector.val, q.from.val + j) := by
        rw [← ht, List.append_assoc, L, getElem!_pos _ _ (by simp; omega), List.getElem_append_right (by omega), List.getElem_append_left (by simp; omega)]
        simp
      rw [this]
  · rintro it it' ⟨s, f, o, k⟩ e ⟨I, J, K, L, M⟩
    simp only [inner.joined_loop0.body, e, bind_tc_ok]
    simp only [Slice.len_val, Slice.length, List.take_length, ← C.last] at I L
    exact (spec_ok _).2 ⟨_, rfl, ⟨I.1, fun e he i hi => (if_pos he).mp (I.2 e he i hi)⟩, J, by rwa [L, ← lp] at M⟩

end Refine.GlazeSamples.Inner.Outer
