import Refine.GlazeSamples.Proof.Inner.Slices
import Refine.GlazeSamples.Proof.Inner.Transforms
/-! # The numbers that are held, and the values of one vector -/
noncomputable section
namespace Refine.GlazeSamples.Inner.Outer
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_samples Finset Own
open MoulinUnaided.Ring (big)

theorem batch_spec (w : Long) (len first step : Usize) (hf : first.val ≤ 2 ^ 30) (hs : step.val ≤ 2 ^ 10) : inner.batch len first step ⦃ r =>
    ∀ c < 4, r.val[c]!.val = if 256 * (first.val + step.val * c) < len.val then 256 * (first.val + step.val * c) else 256 * first.val ⦄ := by
  have big := w; have nD := degree_val; have nB := batch_val
  unfold inner.batch inner.batch_loop
  step as ⟨i, hi⟩
  rw [nD] at hi
  refine index_loop _ (fun k (r : Std.Array Usize 4#usize) => ∀ c < 4, r.val[c]!.val =
    if c < k ∧ 256 * (first.val + step.val * c) < len.val then 256 * (first.val + step.val * c) else 256 * first.val) _ _ _ _ (by simp [nB]) ?_ ?_ ?_
  · intro c hc
    rw [Array.repeat_val, getElem!_pos _ _ (by simpa using hc), List.getElem_replicate, hi]
    split
    · next h => rw [show c = 0 by have : c < 1 := h.1; omega]; simp
    · rfl
  · intro c it it' r hc e I
    rw [nB] at hc
    have : step.val * c.val ≤ 2 ^ 10 * 4 := Nat.mul_le_mul hs hc.le
    simp only [inner.batch_loop.body, e, bind_tc_ok]
    step as ⟨i0, h0⟩; step as ⟨i1, h1⟩; step as ⟨i2, h2⟩
    rw [nD, h1, h0] at h2
    split
    · next lt =>
      have lt : i2.val < len.val := lt
      step as ⟨i3, h3⟩; step as ⟨i4, h4⟩; step as ⟨i5, h5⟩; step as ⟨a, ha⟩
      rw [nD, h4, h3] at h5
      refine ⟨_, rfl, fun d hd => ?_⟩
      rw [ha, Array.set_val_eq, get_set]
      split
      · next q => rw [q.1, if_pos ⟨by omega, by omega⟩, h5]
      · next q => rw [I d hd]; have : d ≠ c.val := fun z => q ⟨z, by simpa using hc⟩; exact if_congr (and_congr_left fun _ => by omega) rfl rfl
    · next ge =>
      have ge : ¬ i2.val < len.val := ge
      refine (spec_ok _).2 ⟨_, rfl, fun d hd => ?_⟩
      rw [I d hd]
      by_cases z : d = c.val
      · rw [if_neg (by omega), if_neg (by rw [z]; omega)]
      · exact if_congr (and_congr_left fun _ => by omega) rfl rfl
  · intro it it' r e I
    simp only [inner.batch_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun c hc => by rw [I c hc, nB]; simp [hc]⟩

theorem find_spec (s : Slice Usize) (n : Usize) : inner.find s n ⦃ r => r.val ≤ s.val.length ∧ (r.val < s.val.length → s.val[r.val]! = n) ∧
    (r.val = s.val.length → n ∉ s.val) ⦄ := by
  unfold inner.find inner.find_loop
  refine loop.spec_decr_nat (fun a => s.val.length - a.val) (fun a => a.val ≤ s.val.length ∧ ∀ j < a.val, s.val[j]! ≠ n) _ _ _ ?_ ⟨by simp, by simp⟩
  rintro a ⟨h1, h2⟩
  unfold inner.find_loop.body
  dsimp only
  split
  · next c =>
    have c : a.val < s.val.length := by simpa using c
    refine spec_bind (at_spec s a c) fun x hx => ?_
    split
    · next d =>
      have := s.property
      step as ⟨a1, ha⟩
      refine ⟨by omega, fun j hj => ?_, by omega⟩
      by_cases z : j = a.val
      · rw [z, ← hx]; rintro rfl; simp at d
      · exact h2 j (by omega)
    · next d => exact (spec_ok _).2 ⟨h1, fun _ => by rw [← hx]; exact UScalar.eq_of_val_eq (by simpa using d), fun z => by omega⟩
  · next c =>
    have c : ¬ a.val < s.val.length := by simpa using c
    refine (spec_ok _).2 ⟨h1, fun z => absurd z c, fun z m => ?_⟩
    obtain ⟨j, hj, e⟩ := List.getElem_of_mem m
    exact h2 j (by omega) (by rw [getElem!_pos s.val j hj, e])

theorem part_at {parts : List inner.Part} {p : ℕ} (h : p < parts.length) : (parts[p]!.first.val, parts[p]!.count.val) ∈ spans parts := by
  rw [getElem!_pos parts p h]; exact List.mem_map_of_mem (List.getElem_mem h)
theorem spans_take {parts : List inner.Part} {p : ℕ} (h : p < parts.length) :
    spans (parts.take (p + 1)) = spans (parts.take p) ++ [(parts[p]!.first.val, parts[p]!.count.val)] := by
  rw [List.take_succ_eq_append_getElem h, getElem!_pos parts p h, spans, List.map_append]; rfl

theorem numbers_spec (w : Long) (parts : Slice inner.Part) (h : Small (spans parts.val)) : inner.numbers parts ⦃ r => r.val.length ≤ 2 ^ 42 ∧
    ∀ n, n ∈ nats r.val ↔ Serves (spans parts.val) n ⦄ := by
  have big := w; have nD := degree_val
  have hl : parts.val.length ≤ 2 ^ 10 := by simpa [spans] using h.1
  unfold inner.numbers inner.numbers_loop0
  refine index_loop _ (fun k (r : alloc.vec.Vec Usize) => r.val.length ≤ k * 2 ^ 32 ∧ ∀ n, n ∈ nats r.val ↔ Serves (spans (parts.val.take k)) n)
    _ _ _ _ (by simp) ⟨by simp, by simp [nats, Serves, spans]⟩ ?_ ?_
  · intro p it it' r hp e ⟨I, J⟩
    have hp : p.val < parts.val.length := by simpa using hp
    have top := h.2.2 _ (part_at hp)
    dsimp only at top
    simp only [inner.numbers_loop0.body, e, bind_tc_ok]
    refine spec_bind (at_spec parts p hp) fun p1 e1 => ?_
    step as ⟨i, hi⟩
    refine spec_bind (at_spec parts p hp) fun p2 e2 => spec_bind (at_spec parts p hp) fun p3 e3 => ?_
    subst e1 e2 e3
    step as ⟨i1, h1⟩; step as ⟨i2, h2⟩
    rw [nD] at hi h2
    have : p.val * 2 ^ 32 ≤ 2 ^ 10 * 2 ^ 32 := Nat.mul_le_mul_right _ (by omega)
    unfold inner.numbers_loop0_loop0
    refine spec_bind (index_loop _ (fun k (y : alloc.vec.Vec Usize) => i.val ≤ k ∧ y.val.length ≤ r.val.length + k ∧
      ∀ n, n ∈ nats y.val ↔ n ∈ nats r.val ∨ (i.val ≤ n ∧ n < k)) (fun y => y.val.length ≤ r.val.length + i2.val ∧
      ∀ n, n ∈ nats y.val ↔ n ∈ nats r.val ∨ (i.val ≤ n ∧ n < i2.val)) _ _ _ (by omega) ⟨le_rfl, by omega, fun n => by simp⟩ ?_ ?_) ?_
    · intro n jt jt' y hn e ⟨K0, K1, K2⟩
      simp only [inner.numbers_loop0_loop0.body, e, bind_tc_ok]
      refine spec_bind (find_spec _ n) fun f ⟨f1, f2, f3⟩ => ?_
      have dv : (alloc.vec.Vec.deref y).val = y.val := deref_val y
      rw [dv] at f1 f2 f3
      split
      · next c =>
        step as ⟨y', hy⟩
        refine ⟨_, rfl, by omega, by rw [hy]; simp; omega, fun m => ?_⟩
        rw [hy, nats, List.map_append, List.mem_append, ← nats, K2, List.map_singleton, List.mem_singleton, or_assoc]
        exact or_congr_right (by omega)
      · next c =>
        have lt : f.val < y.val.length := by have : f.val ≠ y.val.length := fun z => c (by scalar_tac); omega
        have : n.val ∈ nats y.val := by rw [← f2 lt, getElem!_pos y.val _ lt]; exact List.mem_map_of_mem (List.getElem_mem lt)
        refine (spec_ok _).2 ⟨_, rfl, by omega, by omega, fun m => ⟨fun q => ((K2 m).1 q).imp_right (by omega), fun q => ?_⟩⟩
        by_cases z : m = n.val
        · rwa [z]
        · exact (K2 m).2 (q.imp_right (by omega))
    · intro jt jt' y e K
      simp only [inner.numbers_loop0_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, K.2⟩
    · rintro y ⟨K1, K2⟩
      refine (spec_ok _).2 ⟨_, rfl, by rw [Nat.succ_mul]; omega, fun n => ?_⟩
      rw [K2, J, spans_take hp, hi, h2, h1]
      simp only [Serves, List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left]
      exact or_congr_right (by omega)
  · intro it it' r e ⟨I, J⟩
    simp only [inner.numbers_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_, by simpa using J⟩
    have : (Slice.len parts).val * 2 ^ 32 ≤ 2 ^ 10 * 2 ^ 32 := Nat.mul_le_mul_right _ (by simpa using hl)
    omega

/-- The values of entry u at root i stand at k i + u. -/
def Spread (hat : List Two) (k upto : ℕ) (a : ℕ → W) : Prop :=
  hat.length = 256 * k ∧ ∀ i < 256, ∀ u < k, u < upto → Paired 1 hat[k * i + u]! (ntt (fun t => a (256 * u + t)) i)
theorem place_lt {k i u : ℕ} (hi : i < 256) (hu : u < k) : k * i + u < 256 * k := by
  have : k * (i + 1) ≤ k * 256 := Nat.mul_le_mul_left _ hi
  rw [Nat.mul_add] at this; omega
theorem place_inj {k i u i' u' : ℕ} (hu : u < k) (hu' : u' < k) (h : k * i + u = k * i' + u') : i = i' ∧ u = u' := by
  have a := congrArg (· / k) h; have b := congrArg (· % k) h
  simp only [Nat.mul_add_div (show 0 < k by omega), Nat.div_eq_of_lt hu, Nat.div_eq_of_lt hu', Nat.mul_add_mod, Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hu'] at a b
  omega
theorem spread_spec (w : Long) (va : Slice moulin_mpc.ring.int192.I192) (rank : Usize) (four : Slice inner.primes.Batch) (hat : Slice Two)
    (hk : rank.val ≤ 39) (hv : va.val.length = 256 * rank.val) (pos : ∀ v ∈ va.val, 0 ≤ big v) (hf : four.val.length = 256) (hh : hat.val.length = 256 * rank.val) :
    inner.spread va rank four hat ⦃ r => r.1.val.length = 256 ∧ Spread r.2.val rank.val rank.val fun j => (big va.val[j]! : W) ⦄ := by
  have big' := w; have nD := degree_val; have nB := batch_val
  unfold inner.spread inner.spread_loop0
  step as ⟨g, hg⟩
  rw [nB] at hg
  refine index_loop _ (fun n (s : Slice inner.primes.Batch × Slice Two) => s.1.val.length = 256 ∧ Spread s.2.val rank.val (4 * n) fun j => (big va.val[j]! : W))
    _ _ _ _ (by simp) ⟨hf, hh, by simp⟩ ?_ ?_
  · rintro n it it' ⟨f, h⟩ hn e ⟨I, J⟩
    dsimp only at I J
    simp only [inner.spread_loop0.body, e, bind_tc_ok]
    step as ⟨i1, h1⟩
    rw [nB] at h1
    refine spec_bind (batch_spec w _ i1 1#usize (by omega) (by simp)) fun a ha => ?_
    simp only [Slice.len_val, Slice.length, hv, show (1#usize).val = 1 from rfl, one_mul] at ha
    refine spec_bind (public_spec va a f I (fun c hc => by rw [ha c hc]; simp only [Slice.length, hv]; split <;> omega) pos) fun f' hf' => ?_
    step as ⟨i2, h2⟩
    rw [nD, nB] at h2
    unfold inner.spread_loop0_loop0
    refine spec_bind (index_loop _ (fun x (y : Slice Two) => y.val.length = 256 * rank.val ∧ ∀ i < 256, ∀ u < rank.val, u < 4 * n.val ∨ (u < 4 * n.val + 4 ∧ 4 * i + u < 4 * n.val + x) →
      Paired 1 y.val[rank.val * i + u]! (ntt (fun t => (big va.val[256 * u + t]! : W)) i))
      (fun y => Spread y.val rank.val (4 * (n.val + 1)) fun j => (big va.val[j]! : W)) _ _ _ (by simp) ⟨J.1, fun i hi u hu c => J.2 i hi u hu (by simp at c; omega)⟩ ?_ ?_)
      fun y hy => (spec_ok _).2 ⟨_, rfl, hf'.1, hy⟩
    · intro x jt jt' y hx e ⟨K1, K2⟩
      simp only [inner.spread_loop0_loop0.body, e, bind_tc_ok]
      step as ⟨j0, q0⟩; step as ⟨j1, q1⟩
      rw [nB] at q0 q1
      step as ⟨j2, q2⟩
      split
      · next c =>
        have c : j2.val < rank.val := c
        step as ⟨j3, q3⟩; step as ⟨j4, q4⟩
        rw [nB] at q3 q4
        refine spec_bind (at_spec f' j3 (by rw [hf'.1]; omega)) fun b eb => spec_bind (array_at b j4 (by simp; omega)) fun a0 ea => spec_bind (paired_spec a0) fun a1 e1 => ?_
        step as ⟨j5, q5⟩
        rw [nB] at q5
        have lt := place_lt (k := rank.val) (i := j5.val) (by omega) c
        step as ⟨j6, q6⟩; step as ⟨j7, q7⟩
        rw [nB] at q7
        step as ⟨j8, q8⟩; step as ⟨j9, q9⟩
        rw [nB] at q9
        step as ⟨j10, q10⟩
        have e10 : j10.val = rank.val * j5.val + j2.val := by omega
        step as ⟨s, hs⟩
        refine ⟨_, rfl, by rw [hs]; simpa using K1, fun i hi u hu d => ?_⟩
        rw [hs, Slice.set_val_eq, get_set]
        split
        · next z =>
          obtain ⟨rfl, rfl⟩ := place_inj hu c (z.1.trans e10)
          have := hf'.2 j5.val hi j4.val (by omega)
          beta_reduce at this
          rw [ha _ (by omega), if_pos (by omega), show i1.val + j4.val = j2.val by omega, show j5.val = j3.val by omega, ← eb, ← ea] at this
          rw [show j5.val = j3.val by omega]
          exact fun k => by rw [e1 k k.2]; exact this k
        · next z =>
          refine K2 i hi u hu ?_
          by_contra no
          exact z ⟨by rw [e10, show j5.val = i by omega, show j2.val = u by omega], by omega⟩
      · next c =>
        have c : ¬ j2.val < rank.val := c
        exact (spec_ok _).2 ⟨_, rfl, K1, fun i hi u hu d => K2 i hi u hu (by omega)⟩
    · intro jt jt' y e ⟨K1, K2⟩
      simp only [inner.spread_loop0_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, K1, fun i hi u hu d => K2 i hi u hu (by omega)⟩
  · rintro it it' ⟨f, h⟩ e ⟨I, J⟩
    simp only [inner.spread_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I, J.1, fun i hi u hu _ => J.2 i hi u hu (by omega)⟩

end Refine.GlazeSamples.Inner.Outer
