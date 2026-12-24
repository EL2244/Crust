import Refine.GlazeSamples.Proof.Inner.Held
/-! # The sums over all entries -/
noncomputable section
namespace Refine.GlazeSamples.Inner.Outer
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_samples Finset Own

/-- The value holds, for vector e, the values A e u i of entry u at root i. -/
structure Holds (v : inner.Vectors) (A : ℕ → ℕ → ℕ → W) : Prop where
  rank : 1 ≤ v.rank.val ∧ v.rank.val ≤ 39
  few : v.numbers.val.length ≤ 2 ^ 42
  len : v.hat.val.length = v.numbers.val.length * (256 * v.rank.val)
  vals : ∀ e < v.numbers.val.length, ∀ i < 256, ∀ u < v.rank.val, Paired 1 v.hat.val[v.rank.val * (256 * e + i) + u]! (A e u i)
/-- For each of r vectors and each root, sums of n products. -/
def Sum (s : List inner.primes.Totals) (r n : ℕ) (S : ℕ → ℕ → ℕ → W) : Prop := s.length = 256 * r ∧ ∀ e < r, ∀ i < 256, Tot s[256 * e + i]! n (S e i)

theorem products_spec (w : Long) {v A n S} {X : ℕ → ℕ → ℕ → W} (H : Holds v A) (read : Slice Usize) (a size : Usize) (hat : Slice inner.primes.Pairs)
    (sums : Slice inner.primes.Totals) (hr : ∀ e ∈ read.val, e.val < v.numbers.val.length) (few : read.val.length ≤ 2 ^ 20) (hs : size.val ≤ 13)
    (ha : a.val + size.val ≤ v.rank.val) (hn : n + size.val ≤ 39) (hl : hat.val.length = 256 * 13)
    (hx : ∀ i < 256, ∀ u < size.val, ∀ c < 4, Paired 18 (hat.val[13 * i + u]!).val[c]! (X c u i)) (h : Sum sums.val read.val.length n S) :
    inner.products v read a size hat sums ⦃ r => Sum r.val read.val.length (n + size.val) fun e i c =>
      S e i c + ∑ u ∈ range size.val, X c u i * A read.val[e]!.val (a.val + u) i ⦄ := by
  have nD := degree_val; have nG := group_val; have big := w; have := H.rank; have := H.few
  set new : ℕ → ℕ → ℕ → W := fun e i c => S e i c + ∑ u ∈ range size.val, X c u i * A read.val[e]!.val (a.val + u) i
  unfold inner.products inner.products_loop0
  refine index_loop _ (fun k (s : inner.Vectors × Slice inner.primes.Totals) => s.1 = v ∧ s.2.val.length = 256 * read.val.length ∧
    ∀ e < read.val.length, ∀ i < 256, if i < k then Tot s.2.val[256 * e + i]! (n + size.val) (new e i) else Tot s.2.val[256 * e + i]! n (S e i))
    _ _ _ _ (by simp) ⟨rfl, h.1, by simpa using h.2⟩ ?_ ?_
  · rintro i it it' ⟨v', s⟩ hi e ⟨ev, I, J⟩
    dsimp only at ev I J
    rw [ev]
    rw [nD] at hi
    simp only [inner.products_loop0.body, e, bind_tc_ok]
    step as ⟨i1, q1⟩; step as ⟨i2, q2⟩
    rw [nG] at q1 q2
    step as ⟨i3, q3⟩
    refine spec_bind (range_at hat i1 i3 (by omega) (by omega)) fun vals ⟨v1, v2⟩ => ?_
    rw [show i3.val - i1.val = size.val by omega] at v1 v2
    unfold inner.products_loop0_loop0
    refine spec_bind (index_loop _ (fun k (y : Slice inner.primes.Totals) => y.val.length = 256 * read.val.length ∧ ∀ e < read.val.length, ∀ j < 256,
      if j < i.val ∨ (j = i.val ∧ e < k) then Tot y.val[256 * e + j]! (n + size.val) (new e j) else Tot y.val[256 * e + j]! n (S e j))
      (fun y => y.1 = v ∧ y.2.val.length = 256 * read.val.length ∧ ∀ e < read.val.length, ∀ j < 256,
        if j < i.val + 1 then Tot y.2.val[256 * e + j]! (n + size.val) (new e j) else Tot y.2.val[256 * e + j]! n (S e j)) _ _ _ (by simp) ⟨I, by simpa using J⟩ ?_ ?_)
      fun ⟨_, y⟩ hy => (spec_ok _).2 ⟨_, rfl, hy⟩
    · intro e jt jt' y he q ⟨K1, K2⟩
      have he : e.val < read.val.length := by simpa using he
      simp only [inner.products_loop0_loop0.body, q, bind_tc_ok]
      refine spec_bind (at_spec read e he) fun x ex => ?_
      have lt : x.val < v.numbers.val.length := hr x (by rw [ex, getElem!_pos read.val _ he]; exact List.getElem_mem he)
      step as ⟨j2, p2⟩
      rw [nD] at p2
      step as ⟨j3, p3⟩
      have fit : v.rank.val * j3.val + v.rank.val ≤ v.numbers.val.length * (256 * v.rank.val) := by
        rw [← Nat.mul_succ, ← Nat.mul_assoc, Nat.mul_comm _ v.rank.val]; exact Nat.mul_le_mul_left _ (by omega)
      have : v.numbers.val.length * (256 * v.rank.val) ≤ 2 ^ 42 * (256 * 39) := Nat.mul_le_mul H.few (by omega)
      step as ⟨j4, p4⟩; step as ⟨b, pb⟩; step as ⟨j5, p5⟩
      rw [nD] at p5
      step as ⟨j6, p6⟩; step as ⟨t, back, pt, pback⟩; step as ⟨j7, p7⟩
      refine spec_bind (vec_range_at v.hat b j7 (by omega) (by rw [H.len]; omega)) fun z ⟨z1, z2⟩ => ?_
      rw [show j7.val - b.val = size.val by omega] at z1 z2
      have old := K2 e.val he i.val hi
      rw [if_neg (by omega), show 256 * e.val + i.val = j6.val by omega, getElem!_pos y.val _ (by omega), ← pt] at old
      refine spec_bind (totals_add vals z (X := fun c u => X c u i.val) (V := fun u => A x.val (a.val + u) i.val) old (by simp only [Slice.length]; omega)
        (by simp only [Slice.length]; omega) (fun u hu c hc => ?_) fun u hu => ?_) fun t' ht => (spec_ok _).2 ⟨_, rfl, by rw [pback]; simpa using K1, fun f hf j hj => ?_⟩
      · simp only [Slice.length, z1] at hu; rw [v2 u hu, q1]; exact hx _ hi u hu c hc
      · simp only [Slice.length, z1] at hu
        rw [z2 u hu, pb, p4, p3, p2, Nat.add_assoc]; exact H.vals _ lt _ hi _ (by omega)
      · rw [pback, Slice.set_val_eq, get_set]
        by_cases c : f = e.val ∧ j = i.val
        · obtain ⟨rfl, rfl⟩ := c
          rw [if_pos (by omega), if_pos (by omega)]
          simp only [Slice.length, z1, ex] at ht
          exact ht
        · rw [if_neg (c := _ ∧ _) (by omega)]
          exact (if_congr (by omega) rfl rfl).mp (K2 f hf j hj)
    · intro jt jt' y q ⟨K1, K2⟩
      simp only [inner.products_loop0_loop0.body, q, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, rfl, K1, fun f hf j hj => (if_congr (by simp; omega) rfl rfl).mp (K2 f hf j hj)⟩
  · rintro it it' ⟨_, s⟩ e ⟨-, I, J⟩
    simp only [inner.products_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I, fun f hf j hj => by simpa [nD, hj] using J f hf j hj⟩

/-- The vector that lane group c of a batch takes. -/
def col (m first c : ℕ) : ℕ := if first + c < m then first + c else first
theorem summed_spec (w : Long) {v A m} (H : Holds v A) (read : Slice Usize) (x : Slice I32) (first : Usize) (four : Slice inner.primes.Batch)
    (hat : Slice inner.primes.Pairs) (sums : Slice inner.primes.Totals) (hr : ∀ e ∈ read.val, e.val < v.numbers.val.length) (few : read.val.length ≤ 2 ^ 20)
    (hm : m ≤ 2 ^ 10) (lx : x.val.length = 256 * v.rank.val * m) (hx : ∀ y ∈ x.val, |y.val| ≤ 2 ^ 24) (hf : first.val < m) (l4 : four.val.length = 256)
    (hl : hat.val.length = 256 * 13) (h : Sum sums.val read.val.length 0 0) :
    inner.summed v read x first four hat sums ⦃ r => r.1.val.length = 256 ∧ r.2.1.val.length = 256 * 13 ∧ Sum r.2.2.val read.val.length v.rank.val fun e i c =>
      ∑ u ∈ range v.rank.val, ntt (fun t => (x.val[256 * (v.rank.val * col m first.val c + u) + t]!.val : W)) i * A read.val[e]!.val u i ⦄ := by
  have nD := degree_val; have nG := group_val; have big := w; have rk := H.rank
  set X : ℕ → ℕ → ℕ → W := fun c u => ntt fun t => (x.val[256 * (v.rank.val * col m first.val c + u) + t]!.val : W)
  unfold inner.summed inner.summed_loop0
  step as ⟨g, hg⟩
  rw [nG] at hg
  refine index_loop _ (fun k (s : Slice inner.primes.Batch × Slice inner.primes.Pairs × Slice inner.primes.Totals) => s.1.val.length = 256 ∧
    s.2.1.val.length = 256 * 13 ∧ Sum s.2.2.val read.val.length (min (13 * k) v.rank.val) fun e i c =>
      ∑ u ∈ range (min (13 * k) v.rank.val), X c u i * A read.val[e]!.val u i) _ _ _ _ (by simp) ⟨l4, hl, by simpa using (show Sum _ _ 0 (fun _ _ _ => 0) from h)⟩ ?_ ?_
  · rintro n it it' ⟨f, y, s⟩ hn e ⟨I, J, K⟩
    dsimp only at I J K
    simp only [inner.summed_loop0.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    rw [nG] at ha
    step as ⟨i, hi⟩
    refine spec_bind (Pₘ := fun z : Usize => z.val = min i.val 13) ?_ fun size hs => ?_
    · split
      · next c => have : i.val < inner.GROUP.val := c; step as ⟨z, hz⟩; omega
      · next c => have : ¬ i.val < inner.GROUP.val := c; exact (spec_ok _).2 (by omega)
    unfold inner.summed_loop0_loop0
    refine spec_bind (index_loop _ (fun k (z : Slice inner.primes.Batch × Slice inner.primes.Pairs) => z.1.val.length = 256 ∧ z.2.val.length = 256 * 13 ∧
      ∀ j < 256, ∀ u < k, ∀ c < 4, Paired 18 (z.2.val[13 * j + u]!).val[c]! (X c (a.val + u) j)) (fun z => z.1.val.length = 256 ∧ z.2.val.length = 256 * 13 ∧
      ∀ j < 256, ∀ u < size.val, ∀ c < 4, Paired 18 (z.2.val[13 * j + u]!).val[c]! (X c (a.val + u) j)) _ _ _ (by simp) ⟨I, J, by simp⟩ ?_ ?_) ?_
    · rintro u jt jt' ⟨f, y⟩ hu q ⟨K1, K2, K3⟩
      dsimp only at K1 K2 K3
      simp only [inner.summed_loop0_loop0.body, q, bind_tc_ok]
      have b1 : v.rank.val * first.val ≤ 39 * 2 ^ 10 := Nat.mul_le_mul rk.2 (by omega)
      step as ⟨j1, p1⟩; step as ⟨j2, p2⟩; step as ⟨j3, p3⟩
      refine spec_bind (batch_spec w _ j3 v.rank (by omega) (by omega)) fun b hb => ?_
      have hb (c) (hc : c < 4) : b.val[c]!.val = 256 * (v.rank.val * col m first.val c + (a.val + u.val)) ∧ col m first.val c < m := by
        have up : first.val + c < m → v.rank.val * (first.val + c + 1) ≤ v.rank.val * m := fun z => Nat.mul_le_mul_left _ z
        have dn : m ≤ first.val + c → v.rank.val * m ≤ v.rank.val * (first.val + c) := fun z => Nat.mul_le_mul_left _ z
        rw [hb c hc, col, Slice.len_val, Slice.length, lx, Nat.mul_assoc]
        simp only [Nat.mul_add, Nat.mul_one] at up dn
        by_cases z : first.val + c < m
        · have := up z; rw [if_pos z, if_pos (by omega), Nat.mul_add v.rank.val]; omega
        · have := dn (by omega); rw [if_neg z, if_neg (by omega)]; omega
      refine spec_bind (from_mut y u (by omega)) fun ⟨z, back⟩ ⟨⟨z1, _⟩, z3⟩ => ?_
      refine spec_bind (short_spec x b f z inner.GROUP K1 (fun c hc => ?_) hx (by omega) (by omega) (by simp only [Slice.length]; omega)) fun ⟨f', z'⟩ ⟨r1, r2, r3, r4⟩ => ?_
      · have : v.rank.val * (col m first.val c + 1) ≤ v.rank.val * m := Nat.mul_le_mul_left _ (hb c hc).2
        rw [(hb c hc).1, Slice.length, lx, Nat.mul_assoc]; rw [Nat.mul_add] at this; omega
      · obtain ⟨p, p'⟩ := z3 z' (r2.trans z1)
        rw [nG] at r3 r4
        refine (spec_ok _).2 ⟨_, rfl, r1, p.trans K2, fun j hj t ht c hc => ?_⟩
        dsimp only at *
        rw [p']
        by_cases d : t = u.val
        · rw [if_pos (by omega), show 13 * j + t - u.val = 13 * j by omega, d]
          have := r3 j hj c hc
          rwa [(hb c hc).1] at this
        · split
          · rw [r4 _ (by omega), ‹∀ i < _, z.val[i]! = _› _ (by omega), show u.val + (13 * j + t - u.val) = 13 * j + t by omega]
            exact K3 j hj t (by omega) c hc
          · exact K3 j hj t (by omega) c hc
    · rintro jt jt' ⟨f, y⟩ q K
      simp only [inner.summed_loop0_loop0.body, q, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, K⟩
    · rintro ⟨f', y'⟩ ⟨K1, K2, K3⟩
      refine spec_bind (products_spec w H read a size y' s hr few (by omega) (by omega) (by omega) K2 K3 K) fun s' hs' => (spec_ok _).2 ⟨_, rfl, K1, K2, ?_⟩
      rw [show min (13 * n.val) v.rank.val = a.val by omega] at hs'
      rw [show min (13 * (n.val + 1)) v.rank.val = a.val + size.val by omega]
      simpa only [sum_range_add] using hs'
  · rintro it it' ⟨f, y, s⟩ e ⟨I, J, K⟩
    simp only [inner.summed_loop0.body, e, bind_tc_ok]
    rw [show min (13 * g.val) v.rank.val = v.rank.val by omega] at K
    exact (spec_ok _).2 ⟨_, rfl, I, J, K⟩

end Refine.GlazeSamples.Inner.Outer
