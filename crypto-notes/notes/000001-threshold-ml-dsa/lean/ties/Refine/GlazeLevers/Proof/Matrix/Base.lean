import Refine.GlazeLevers.Statement.Matrix
import Refine.GlazeLasting.Proof.Matrix.Read
/-! # Classes, rows, inner products and products of rows of the factor -/
noncomputable section
namespace Refine.GlazeLevers.Matrix
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar glaze_lasting_levers Classical Finset
open GlazeLasting GlazeLasting.Matrix
open Glaze.Rotation (bmod_small shl128)
theorem sizes_le (c) : 47 ≤ (sizes c).rows ∧ (sizes c).rows ≤ 99 ∧ (sizes c).f ≤ 28 ∧ (sizes c).cap ≤ 65536 ∧ (sizes c).number ≤ 6 := by cases c <;> simp [sizes, kind]
theorem Is.few {m c n G} (h : Is m c n G) : G.length ≤ 99 := h.rows.1 ▸ (sizes_le c).2.1
theorem times_ok (x : U64) (k : U32) (h : k.val < 191) : class.times x k ⦃ _ => True ⦄ := by
  unfold class.times
  exact spec_bind (MoulinUnaided.Ring.pow2_spec k h) fun a _ => spec_mono (MoulinUnaided.Ring.mul_u64_spec a x) fun _ _ => trivial
theorem chain_ok (d) (x : U64) (k : U32) (h : k.val < 191) : class.chain d x k ⦃ _ => True ⦄ := by
  unfold class.chain
  exact spec_bind (times_ok x k h) fun _ _ => (spec_ok _).2 trivial
theorem disc (c : class.Class) : (read_discriminant c : Isize).val = (sizes c).number - 1 := by
  cases c <;> simp [read_discriminant, class.Class.read_discriminant, sizes, kind]
theorem disc_cast (t) (c : class.Class) : (IScalar.hcast t (read_discriminant c : Isize)).val = (sizes c).number - 1 := by
  have := IScalar.hcast_val_eq t (read_discriminant c : Isize)
  have b : 2 ^ 8 ≤ 2 ^ t.numBits := Nat.pow_le_pow_right (by norm_num) (by rcases System.Platform.numBits_eq with h | h <;> cases t <;> simp [UScalarTy.numBits, h])
  have n : 1 ≤ (sizes c).number ∧ (sizes c).number ≤ 6 := by cases c <;> simp [sizes, kind]
  rw [disc, Int.emod_eq_of_lt (by omega) (by have : ((2 ^ 8 : ℕ) : ℤ) ≤ ((2 ^ t.numBits : ℕ) : ℤ) := by exact_mod_cast b
                                             push_cast at this ⊢; omega)] at this
  omega
theorem constants_spec (c) : class.Class.constants c ⦃ k => k.rows.val = (sizes c).rows ∧ k.gram.val = (sizes c).f ∧ k.slots.val = (sizes c).cap ⦄ := by
  have T (x : U64) (k : U32) (h : k.val < 191) : ∃ y, class.times x k = ok y := let ⟨y, e, _⟩ := spec_imp_exists (times_ok x k h); ⟨y, e⟩
  have C (d) (x : U64) (k : U32) (h : k.val < 191) : ∃ y, class.chain d x k = ok y := let ⟨y, e, _⟩ := spec_imp_exists (chain_ok d x k h); ⟨y, e⟩
  choose t ht using T; choose u hu using C
  unfold class.Class.constants
  simp only [lift, bind_tc_ok]
  step as ⟨s, hs⟩
  rw [disc_cast] at hs
  have one (x : Usize) (e : x.val = ((sizes c).number - 1) % 3) : s = x := UScalar.eq_of_val_eq (hs.trans e.symm)
  cases c <;> simp (disch := decide) only [ht, hu, bind_tc_ok]
  exacts [by rw [one 0#usize (by simp [sizes, kind])]; simp [Array.index_usize, Array.make, sizes, kind], by rw [one 1#usize (by simp [sizes, kind])]; simp [Array.index_usize, Array.make, sizes, kind],
    by rw [one 2#usize (by simp [sizes, kind])]; simp [Array.index_usize, Array.make, sizes, kind], by rw [one 0#usize (by simp [sizes, kind])]; simp [Array.index_usize, Array.make, sizes, kind],
    by rw [one 1#usize (by simp [sizes, kind])]; simp [Array.index_usize, Array.make, sizes, kind], by rw [one 2#usize (by simp [sizes, kind])]; simp [Array.index_usize, Array.make, sizes, kind]]
/-- The slice holds the n entries x, of size 733 at most. -/
def RowIs (s : Slice I16) (n : ℕ) (x : List ℤ) : Prop := s.length = n ∧ x.length = n ∧ n ≤ 65536 ∧ ∀ c < n, s.val[c]!.val = x[c]! ∧ |x[c]!| ≤ 733
theorem row_spec {m c n G} (h : Is m c n G) (r : Usize) (hr : r.val < G.length) : matrix.Matrix.row m r ⦃ s => RowIs s n G[r.val]! ⦄ := by
  have top := h.few
  obtain ⟨⟨-, -, e, le⟩, ⟨l, all⟩, d⟩ := h
  have fl : m.g.val.length = n * G.length := by rw [← flat_length G fun x hx => (all x hx).1, ← d, List.length_map]
  have b : n * (r.val + 1) ≤ n * G.length := Nat.mul_le_mul_left _ hr
  have b0 : n * G.length ≤ 65536 * 99 := Nat.mul_le_mul le top
  have := usize_big
  have mem : G[r.val]! ∈ G := by rw [getElem!_pos G _ (by omega)]; exact List.getElem_mem _
  unfold matrix.Matrix.row
  have b' : n * (r.val + 1) = n * r.val + n := by ring
  step as ⟨i, hi⟩
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  rw [e] at hi; rw [e, h1] at h2
  step as ⟨s, hs, hl⟩
  have key : s.val.map (·.val) = G[r.val]! := by
    rw [← flat_row G r.val (fun x hx => (all x hx).1) (by omega), ← d, hs, List.slice, hi, h2, List.map_take, List.map_drop]
    congr 1; omega
  have ln : s.val.length = n := by rw [← (all _ mem).1, ← key, List.length_map]
  refine ⟨ln, (all _ mem).1, le, fun c hc => ⟨?_, (all _ mem).2 _ ?_⟩⟩
  · rw [← key, getElem!_pos s.val c (by omega), getElem!_pos _ c (by simpa [ln] using hc), List.getElem_map]
  · rw [getElem!_pos _ c (by rw [(all _ mem).1]; exact hc)]; exact List.getElem_mem _

theorem part_spec (a b : Slice I16) (f g : ℕ → ℤ) (la : a.length ≤ 2048) (lb : b.length = a.length)
    (ha : ∀ c < a.length, a.val[c]!.val = f c ∧ |f c| ≤ 733) (hb : ∀ c < a.length, b.val[c]!.val = g c ∧ |g c| ≤ 733) :
    matrix.inner_loop0_loop0 ⟨0#usize, a.len⟩ 0#i32 a b ⦃ s => s.val = ∑ c ∈ range a.length, f c * g c ⦄ := by
  unfold matrix.inner_loop0_loop0
  refine index_loop _ (fun k (s : I32) => s.val = ∑ c ∈ range k, f c * g c) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' s hi e h
    have hi : i.val < a.length := by simpa using hi
    simp only [matrix.inner_loop0_loop0.body, e, bind_tc_ok, lift]
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    obtain ⟨a1, a2⟩ := ha _ hi; obtain ⟨b1, b2⟩ := hb _ hi
    rw [getElem!_pos a.val _ hi, ← hx] at a1; rw [getElem!_pos b.val _ (lb ▸ hi :), ← hy] at b1
    have t := term_le a2 b2
    have u := sum_le (f := fun c => f c * g c) (b := 537289) (n := i.val + 1) fun c hc => term_le (ha c (by omega)).2 (hb c (by omega)).2
    refine ⟨_, rfl, ?_⟩
    rw [sum_range_succ] at u ⊢
    have c1 : (IScalar.cast .I32 x).val = f i.val := by rw [widen .I32 x (by decide), a1]
    have c2 : (IScalar.cast .I32 y).val = g i.val := by rw [widen .I32 y (by decide), b1]
    rw [add32 _ _ (by rw [mul32 _ _ (by rw [c1, c2]; omega), c1, c2, h]; push_cast at u; omega), mul32 _ _ (by rw [c1, c2]; omega), c1, c2, h]
  · intro it it' s e h
    simp only [matrix.inner_loop0_loop0.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, by simpa using h⟩
theorem inner_le {a b n x y} (ha : RowIs a n x) (hb : RowIs b n y) : |Matrix.inner x y| ≤ 65536 * 537289 := by
  have := sum_le (f := fun c => x[c]! * y[c]!) (b := 537289) (n := n) fun c hc => term_le (ha.2.2.2 c hc).2 (hb.2.2.2 c hc).2
  have := ha.2.2.1
  rw [Matrix.inner, ha.2.1]; omega
theorem inner_spec {a b n x y} (ha : RowIs a n x) (hb : RowIs b n y) : matrix.inner a b ⦃ r => r.val = Matrix.inner x y ⦄ := by
  obtain ⟨a1, a2, a3, a4⟩ := ha; obtain ⟨b1, b2, -, b4⟩ := hb
  have run : matrix.RUN.val = 2048 := by simp [matrix.RUN]
  have := usize_big
  unfold matrix.inner matrix.inner_loop0
  step as ⟨k, hk⟩
  have hk : k.val = (n + 2047) / 2048 := by rw [hk, run]; simp only [Slice.len_val, a1]; omega
  refine index_loop _ (fun j (s : I128) => s.val = ∑ c ∈ range (min n (2048 * j)), x[c]! * y[c]!) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' s hi e h
    simp only [matrix.inner_loop0.body, e, bind_tc_ok, lift]
    step as ⟨f, hf⟩
    rw [run] at hf
    step as ⟨d, hd⟩
    have upto : (if d < matrix.RUN then ok a.len else f + matrix.RUN : Result Usize) ⦃ t => t.val = min n (2048 * (i.val + 1)) ⦄ := by
      split <;> rename_i c <;> rw [UScalar.lt_equiv] at c
      · simp only [spec_ok, Slice.len_val] at *; omega
      · step as ⟨t, ht⟩; simp only [Slice.len_val] at *; omega
    step with upto as ⟨t, ht⟩
    step as ⟨a', ea, la⟩
    step as ⟨b', eb, lb⟩
    have get (u u' : Slice I16) (e : u'.val = u.val.slice f.val t.val) (l : u.val.length = n) (c) (hc : c < t.val - f.val) : u'.val[c]! = u.val[f.val + c]! := by
      rw [e, List.slice, getElem!_pos _ c (by simp; omega), getElem!_pos u.val _ (by omega)]; simp
    step with part_spec a' b' (fun c => x[f.val + c]!) (fun c => y[f.val + c]!) (by omega) (by omega)
      (fun c hc => by rw [get a a' ea a1 c (by omega)]; exact a4 _ (by omega)) (fun c hc => by rw [get b b' eb b1 c (by omega)]; exact b4 _ (by omega)) as ⟨p, hp⟩
    have whole : ∑ c ∈ range t.val, x[c]! * y[c]! = s.val + p.val := by
      rw [h, hp, show t.val = f.val + a'.length by omega, sum_range_add, show min n (2048 * i.val) = f.val by omega]
    have u := sum_le (f := fun c => x[c]! * y[c]!) (b := 537289) (n := t.val) fun c hc => term_le (a4 c (by omega)).2 (b4 c (by omega)).2
    have c1 : (IScalar.cast .I128 p).val = p.val := widen .I128 p (by decide)
    rw [whole, abs_le] at u
    step as ⟨o, ho⟩
    exact ⟨_, rfl, by rw [← ht, whole, ho, c1]⟩
  · intro it it' s e h
    simp only [matrix.inner_loop0.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, by rw [h, Matrix.inner, a2, show min n (2048 * k.val) = n by omega]⟩

/-- The slice holds a square of m rows. -/
def Sq (m : ℕ) (l : List I128) (L : Square) : Prop := l.length = m * m ∧ ∀ i < m, ∀ k < m, l[m * i + k]!.val = L i k
def Under (m : ℕ) (b : ℤ) (L : Square) : Prop := ∀ i < m, ∀ k < m, |L i k| ≤ b
theorem place_lt {m i k : ℕ} (hi : i < m) (hk : k < m) : m * i + k < m * m := by
  have : m * (i + 1) ≤ m * m := Nat.mul_le_mul_left _ hi
  rw [Nat.mul_succ] at this; omega
theorem place_inj {m i k i' k' : ℕ} (hk : k < m) (hk' : k' < m) (e : m * i + k = m * i' + k') : i = i' ∧ k = k' := by
  have a := congrArg (· / m) e; have b := congrArg (· % m) e
  have p : 0 < m := by omega
  simp only [Nat.mul_add_div p, Nat.div_eq_of_lt hk, Nat.div_eq_of_lt hk', Nat.mul_add_mod, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hk'] at a b
  exact ⟨by omega, b⟩
theorem at_spec (l : Slice I128) (m : Usize) (hm : m.val ≤ 99) {L} (h : Sq m.val l.val L) (i k : Usize) (hi : i.val < m.val) (hk : k.val < m.val) {β}
    (f : I128 → Result β) (P) (hf : ∀ x : I128, x.val = L i.val k.val → f x ⦃ P ⦄) :
    (do let a ← m * i; let b ← a + k; let x ← Slice.index_usize l b; f x) ⦃ P ⦄ := by
  have := usize_big; have := h.1; have := place_lt hi hk; have : m.val * m.val ≤ 99 * 99 := Nat.mul_le_mul hm hm
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨x, hx⟩
  exact hf x (by rw [← h.2 _ hi _ hk, hx, getElem!_pos l.val _ (by omega)]; congr 2; omega)
theorem prod_le {m L i j k} (u : Under m (2 ^ 40) L) (hi : i < m) (hj : j < m) (hk : k < m) : |L i k * L j k| ≤ 2 ^ 80 := by
  rw [abs_mul]; exact (mul_le_mul (u i hi k hk) (u j hj k hk) (abs_nonneg _) (by norm_num)).trans (by norm_num)
theorem sum_prod_le {m L i j c} (hm : m ≤ 99) (u : Under m (2 ^ 40) L) (hi : i < m) (hj : j < m) (hc : c ≤ m) : |∑ k ∈ range c, L i k * L j k| ≤ 99 * 2 ^ 80 := by
  have := sum_le (f := fun k => L i k * L j k) (n := c) fun k hk => prod_le u hi hj (by omega)
  omega
theorem product_spec (l : Slice I128) (m : Usize) (hm : m.val ≤ 99) {L} (h : Sq m.val l.val L) (u : Under m.val (2 ^ 40) L) (i j c : Usize)
    (hi : i.val < m.val) (hj : j.val < m.val) (hc : c.val ≤ m.val) :
    matrix.product l m i j c ⦃ r => r.val = ∑ k ∈ range c.val, L i.val k * L j.val k ⦄ := by
  unfold matrix.product matrix.product_loop
  refine index_loop _ (fun k (s : I128) => s.val = ∑ k ∈ range k, L i.val k * L j.val k) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro k it it' s hk e hs
    simp only [matrix.product_loop.body, e, bind_tc_ok]
    refine at_spec l m hm h i k hi (by omega) _ _ fun x hx => at_spec l m hm h j k hj (by omega) _ _ fun y hy => ?_
    have p := abs_le.1 (prod_le u hi hj (k := k.val) (by omega))
    have q := abs_le.1 (sum_prod_le hm u hi hj (c := k.val + 1) (by omega))
    rw [sum_range_succ, ← hs] at q
    rw [← hx, ← hy] at p q
    step as ⟨z, hz⟩
    step as ⟨o, ho⟩
    exact ⟨_, rfl, by rw [sum_range_succ, ho, hz, hs, hx, hy]⟩
  · intro it it' s e h
    simp only [matrix.product_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, h⟩
end Refine.GlazeLevers.Matrix
