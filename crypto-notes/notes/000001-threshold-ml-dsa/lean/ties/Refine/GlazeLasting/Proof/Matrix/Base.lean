import Refine.GlazeLasting.Statement.Matrix
import Refine.GlazeLasting.Proof.Use.Arith
import Refine.Glaze.Proof.Rotation.Loops
/-! # Rows, inner products and products of rows of the factor -/
noncomputable section
namespace Refine.GlazeLasting.Matrix
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar glaze_lasting Classical Finset
open Glaze.Rotation (bmod_small shl128)

theorem flat_row {α} [Inhabited α] {n} : ∀ (G : List (List α)) (r : ℕ), (∀ x ∈ G, x.length = n) → r < G.length → (G.flatten.drop (n * r)).take n = G[r]!
  | x :: G, 0, h, _ => by simp [← h x (by simp)]
  | x :: G, r + 1, h, l => by
    have := flat_row G r (fun y m => h y (by simp [m])) (by simpa using l)
    rw [List.flatten_cons, Nat.mul_succ, Nat.add_comm, ← List.drop_drop, List.drop_left' (h x (by simp)), this]; simp
theorem flat_length {α} {n} : ∀ (G : List (List α)), (∀ x ∈ G, x.length = n) → G.flatten.length = n * G.length
  | [], _ => rfl
  | x :: G, h => by simp only [List.flatten_cons, List.length_append, List.length_cons, h x (by simp), flat_length G fun y m => h y (by simp [m])]; ring
/-- The slice holds the n entries x, of size 733 at most. -/
def RowIs (s : Slice I16) (n : ℕ) (x : List ℤ) : Prop := s.length = n ∧ x.length = n ∧ n ≤ 16384 ∧ ∀ c < n, s.val[c]!.val = x[c]! ∧ |x[c]!| ≤ 733
theorem row_spec {m n G} (h : Is m n G) (r : Usize) (hr : r.val < 48) : matrix.Matrix.row m r ⦃ s => RowIs s n G[r.val]! ⦄ := by
  obtain ⟨⟨e, le⟩, ⟨l, all⟩, d⟩ := h
  have fl : m.g.val.length = n * 48 := by rw [← l, ← flat_length G fun x hx => (all x hx).1, ← d, List.length_map]
  have b : n * (r.val + 1) ≤ n * 48 := Nat.mul_le_mul_left _ hr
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

theorem widen {a : IScalarTy} (b : IScalarTy) (x : IScalar a) (h : a.numBits ≤ b.numBits) : (IScalar.cast b x).val = x.val := by
  obtain ⟨k, e⟩ : ∃ k, a.numBits = k + 1 := ⟨a.numBits - 1, by have := a.numBits_nonzero; omega⟩
  have := x.hBounds
  have p : ((2 ^ (k + 1) : ℕ) : ℤ) = 2 * 2 ^ k := by push_cast; ring
  rw [IScalar.cast_val_eq, min_eq_right h]
  rw [e, Nat.add_sub_cancel] at this
  rw [e]; exact Int.bmod_eq_of_le (by rw [p]; omega) (by rw [p]; omega)
theorem narrow (x : I64) (h : |x.val| < 2 ^ 31) : (IScalar.cast .I32 x).val = x.val := by rw [IScalar.cast_val_eq]; exact bmod_small (k := 31) h
theorem add32 (x y : I32) (h : |x.val + y.val| < 2 ^ 31) : (core.num.I32.wrapping_add x y).val = x.val + y.val := by
  rw [core.num.I32.wrapping_add_val_eq]; exact bmod_small (k := 31) h
theorem mul32 (x y : I32) (h : |x.val * y.val| < 2 ^ 31) : (core.num.I32.wrapping_mul x y).val = x.val * y.val := by
  rw [core.num.I32.wrapping_mul_val_eq]; exact bmod_small (k := 31) h
theorem add64 (x y : I64) (h : |x.val + y.val| < 2 ^ 63) : (core.num.I64.wrapping_add x y).val = x.val + y.val := by
  rw [core.num.I64.wrapping_add_val_eq]; exact bmod_small (k := 63) h
theorem mul64 (x y : I64) (h : |x.val * y.val| < 2 ^ 63) : (core.num.I64.wrapping_mul x y).val = x.val * y.val := by
  rw [core.num.I64.wrapping_mul_val_eq]; exact bmod_small (k := 63) h
theorem add128 (x y : I128) (h : |x.val + y.val| < 2 ^ 127) : (core.num.I128.wrapping_add x y).val = x.val + y.val := by
  rw [core.num.I128.wrapping_add_val_eq]; exact bmod_small (k := 127) h
theorem term_le {x y : ℤ} (hx : |x| ≤ 733) (hy : |y| ≤ 733) : |x * y| ≤ 537289 := by
  rw [abs_mul]; exact (mul_le_mul hx hy (abs_nonneg _) (by norm_num)).trans (by norm_num)
theorem sum_le {f : ℕ → ℤ} {b : ℤ} {n} (h : ∀ i < n, |f i| ≤ b) : |∑ i ∈ range n, f i| ≤ n * b :=
  (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ b fun i hi => h i (mem_range.1 hi)).trans (by simp))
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
theorem inner_le {a b n x y} (ha : RowIs a n x) (hb : RowIs b n y) : |inner x y| ≤ 16384 * 537289 := by
  have := sum_le (f := fun c => x[c]! * y[c]!) (b := 537289) (n := n) fun c hc => term_le (ha.2.2.2 c hc).2 (hb.2.2.2 c hc).2
  have := ha.2.2.1
  rw [inner, ha.2.1]; omega
theorem inner_spec {a b n x y} (ha : RowIs a n x) (hb : RowIs b n y) : matrix.inner a b ⦃ r => r.val = inner x y ⦄ := by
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
    exact ⟨_, rfl, by rw [h, inner, a2, show min n (2048 * k.val) = n by omega]⟩

/-- The slice holds a square of 48 rows. -/
def Sq (l : List I128) (L : Square) : Prop := l.length = 2304 ∧ ∀ i < 48, ∀ k < 48, l[48 * i + k]!.val = L i k
def Under (b : ℤ) (L : Square) : Prop := ∀ i < 48, ∀ k < 48, |L i k| ≤ b
theorem at_spec (l : Slice I128) {L} (h : Sq l.val L) (i k : Usize) (hi : i.val < 48) (hk : k.val < 48) {β} (f : I128 → Result β) (P)
    (hf : ∀ x : I128, x.val = L i.val k.val → f x ⦃ P ⦄) :
    (do let a ← params.MASKS * i; let b ← a + k; let x ← Slice.index_usize l b; f x) ⦃ P ⦄ := by
  have := usize_big; have := masks_val; have := h.1
  step as ⟨a, ha⟩
  rw [masks_val] at ha
  step as ⟨b, hb⟩
  step as ⟨x, hx⟩
  exact hf x (by rw [← h.2 _ hi _ hk, hx, getElem!_pos l.val _ (by omega)]; congr 2; omega)
theorem prod_le {L i j k} (u : Under (2 ^ 39) L) (hi : i < 48) (hj : j < 48) (hk : k < 48) : |L i k * L j k| ≤ 2 ^ 78 := by
  rw [abs_mul]; exact (mul_le_mul (u i hi k hk) (u j hj k hk) (abs_nonneg _) (by norm_num)).trans (by norm_num)
theorem sum_prod_le {L i j c} (u : Under (2 ^ 39) L) (hi : i < 48) (hj : j < 48) (hc : c ≤ 48) : |∑ k ∈ range c, L i k * L j k| ≤ 48 * 2 ^ 78 := by
  have := sum_le (f := fun k => L i k * L j k) (n := c) fun k hk => prod_le u hi hj (by omega)
  omega
theorem product_spec (l : Slice I128) {L} (h : Sq l.val L) (u : Under (2 ^ 39) L) (i j c : Usize) (hi : i.val < 48) (hj : j.val < 48) (hc : c.val ≤ 48) :
    matrix.product l i j c ⦃ r => r.val = ∑ k ∈ range c.val, L i.val k * L j.val k ⦄ := by
  unfold matrix.product matrix.product_loop
  refine index_loop _ (fun k (s : I128) => s.val = ∑ k ∈ range k, L i.val k * L j.val k) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro k it it' s hk e hs
    simp only [matrix.product_loop.body, e, bind_tc_ok]
    refine at_spec l h i k hi (by omega) _ _ fun x hx => at_spec l h j k hj (by omega) _ _ fun y hy => ?_
    have p := abs_le.1 (prod_le u hi hj (k := k.val) (by omega))
    have q := abs_le.1 (sum_prod_le u hi hj (c := k.val + 1) (by omega))
    rw [sum_range_succ, ← hs] at q
    rw [← hx, ← hy] at p q
    step as ⟨z, hz⟩
    step as ⟨o, ho⟩
    exact ⟨_, rfl, by rw [sum_range_succ, ho, hz, hs, hx, hy]⟩
  · intro it it' s e h
    simp only [matrix.product_loop.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, h⟩
end Refine.GlazeLasting.Matrix
