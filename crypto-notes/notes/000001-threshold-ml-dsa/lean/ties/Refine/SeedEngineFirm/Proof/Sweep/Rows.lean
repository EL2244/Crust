import Refine.SeedEngineFirm.Proof.Sweep.Cells
import Refine.SeedEngineFirm.Proof.Sweep.Tables
import Refine.SeedEngine.Proof.Kernels.Narrow
/-! # The rows of a job, and mutable parts of lists -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Pass
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Classical Finset
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.firm.sweep (Logs Table Job Drawn Units)

variable {J : Job} {t d : ℕ}

/-- The lengths of the rows from number t on, the units before row d, and the units of row d in the stream z. -/
def lensFrom (J : Job) (t : ℕ) : List ℕ := (nats J.lens.val).drop t
def pre (l : List ℕ) (d : ℕ) : ℕ := (l.take d).sum
def seedRow (J : Job) (t : ℕ) (z : ℕ → ℕ) (d u : ℕ) : ℕ :=
  if u < (lensFrom J t)[d]! then z (J.«at».val + pre (lensFrom J t) d + u) else 0
/-- The length of the first row, the count of rows, and the units from row t on. -/
def len0 (J : Job) : ℕ := (nats J.lens.val)[0]!
def rows (J : Job) : ℕ := J.lens.val.length
def units (J : Job) (t : ℕ) : ℕ := (lensFrom J t).sum
/-- The sizes of a job. -/
structure Sized (J : Job) : Prop where
  kind : J.«class».val < 5
  len : 0 < len0 J ∧ len0 J < 2 ^ 43
  count : 0 < rows J ∧ rows J ≤ 32
  most : ∀ n ∈ nats J.lens.val, n ≤ len0 J
  place : J.«at».val < 2 ^ 55
  single : rows J = 1 ∨ J.own = false ∧ J.«class».val < 4 ∧ (J.«class».val = 2 → 3 ∣ J.«at».val ∧ ∀ n ∈ nats J.lens.val, 3 ∣ n)
  own : J.own = true → J.«class».val < 3
theorem sized_of {k meets f s} (h : JobOk k meets J f s) : Sized J := by
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := h.sizes
  refine ⟨h1, h2, ⟨Nat.pos_of_ne_zero fun e => ?_, h3⟩, h4, h5, h.single.imp_left (·.1), h.own⟩
  rw [rows, List.length_eq_zero_iff] at e
  simp [e, nats] at h2

theorem pre_zero (l : List ℕ) : pre l 0 = 0 := rfl
theorem pre_succ (l : List ℕ) (d : ℕ) : pre l (d + 1) = pre l d + l[d]! := by
  by_cases h : d < l.length
  · rw [pre, List.sum_take_succ _ _ h, getElem!_pos l d h, pre]
  · rw [pre, pre, List.take_of_length_le (by omega), List.take_of_length_le (by omega), getElem!_neg l d h]; rfl
theorem pre_le (l : List ℕ) (d : ℕ) : pre l d ≤ l.sum := by
  rw [← List.sum_take_add_sum_drop l d]; exact Nat.le_add_right ..
theorem pre_all {l : List ℕ} (h : l.length ≤ d) : pre l d = l.sum := by rw [pre, List.take_of_length_le h]
theorem lens_length (J : Job) (t : ℕ) : (lensFrom J t).length = rows J - t := by simp [lensFrom, rows]
theorem lens_get (J : Job) (t d : ℕ) : (lensFrom J t)[d]! = (J.lens.val[t + d]!).val := by rw [lensFrom, get_drop, Gr.nats_at]
theorem lens_past (h : rows J ≤ t + d) : (lensFrom J t)[d]! = 0 := getElem!_neg _ _ (by rw [lens_length]; omega)
theorem lens_all {p : ℕ → Prop} (h0 : p 0) (h : ∀ n ∈ nats J.lens.val, p n) (t d : ℕ) : p (lensFrom J t)[d]! := by
  by_cases c : t + d < rows J
  · rw [lensFrom, get_drop]; exact get_of_all h (by simpa [rows] using c)
  · rwa [lens_past (by omega)]
theorem Sized.le (h : Sized J) (t d : ℕ) : (lensFrom J t)[d]! ≤ len0 J := lens_all (p := (· ≤ len0 J)) (Nat.zero_le _) h.most t d
theorem Sized.pre_le (h : Sized J) (t d : ℕ) : pre (lensFrom J t) d ≤ d * len0 J := by
  induction d with
  | zero => simp [pre_zero]
  | succ d ih => rw [pre_succ, Nat.succ_mul]; exact Nat.add_le_add ih (h.le t d)
theorem Sized.units_lt (h : Sized J) (t : ℕ) : units J t < 2 ^ 48 := by
  have := h.pre_le t 32
  rw [pre_all (by rw [lens_length]; have := h.count; omega)] at this
  have := h.len
  unfold units; omega
theorem seedRow_past (z : ℕ → ℕ) (h : rows J ≤ t + d) (u : ℕ) : seedRow J t z d u = 0 := by rw [seedRow, lens_past h, if_neg (by omega)]
theorem units_pos (h : 0 < units J t) : t < rows J := by
  by_contra c
  rw [units, List.eq_nil_of_length_eq_zero (l := lensFrom J t) (by rw [lens_length]; omega)] at h
  simp at h
theorem seedRow_none (z : ℕ → ℕ) (h : units J t = 0) (d u : ℕ) : seedRow J t z d u = 0 := by
  have := pre_le (lensFrom J t) (d + 1)
  rw [pre_succ] at this
  rw [seedRow, if_neg (by unfold units at h; omega)]
theorem single_units (h : rows J = 1) : units J 0 = len0 J ∧ (lensFrom J 0)[0]! = len0 J := by
  rw [units, ← pre_all (d := 1) (by rw [lens_length]; omega), pre_succ, pre_zero, zero_add]
  exact ⟨rfl, rfl⟩
theorem units_spec (W : Words64) (h : Sized J) (t : Usize) : Job.units J t ⦃ r => r.val = units J t.val ⦄ := by
  have := umax W
  have := h.units_lt t.val
  unfold Job.units Job.units_loop
  refine span_loop stepsSize _ (fun i (s : Usize) => s.val = pre (lensFrom J t.val) (i - t.val)) _ _ _ _ (by simp [pre_zero]) ?_ ?_
  · intro i it it' s h1 h2 nx g
    have := pre_le (lensFrom J t.val) (i.val - t.val + 1)
    rw [pre_succ, lens_get, show t.val + (i.val - t.val) = i.val by omega] at this
    simp only [Job.units_loop.body, nx, bind_tc_ok]
    refine spec_bind (cell_spec J.lens i h2) fun a ha => ?_
    have : s.val + a.val < 2 ^ 48 := by rw [ha]; unfold units at *; omega
    step as ⟨r, hr⟩
    exact .inl ⟨_, rfl, by rw [hr, show i.val + 1 - t.val = i.val - t.val + 1 by omega, pre_succ, lens_get, g, ha]; congr 3; omega⟩
  · intro it it' s nx g
    simp only [Job.units_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g.trans (pre_all (by rw [lens_length, rows]; simp))⟩

variable {T β : Type}
/-- &mut v[a..][..n] -/
theorem part_mut [Inhabited T] (v : alloc.vec.Vec T) (a n : Usize) (h : a.val + n.val ≤ v.val.length)
    {f : Slice T → (Slice T → Slice T) → (Slice T → alloc.vec.Vec T) → Result β} {post : β → Prop}
    (hf : ∀ s b1 b0, s.val.length = n.val → (∀ j < n.val, s.val[j]! = v.val[a.val + j]!) → (∀ u : Slice T, u.val.length = n.val →
      (b0 (b1 u)).val.length = v.val.length ∧ ∀ j, (b0 (b1 u)).val[j]! = if a.val ≤ j ∧ j < a.val + n.val then u.val[j - a.val]! else v.val[j]!) →
      f s b1 b0 ⦃ post ⦄) :
    (do let (s, b0) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice T) v { start := a }
        let (s1, b1) ← core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice T) s { «end» := n }
        f s1 b1 b0) ⦃ post ⦄ := by
  step as ⟨s, b0, h1, h2, h3⟩
  have : n.val ≤ s.length := by rw [h2]; show _ ≤ v.val.length - _; omega
  step as ⟨u, b1, h4, h5, h6⟩
  refine hf u b1 b0 h5 (fun j hj => by rw [h4, h1]; simp [List.slice, hj]) fun y hy => ?_
  rw [h3, h6, h1, Reader.put_twice _ _ _ (by omega)]
  exact ⟨by simp, fun j => hy ▸ get_put _ _ (by omega) j⟩
theorem part_slice [Inhabited T] (v : Slice T) (a n : Usize) (h : a.val + n.val ≤ v.val.length)
    {f : Slice T → (Slice T → Slice T) → (Slice T → Slice T) → Result β} {post : β → Prop}
    (hf : ∀ s b1 b0, s.val.length = n.val → (∀ j < n.val, s.val[j]! = v.val[a.val + j]!) → (∀ u : Slice T, u.val.length = n.val →
      (b0 (b1 u)).val.length = v.val.length ∧ ∀ j, (b0 (b1 u)).val[j]! = if a.val ≤ j ∧ j < a.val + n.val then u.val[j - a.val]! else v.val[j]!) →
      f s b1 b0 ⦃ post ⦄) :
    (do let (s, b0) ← core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice T) v { start := a }
        let (s1, b1) ← core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice T) s { «end» := n }
        f s1 b1 b0) ⦃ post ⦄ := by
  step as ⟨s, b0, h1, h2, h3⟩
  have : n.val ≤ s.length := by rw [h2]; show _ ≤ v.val.length - _; omega
  step as ⟨u, b1, h4, h5, h6⟩
  refine hf u b1 b0 h5 (fun j hj => by rw [h4, h1]; simp [List.slice, hj]) fun y hy => ?_
  rw [h3, h6, h1, Reader.put_twice _ _ _ (by omega)]
  exact ⟨by simp, fun j => hy ▸ get_put _ _ (by omega) j⟩
/-- Whole pieces of N bytes. -/
theorem chunks (N : Usize) (hN : 0 < N.val) (b : Slice U8) : core.slice.Slice.as_chunks N b ⦃ c _ => c.val.length = b.val.length / N.val ∧
    ∀ j < c.val.length, (c.val[j]!).val = (b.val.drop (N.val * j)).take N.val ⦄ := by
  obtain ⟨c, r, e, h⟩ := Kernels.chunks_spec N hN b
  rw [e]; exact (spec_ok _).2 h
/-- The bytes b hold n units of N bytes, which are z a, z (a + 1), ... -/
def HasUnits (N : ℕ) (b : List U8) (z : ℕ → ℕ) (a n : ℕ) : Prop :=
  N * n ≤ b.length ∧ ∀ u < n, number (bytes ((b.drop (N * u)).take N)) = z (a + u)
/-- The pieces of a row. -/
theorem row_chunks (N : Usize) (hN : 0 < N.val) (b : Slice U8) {z a n} (h : HasUnits N.val b.val z a n) (lo hi : Usize) {p k : ℕ} (h1 : lo.val = N.val * p)
    (h2 : hi.val = N.val * (p + k)) (hk : p + k ≤ n) {f : Slice (Array U8 N) → Result β} {post : β → Prop}
    (hf : ∀ c : Slice (Array U8 N), c.val.length = k → (∀ j < k, number (bytes (c.val[j]!).val) = z (a + p + j)) → f c ⦃ post ⦄) :
    (do let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) b { start := lo, «end» := hi }
        let (c, _) ← core.slice.Slice.as_chunks N s
        f c) ⦃ post ⦄ := by
  have := Nat.mul_le_mul_left N.val hk
  have := h.1
  rw [Nat.mul_add] at h2
  refine spec_bind (range_slice b lo hi (by omega) (by rw [Nat.mul_add] at *; omega)) fun s ⟨g, l⟩ => spec_bind (chunks N hN s) fun ⟨c, _⟩ ⟨lc, gc⟩ => ?_
  have lc : c.val.length = k := by rw [lc, l, h2, h1, Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ hN]
  refine hf c lc fun j hj => ?_
  have := row_le (n := N.val) hj
  rw [gc j (lc ▸ hj), g, add_assoc, ← h.2 _ (by omega), List.drop_take, List.take_take, List.drop_drop, min_eq_left (by rw [mul_comm N.val j, h2, h1, mul_comm _ k]; omega),
    h1, Nat.mul_add]

/-- The products in the Galois ring and modulo the large prime. -/
def Far (m : ℕ) (w : Weights) (v : Array U64 8#usize × U64) : Prop := IsZ m v.1 w.l ∧ Large.IsP v.2 w.g
open Refine.SeedEngine.Batch.Proof.Draw in
theorem broad_products {m : ℕ} {e} (he : IsSmall e m) (u : Slice Units) (f : ℕ → Weights) {n : ℕ} (hn : u.val.length = n) (h16 : n ≤ 16)
    (hf : ∀ i (h : i < u.val.length), IsUnits m u.val[i] (f i)) : firm.sweep.Broad.products e u ⦃ v => v.val.length = 2 ^ n ∧
      ∀ S < 2 ^ n, IsZ m (v.val[S]!).1 (fun a => bitsProd n (f · |>.l a) S) ∧ Large.IsP (v.val[S]!).2 (bitsProd n (f · |>.g) S) ⦄ := by
  unfold firm.sweep.Broad.products
  refine spec_bind (table_shl _ (by simp; omega)) fun i1 h1 => spec_bind (fromElem_spec _ _ rfl i1) fun out ho => ?_
  unfold firm.sweep.Broad.products_loop
  refine table_loop (n := n) _ (fun S v => IsZ m v.1 (fun a => bitsProd n (f · |>.l a) S) ∧ Large.IsP v.2 (bitsProd n (f · |>.g) S)) (gr.ONE, 1#u64) out
    (by rw [ho, h1]; simp [hn]) ?_ ?_ ?_
  · simp only [bitsProd_zero]
    exact ⟨isZ_one he.1, Large.isP_one⟩
  · intro S it it' v p1 hS ee lv p
    simp only [firm.sweep.Broad.products_loop.body, ee, bind_tc_ok]
    refine table_head v u S hn (by omega) p1 hS lv fun t ht low lt => ?_
    obtain ⟨r1, r2⟩ := p _ lt
    obtain ⟨-, -, -, f1, f2⟩ := hf t ht
    generalize v.val[S.val &&& (S.val - 1)]! = rest at *
    generalize u.val[t] = x at *
    obtain ⟨a1, a2⟩ := rest
    obtain ⟨b1, b2, b3, b4, b5⟩ := x
    refine spec_bind (mulZ he r1 f1) fun y1 q1 => spec_bind (Large.mulP _ _ r2 f2) fun y2 q2 => ?_
    step as ⟨o, back, _, hback⟩
    exact ⟨_, _, rfl, by rw [hback, alloc.vec.Vec.set_val_eq], by simpa only [low.prod (hn ▸ ht)] using q1, by rwa [low.prod (hn ▸ ht)]⟩
  · intro it it' v ee
    simp only [firm.sweep.Broad.products_loop.body, ee, bind_tc_ok]; rfl
/-- B gives the products of the factors f over each set of n holders. -/
def IsBroad (m n : ℕ) (e : small.Small) (B : firm.sweep.Broad) (f : ℕ → Weights) : Prop :=
  ∀ U : U32, U.val < 2 ^ n → firm.sweep.Broad.of B e U ⦃ Far m (prodOn (members U.val) f) ⦄
theorem broad_spec {m n : ℕ} {e} (he : IsSmall e m) {T : Table} {f} (h : IsTable m n T f) (hn : n ≤ 32) : firm.sweep.Broad.new e T ⦃ B => IsBroad m n e B f ⦄ := by
  obtain ⟨hh, hl, hf⟩ := h.factors
  unfold firm.sweep.Broad.new
  step as ⟨a, ha, la⟩
  have la : a.val.length = T.half.val := la
  refine spec_bind (broad_products he a f la (by omega) fun i h => ?_) fun low h1 => ?_
  · have := hf i (by omega)
    simpa [ha, List.slice] using this
  step as ⟨b, hb, lb⟩
  have lb : b.val.length = n - T.half.val := hl ▸ lb
  refine spec_bind (broad_products he b (fun i => f (T.half.val + i)) lb (by omega) fun i h => ?_) fun high h2 => (spec_ok _).2 fun U hU => ?_
  · have := hf (T.half.val + i) (by omega)
    simpa [hb] using this
  obtain ⟨u1, u2⟩ := halves_lt (h := T.half.val) (by omega) hU
  unfold firm.sweep.Broad.of
  refine table_halves low high U T.half (by omega) (by omega) (by omega) ?_
  obtain ⟨r1, r2⟩ := h1.2 _ u1
  obtain ⟨s1, s2⟩ := h2.2 _ u2
  generalize low.val[U.val % 2 ^ T.half.val]! = x at *
  generalize high.val[U.val / 2 ^ T.half.val]! = y at *
  obtain ⟨a1, a2⟩ := x
  obtain ⟨b1, b2⟩ := y
  refine spec_bind (mulZ he r1 s1) fun y1 q1 => spec_bind (Large.mulP _ _ r2 s2) fun y2 q2 => (spec_ok _).2 ?_
  rw [prod_halves hn (by omega) hU] at q2
  exact ⟨⟨q1.1, fun a p q => (q1.2 a p q).trans (prod_halves hn (by omega) hU fun u => (f u).l a)⟩, q2⟩

end Refine.SeedEngineFirm.Proof.Pass
