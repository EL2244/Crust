import Refine.LargeEngine.Proof.Points.Single
import Refine.LargeEngine.Proof.Matrices.Plain
/-! # The matrix over the values of a matrix of points -/
noncomputable section
namespace Refine.LargeEngine.Proof.Points
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Finset Refine.SeedEngine Refine.SeedEngine.Proof
open large_engine.base (Ring)
open Gr (aget)
open Roots (set_same set_other sget vmut')
variable {Self : Type} {ty : UScalarTy} {B : base.Base Self (UScalar ty)} {ρ : Ring}

/-- The cells in done hold their entries. -/
structure Partly (ρ : Ring) (M : Mat) (done : ℕ → ℕ → Prop) (m : base.Matrix) : Prop where
  rows : m.rows.val = M.rows
  cols : m.cols.val = M.cols
  length : m.at.val.length = M.rows * M.cols
  high : m.high.val = []
  good : ∀ a ∈ m.at.val, Good ρ a
  val : ∀ r < M.rows, ∀ c < M.cols, done r c → IsScalar ρ m.at.val[r * M.cols + c]! (M.val r c)
variable {M : Mat} {done done' : ℕ → ℕ → Prop} {m : base.Matrix}
theorem Partly.mono (h : Partly ρ M done m) (e : ∀ r < M.rows, ∀ c < M.cols, done' r c → done r c) : Partly ρ M done' m :=
  { h with val := fun r hr c hc d => h.val r hr c hc (e r hr c hc d) }
theorem cell_lt {r c rows cols : ℕ} (hr : r < rows) (hc : c < cols) : r * cols + c < rows * cols := by nlinarith
theorem Partly.put (h : Partly ρ M done m) {r c : ℕ} (hr : r < M.rows) (hc : c < M.cols) {p : Usize} (hp : p.val = r * M.cols + c) {v : U64}
    (hv : IsScalar ρ v (M.val r c)) : Partly ρ M (fun r' c' => done r' c' ∨ r' = r ∧ c' = c) { m with «at» := m.at.set p v } := by
  refine ⟨h.rows, h.cols, by simpa using h.length, h.high, fun a ha => ?_, fun r' hr' c' hc' d => ?_⟩ <;> dsimp only at *
  · rw [alloc.vec.Vec.set_val_eq] at ha
    rcases List.mem_or_eq_of_mem_set ha with e | rfl
    exacts [h.good a e, hv.1]
  · rw [alloc.vec.Vec.set_val_eq, hp]
    by_cases e : r * M.cols + c = r' * M.cols + c'
    · obtain rfl : r = r' := by rw [← block_div r hc, e, block_div r' hc']
      obtain rfl : c = c' := by omega
      rwa [set_same (h.length ▸ cell_lt hr hc)]
    · rw [set_other _ e]
      exact h.val r' hr' c' hc' (d.resolve_right fun ⟨e1, e2⟩ => e (by rw [e1, e2]))
theorem Partly.whole (h : Partly ρ M (fun _ _ => True) m) (caps : M.rows < 2 ^ 16 ∧ M.cols < 2 ^ 16) : IsMat ρ m M :=
  ⟨h.rows, h.cols, caps, h.length, .inl h.high, h.good, fun r hr c hc => by
    have : above ρ ((nats m.high.val).getD (r * M.cols + c) 0) = 0 := by rw [h.high]; cases ρ <;> simp [above, nats]
    rw [this, add_zero]
    exact (h.val r hr c hc trivial).2⟩

variable {y : List (Pt ρ)} {cols w i : Usize} (hw : w.val = coords ρ) (h1 : 1 ≤ cols.val) (cap : cols.val ≤ 512) (dvd : cols.val ∣ y.length)
  (cap' : y.length / cols.val ≤ 4096) (hi : i.val < y.length)
/-- The number of the point that cell (r, c) reads. -/
def owner (ρ : Ring) (cols r c : ℕ) : ℕ := r / coords ρ * cols + c / coords ρ
include hw h1 cap dvd cap' hi
theorem column_spec {column : Element} {f : ℕ → ℤ} (c : Usize) (hc : c.val < coords ρ) (hf : IsRow ρ column.val f)
    (e : elem ρ f = y.getD i.val 0 * zed ρ ^ c.val) (h : Partly ρ (expand ρ y cols.val) done m) :
    points.expand_loop0_loop0_loop0 ⟨0#usize, w⟩ cols w m i column c ⦃ r => Partly ρ (expand ρ y cols.val)
      (fun r' c' => done r' c' ∨ owner ρ cols.val r' c' = i.val ∧ c' % coords ρ = c.val) r ⦄ := by
  have le := coords_le ρ
  have row : i.val / cols.val < y.length / cols.val := Nat.div_lt_div_of_lt_of_dvd dvd hi
  have col : i.val % cols.val < cols.val := Nat.mod_lt _ h1
  have big := @usize_big
  unfold points.expand_loop0_loop0_loop0
  refine index_loop _ (fun d s => Partly ρ (expand ρ y cols.val)
    (fun r' c' => done r' c' ∨ owner ρ cols.val r' c' = i.val ∧ c' % coords ρ = c.val ∧ r' % coords ρ < d) s) _ _ _ _ (by simp)
    (h.mono fun _ _ _ _ d => d.resolve_right (by simp)) ?_ ?_
  · rintro d it it' s hd nx p
    have hd : d.val < coords ρ := hw ▸ hd
    have hr : i.val / cols.val * coords ρ + d.val < y.length / cols.val * coords ρ := cell_lt row hd
    have hc' : i.val % cols.val * coords ρ + c.val < cols.val * coords ρ := cell_lt col hc
    have b1 : y.length / cols.val * coords ρ ≤ 4096 * 8 := Nat.mul_le_mul cap' le
    have b2 : cols.val * coords ρ ≤ 512 * 8 := Nat.mul_le_mul cap le
    have b3 : (i.val / cols.val * coords ρ + d.val) * cols.val ≤ 4096 * 8 * 512 := Nat.mul_le_mul (by omega) cap
    have b4 : (i.val / cols.val * coords ρ + d.val) * cols.val * coords ρ ≤ 4096 * 8 * 512 * 8 := Nat.mul_le_mul b3 le
    simp only [points.expand_loop0_loop0_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair, aget column d (show _ < 8 by omega)]
    step as ⟨i2, e2⟩
    refine spec_bind (Usize.mul_spec (by rw [e2, hw]; omega)) fun i3 e3 => ?_
    rw [e2, hw] at e3
    refine spec_bind (Usize.add_spec (by omega)) fun i4 e4 => spec_bind (Usize.mul_spec (by rw [e4, e3]; omega)) fun i5 e5 => ?_
    rw [e4, e3] at e5
    refine spec_bind (Usize.mul_spec (by rw [e5, hw]; omega)) fun i6 e6 => ?_
    rw [e5, hw] at e6
    step as ⟨i7, e7⟩
    refine spec_bind (Usize.mul_spec (by rw [e7, hw]; omega)) fun i8 e8 => ?_
    rw [e7, hw] at e8
    refine spec_bind (Usize.add_spec (by omega)) fun i9 e9 => spec_bind (Usize.add_spec (by omega)) fun i10 e10 => ?_
    have hp : i10.val = (i.val / cols.val * coords ρ + d.val) * (cols.val * coords ρ) + (i.val % cols.val * coords ρ + c.val) := by
      rw [e10, e9, e6, e8, mul_assoc, add_assoc]
    simp only [vmut' s.at i10 (by rw [p.length, hp]; exact cell_lt hr hc'), bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, (p.put hr hc' hp (scalar_congr (row_eight.1 hf d.val (by omega)) ?_)).mono ?_⟩
    · rw [expand_val y _ _ _ hd hc, Nat.div_add_mod', ← e, coord_elem_mod f hd]
    · rintro r' - c' hc'' (t | ⟨t1, t2, t3⟩)
      · exact .inl (.inl t)
      rcases Nat.lt_succ_iff_lt_or_eq.1 t3 with t | t
      · exact .inl (.inr ⟨t1, t2, t⟩)
      have lt : c' / coords ρ < cols.val := Nat.div_lt_of_lt_mul (mul_comm cols.val _ ▸ hc'')
      rw [← t1, owner, block_div _ lt, block_mod _ lt, ← t, ← t2, Nat.div_add_mod', Nat.div_add_mod']
      exact .inr ⟨rfl, rfl⟩
  · rintro it it' s nx p
    simp only [points.expand_loop0_loop0_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, p.mono fun r' _ c' _ t => t.imp_right fun t => ⟨t.1, t.2, (Nat.mod_lt _ (coords_pos ρ)).trans_eq hw.symm⟩⟩
variable [L : Laws B ρ] (ne : ρ ≠ .Huge)
include ne
theorem block_spec {a : Element} (ha : IsElem ρ a (y.getD i.val 0)) (h : Partly ρ (expand ρ y cols.val) done m) :
    points.expand_loop0_loop0 B ⟨0#usize, w⟩ cols w m i a ⦃ r => Partly ρ (expand ρ y cols.val)
      (fun r' c' => done r' c' ∨ owner ρ cols.val r' c' = i.val) r ⦄ := by
  unfold points.expand_loop0_loop0
  refine index_loop _ (fun c (s : base.Matrix × Element) => Partly ρ (expand ρ y cols.val)
    (fun r' c' => done r' c' ∨ owner ρ cols.val r' c' = i.val ∧ c' % coords ρ < c) s.1 ∧
    ∃ f, IsRow ρ s.2.val f ∧ (c < coords ρ → elem ρ f = y.getD i.val 0 * zed ρ ^ c)) _ _ _ _ (by simp)
    ⟨h.mono fun _ _ _ _ d => d.resolve_right (by simp), _, ha, fun _ => by simp⟩ ?_ ?_
  · rintro c it it' ⟨s, column⟩ hc nx ⟨p, f, hf, e⟩
    dsimp only at p hf
    simp only [points.expand_loop0_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (column_spec hw h1 cap dvd cap' hi c (by omega) hf (e (by omega)) p) fun s1 p1 =>
      spec_bind (double_row hf fun _ => tame_of ne _) fun c1 h2 => (spec_ok _).2 ⟨_, rfl, p1.mono ?_, _, h2, fun lt => ?_⟩
    · rintro r' - c' - (t | ⟨t1, t2⟩)
      · exact .inl (.inl t)
      rcases Nat.lt_succ_iff_lt_or_eq.1 t2 with t | t
      exacts [.inl (.inr ⟨t1, t⟩), .inr ⟨t1, t⟩]
    · rw [elem_twice (by rintro rfl; rw [coords_Q] at lt; omega), e (by omega)]; ring
  · rintro it it' ⟨s, column⟩ nx ⟨p, -⟩
    simp only [points.expand_loop0_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, p.mono fun r' _ c' _ t => t.imp_right fun t => ⟨t, (Nat.mod_lt _ (coords_pos ρ)).trans_eq hw.symm⟩⟩
omit hw hi
theorem expand_spec {a : Slice Element} (ha : AreElems ρ a.val y) :
    points.expand B a cols ⦃ r => IsMat ρ r (expand ρ y cols.val) ∧ r.high.val = [] ⦄ := by
  obtain ⟨w, ew, hw⟩ := planes_ok ρ
  have le := coords_le ρ
  have hn : a.len.val = y.length := by simpa using elems_length ha
  have b1 : y.length / cols.val * coords ρ ≤ 4096 * 8 := Nat.mul_le_mul cap' le
  have b2 : cols.val * coords ρ ≤ 512 * 8 := Nat.mul_le_mul cap le
  have big := @usize_big
  unfold points.expand points.expand_loop0
  simp only [L.ring, ew, bind_tc_ok]
  refine spec_bind (Usize.div_spec _ (by omega)) fun i1 e1 => spec_bind (Usize.mul_spec (by rw [e1, hn, hw]; omega)) fun i2 e2 =>
    spec_bind (Usize.mul_spec (by rw [hw]; omega)) fun i3 e3 => ?_
  rw [e1, hn, hw] at e2
  rw [hw] at e3
  refine spec_bind (matrix_new i2 i3 (by omega) (by omega)) fun m ⟨hm, high⟩ => ?_
  have hm := hm ρ
  rw [e2, e3] at hm
  refine index_loop _ (fun i s => Partly ρ (expand ρ y cols.val) (fun r' c' => owner ρ cols.val r' c' < i) s) _ _ _ _ (by simp)
    ⟨hm.rows, hm.cols, hm.length, high, hm.good, by simp⟩ ?_ ?_
  · rintro i it it' s hi nx p
    simp only [points.expand_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair, sget a i (by have := elems_length ha; omega)]
    exact spec_bind (block_spec hw h1 cap dvd cap' (by omega) ne (elems_at ha (by omega)) p) fun s1 p1 =>
      (spec_ok _).2 ⟨_, rfl, p1.mono fun _ _ _ _ t => Nat.lt_succ_iff_lt_or_eq.1 t⟩
  · rintro it it' s nx p
    simp only [points.expand_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, Partly.whole (p.mono fun r hr c hc _ => ?_) hm.caps, p.high⟩
    rw [hn, ← Nat.div_mul_cancel dvd]
    exact cell_lt (Nat.div_lt_of_lt_mul (mul_comm _ (coords ρ) ▸ hr)) (Nat.div_lt_of_lt_mul (mul_comm _ (coords ρ) ▸ hc))

end Refine.LargeEngine.Proof.Points
