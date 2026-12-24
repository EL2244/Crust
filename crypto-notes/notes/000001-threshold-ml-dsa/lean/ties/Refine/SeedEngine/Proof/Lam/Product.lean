import Refine.SeedEngine.Proof.Lam.Lists
import Refine.SeedEngine.Statement.Lam
/-! # Products of points, lane by lane -/
noncomputable section
namespace Refine.SeedEngine.Polys
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Finset Refine.SeedEngine.Proof
variable {W R : Type} [CommRing R] {I : lam.Word W} {φ : W → R} {x : R}

/-- The point in lane i of m planes with count words each, at z. -/
def laneAt (z : R) (m count : ℕ) (l : List U64) (i : ℕ) : R := sm z m fun c => rd (w64 R) l (c * count + i)
theorem laneG_at (m n count : ℕ) (l : List U64) (i : ℕ) : laneG m n count l i = laneAt (genG m n) m count l i :=
  sm_congr fun _ _ => (rd_w64 _ _).symm
theorem w64_add (h : (2 : R) ^ 64 = 0) (a b : U64) : w64 R (core.num.U64.wrapping_add a b) = w64 R a + w64 R b :=
  (spec_ok (core.num.U64.wrapping_add a b)).1 ((plain64.laws R h).add a b)
theorem block_apart {count c c' i : ℕ} (hi : i < count) (h : c' ≠ c) : c' * count + i < c * count ∨ (c + 1) * count ≤ c' * count + i := by
  rcases Nat.lt_or_gt_of_ne h with q | q
  · have := Nat.mul_le_mul_right count (Nat.succ_le_of_lt q); rw [Nat.succ_mul] at this; omega
  · have : (c + 1) * count ≤ c' * count := Nat.mul_le_mul_right count q; omega
theorem le_wordBits {n : ℕ} (h : n ≤ 64) : n ≤ wordBits n := by unfold wordBits; split <;> omega
theorem rows_zero {N : Usize} {z : Array W N} (h : ∀ i, rd φ z.val i = 0) (n a c : ℕ) : rd (cell φ a) (List.replicate n z) c = 0 :=
  rd_replicate (φ := cell φ a) _ (h a) c

section
variable (L : Laws I φ) (hw : ∀ a, I.wide a ⦃ r => w64 R r = φ a ⦄) (h64 : (2 : R) ^ 64 = 0)
include hw h64
theorem add_row_spec (plane : Slice U64) (row : Array W 256#usize) : lam.add_row I plane row ⦃ r => r.val.length = plane.val.length ∧
    ∀ j < plane.val.length, rd (w64 R) r.val j = rd (w64 R) plane.val j + cell φ j row ⦄ := by
  unfold lam.add_row lam.add_row_loop
  step as ⟨n, hn⟩
  refine spec_mono (put_loop (w64 R) (·.val) _ 0 (fun j => rd (w64 R) plane.val j + cell φ j row) _ _ _ (by simp) (by simp [hn]) ?_ ?_)
    fun r h => ⟨h.1, fun j hj => ?_⟩
  · intro i it it' t _ hi e hl h
    simp only [lam.add_row_loop.body, e, bind_tc_ok]
    step with get_slice (w64 R) as ⟨u, hu⟩
    step with get_array φ as ⟨v, hv⟩
    refine spec_bind (hw v) fun w ew => ?_
    simp only [lift, bind_tc_ok]
    step as ⟨y, hy⟩
    exact ⟨_, core.num.U64.wrapping_add u w, rfl, by simp [hy], by rw [w64_add h64, hu, ew, hv, h _ (by omega), cell]⟩
  · intro it it' t e
    simp [lam.add_row_loop.body, e]
  · rw [h.2]
    split
    · simp
    · rw [cell, rd_past (l := row.val) (by simp; scalar_tac), add_zero]
theorem add_rows_spec (m count g : Usize) (out : Slice U64) (rows : alloc.vec.Vec (Array W 256#usize)) (ho : out.val.length = m.val * count.val)
    (hr : m.val ≤ rows.val.length) (hg : 256 * g.val ≤ count.val) :
    lam.product_on_loop0_loop0 I ⟨0#usize, m⟩ out count rows g ⦃ r => r.val.length = out.val.length ∧ ∀ c < m.val, ∀ i < count.val,
      rd (w64 R) r.val (c * count.val + i) = rd (w64 R) out.val (c * count.val + i) +
        if 256 * g.val ≤ i then rd (cell φ (i - 256 * g.val)) rows.val c else 0 ⦄ := by
  unfold lam.product_on_loop0_loop0
  refine index_loop _ (fun k (r : Slice U64) => r.val.length = out.val.length ∧ ∀ c < m.val, ∀ i < count.val,
      rd (w64 R) r.val (c * count.val + i) = rd (w64 R) out.val (c * count.val + i) +
        if c < k ∧ 256 * g.val ≤ i then rd (cell φ (i - 256 * g.val)) rows.val c else 0) _ _ _ _ (by simp) ⟨rfl, fun c _ i _ => by simp⟩ ?_ ?_
  · rintro c it it' t hc e ⟨hl, ht⟩
    simp only [lam.product_on_loop0_loop0.body, e, bind_tc_ok]
    have b1 : (c.val + 1) * count.val ≤ m.val * count.val := Nat.mul_le_mul_right _ hc
    have b2 : (c.val + 1) * count.val = c.val * count.val + count.val := Nat.succ_mul ..
    have := out.property
    step as ⟨i0, e0⟩
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    rw [e3] at e4
    step as ⟨s, back, hs, ls, hb⟩
    have ls : s.val.length = i4.val - i2.val := ls
    step as ⟨p, hp⟩
    refine spec_bind (add_row_spec hw h64 s p) fun y ⟨ly, hy⟩ => (spec_ok _).2 ⟨_, rfl, by simp [hb, hl], fun c' hc' i hi => ?_⟩
    rw [hb, Slice.setSlice!_val, rd_setSlice _ _ _ _ (by omega)]
    by_cases q : c' = c.val
    · subst q
      split
      · rw [hy _ (by omega), hs, rd_slice, if_pos (by omega), show i2.val + (c.val * count.val + i - i2.val) = c.val * count.val + i by omega,
          ht _ hc' i hi, if_neg (by omega), if_pos (by omega), add_zero, hp, rd_get (φ := cell φ _)]
        congr 3; omega
      · rw [ht _ hc' i hi, if_neg (by omega), if_neg (by omega)]
    · have := block_apart hi q
      rw [if_neg (by omega), ht _ hc' i hi]
      congr 1
      exact if_congr (by omega) rfl rfl
  · rintro it it' t e ⟨hl, ht⟩
    simp only [lam.product_on_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hl, fun c hc i hi => by simpa [hc] using ht c hc i hi⟩
include L
theorem product_on_spec {m : ℕ} {z : R} (root : modulusE m z = 0) (e : small.Small) (he : IsSmall e m) (out u v : Slice U64) {count : ℕ}
    (ho : out.val.length = m * count) (hu : u.val.length = m * count) (hv : v.val.length = m * count) :
    lam.product_on I e out u v ⦃ r => r.val.length = m * count ∧ ∀ i < count,
      laneAt z m count r.val i = laneAt z m count out.val i + laneAt z m count u.val i * laneAt z m count v.val i ⦄ := by
  obtain ⟨em, m2, m8, lo, el⟩ := small_facts he
  have cl := clone_array (N := 256#usize) L.clone
  unfold lam.product_on lam.product_on_loop0
  step as ⟨n, hn⟩
  have en : n.val = count := by rw [hn]; simp [ho, em, Nat.mul_div_cancel_left _ (show 0 < m by omega)]
  step with zero_spec L as ⟨z0, _⟩
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ (cl _)) fun rows ⟨_, lr⟩ => ?_
  step with zero_spec L as ⟨z1, _⟩
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ (cl _)) fun a ⟨_, la⟩ => ?_
  step with zero_spec L as ⟨z2, _⟩
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ (cl _)) fun b ⟨_, lb⟩ => ?_
  step as ⟨groups, eg⟩
  refine spec_bind (index_loop _ (fun k (r : Slice U64 × alloc.vec.Vec (Array W 256#usize) × alloc.vec.Vec (Array W 256#usize) × alloc.vec.Vec (Array W 256#usize)) =>
      r.1.val.length = m * count ∧ r.2.1.val.length = 2 * m - 1 ∧ r.2.2.1.val.length = m ∧ r.2.2.2.val.length = m ∧ ∀ i < count,
      laneAt z m count r.1.val i = laneAt z m count out.val i + if i < 256 * k then laneAt z m count u.val i * laneAt z m count v.val i else 0)
    (fun r => r.1.val.length = m * count ∧ ∀ i < count,
      laneAt z m count r.1.val i = laneAt z m count out.val i + laneAt z m count u.val i * laneAt z m count v.val i) _ _ _ (by simp)
    ⟨ho, by scalar_tac, by scalar_tac, by scalar_tac, fun i _ => by simp⟩ ?_ ?_) ?_
  · rintro g it it' ⟨t, rows, a, b⟩ hg e' ⟨lt, lr, la, lb, ht⟩
    dsimp only at lt lr la lb ht
    simp only [lam.product_on_loop0.body, e', bind_tc_ok]
    have hg' : 256 * g.val ≤ count := by scalar_tac
    step with lend_vec as ⟨s, k0, es, f0⟩
    refine spec_bind (planes_spec L u g s (count := count) (by rw [es]; omega) (by rw [es, la, hu]) hg') fun s1 ⟨l1, h1⟩ => ?_
    step with lend_vec as ⟨s2, k1, es2, f1⟩
    refine spec_bind (planes_spec L v g s2 (count := count) (by rw [es2]; omega) (by rw [es2, lb, hv]) hg') fun s3 ⟨l3, h3⟩ => ?_
    step with lend_vec as ⟨s4, k2, es4, f2⟩
    step with zero_spec L as ⟨z3, hz⟩
    refine spec_bind (fill_spec s4 z3 (cl _)) fun s5 h5 => ?_
    step with lend_vec as ⟨s6, k3, es6, f3⟩
    rw [es, la] at l1 h1
    rw [es2, lb] at l3 h3
    rw [f2, h5, es4, lr] at es6
    have l6 : s6.val.length = 2 * m - 1 := by simp [es6]
    refine spec_bind (add_products_spec L z s6 _ _ (by simp only [deref_val, f0, f1]; omega)) fun s9 ⟨l9, h9⟩ => ?_
    simp only [deref_val, f0, f1, l1, l3, l6] at h9
    step with lend_vec as ⟨s10, k4, es10, f4⟩
    rw [f3] at es10
    refine spec_bind (lower_spec L root ⟨e.m, e.low⟩ he s10 (by rw [es10, l9, l6])) fun s11 ⟨l11, h11⟩ => ?_
    refine spec_bind (add_rows_spec hw h64 e.m n g t (k4 s11) (by rw [lt, em, en]) (by rw [f4, l11, es10, l9, l6]; omega) (by omega))
      fun y ⟨ly, hy⟩ => (spec_ok _).2 ⟨_, rfl, ly.trans lt, by rw [f4, l11, es10, l9, l6], by rw [f0, l1], by rw [f1, l3], fun i hi => ?_⟩
    rw [em, en, f4] at hy
    have step : laneAt z m count y.val i = laneAt z m count t.val i + if 256 * g.val ≤ i then sm z m (rd (cell φ (i - 256 * g.val)) s11.val) else 0 := by
      rw [laneAt, sm_congr fun c hc => hy c hc i hi, sm_add]
      congr 1
      split
      · rfl
      · exact sm_zero fun _ _ => rfl
    dsimp only
    rw [step, ht i hi, add_assoc]
    congr 1
    by_cases c1 : i < 256 * g.val
    · rw [if_pos c1, if_neg (by omega), if_pos (by omega), add_zero]
    · rw [if_neg c1, if_pos (by omega), zero_add]
      split
      · rw [h11, es10, h9, es6, sm_zero fun c _ => rows_zero hz _ _ c, zero_add, sm_congr fun c hc => h1 c hc _ (by omega),
          sm_congr fun c hc => h3 c hc _ (by omega)]
        simp only [show 256 * g.val + (i - 256 * g.val) = i by omega, hi, if_true]
        rfl
      · exact sm_zero fun c _ => cell_past _ (by simp; omega) c
  · rintro it it' ⟨t, rows, a, b⟩ e' ⟨lt, -, -, -, ht⟩
    simp only [lam.product_on_loop0.body, e', bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, lt, fun i hi => by rw [ht i hi, if_pos (by scalar_tac)]⟩
  · rintro ⟨t, rows, a, b⟩ h
    have wp := (L.wipes.arrays 256#usize).vec
    exact spec_bind (wp rows) fun _ _ => spec_bind (wp a) fun _ _ => spec_bind (wp b) fun _ _ => (spec_ok _).2 h
end
theorem Plain.wide' {w : ℕ} {val : W → ℕ} (P : Plain I w val) (R : Type) [CommRing R] (a : W) : I.wide a ⦃ r => w64 R r = num R val a ⦄ :=
  spec_mono (P.wide a) fun _ h => congrArg Nat.cast h
theorem Plain.product {w : ℕ} {val : W → ℕ} (P : Plain I w val) (hw : w ≤ 64) {m} (e : small.Small) (he : IsSmall e m) (out x y : Slice U64) {count : ℕ}
    (ho : out.val.length = m * count) (hx : x.val.length = m * count) (hy : y.val.length = m * count) :
    lam.product_on I e out x y ⦃ r => r.val.length = m * count ∧ ∀ k ≤ w, ∀ i < count,
      laneG m k count r.val i = laneG m k count out.val i + laneG m k count x.val i * laneG m k count y.val i ⦄ := by
  refine spec_mono (spec_all (n := w + 1) (by omega) fun k hk => product_on_spec (P.laws _ (two_pow_G m (n := k) (by omega))) (P.wide' _)
    (two_pow_G m (by omega)) (root_G m k) e he out x y ho hx hy) fun r h => ⟨(h 0 (by omega)).1, fun k hk i hi => ?_⟩
  simp only [laneG_at]
  exact (h k (by omega)).2 i hi

theorem add_product_spec (_ : Words64) {m} (e : small.Small) (he : IsSmall e m) (n : Usize) (out x y : Slice U64) {count : ℕ}
    (ho : out.val.length = m * count) (hx : x.val.length = m * count) (hy : y.val.length = m * count) :
    lam.add_product e out x y n ⦃ r => r.val.length = m * count ∧ ∀ w ≤ wordBits n.val, ∀ i < count,
      laneG m w count r.val i = laneG m w count out.val i + laneG m w count x.val i * laneG m w count y.val i ⦄ := by
  unfold lam.add_product wordBits
  split <;> rename_i c
  · rw [if_pos (by scalar_tac)]; exact plain32.product (by omega) e he out x y ho hx hy
  · rw [if_neg (by scalar_tac)]; exact plain64.product (by omega) e he out x y ho hx hy

end Refine.SeedEngine.Polys
