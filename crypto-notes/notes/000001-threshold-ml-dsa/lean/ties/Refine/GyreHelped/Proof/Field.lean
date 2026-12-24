import Refine.GyreHelped.Proof.Base
/-! # Inverses, the lock field and Lagrange weights -/
noncomputable section
namespace Refine.GyreHelped
open Aeneas Aeneas.Std Result Rust Classical Finset Common _root_.GyreHelped
open gyre_helped
open gyre_helped.wire (Abort)
open List (ofFn)

theorem neg_is {a x} (ha : Is a x) : field.neg a ⦃ r => Is r (-x) ⦄ := by
  unfold field.neg
  exact WP.spec_mono (sub_is (x := 0) rfl ha) fun r hr => by rwa [zero_sub] at hr
theorem pow_is {a x} (e : U32) (ha : Is a x) : field.pow a e ⦃ r => Is r (x ^ e.val) ⦄ := by
  unfold field.pow field.pow_loop
  refine loop.spec_decr_nat (fun s : U32 × U32 × U32 => s.2.2.val) (fun s : U32 × U32 × U32 => ∃ u v, Is s.1 u ∧ Is s.2.1 v ∧ u * v ^ s.2.2.val = x ^ e.val) _ _ _ ?_
    ⟨1, x, rfl, ha, one_mul _⟩
  rintro ⟨p, s, n⟩ ⟨u, v, h1, h2, h3⟩
  dsimp only at h1 h2 h3 ⊢
  unfold field.pow_loop.body
  split
  · step as ⟨i, hi⟩
    split
    · step with mul_is h1 h2 as ⟨r, hr⟩
      step with mul_is h2 h2 as ⟨b, hb⟩
      step as ⟨m, hm⟩
      refine ⟨⟨_, _, hr, hb, ?_⟩, by scalar_tac⟩
      rw [← h3, show n.val = 2 * m.val + 1 by scalar_tac]; ring
    · simp only [bind_tc_ok]
      step with mul_is h2 h2 as ⟨b, hb⟩
      step as ⟨m, hm⟩
      refine ⟨⟨_, _, h1, hb, ?_⟩, by scalar_tac⟩
      rw [← h3, show n.val = 2 * m.val by scalar_tac]; ring
  · simp only [WP.spec_ok]
    rw [← h3, show n.val = 0 by scalar_tac, pow_zero, mul_one]
    exact h1
theorem inverse_is {a x} (ha : Is a x) : field.inverse a ⦃ r => Is r x⁻¹ ⦄ := by
  unfold field.inverse mldsa.ring.Q
  step as ⟨e, he, _⟩
  refine WP.spec_mono (pow_is e ha) fun r hr => ?_
  rw [show e.val = q - 2 from by simpa [q] using he] at hr
  by_cases h : x = 0
  · rwa [h, zero_pow (by decide), ← inv_zero (G₀ := Fq), ← h] at hr
  · rwa [eq_inv_of_mul_eq_one_left (a := x ^ (q - 2)) (b := x) (by rw [← pow_succ]; exact ZMod.pow_card_sub_one_eq_one h)] at hr

theorem IsF.cell {a y} (h : IsF a y) (j : Fin 11) : Is a.val[j.val]! (coords y j) := Holds.ofFn_get h j
theorem isF_of {a : Array U32 11#usize} {y} (h : ∀ j : Fin 11, Is a.val[j.val]! (coords y j)) : IsF a y :=
  holds_ofFn (by simp) h
theorem coords_zero : coords 0 = 0 := by simpa using coords_smul 0 0
theorem coords_sub (x y : F11) : coords (x - y) = coords x - coords y := by
  rw [eq_sub_iff_add_eq, ← coords_add, sub_add_cancel]
theorem root_pow : AdjoinRoot.root modulus ^ 11 = 2 := by
  have := AdjoinRoot.eval₂_root modulus
  rw [modulus, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, sub_eq_zero] at this
  exact this.trans (map_ofNat _ 2)
/-- The product from the sums along the diagonals, folded by `Z¹¹ = 2`. -/
theorem elem_mul (a b : Fin 11 → Fq) (w : ℕ → Fq) (hw : ∀ k, w k = ∑ i : Fin 11, ∑ j : Fin 11, if i.val + j.val = k then a i * b j else 0) :
    elem a * elem b = elem fun k => w k + w (k + 11) * 2 := by
  have e (k : ℕ) : w k • AdjoinRoot.root modulus ^ k =
      ∑ i : Fin 11, ∑ j : Fin 11, if i.val + j.val = k then (a i * b j) • AdjoinRoot.root modulus ^ (i.val + j.val) else 0 := by
    simp only [hw, sum_smul, ite_smul, zero_smul]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by split_ifs with c <;> simp [c]
  have two (x : Fq) (y : F11) : (x * 2) • y = x • (y * AdjoinRoot.root modulus ^ 11) := by
    rw [root_pow, mul_smul, two_smul, mul_two]
  simp only [elem, add_smul, two, ← pow_add, sum_add_distrib]
  rw [Fin.sum_univ_eq_sum_range (fun k => w k • AdjoinRoot.root modulus ^ k) 11,
    Fin.sum_univ_eq_sum_range (fun k => w (k + 11) • AdjoinRoot.root modulus ^ (k + 11)) 11]
  simp only [add_comm _ 11]
  rw [← sum_range_add (fun k => w k • AdjoinRoot.root modulus ^ k) 11 11]
  simp only [e, sum_mul_sum, smul_mul_smul_comm, ← pow_add]
  rw [sum_comm (s := range _)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm (s := range _)]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_ite_eq, if_pos (mem_range.2 (by omega))]

theorem zero_isF : IsF (extension.Ext.ZERO 11#usize) 0 := by
  refine isF_of fun j => ?_
  unfold extension.Ext.ZERO
  rw [get_repeat _ j.2, coords_zero]
  rfl
theorem at_spec {x} (v : Slice U32) (a : Usize) (hv : Holds v.val x) (h : a.val + 11 ≤ x.length) :
    extension.Ext.at 11#usize v a ⦃ r => IsF r (elem fun b => x.getD (a.val + b) 0) ⦄ := by
  unfold extension.Ext.at extension.Ext.at_loop
  have hl := hv.length
  refine WP.spec_bind (fill_loop _ (fun j w => Is w (x.getD (a.val + j) 0)) _ _ _ (by simp) (by simp) ?_ ?_) fun r hr => ?_
  · intro i it it' y _ hi e _ _
    have hi : i.val < 11 := hi
    simp only [extension.Ext.at_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨k, hk⟩
    step with slice_get as ⟨u, hu⟩
    step as ⟨o, ho⟩
    refine ⟨u, ?_, by rw [ho]⟩
    rw [hu, hk, List.getD_eq_getElem _ _ (by omega)]
    exact hv.get _
  · intro it it' y e
    simp [extension.Ext.at_loop.body, e]
  · simp only [WP.spec_ok]
    exact isF_elem (holds_ofFn (by simp) fun j => hr.1 j (by simp) j.2)
theorem plus_spec {a b : extension.Ext 11#usize} {x y} (ha : IsF a x) (hb : IsF b y) : a.plus b ⦃ r => IsF r (x + y) ⦄ := by
  unfold extension.Ext.plus extension.Ext.plus_loop
  refine WP.spec_bind (index_loop _ (fun k (s : extension.Ext 11#usize × Array U32 11#usize) => s.1 = b ∧
    ∀ j : Fin 11, Is s.2.val[j.val]! (if j.val < k then coords (x + y) j else coords x j)) (fun r => IsF r (x + y)) _ _ _ (by simp)
    ⟨rfl, fun j => by simpa using ha.cell j⟩ ?_ ?_) fun r hr => by simpa using hr
  · rintro i it it' ⟨b', out⟩ hi e ⟨rfl, h⟩
    have hi : i.val < 11 := hi
    have h1 := h ⟨i.val, hi⟩
    have h2 := hb.cell ⟨i.val, hi⟩
    simp only [lt_self_iff_false, if_false] at h1
    simp only [extension.Ext.plus_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step with array_get as ⟨u, hu⟩
    step with array_get as ⟨v, hv⟩
    step with add_is (hu ▸ h1) (hv ▸ h2) as ⟨w, hw⟩
    step as ⟨o, ho⟩
    refine ⟨_, rfl, rfl, fun j => ?_⟩
    rw [ho, Array.set_val_eq, get_set (by simpa using hi)]
    split_ifs with c d d
    · obtain rfl : j = ⟨i.val, hi⟩ := Fin.ext c
      rw [coords_add]; exact hw
    · omega
    · simpa [show j.val < i.val by omega] using h j
    · simpa [show ¬ j.val < i.val by omega] using h j
  · rintro it it' ⟨b', out⟩ e ⟨-, h⟩
    simp only [extension.Ext.plus_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact ⟨_, rfl, isF_of fun j => by simpa using h j⟩
theorem minus_spec {a b : extension.Ext 11#usize} {x y} (ha : IsF a x) (hb : IsF b y) : a.minus b ⦃ r => IsF r (x - y) ⦄ := by
  unfold extension.Ext.minus extension.Ext.minus_loop
  refine WP.spec_bind (index_loop _ (fun k (s : extension.Ext 11#usize × Array U32 11#usize) => s.1 = b ∧
    ∀ j : Fin 11, Is s.2.val[j.val]! (if j.val < k then coords (x - y) j else coords x j)) (fun r => IsF r (x - y)) _ _ _ (by simp)
    ⟨rfl, fun j => by simpa using ha.cell j⟩ ?_ ?_) fun r hr => by simpa using hr
  · rintro i it it' ⟨b', out⟩ hi e ⟨rfl, h⟩
    have hi : i.val < 11 := hi
    have h1 := h ⟨i.val, hi⟩
    have h2 := hb.cell ⟨i.val, hi⟩
    simp only [lt_self_iff_false, if_false] at h1
    simp only [extension.Ext.minus_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step with array_get as ⟨u, hu⟩
    step with array_get as ⟨v, hv⟩
    step with sub_is (hu ▸ h1) (hv ▸ h2) as ⟨w, hw⟩
    step as ⟨o, ho⟩
    refine ⟨_, rfl, rfl, fun j => ?_⟩
    rw [ho, Array.set_val_eq, get_set (by simpa using hi)]
    split_ifs with c d d
    · obtain rfl : j = ⟨i.val, hi⟩ := Fin.ext c
      rw [coords_sub]; exact hw
    · omega
    · simpa [show j.val < i.val by omega] using h j
    · simpa [show ¬ j.val < i.val by omega] using h j
  · rintro it it' ⟨b', out⟩ e ⟨-, h⟩
    simp only [extension.Ext.minus_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact ⟨_, rfl, isF_of fun j => by simpa using h j⟩
theorem scale_spec {a : extension.Ext 11#usize} {b x y} (ha : IsF a x) (hb : Is b y) : a.scale b ⦃ r => IsF r (y • x) ⦄ := by
  unfold extension.Ext.scale extension.Ext.scale_loop
  refine WP.spec_bind (fill_loop _ (fun j w => ∀ h : j < 11, Is w (coords (y • x) ⟨j, h⟩)) _ _ _ (by simp) (by simp) ?_ ?_) fun r hr => ?_
  · intro i it it' o _ hi e _ rest
    have hi : i.val < 11 := hi
    simp only [extension.Ext.scale_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step with array_get as ⟨u, hu⟩
    rw [rest _ (.inr le_rfl)] at hu
    step with mul_is (hu ▸ ha.cell ⟨i.val, hi⟩) hb as ⟨w, hw⟩
    step as ⟨o', ho⟩
    refine ⟨w, fun _ => ?_, by rw [ho]⟩
    rw [coords_smul, Pi.smul_apply, smul_eq_mul, mul_comm]; exact hw
  · intro it it' y e
    simp [extension.Ext.scale_loop.body, e]
  · simp only [WP.spec_ok]
    exact isF_of fun j => hr.1 j (by simp) j.2 j.2
/-- The sum along the diagonal `k` of the products in the rows below `i` and in row `i` below `j`. -/
def diagonal (a b : List U32) (i j k : ℕ) : ℕ :=
  (∑ r ∈ range i, ∑ s ∈ range 11, if r + s = k then a[r]!.val * b[s]!.val else 0) +
    ∑ s ∈ range j, if i + s = k then a[i]!.val * b[s]!.val else 0
theorem diagonal_le {a b : List U32} (ha : ∀ r < 11, a[r]!.val < q) (hb : ∀ r < 11, b[r]!.val < q) {i j : ℕ} (hi : i ≤ 10)
    (hj : j ≤ 11) (k : ℕ) : diagonal a b i j k ≤ (i + 1) * 2 ^ 46 := by
  have row (r n : ℕ) (hr : r < 11) (hn : n ≤ 11) : (∑ s ∈ range n, if r + s = k then a[r]!.val * b[s]!.val else 0) ≤ 2 ^ 46 := by
    calc _ ≤ ∑ s ∈ range n, if s = k - r then 2 ^ 46 else 0 := sum_le_sum fun s hs => by
            have h1 := ha r hr
            have h2 := hb s (by have := mem_range.1 hs; omega)
            have : a[r]!.val * b[s]!.val ≤ 2 ^ 23 * 2 ^ 23 := Nat.mul_le_mul (by unfold q at h1; omega) (by unfold q at h2; omega)
            split_ifs <;> omega
      _ ≤ 2 ^ 46 := by rw [sum_ite_eq']; split_ifs <;> omega
  have := sum_le_card_nsmul (range i) _ _ fun r hr => row r 11 (by have := mem_range.1 hr; omega) le_rfl
  have := row i j (by omega) hj
  simp only [card_range, smul_eq_mul] at *
  unfold diagonal
  nlinarith
theorem times_row (a b : extension.Ext 11#usize) (w : Array U64 32#usize) (i : Usize) (hi : i.val < 11)
    (ha : ∀ r < 11, a.val[r]!.val < q) (hb : ∀ r < 11, b.val[r]!.val < q)
    (hw : ∀ k < 32, w.val[k]!.val = diagonal a.val b.val i.val 0 k) :
    extension.Ext.times_loop0_loop0 ⟨0#usize, 11#usize⟩ a b w i ⦃ a' b' w' =>
      a' = a ∧ b' = b ∧ ∀ k < 32, w'.val[k]!.val = diagonal a.val b.val (i.val + 1) 0 k ⦄ := by
  unfold extension.Ext.times_loop0_loop0
  refine index_loop _ (fun j (s : extension.Ext 11#usize × extension.Ext 11#usize × Array U64 32#usize) =>
    s.1 = a ∧ s.2.1 = b ∧ ∀ k < 32, s.2.2.val[k]!.val = diagonal a.val b.val i.val j k) _ _ _ _ (by simp) ⟨rfl, rfl, hw⟩ ?_ ?_
  · rintro j it it' ⟨a', b', y⟩ hj e ⟨rfl, rfl, h⟩
    have hj : j.val < 11 := hj
    dsimp only at h ha hb
    simp only [extension.Ext.times_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, Std.lift]
    step with array_get as ⟨u, hu⟩
    step with array_get as ⟨v, hv⟩
    have e1 : (UScalar.cast .U64 u).val = a'.val[i.val]!.val := by rw [← hu]; simp
    have e2 : (UScalar.cast .U64 v).val = b'.val[j.val]!.val := by rw [← hv]; simp
    have next (k : ℕ) : diagonal a'.val b'.val i.val (j.val + 1) k = diagonal a'.val b'.val i.val j.val k +
        if i.val + j.val = k then a'.val[i.val]!.val * b'.val[j.val]!.val else 0 := by
      simp only [diagonal, sum_range_succ _ j.val, add_assoc]
    have bound := diagonal_le ha hb (i := i.val) (j := j.val + 1) (by omega) (by omega) (i.val + j.val)
    rw [next, if_pos rfl] at bound
    step as ⟨m, hm⟩
    step as ⟨k, hk⟩
    step with array_get as ⟨z, hz⟩
    have e3 : z.val = diagonal a'.val b'.val i.val j.val (i.val + j.val) := by rw [hz, hk]; exact h _ (by omega)
    rw [e1, e2] at hm
    step as ⟨s, hs⟩
    step as ⟨o, ho⟩
    refine ⟨_, rfl, rfl, rfl, fun n hn => ?_⟩
    rw [ho, Array.set_val_eq, get_set (by simp; omega), next, hk]
    split_ifs with c d d
    · rw [hs, e3, hm, c]
    · omega
    · omega
    · exact h n hn
  · rintro it it' ⟨a', b', y⟩ e ⟨rfl, rfl, h⟩
    simp only [extension.Ext.times_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine ⟨_, rfl, rfl, rfl, fun k hk => ?_⟩
    rw [h k hk]
    simp [diagonal, sum_range_succ _ i.val]
theorem times_spec {a b : extension.Ext 11#usize} {x y} (ha : IsF a x) (hb : IsF b y) : a.times b ⦃ r => IsF r (x * y) ⦄ := by
  have h1 : ∀ r < 11, a.val[r]!.val < q := fun r hr => (ha.cell ⟨r, hr⟩).lt
  have h2 : ∀ r < 11, b.val[r]!.val < q := fun r hr => (hb.cell ⟨r, hr⟩).lt
  unfold extension.Ext.times extension.Ext.times_loop0 extension.Ext.times_loop1
  refine WP.spec_bind (index_loop _ (fun i (s : extension.Ext 11#usize × extension.Ext 11#usize × Array U64 32#usize) =>
    s.1 = a ∧ s.2.1 = b ∧ ∀ k < 32, s.2.2.val[k]!.val = diagonal a.val b.val i 0 k)
    (fun w => ∀ k < 32, w.val[k]!.val = diagonal a.val b.val 11 0 k) _ _ _ (by simp)
    ⟨rfl, rfl, fun k hk => by rw [get_repeat _ hk]; simp [diagonal]⟩ ?_ ?_) fun w hw => ?_
  · rintro i it it' ⟨a', b', y⟩ hi e ⟨rfl, rfl, h⟩
    simp only [extension.Ext.times_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step with times_row _ _ y i hi h1 h2 h as ⟨a', b', w, e1, e2, hw⟩
    exact ⟨_, rfl, e1, e2, hw⟩
  · rintro it it' ⟨a', b', y⟩ e ⟨rfl, rfl, h⟩
    simp only [extension.Ext.times_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact ⟨_, rfl, h⟩
  have small (k : ℕ) (hk : k < 32) : w.val[k]!.val < 2 ^ 52 := by
    have := diagonal_le h1 h2 (i := 10) (j := 11) le_rfl le_rfl k
    have e : diagonal a.val b.val 11 0 k = diagonal a.val b.val 10 11 k := by simp [diagonal, sum_range_succ _ 10]
    rw [hw k hk, e]; omega
  refine WP.spec_bind (fill_loop _ (fun k v => Is v ((diagonal a.val b.val 11 0 k : Fq) + diagonal a.val b.val 11 0 (k + 11) * 2))
    _ _ _ (by simp) (by simp) ?_ ?_) fun r hr => ?_
  · intro i it it' o _ hi e _ _
    have hi : i.val < 11 := hi
    simp only [extension.Ext.times_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨k, hk⟩
    step with array_get as ⟨u, hu⟩
    step with Mldsa.reduce_spec u (hu ▸ small _ (by scalar_tac)) as ⟨u', hu'⟩
    step with array_get as ⟨v, hv⟩
    step with Mldsa.reduce_spec v (hv ▸ small _ (by scalar_tac)) as ⟨v', hv'⟩
    have : extension.tail 11#usize = ok 2#u32 := rfl
    simp only [this, bind_tc_ok]
    step with mul_is (b := 2#u32) (y := 2) (is_mod hu') rfl as ⟨m, hm⟩
    step with add_is (is_mod hv') hm as ⟨s, hs⟩
    step as ⟨o', ho⟩
    refine ⟨s, ?_, by rw [ho]⟩
    rwa [hu, hv, hw _ (by scalar_tac), hw _ (by omega), hk] at hs
  · intro it it' y e
    simp [extension.Ext.times_loop1.body, e]
  · simp only [WP.spec_ok]
    rw [← elem_coords x, ← elem_coords y, elem_mul _ _ fun k => (diagonal a.val b.val 11 0 k : Fq)]
    · exact isF_elem (holds_ofFn (by simp) fun j => hr.1 j (by simp) j.2)
    · intro k
      simp only [diagonal, range_zero, sum_empty, add_zero, ← Fin.sum_univ_eq_sum_range, Nat.cast_sum, Nat.cast_ite, Nat.cast_mul,
        Nat.cast_zero, (ha.cell _).cast, (hb.cell _).cast]
theorem plus_product_spec {s a b : extension.Ext 11#usize} {z x y} (hs : IsF s z) (ha : IsF a x) (hb : IsF b y) :
    s.plus_product a b ⦃ r => IsF r (z + x * y) ⦄ := by
  unfold extension.Ext.plus_product
  step with times_spec ha hb as ⟨e, he⟩
  exact plus_spec hs he
theorem plus_scaled_spec {s a : extension.Ext 11#usize} {b z x y} (hs : IsF s z) (ha : IsF a x) (hb : Is b y) :
    s.plus_scaled a b ⦃ r => IsF r (z + y • x) ⦄ := by
  unfold extension.Ext.plus_scaled extension.Ext.plus_scaled_loop
  refine WP.spec_bind (index_loop _ (fun k (s : extension.Ext 11#usize × Array U32 11#usize) => s.1 = a ∧
    ∀ j : Fin 11, Is s.2.val[j.val]! (if j.val < k then coords (z + y • x) j else coords z j)) (fun r => IsF r (z + y • x)) _ _ _ (by simp)
    ⟨rfl, fun j => by simpa using hs.cell j⟩ ?_ ?_) fun r hr => by simpa using hr
  · rintro i it it' ⟨b', out⟩ hi e ⟨rfl, h⟩
    have hi : i.val < 11 := hi
    have h1 := h ⟨i.val, hi⟩
    have h2 := ha.cell ⟨i.val, hi⟩
    simp only [lt_self_iff_false, if_false] at h1
    simp only [extension.Ext.plus_scaled_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step with array_get as ⟨u, hu⟩
    step with array_get as ⟨v, hv⟩
    step with mul_is (hv ▸ h2) hb as ⟨m, hm⟩
    step with add_is (hu ▸ h1) hm as ⟨w, hw⟩
    step as ⟨o, ho⟩
    refine ⟨_, rfl, rfl, fun j => ?_⟩
    rw [ho, Array.set_val_eq, get_set (by simpa using hi)]
    split_ifs with c d d
    · obtain rfl : j = ⟨i.val, hi⟩ := Fin.ext c
      rw [coords_add, coords_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm]; exact hw
    · omega
    · simpa [show j.val < i.val by omega] using h j
    · simpa [show ¬ j.val < i.val by omega] using h j
  · rintro it it' ⟨b', out⟩ e ⟨-, h⟩
    simp only [extension.Ext.plus_scaled_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact ⟨_, rfl, isF_of fun j => by simpa using h j⟩
theorem push_to_spec [Wide] (a : extension.Ext 11#usize) (out : alloc.vec.Vec U32) (h : out.val.length < 2 ^ 50) :
    a.push_to out ⦃ r => r.val = out.val ++ a.val ⦄ := by
  unfold extension.Ext.push_to
  simp only [Std.lift, bind_tc_ok]
  have := Wide.max
  refine WP.spec_mono (extend_spec' _ (fun _ => rfl) _ _ (by simp; omega)) fun r hr => by simpa using hr

theorem point_spec (j : Usize) (h : j.val < 1024) : pack.point j ⦃ r => Is r ((j.val + 1 : ℕ) : Fq) ⦄ := by
  unfold pack.point
  step as ⟨i, hi⟩
  rw [Is, ZMod.val_cast_of_lt (by unfold q; omega), UScalar.cast_val_eq, hi]
  exact Nat.mod_eq_of_lt (by simp; omega)
theorem lane_spec (s : Usize) (h : s.val < 1024) : pack.lane s ⦃ r => Is r (-(s.val : Fq)) ⦄ := by
  unfold pack.lane mldsa.ring.Q
  have e : (UScalar.cast .U32 s).val = s.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
  simp only [Std.lift, bind_tc_ok]
  step as ⟨i, hi, _⟩
  step as ⟨r, hr⟩
  have : Is r ((q - s.val : ℕ) : Fq) := is_mod (by rw [hr, hi, e])
  rwa [Nat.cast_sub (show s.val ≤ q by unfold q; omega), ZMod.natCast_self, zero_sub] at this
/-- A product over the nodes other than `i`. -/
theorem prod_other {x : List Fq} (i : Fin x.length) (f : Fq → Fq) :
    ∏ j ∈ range x.length, (if j ≠ i.val then f (x.getD j 0) else 1) = ∏ j ∈ univ.erase i, f x[j] := by
  rw [← Fin.prod_univ_eq_prod_range (fun j => if j ≠ i.val then f (x.getD j 0) else 1), ← prod_filter, ← filter_ne']
  exact prod_congr (filter_congr fun j _ => by simp [Fin.ext_iff]) fun j _ => by simp
theorem Holds.getD {l x} (h : Holds l x) {i : ℕ} (hi : i < l.length) : Is l[i]! (x.getD i 0) := by
  rw [List.getD_eq_getElem _ _ (h.length ▸ hi)]; exact h.get _
theorem denominator_spec {x : List Fq} (nodes : Slice U32) (hn : Holds nodes.val x) (i : Usize) (hi : i.val < x.length) :
    pack.weights_loop0_loop0 ⟨0#usize, nodes.len⟩ nodes i 1#u32 ⦃ r => Is r (∏ j ∈ univ.erase (⟨i.val, hi⟩ : Fin x.length), (x[i.val] - x[j])) ⦄ := by
  have hl := hn.length
  unfold pack.weights_loop0_loop0
  refine index_loop _ (fun k r => Is r (∏ j ∈ range k, if j ≠ i.val then x[i.val] - x.getD j 0 else 1)) _ _ _ _ (by simp) rfl ?_ ?_
  · intro j it it' r hj e h
    have hj : j.val < nodes.val.length := by simpa using hj
    simp only [pack.weights_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    split
    · step with slice_get as ⟨u, hu⟩
      step with slice_get as ⟨v, hv⟩
      step with sub_is (hu ▸ hn.get hi) (hv ▸ hn.getD hj) as ⟨d, hd⟩
      step with mul_is h hd as ⟨m, hm⟩
      exact ⟨_, rfl, by rwa [prod_range_succ, if_pos (by scalar_tac)]⟩
    · exact ⟨_, rfl, by rwa [prod_range_succ, if_neg (by scalar_tac), mul_one]⟩
  · intro it it' r e h
    simp only [pack.weights_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine ⟨_, rfl, ?_⟩
    rw [show nodes.len.val = x.length by simpa using hl] at h
    rwa [← prod_other ⟨i.val, hi⟩ (x[i.val] - ·)]
theorem numerator_spec {x : List Fq} {a d} (nodes : Slice U32) (hn : Holds nodes.val x) (t : U32) (ht : Is t a) (i : Usize)
    (hi : i.val < x.length) (s : U32) (hs : Is s d) :
    pack.weights_loop1_loop1_loop0 ⟨0#usize, nodes.len⟩ nodes t i s ⦃ r => Is r (d * ∏ j ∈ univ.erase (⟨i.val, hi⟩ : Fin x.length), (a - x[j])) ⦄ := by
  have hl := hn.length
  unfold pack.weights_loop1_loop1_loop0
  refine index_loop _ (fun k r => Is r (d * ∏ j ∈ range k, if j ≠ i.val then a - x.getD j 0 else 1)) _ _ _ _ (by simp)
    (by simpa using hs) ?_ ?_
  · intro j it it' r hj e h
    have hj : j.val < nodes.val.length := by simpa using hj
    simp only [pack.weights_loop1_loop1_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    split
    · step with slice_get as ⟨v, hv⟩
      step with sub_is ht (hv ▸ hn.getD hj) as ⟨d, hd⟩
      step with mul_is h hd as ⟨m, hm⟩
      exact ⟨_, rfl, by rwa [prod_range_succ, if_pos (by scalar_tac), ← mul_assoc]⟩
    · exact ⟨_, rfl, by rwa [prod_range_succ, if_neg (by scalar_tac), mul_one]⟩
  · intro it it' r e h
    simp only [pack.weights_loop1_loop1_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine ⟨_, rfl, ?_⟩
    rw [show nodes.len.val = x.length by simpa using hl] at h
    rwa [← prod_other ⟨i.val, hi⟩ (a - ·)]
theorem no_node_spec {x : List Fq} {a} (nodes : Slice U32) (hn : Holds nodes.val x) (t : U32) (ht : Is t a) (h : a ∉ x) (n : Usize) :
    pack.weights_loop1_loop0 ⟨0#usize, nodes.len⟩ nodes t n ⦃ r => r = n ⦄ := by
  unfold pack.weights_loop1_loop0
  refine index_loop _ (fun _ r => r = n) (fun r => r = n) _ _ _ (by simp) rfl ?_ ?_
  · rintro j it it' r hj e rfl
    have hj : j.val < nodes.val.length := by simpa using hj
    simp only [pack.weights_loop1_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step with slice_get as ⟨v, hv⟩
    split
    · rename_i c
      have h1 := hn.get (hn.length ▸ hj)
      rw [← hv, c] at h1
      exact absurd (ht.cast.symm.trans h1.cast ▸ List.getElem_mem _) h
    · simp
  · rintro it it' r e rfl
    simp only [pack.weights_loop1_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact ⟨_, rfl, rfl⟩
/-- The weights for targets that are no nodes. -/
theorem weights_spec {x y : List Fq} (nodes targets : Slice U32) (hn : Holds nodes.val x) (ht : Holds targets.val y)
    (apart : ∀ a ∈ y, a ∉ x) : pack.weights nodes targets ⦃ r => List.Forall₂ (fun row a => Holds row.val
      (ofFn fun i : Fin x.length => ∏ j ∈ univ.erase i, (a - x[j]) * (x[i] - x[j])⁻¹)) r.val y ⦄ := by
  have hl := hn.length
  unfold pack.weights pack.weights_loop0 pack.weights_loop1
  refine WP.spec_bind (push_loop _ (fun i r => ∀ hi : i < x.length, Is r (∏ j ∈ univ.erase (⟨i, hi⟩ : Fin x.length), (x[i] - x[j]))⁻¹) _ _ rfl ?_ ?_)
    fun den hden => ?_
  · intro i it it' v hi e hv
    have hi : i.val < x.length := by simpa [← hl] using hi
    simp only [pack.weights_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step with denominator_spec nodes hn i hi as ⟨d, hd⟩
    step with inverse_is hd as ⟨u, hu⟩
    step as ⟨w, hw⟩
    exact ⟨u, w, fun _ => hu, hw, rfl⟩
  · intro it it' v e
    simp [pack.weights_loop0.body, e]
  refine WP.spec_mono (push_loop _ (fun t (row : alloc.vec.Vec U32) => ∀ h : t < y.length, Holds row.val
    (ofFn fun i : Fin x.length => ∏ j ∈ univ.erase i, (y[t] - x[j]) * (x[i] - x[j])⁻¹)) _ _ rfl ?_ ?_) fun r hr => ?_
  · intro t it it' v hi e hv
    have hi : t.val < targets.val.length := by simpa using hi
    have hi' : t.val < y.length := ht.length ▸ hi
    simp only [pack.weights_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step with slice_get as ⟨a, ha⟩
    have ha' : Is a y[t.val] := ha ▸ ht.get hi'
    step with no_node_spec nodes hn a ha' (apart _ (List.getElem_mem _)) as ⟨n, hn'⟩
    subst hn'
    unfold pack.weights_loop1_loop1
    refine WP.spec_bind (push_loop _ (fun i r => ∀ hi : i < x.length,
      Is r (∏ j ∈ univ.erase (⟨i, hi⟩ : Fin x.length), (y[t.val] - x[j]) * (x[i] - x[j])⁻¹)) _ _ rfl ?_ ?_) fun row hrow => ?_
    · intro i it it' w hi e hw
      have hi0 : i.val < nodes.val.length := by simpa using hi
      have hi : i.val < x.length := hl ▸ hi0
      simp only [pack.weights_loop1_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair, lt_self_iff_false, if_false,
        alloc.vec.Vec.index_slice_index]
      step with vec_get as ⟨d, hd⟩
      step with numerator_spec nodes hn a ha' i hi d (hd ▸ hden.2 _ (by simpa using hi0) hi) as ⟨m, hm⟩
      step as ⟨w', hw'⟩
      refine ⟨m, w', fun _ => ?_, hw', rfl⟩
      rwa [prod_mul_distrib, prod_inv_distrib, mul_comm]
    · intro it it' v e
      simp [pack.weights_loop1_loop1.body, e]
    step as ⟨o, ho⟩
    exact ⟨row, o, fun _ => holds_ofFn (by simpa [hl] using hrow.1) fun i => hrow.2 i (by simp [hl]) i.2, ho, rfl⟩
  · intro it it' v e
    simp [pack.weights_loop1.body, e]
  · have hr1 : r.val.length = y.length := by simpa [ht.length] using hr.1
    refine List.forall₂_iff_get.2 ⟨hr1, fun i h1 h2 => ?_⟩
    have := hr.2 i (by simpa [ht.length] using h2) h2
    rwa [getElem!_pos _ i h1] at this
/-- The place of a word in a list. -/
@[step] theorem place_of_spec (l : Slice U32) (a : U32) : hand_off.place_of l a ⦃ r => r.val = l.val.idxOf a ⦄ := by
  unfold hand_off.place_of hand_off.place_of_loop
  refine index_loop _ (fun k (p : Usize) => p.val = if l.val.idxOf a < k then l.val.idxOf a else l.val.length) _ _ _ _
    (by simp) (by simp) ?_ ?_
  · intro i it it' p hi e h
    have hi : i.val < l.val.length := by simpa using hi
    simp only [hand_off.place_of_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    split
    · have c : ¬ l.val.idxOf a < i.val := fun c => by rw [if_pos c] at h; scalar_tac
      step as ⟨u, hu⟩
      split
      · have : l.val.idxOf a ≤ i.val := by
          by_contra d
          have := List.not_of_lt_findIdx (p := (· == a)) (xs := l.val) (i := i.val) (by unfold List.idxOf at d; omega)
          simp_all
        simp only [WP.spec_ok]
        exact ⟨_, rfl, by rw [if_pos (by omega)]; omega⟩
      · have : l.val.idxOf a ≠ i.val := fun c => by
          have := List.getElem_idxOf (x := a) (xs := l.val) (c ▸ hi)
          simp_all
        simp only [WP.spec_ok]
        exact ⟨_, rfl, by rw [if_neg (by omega), h, if_neg c]⟩
    · have c : l.val.idxOf a < i.val := by
        by_contra c; rw [if_neg c] at h; scalar_tac
      exact ⟨_, rfl, by rw [h, if_pos c, if_pos (by omega)]⟩
  · intro it it' p e h
    simp only [hand_off.place_of_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine ⟨_, rfl, ?_⟩
    have := List.idxOf_le_length (a := a) (l := l.val)
    rw [h]; split_ifs with c
    · rfl
    · simp at c; omega
end Refine.GyreHelped
