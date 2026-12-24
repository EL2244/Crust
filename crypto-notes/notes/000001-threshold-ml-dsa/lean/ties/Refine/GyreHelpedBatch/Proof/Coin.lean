import Refine.GyreHelpedBatch.Statement.Values
import Refine.GyreHelped.Proof.Field
/-! # The field of coins -/
noncomputable section
namespace Refine.GyreHelpedBatch
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open List (ofFn)

variable {a b : extension.Ext 16#usize} {x y : Ext Fq}
theorem IsCoin.cell (h : IsCoin a x) (j : Fin 16) : Is a.val[j.val]! (x j) := Holds.ofFn_get h j
theorem isCoin_of (h : ∀ j : Fin 16, Is a.val[j.val]! (x j)) : IsCoin a x := holds_ofFn (by simp) h
theorem coin_zero : IsCoin (extension.Ext.ZERO 16#usize) 0 := by
  refine isCoin_of fun j => ?_
  unfold extension.Ext.ZERO
  rw [get_repeat _ j.2]
  rfl
theorem coin_of {c : U32} {z : Fq} (h : Is c z) : extension.Ext.of 16#usize c ⦃ r => IsCoin r (.of z) ⦄ := by
  unfold extension.Ext.of
  step as ⟨o, ho⟩
  refine isCoin_of fun j => ?_
  rw [ho, Array.set_val_eq, get_set (by simp)]
  by_cases e : j = 0
  · subst e; simpa [Ext.of] using h
  · have : j.val ≠ 0 := fun e' => e (Fin.ext e')
    rw [if_neg (by simpa using this), get_repeat _ j.2]
    simp only [Ext.of, if_neg e]
    rfl
theorem coin_at {l : List Fq} (v : Slice U32) (i : Usize) (hv : Holds v.val l) (h : i.val + 16 ≤ l.length) :
    extension.Ext.at 16#usize v i ⦃ r => IsCoin r (Ext.read (l.getD · 0) i.val) ⦄ := by
  unfold extension.Ext.at extension.Ext.at_loop
  have hl := hv.length
  refine WP.spec_bind (fill_loop _ (fun j w => Is w (l.getD (i.val + j) 0)) _ _ _ (by simp) (by simp) ?_ ?_) fun r hr => ?_
  · intro j it it' y _ hj e _ _
    have hj : j.val < 16 := hj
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
    exact isCoin_of fun j => hr.1 j (by simp) j.2
theorem coin_plus (ha : IsCoin a x) (hb : IsCoin b y) : a.plus b ⦃ r => IsCoin r (x + y) ⦄ := by
  unfold extension.Ext.plus extension.Ext.plus_loop
  refine WP.spec_bind (index_loop _ (fun k (s : extension.Ext 16#usize × Array U32 16#usize) => s.1 = b ∧
    ∀ j : Fin 16, Is s.2.val[j.val]! (if j.val < k then (x + y) j else x j)) (fun r => IsCoin r (x + y)) _ _ _ (by simp)
    ⟨rfl, fun j => by simpa using ha.cell j⟩ ?_ ?_) fun r hr => by simpa using hr
  · rintro i it it' ⟨b', out⟩ hi e ⟨rfl, h⟩
    have hi : i.val < 16 := hi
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
      exact hw
    · omega
    · simpa [show j.val < i.val by omega] using h j
    · simpa [show ¬ j.val < i.val by omega] using h j
  · rintro it it' ⟨b', out⟩ e ⟨-, h⟩
    simp only [extension.Ext.plus_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact ⟨_, rfl, isCoin_of fun j => by simpa using h j⟩
theorem coin_minus (ha : IsCoin a x) (hb : IsCoin b y) : a.minus b ⦃ r => IsCoin r (x - y) ⦄ := by
  unfold extension.Ext.minus extension.Ext.minus_loop
  refine WP.spec_bind (index_loop _ (fun k (s : extension.Ext 16#usize × Array U32 16#usize) => s.1 = b ∧
    ∀ j : Fin 16, Is s.2.val[j.val]! (if j.val < k then (x - y) j else x j)) (fun r => IsCoin r (x - y)) _ _ _ (by simp)
    ⟨rfl, fun j => by simpa using ha.cell j⟩ ?_ ?_) fun r hr => by simpa using hr
  · rintro i it it' ⟨b', out⟩ hi e ⟨rfl, h⟩
    have hi : i.val < 16 := hi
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
      exact hw
    · omega
    · simpa [show j.val < i.val by omega] using h j
    · simpa [show ¬ j.val < i.val by omega] using h j
  · rintro it it' ⟨b', out⟩ e ⟨-, h⟩
    simp only [extension.Ext.minus_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact ⟨_, rfl, isCoin_of fun j => by simpa using h j⟩
theorem coin_scale {c : U32} {z : Fq} (ha : IsCoin a x) (h : Is c z) : a.scale c ⦃ r => IsCoin r (x.scale z) ⦄ := by
  unfold extension.Ext.scale extension.Ext.scale_loop
  refine WP.spec_bind (fill_loop _ (fun j w => ∀ h : j < 16, Is w (x.scale z ⟨j, h⟩)) _ _ _ (by simp) (by simp) ?_ ?_) fun r hr => ?_
  · intro i it it' o _ hi e _ rest
    have hi : i.val < 16 := hi
    simp only [extension.Ext.scale_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step with array_get as ⟨u, hu⟩
    rw [rest _ (.inr le_rfl)] at hu
    step with mul_is (hu ▸ ha.cell ⟨i.val, hi⟩) h as ⟨w, hw⟩
    step as ⟨o', ho⟩
    exact ⟨w, fun _ => hw, by rw [ho]⟩
  · intro it it' y e
    simp [extension.Ext.scale_loop.body, e]
  · simp only [WP.spec_ok]
    exact isCoin_of fun j => hr.1 j (by simp) j.2 j.2
/-- The sum along the diagonal `k` of the products in the rows below `i` and in row `i` below `j`. -/
def diag16 (a b : List U32) (i j k : ℕ) : ℕ :=
  (∑ r ∈ range i, ∑ s ∈ range 16, if r + s = k then a[r]!.val * b[s]!.val else 0) +
    ∑ s ∈ range j, if i + s = k then a[i]!.val * b[s]!.val else 0
theorem diag16_le {a b : List U32} (ha : ∀ r < 16, a[r]!.val < q) (hb : ∀ r < 16, b[r]!.val < q) {i j : ℕ} (hi : i ≤ 15)
    (hj : j ≤ 16) (k : ℕ) : diag16 a b i j k ≤ (i + 1) * 2 ^ 46 := by
  have row (r n : ℕ) (hr : r < 16) (hn : n ≤ 16) : (∑ s ∈ range n, if r + s = k then a[r]!.val * b[s]!.val else 0) ≤ 2 ^ 46 := by
    calc _ ≤ ∑ s ∈ range n, if s = k - r then 2 ^ 46 else 0 := sum_le_sum fun s hs => by
            have h1 := ha r hr
            have h2 := hb s (by have := mem_range.1 hs; omega)
            have : a[r]!.val * b[s]!.val ≤ 2 ^ 23 * 2 ^ 23 := Nat.mul_le_mul (by unfold q at h1; omega) (by unfold q at h2; omega)
            split_ifs <;> omega
      _ ≤ 2 ^ 46 := by rw [sum_ite_eq']; split_ifs <;> omega
  have := sum_le_card_nsmul (range i) _ _ fun r hr => row r 16 (by have := mem_range.1 hr; omega) le_rfl
  have := row i j (by omega) hj
  simp only [card_range, smul_eq_mul] at *
  unfold diag16
  nlinarith
theorem times_row16 (a b : extension.Ext 16#usize) (w : Array U64 32#usize) (i : Usize) (hi : i.val < 16)
    (ha : ∀ r < 16, a.val[r]!.val < q) (hb : ∀ r < 16, b.val[r]!.val < q)
    (hw : ∀ k < 32, w.val[k]!.val = diag16 a.val b.val i.val 0 k) :
    extension.Ext.times_loop0_loop0 ⟨0#usize, 16#usize⟩ a b w i ⦃ a' b' w' =>
      a' = a ∧ b' = b ∧ ∀ k < 32, w'.val[k]!.val = diag16 a.val b.val (i.val + 1) 0 k ⦄ := by
  unfold extension.Ext.times_loop0_loop0
  refine index_loop _ (fun j (s : extension.Ext 16#usize × extension.Ext 16#usize × Array U64 32#usize) =>
    s.1 = a ∧ s.2.1 = b ∧ ∀ k < 32, s.2.2.val[k]!.val = diag16 a.val b.val i.val j k) _ _ _ _ (by simp) ⟨rfl, rfl, hw⟩ ?_ ?_
  · rintro j it it' ⟨a', b', y⟩ hj e ⟨rfl, rfl, h⟩
    have hj : j.val < 16 := hj
    dsimp only at h ha hb
    simp only [extension.Ext.times_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, Std.lift]
    step with array_get as ⟨u, hu⟩
    step with array_get as ⟨v, hv⟩
    have e1 : (UScalar.cast .U64 u).val = a'.val[i.val]!.val := by rw [← hu]; simp
    have e2 : (UScalar.cast .U64 v).val = b'.val[j.val]!.val := by rw [← hv]; simp
    have next (k : ℕ) : diag16 a'.val b'.val i.val (j.val + 1) k = diag16 a'.val b'.val i.val j.val k +
        if i.val + j.val = k then a'.val[i.val]!.val * b'.val[j.val]!.val else 0 := by
      simp only [diag16, sum_range_succ _ j.val, add_assoc]
    have bound := diag16_le ha hb (i := i.val) (j := j.val + 1) (by omega) (by omega) (i.val + j.val)
    rw [next, if_pos rfl] at bound
    step as ⟨m, hm⟩
    step as ⟨k, hk⟩
    step with array_get as ⟨z, hz⟩
    have e3 : z.val = diag16 a'.val b'.val i.val j.val (i.val + j.val) := by rw [hz, hk]; exact h _ (by omega)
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
    simp [diag16, sum_range_succ _ i.val]
/-- The product from the sums along the diagonals, folded by `Z¹⁶ = 5`. -/
theorem mul_diag (x y : Ext Fq) (k : Fin 16) : x.mul y k =
    (∑ i : Fin 16, ∑ j : Fin 16, if i.val + j.val = k then x i * y j else 0) +
      (∑ i : Fin 16, ∑ j : Fin 16, if i.val + j.val = k + 16 then x i * y j else 0) * 5 := by
  rw [sum_mul, ← sum_add_distrib]
  simp only [Ext.mul, Ext.act, smul_eq_mul]
  refine sum_congr rfl fun i _ => ?_
  have hi := i.2
  have hk := k.2
  have e : (k - i).val = (16 - i.val + k.val) % 16 := Fin.sub_def .. ▸ rfl
  rw [sum_mul, ← sum_add_distrib, sum_eq_single (k - i)]
  · by_cases c : i ≤ k
    · have c' : i.val ≤ k.val := c
      rw [if_pos c, if_pos (by omega), if_neg (by omega)]; ring
    · have c' : ¬ i.val ≤ k.val := c
      rw [if_neg c, if_neg (by omega), if_pos (by omega)]; ring
  · intro j _ hj
    have := j.2
    have : j.val ≠ (k - i).val := fun h => hj (Fin.ext h)
    rw [if_neg (by omega), if_neg (by omega)]; ring
  · simp
theorem coin_times (ha : IsCoin a x) (hb : IsCoin b y) : a.times b ⦃ r => IsCoin r (x.mul y) ⦄ := by
  have h1 : ∀ r < 16, a.val[r]!.val < q := fun r hr => (ha.cell ⟨r, hr⟩).lt
  have h2 : ∀ r < 16, b.val[r]!.val < q := fun r hr => (hb.cell ⟨r, hr⟩).lt
  unfold extension.Ext.times extension.Ext.times_loop0 extension.Ext.times_loop1
  refine WP.spec_bind (index_loop _ (fun i (s : extension.Ext 16#usize × extension.Ext 16#usize × Array U64 32#usize) =>
    s.1 = a ∧ s.2.1 = b ∧ ∀ k < 32, s.2.2.val[k]!.val = diag16 a.val b.val i 0 k)
    (fun w => ∀ k < 32, w.val[k]!.val = diag16 a.val b.val 16 0 k) _ _ _ (by simp)
    ⟨rfl, rfl, fun k hk => by rw [get_repeat _ hk]; simp [diag16]⟩ ?_ ?_) fun w hw => ?_
  · rintro i it it' ⟨a', b', y⟩ hi e ⟨rfl, rfl, h⟩
    simp only [extension.Ext.times_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step with times_row16 _ _ y i hi h1 h2 h as ⟨a', b', w, e1, e2, hw⟩
    exact ⟨_, rfl, e1, e2, hw⟩
  · rintro it it' ⟨a', b', y⟩ e ⟨rfl, rfl, h⟩
    simp only [extension.Ext.times_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact ⟨_, rfl, h⟩
  have small (k : ℕ) (hk : k < 32) : w.val[k]!.val < 2 ^ 52 := by
    have := diag16_le h1 h2 (i := 15) (j := 16) le_rfl le_rfl k
    have e : diag16 a.val b.val 16 0 k = diag16 a.val b.val 15 16 k := by simp [diag16, sum_range_succ _ 15]
    rw [hw k hk, e]; omega
  refine WP.spec_bind (fill_loop _ (fun k v => Is v ((diag16 a.val b.val 16 0 k : Fq) + diag16 a.val b.val 16 0 (k + 16) * 5))
    _ _ _ (by simp) (by simp) ?_ ?_) fun r hr => ?_
  · intro i it it' o _ hi e _ _
    have hi : i.val < 16 := hi
    simp only [extension.Ext.times_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨k, hk⟩
    step with array_get as ⟨u, hu⟩
    step with Mldsa.reduce_spec u (hu ▸ small _ (by scalar_tac)) as ⟨u', hu'⟩
    step with array_get as ⟨v, hv⟩
    step with Mldsa.reduce_spec v (hv ▸ small _ (by scalar_tac)) as ⟨v', hv'⟩
    have : extension.tail 16#usize = ok 5#u32 := rfl
    simp only [this, bind_tc_ok]
    step with mul_is (b := 5#u32) (y := 5) (is_mod hu') rfl as ⟨m, hm⟩
    step with add_is (is_mod hv') hm as ⟨s, hs⟩
    step as ⟨o', ho⟩
    refine ⟨s, ?_, by rw [ho]⟩
    rwa [hu, hv, hw _ (by scalar_tac), hw _ (by omega), hk] at hs
  · intro it it' y e
    simp [extension.Ext.times_loop1.body, e]
  · simp only [WP.spec_ok]
    refine isCoin_of fun j => ?_
    have := hr.1 j (by simp) j.2
    rw [mul_diag]
    simpa only [diag16, range_zero, sum_empty, add_zero, ← Fin.sum_univ_eq_sum_range, Nat.cast_sum, Nat.cast_ite, Nat.cast_mul,
      Nat.cast_zero, (ha.cell _).cast, (hb.cell _).cast] using this
theorem coin_is_base (ha : IsCoin a x) : a.is_base ⦃ r => r = true ↔ x = .of (x 0) ⦄ := by
  unfold extension.Ext.is_base extension.Ext.is_base_loop
  refine index_loop _ (fun k (s : extension.Ext 16#usize × Bool) => s.1 = a ∧ 1 ≤ k ∧
    (s.2 = true ↔ ∀ j : Fin 16, 1 ≤ j.val → j.val < k → x j = 0)) _ _ _ _ (by simp) ⟨rfl, by simp, by simp; omega⟩ ?_ ?_
  · rintro i it it' ⟨a', s⟩ hi e ⟨rfl, h0, h⟩
    have hi : i.val < 16 := hi
    have h1 := ha.cell ⟨i.val, hi⟩
    dsimp only at h h1
    simp only [extension.Ext.is_base_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step with array_get as ⟨u, hu⟩
    have z : u = 0#u32 ↔ x ⟨i.val, hi⟩ = 0 := by
      rw [← hu] at h1
      rw [← ZMod.val_eq_zero, ← h1]
      exact ⟨fun e => by rw [e]; rfl, fun e => UScalar.eq_of_val_eq e⟩
    have next : (∀ j : Fin 16, 1 ≤ j.val → j.val < i.val + 1 → x j = 0) ↔
        (∀ j : Fin 16, 1 ≤ j.val → j.val < i.val → x j = 0) ∧ x ⟨i.val, hi⟩ = 0 :=
      ⟨fun g => ⟨fun j a b => g j a (by omega), g _ h0 (by simp)⟩, fun g j a b => by
        by_cases c : j.val < i.val
        · exact g.1 j a c
        · obtain rfl : j = ⟨i.val, hi⟩ := Fin.ext (by simp; omega)
          exact g.2⟩
    by_cases c : u = 0#u32
    · rw [if_neg (by simp [c])]
      exact ⟨_, rfl, rfl, by omega, by rw [next, h]; simp [z.1 c]⟩
    · rw [if_pos (by simpa using c)]
      exact ⟨_, rfl, rfl, by omega, by rw [next]; simp [mt z.2 c]⟩
  · rintro it it' ⟨a', s⟩ e ⟨rfl, -, h⟩
    simp only [extension.Ext.is_base_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine ⟨_, rfl, h.trans ⟨fun g => funext fun j => ?_, fun g j h1 _ => ?_⟩⟩
    · by_cases c : j = 0
      · simp [c, Ext.of]
      · rw [g j (Nat.pos_of_ne_zero fun h => c (Fin.ext h)) j.2, Ext.of, if_neg c]
    · rw [g, Ext.of, if_neg fun h => by simp [h] at h1]
theorem IsCoin.eq_iff (ha : IsCoin a x) (hb : IsCoin b y) : a = b ↔ x = y := by
  refine ⟨fun e => List.ofFn_injective (Holds.right_unique ha (e ▸ hb)), fun e => ?_⟩
  subst e
  exact Std.Array.ext _ _ (Holds.left_unique ha hb)
theorem coins_iff {l y} : Coins l y ↔ l.length = y.length ∧ ∀ i (hi : i < y.length), IsCoin l[i]! y[i] := by
  rw [Coins, List.forall₂_iff_get]
  refine and_congr_right fun hl => ⟨fun h i hi => ?_, fun h i h1 h2 => ?_⟩
  · rw [getElem!_pos l i (hl ▸ hi)]; exact h i _ hi
  · have := h i h2
    rwa [getElem!_pos l i h1] at this
theorem Coins.length {l y} (h : Coins l y) : l.length = y.length := (coins_iff.1 h).1
theorem Coins.getD {l y} (h : Coins l y) {i : ℕ} (hi : i < l.length) : IsCoin l[i]! (y.getD i 0) := by
  rw [List.getD_eq_getElem _ _ (h.length ▸ hi)]; exact (coins_iff.1 h).2 i _
theorem Coins.push {l y} (h : Coins l y) (ha : IsCoin a x) : Coins (l ++ [a]) (y ++ [x]) :=
  List.rel_append h (.cons ha .nil)
theorem coins_range {l} {n : ℕ} {f : ℕ → Ext Fq} (hl : l.length = n) (h : ∀ i < n, IsCoin l[i]! (f i)) :
    Coins l ((List.range n).map f) := coins_iff.2 ⟨by simp [hl], fun i hi => by simpa using h i (by simpa using hi)⟩
end Refine.GyreHelpedBatch
