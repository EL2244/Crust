import Refine.OwnKeys.Proof.Scalar
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.OwnKeys
open Aeneas Aeneas.Std Result Rust Classical Finset Seed Seed.OwnKeys own_key_timelock
variable {N : ℕ} [X : Ext]

theorem Holds.lt {a : Array U16 21#usize} {v : Value} (h : Holds a v) {i : ℕ} (hi : i < 21) : a.val[i]!.val < 3329 := by
  rw [(holds_iff a v).1 h ⟨i, hi⟩]; exact ZMod.val_lt _
theorem Holds.cast {a : Array U16 21#usize} {v : Value} (h : Holds a v) (i : Fin 21) :
    (a.val[i.val]!.val : ZMod 3329) = v i := by rw [(holds_iff a v).1 h i, ZMod.natCast_zmod_val]

@[step] theorem add_scaled_spec (a b : Array U16 21#usize) (c : U16) (u v : Value) (ha : Holds a u) (hb : Holds b v)
    (hc : c.val < 3329) : field.add_scaled a c b ⦃ r => Holds r (u + (c.val : ZMod 3329) • v) ⦄ := by
  unfold field.add_scaled field.add_scaled_loop
  have hw := w_val
  refine WP.spec_mono (fill_loop _ (fun j (y : U16) => y.val = (a.val[j]!.val + c.val * b.val[j]!.val % 3329) % 3329) _ _ _
    (by simp) (by simp [hw]) ?_ ?_) ?_
  · intro i it it' x _ hi e _ _
    have hi : i.val < 21 := hw ▸ hi
    simp only [field.add_scaled_loop.body, e, bind_tc_ok]
    step as ⟨p, hp⟩
    step as ⟨q, hq⟩
    have hp' : p = a.val[i.val]! := by rw [hp]; simp_lists
    have hq' : q = b.val[i.val]! := by rw [hq]; simp_lists
    have := hp' ▸ ha.lt hi
    have := hq' ▸ hb.lt hi
    step as ⟨m, hm⟩
    have : m.val < 3329 := by omega
    step as ⟨s, hs⟩
    step as ⟨y, hy⟩
    exact ⟨s, by rw [hs, hm, hp', hq'], by rw [hy]⟩
  · intro it it' x e
    simp [field.add_scaled_loop.body, e]
  · intro r h
    refine (holds_iff _ _).2 fun i => ?_
    rw [h.1 i.val (by simp) (by have := i.isLt; show i.val < field.W.val; omega), Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← ha.cast i, ← hb.cast i,
      ← Nat.cast_mul, ← Nat.cast_add, ZMod.val_natCast]
    omega

theorem poly_spec (t : Usize) (s : Array U16 21#usize) (a : Slice (Array U16 21#usize)) (z : U16) (σ : Value)
    (A : Fin N → Value) (ht : 0 < t.val) (htN : t.val ≤ N) (hl : a.val.length = N) (hs : Holds s σ)
    (ha : ∀ j : Fin N, Holds a.val[j.val]! (A j)) (hz : z.val < 3329) :
    field.poly t s a z ⦃ r => Holds r (poly t.val σ A (z.val : ZMod 3329)) ⦄ := by
  unfold field.poly field.poly_loop
  step as ⟨n, hn⟩
  refine index_loop _ (fun i (y : Array U16 21#usize × U16) => Holds y.1 (poly (i + 1) σ A (z.val : ZMod 3329)) ∧
    y.2.val < 3329 ∧ (y.2.val : ZMod 3329) = (z.val : ZMod 3329) ^ i) _ _ _ _ (by simp) ⟨by simpa [poly] using hs, by simp, by simp⟩ ?_ ?_
  · rintro i it it' ⟨sum, power⟩ hi e ⟨h1, h2, h3⟩
    simp only [field.poly_loop.body, e, bind_tc_ok]
    step with mul_res as ⟨p, hp, hp'⟩
    step as ⟨y, hy⟩
    have hi' : i.val < N := by omega
    have hy' : Holds y (A ⟨i.val, hi'⟩) := by
      have : y = a.val[i.val]! := by rw [hy]; simp_lists
      rw [this]; exact ha ⟨i.val, hi'⟩
    step with add_scaled_spec _ _ _ _ _ h1 hy' hp as ⟨r, hr⟩
    refine ⟨_, rfl, ?_, hp, by rw [hp', h3, pow_succ]⟩
    have : poly (i.val + 1 + 1) σ A (z.val : ZMod 3329) =
        poly (i.val + 1) σ A (z.val : ZMod 3329) + (p.val : ZMod 3329) • A ⟨i.val, hi'⟩ := by
      have hf : (univ.filter fun j : Fin N => j.val + 1 < i.val + 1 + 1) =
          insert ⟨i.val, hi'⟩ (univ.filter fun j : Fin N => j.val + 1 < i.val + 1) := by
        ext j; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
      rw [poly, poly, hf, sum_insert (by simp), hp', h3, ← pow_succ, add_assoc, add_comm (_ • _)]
    exact this ▸ hr
  · rintro it it' ⟨sum, power⟩ e ⟨h1, _⟩
    simp only [field.poly_loop.body, e, bind_tc_ok]
    exact WP.spec_ok _ |>.2 ⟨_, rfl, by rwa [show n.val + 1 = t.val by omega] at h1⟩

theorem erase_succ (k j : ℕ) (h : k ≠ j) : (range (k + 1)).erase j = insert k ((range k).erase j) := by
  ext i; simp only [mem_erase, mem_range, mem_insert]; omega
theorem erase_succ_self (k : ℕ) : (range (k + 1)).erase k = (range k).erase k := by
  ext i; simp only [mem_erase, mem_range]; omega

theorem weight_spec (t : Usize) (x : Slice U16) (j : Usize) (hx : t.val ≤ x.val.length) (hj : j.val < t.val)
    (hp : ∀ i < t.val, x.val[i]!.val < 3329) : field.weight t x j ⦃ r => r.val < 3329 ∧ (r.val : ZMod 3329) =
      ∏ i ∈ (range t.val).erase j.val,
        (x.val[i]!.val : ZMod 3329) / ((x.val[i]!.val : ZMod 3329) - (x.val[j.val]!.val : ZMod 3329)) ⦄ := by
  have hl : field.weight_loop ⟨0#usize, t⟩ x j 1#u16 1#u16 ⦃ y => y.1.val < 3329 ∧ y.2.val < 3329 ∧
      (y.1.val : ZMod 3329) = ∏ i ∈ (range t.val).erase j.val, (x.val[i]!.val : ZMod 3329) ∧
      (y.2.val : ZMod 3329) = ∏ i ∈ (range t.val).erase j.val,
        ((x.val[i]!.val : ZMod 3329) - (x.val[j.val]!.val : ZMod 3329)) ⦄ := by
    unfold field.weight_loop
    refine index_loop _ (fun k (y : U16 × U16) => y.1.val < 3329 ∧ y.2.val < 3329 ∧
      (y.1.val : ZMod 3329) = ∏ i ∈ (range k).erase j.val, (x.val[i]!.val : ZMod 3329) ∧
      (y.2.val : ZMod 3329) = ∏ i ∈ (range k).erase j.val,
        ((x.val[i]!.val : ZMod 3329) - (x.val[j.val]!.val : ZMod 3329))) _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro i it it' ⟨u, d⟩ hi e ⟨h1, h2, h3, h4⟩
      simp only [field.weight_loop.body, e, bind_tc_ok]
      change WP.spec (if (i != j) = true then _ else _) _
      dsimp only at h1 h2 h3 h4
      split
      · rename_i h
        have h : i.val ≠ j.val := fun e => (bne_iff_ne.1 h) (UScalar.eq_of_val_eq e)
        step as ⟨p, hp1⟩
        have hp' : p = x.val[i.val]! := by rw [hp1]; simp_lists
        have := hp' ▸ hp _ hi
        step with mul_res as ⟨u', hu, hu'⟩
        step as ⟨p2, hp2⟩
        obtain rfl : p = p2 := hp1.trans hp2.symm
        step as ⟨q, hq1⟩
        have hq' : q = x.val[j.val]! := by rw [hq1]; simp_lists
        have := hq' ▸ hp _ hj
        step with sub_res as ⟨w, hw, hw'⟩
        step with mul_res as ⟨d', hd, hd'⟩
        refine ⟨_, rfl, hu, hd, ?_, ?_⟩
        · rw [erase_succ _ _ h, prod_insert (by simp), hu', h3, hp', mul_comm]
        · rw [erase_succ _ _ h, prod_insert (by simp), hd', h4, hw', hp', hq', mul_comm]
      · rename_i h
        have h : i.val = j.val := by simpa using h
        refine WP.spec_ok _ |>.2 ⟨_, rfl, h1, h2, ?_, ?_⟩
        · rw [h, erase_succ_self, h3, h]
        · rw [h, erase_succ_self, h4, h]
    · rintro it it' ⟨u, d⟩ e h
      simp only [field.weight_loop.body, e, bind_tc_ok]
      exact WP.spec_ok _ |>.2 ⟨_, rfl, h⟩
  unfold field.weight
  step with hl as ⟨u, d, h1, h2, h3, h4⟩
  step with inv_res as ⟨v, hv, hv'⟩
  refine WP.spec_mono (mul_res u v h1 hv) fun r h => ⟨h.1, ?_⟩
  rw [h.2, hv', h3, h4, prod_div_distrib, div_eq_mul_inv]

/-- Interpolation at 0 through the first t points, which are distinct. -/
theorem at_zero_spec (t : Usize) (x : Slice U16) (y : Slice (Array U16 21#usize)) (Y : ℕ → Value)
    (hx : t.val ≤ x.val.length) (hy : t.val ≤ y.val.length) (hp : ∀ i < t.val, x.val[i]!.val < 3329)
    (hY : ∀ i < t.val, Holds y.val[i]! (Y i)) :
    field.at_zero t x y ⦃ r => Holds r (∑ j ∈ range t.val, (∏ i ∈ (range t.val).erase j,
      (x.val[i]!.val : ZMod 3329) / ((x.val[i]!.val : ZMod 3329) - (x.val[j]!.val : ZMod 3329))) • Y j) ⦄ := by
  unfold field.at_zero field.at_zero_loop
  refine index_loop _ (fun k (s : Array U16 21#usize) => Holds s (∑ j ∈ range k, (∏ i ∈ (range t.val).erase j,
      (x.val[i]!.val : ZMod 3329) / ((x.val[i]!.val : ZMod 3329) - (x.val[j]!.val : ZMod 3329))) • Y j)) _ _ _ _ (by simp) ?_ ?_ ?_
  · refine (holds_iff _ _).2 fun i => ?_
    rw [getElem!_pos _ i.val (by simp)]
    simp [-List.reduceReplicate]
  · intro j it it' s hj e h
    simp only [field.at_zero_loop.body, e, bind_tc_ok]
    step with weight_spec t x j hx hj hp as ⟨w, hw, hw'⟩
    step as ⟨a, ha⟩
    have ha' : Holds a (Y j.val) := by
      have : a = y.val[j.val]! := by rw [ha]; simp_lists
      rw [this]; exact hY _ hj
    step with add_scaled_spec _ _ _ _ _ h ha' hw as ⟨r, hr⟩
    exact ⟨_, rfl, by rw [sum_range_succ, ← hw']; exact hr⟩
  · intro it it' s e h
    simp only [field.at_zero_loop.body, e, bind_tc_ok]
    exact WP.spec_ok _ |>.2 ⟨_, rfl, h⟩
end Refine.OwnKeys
