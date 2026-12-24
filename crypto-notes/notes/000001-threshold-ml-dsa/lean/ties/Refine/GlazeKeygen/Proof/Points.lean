import Refine.GlazeKeygen.Proof.Class
/-! # Points modulo q, and the image -/
noncomputable section
namespace Refine.GlazeKeygen
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_keygen
open Common (Bytes Fq q)
open Refine.Mldsa (Gives read)
open Refine.Glaze (Runs Words64 Flow Ints Vec ip strs text keyOf setting label cshake two IsListed)
open Refine.Pingo (P Crypto Obeys Res lex hashed slice Doing Reading Left)
open Refine.Pingo.Kg (Hx Has links)
open pingo (Abort)
open List (range)
open Refine.Pingo.Sto (cell cell_set vget vmut sget aget grid_spec bang_set)
open ControlFlow

theorem small_ne {a b : ℕ} (ha : a ≤ 26) (hb : b ≤ 26) (h : a ≠ b) : (a : Fq) ≠ b := fun e =>
  h (by have := (ZMod.natCast_eq_natCast_iff' a b q).1 e; rwa [Nat.mod_eq_of_lt (by simp [q]; omega), Nat.mod_eq_of_lt (by simp [q]; omega)] at this)
theorem through_eq (T : ℕ) (y : ℕ → Fq) (x : Fq) :
    through T y x = (Lagrange.interpolate (Finset.range T) (fun u : ℕ => (u + 1 : Fq)) y).eval x := by
  simp only [through, Lagrange.interpolate_apply, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C, Lagrange.basis,
    Polynomial.eval_prod, Lagrange.basisDivisor, Polynomial.eval_sub, Polynomial.eval_X, add_sub_add_right_eq_sub, mul_comm]
theorem nodes {T : ℕ} (hT : T ≤ 25) : Set.InjOn (fun u : ℕ => (u + 1 : Fq)) (Finset.range T) := fun a ha b hb e => by
  by_contra n
  exact small_ne (by simp at ha; omega) (by simp at hb; omega) n (add_right_cancel e)
theorem through_node {T : ℕ} (hT : T ≤ 25) (y : ℕ → Fq) {j} (hj : j < T) : through T y (j + 1) = y j := by
  rw [through_eq]; exact Lagrange.eval_interpolate_at_node y (nodes hT) (Finset.mem_range.2 hj)
/-- Values of a polynomial of degree below T lie on it. -/
theorem through_eval {T : ℕ} (hT : T ≤ 25) (F : Polynomial Fq) (hF : F.degree < T) (x : Fq) : through T (fun u => F.eval (u + 1 : Fq)) x = F.eval x := by
  rw [through_eq, ← Lagrange.eq_interpolate (nodes hT) (by simpa using hF)]
theorem vec_at {α : Type} [Inhabited α] {n : ℕ} (v : Vector α n) (i : ℕ) (h : i < n) : v[i]! = v[i] := getElem!_pos ..
theorem vec_out {α : Type} [Inhabited α] {n : ℕ} (v : Vector α n) (i : ℕ) (h : ¬ i < n) : v[i]! = default := getElem!_neg _ _ h
theorem list_at {α : Type} [Inhabited α] (v : List α) (i : ℕ) (h : i < v.length) : v[i]! = v[i] := getElem!_pos ..
theorem image_eq (c : Class) (rho) (x : ℕ → Fq) (e) : c.image rho x e = if h : e / 256 < c.par.k then
    (∑ j : Fin c.par.l, ∑ i : Fin 256, (let a := (Fips204.untransform (c.matrix rho))[e / 256][j]; let t : Fin 256 := ⟨e % 256, Nat.mod_lt _ (by decide)⟩
      if i ≤ t then a[t - i] else -a[t - i]) * x (256 * j + i)) + x (256 * (c.par.l + e / 256) + e % 256)
    else (default : Fips204.Rq)[e % 256]! := by
  have m : e % 256 < 256 := Nat.mod_lt _ (by decide)
  unfold Class.image
  dsimp only
  split
  · rename_i h
    rw [vec_at _ _ h, vec_at _ _ m]
    simp [Fips204.add, Fips204.matrixVector, Fips204.ringProduct]
  · rename_i h
    rw [vec_out _ _ h]
theorem default_zero (i : ℕ) : (default : Fips204.Rq)[i]! = 0 := by
  by_cases h : i < 256
  · rw [getElem!_pos _ i h]; exact Vector.getElem_replicate h
  · rw [getElem!_neg _ i h]; rfl
theorem image_add (c : Class) (rho) (x y : ℕ → Fq) (e) : c.image rho (x + y) e = c.image rho x e + c.image rho y e := by
  simp only [image_eq, default_zero, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  split
  · ring
  · simp
theorem image_smul (c : Class) (rho) (a : Fq) (x : ℕ → Fq) (e) : c.image rho (a • x) e = a * c.image rho x e := by
  simp only [image_eq, default_zero, Pi.smul_apply, smul_eq_mul]
  split
  · simp only [mul_add, Finset.mul_sum, mul_left_comm]
  · simp
theorem image_congr (c : Class) (rho) {x y : ℕ → Fq} (h : ∀ e < 256 * c.polys, x e = y e) (e) : c.image rho x e = c.image rho y e := by
  have m : e % 256 < 256 := Nat.mod_lt _ (by decide)
  simp only [image_eq]
  split
  · exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
      congrArg _ (h _ (by have := j.2; have := i.2; unfold Class.polys; omega))) (h _ (by unfold Class.polys; omega))
  · rfl
theorem Has.row' {v n} {g h' : ℕ → Fq} (op : Fq → Fq → Fq) (l : ℕ) (hl : l < n) (h : Has v n fun c => if c / 256 < l then op (g c) (h' c) else g c)
    (b r : Mldsa.Poly) (hb : ∀ i < 256, ((b.val[i]!).val : Fq) = h' (256 * l + i)) (h1 : Mldsa.Red r)
    (h2 : Mldsa.rq r = Vector.zipWith op (Mldsa.rq v[l]!) (Mldsa.rq b)) : Has (v.set l r) n fun c => if c / 256 < l + 1 then op (g c) (h' c) else g c := by
  refine ⟨by simp [h.1], fun c hc => ?_⟩
  have m : c % 256 < 256 := Nat.mod_lt _ (by decide)
  unfold cell
  rw [bang_set _ _ _ _ (by rw [h.1]; exact hl)]
  split
  · rename_i e
    refine ⟨h1 _ m, ?_⟩
    have := (h.2 c hc).2
    dsimp only at this ⊢
    rw [if_neg (by omega), e, cell] at this
    rw [← Pingo.Kg.rq_at r _ m, h2, Vector.getElem_zipWith, Pingo.Kg.rq_at, Pingo.Kg.rq_at, this, hb _ m, if_pos (by omega), show 256 * l + c % 256 = c by omega]
  · exact ⟨(h.2 c hc).1, (h.2 c hc).2.trans (if_congr (by omega) rfl rfl)⟩
variable [pingo.Keys]

theorem inverse_spec (x : U32) (hx : x.val < q) (h0 : (x.val : Fq) ≠ 0) : points.inverse x ⦃ y => y.val < q ∧ (y.val : Fq) = (x.val : Fq)⁻¹ ⦄ := by
  unfold points.inverse points.inverse_loop
  refine span_loop steps32 _ (fun k (o : U32 × U32) => o.1.val < q ∧ o.2.val < q ∧ (o.1.val : Fq) = (x.val : Fq) ^ ((q - 2) % 2 ^ k) ∧
    (o.2.val : Fq) = (x.val : Fq) ^ 2 ^ k) _ _ _ _ ⟨by simp [q], hx, by simp [Nat.mod_one], by simp⟩ ?_ ?_
  · rintro i it it' ⟨o, p⟩ - hi e ⟨h1, h2, h3, h4⟩
    have hi : i.val < 23 := hi
    simp only [points.inverse_loop.body, e, bind_tc_ok, lift, uncurry_apply_pair]
    have Q := Pingo.Sto.Q_val
    step as ⟨b, eb⟩
    step as ⟨c, ec, _⟩
    have ec' : c.val = (q - 2) / 2 ^ i.val := by rw [ec, eb, Q, Nat.shiftRight_eq_div_pow]
    have sp : (q - 2) % 2 ^ (i.val + 1) = (q - 2) % 2 ^ i.val + 2 ^ i.val * (c.val % 2) := by rw [ec', pow_succ, Nat.mod_mul]
    have : (if c &&& 1#u32 = 1#u32 then mldsa.ring.mul o p else ok o) ⦃ w => w.val < q ∧ (w.val : Fq) = (x.val : Fq) ^ ((q - 2) % 2 ^ (i.val + 1)) ⦄ := by
      split
      · next g =>
        have : c.val % 2 = 1 := by simpa [UScalar.eq_equiv, Nat.and_one_is_mod] using g
        exact spec_mono (Mldsa.mul_spec o p h1 h2) fun w ⟨w1, w2⟩ => ⟨w1, by rw [w2, sp, this, mul_one, pow_add, h3, h4]⟩
      · next g =>
        have : c.val % 2 = 0 := by
          have : ¬ c.val % 2 = 1 := by simpa [UScalar.eq_equiv, Nat.and_one_is_mod] using g
          omega
        exact (spec_ok _).2 ⟨h1, by rw [sp, this, mul_zero, add_zero, h3]⟩
    step with this as ⟨w, w1, w2⟩
    step with Mldsa.mul_spec p p h2 h2 as ⟨a, a1, a2⟩
    exact .inl ⟨_, rfl, w1, a1, w2, by rw [a2, h4, pow_succ, pow_mul, sq]⟩
  · rintro it it' ⟨o, p⟩ e ⟨h1, -, h3, -⟩
    simp only [points.inverse_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, h1, ?_⟩
    rw [h3, show (q - 2) % 2 ^ max (0#u32).val (23#u32).val = q - 2 by decide]
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← pow_succ]; exact ZMod.pow_card_sub_one_eq_one h0
theorem factors_spec (n i : Usize) (hn : n.val ≤ 25) (hi : i.val < n.val) : points.factors n i ⦃ r => r.length = n.val ∧ ∀ u < n.val,
    (r.val[u]!).val < q ∧ ((r.val[u]!).val : Fq) = ((u + 1 : Fq) - (i.val + 1)) * (u + 1 : Fq)⁻¹ ⦄ := by
  unfold points.factors points.factors_loop
  have cn := Pingo.Sto.cast_small (b := .U32) n (by omega) (by simp)
  have ci := Pingo.Sto.cast_small (b := .U32) i (by omega) (by simp)
  simp only [lift, bind_tc_ok]
  refine span_loop steps32 _ (fun k (r : Vec U32) => r.length = k ∧ ∀ u < k, (r.val[u]!).val < q ∧
    ((r.val[u]!).val : Fq) = ((u + 1 : Fq) - (i.val + 1)) * (u + 1 : Fq)⁻¹) _ _ _ _ ⟨rfl, by simp⟩ ?_ ?_
  · rintro u it it' r - hu e ⟨h1, h2⟩
    rw [cn] at hu
    simp only [points.factors_loop.body, e, bind_tc_ok, lift, uncurry_apply_pair]
    step as ⟨a, ea⟩
    step as ⟨b, eb⟩
    step with Mldsa.sub_spec a b (by simp [q]; omega) (by simp [q]; omega) as ⟨c, c1, c2⟩
    step as ⟨d, ed⟩
    step with inverse_spec d (by simp [q]; omega) (by simpa using small_ne (a := d.val) (b := 0) (by omega) (by omega) (by omega)) as ⟨f, f1, f2⟩
    step with Mldsa.mul_spec c f c1 f1 as ⟨g, g1, g2⟩
    step as ⟨w, hw⟩
    refine .inl ⟨_, rfl, by simp [hw, ← h1], fun x hx => ?_⟩
    have l : r.val.length = u.val := h1
    rw [hw]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hx with hx | rfl
    · rw [list_at _ x (by simp; omega), List.getElem_append_left (by omega), ← list_at _ x (by omega)]; exact h2 x hx
    · rw [list_at _ _ (by simp; omega), List.getElem_append_right (by omega)]
      simp only [l, Nat.sub_self, List.getElem_cons_zero]
      exact ⟨g1, by rw [g2, c2, f2, ea, eb, ed, ci]; push_cast; rfl⟩
  · rintro it it' r e h
    simp only [points.factors_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    rw [cn, max_eq_right (by simp)] at h
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem weight_spec {p k} (h : IsPlan p k) (hN : k.c.N ≤ 25) (f : Slice U32) (hf : f.val = p.factors.val) (H : U32) :
    points.weight f H ⦃ r => r.val < q ∧ (r.val : Fq) = k.c.lagrange (Run.members k.c.N H.val) (k.i + 1) ⦄ := by
  unfold points.weight points.weight_loop
  have lf : f.val.length = k.c.N := hf ▸ h.factors.1
  refine index_loop _ (fun n (r : U32) => r.val < q ∧ (r.val : Fq) = ∏ u ∈ Finset.range n with ¬ H.val.testBit u, ((u + 1 : Fq) - (k.i + 1)) * (u + 1 : Fq)⁻¹)
    _ _ _ _ (by simp) ⟨by decide, by simp⟩ ?_ ?_
  · rintro u it it' r hu e ⟨h1, h2⟩
    have hu : u.val < k.c.N := by simpa [lf] using hu
    simp only [points.weight_loop.body, e, bind_tc_ok, lift, uncurry_apply_pair]
    step as ⟨a, ea, _⟩
    have b : a &&& 1#u32 = 0#u32 ↔ ¬ H.val.testBit u.val := by
      rw [UScalar.eq_equiv, UScalar.val_and, ea, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
      simp [Nat.and_one_is_mod]
    rw [Finset.range_add_one, Finset.filter_insert]
    split
    · rename_i g
      step with sget f u (by omega) as ⟨x, ex⟩
      have := h.factors.2 _ hu
      rw [← hf, ← ex] at this
      step with Mldsa.mul_spec r x h1 this.1 as ⟨w, w1, w2⟩
      exact ⟨_, rfl, w1, by rw [if_pos (b.1 g), Finset.prod_insert (by simp), w2, h2, this.2, mul_comm]⟩
    · rename_i g
      exact (spec_ok _).2 ⟨_, rfl, h1, by rw [if_neg (mt b.2 g), h2]⟩
  · rintro it it' r e ⟨h1, h2⟩
    simp only [points.weight_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, h1, h2.trans (Finset.prod_congr ?_ fun _ _ => rfl)⟩
    ext u; simp [Run.members, lf]; tauto
theorem basis_spec (t u x : U32) (ht : t.val ≤ 25) (hu : u.val < t.val) (hx : x.val ≤ 26) : points.basis t u x ⦃ r => r.val < q ∧
    (r.val : Fq) = ∏ v ∈ (Finset.range t.val).erase u.val, ((x.val : Fq) - (v + 1)) * ((u.val : Fq) - v)⁻¹ ⦄ := by
  unfold points.basis points.basis_loop
  refine span_loop steps32 _ (fun n (r : U32) => r.val < q ∧ (r.val : Fq) = ∏ v ∈ (Finset.range n).erase u.val, ((x.val : Fq) - (v + 1)) * ((u.val : Fq) - v)⁻¹)
    _ _ _ _ ⟨by decide, by simp⟩ ?_ ?_
  · rintro v it it' r - hv e ⟨h1, h2⟩
    simp only [points.basis_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    split
    · rename_i g
      have g : v.val ≠ u.val := by simpa [UScalar.eq_equiv] using g
      step as ⟨a, ea⟩
      step with Mldsa.sub_spec x a (by simp [q]; omega) (by simp [q]; omega) as ⟨b, b1, b2⟩
      step with Mldsa.sub_spec u v (by simp [q]; omega) (by simp [q]; omega) as ⟨c, c1, c2⟩
      step with inverse_spec c c1 (c2 ▸ sub_ne_zero.2 (small_ne (by omega) (by omega) g.symm)) as ⟨d, d1, d2⟩
      step with Mldsa.mul_spec b d b1 d1 as ⟨f, f1, f2⟩
      step with Mldsa.mul_spec r f h1 f1 as ⟨w, w1, w2⟩
      refine .inl ⟨_, rfl, w1, ?_⟩
      rw [Finset.range_add_one, Finset.erase_insert_of_ne g, Finset.prod_insert (by simp), w2, h2, f2, b2, d2, c2, ea, mul_comm]; push_cast; rfl
    · rename_i g
      have g : v.val = u.val := by simpa [UScalar.eq_equiv] using g
      refine (spec_ok _).2 (.inl ⟨_, rfl, h1, ?_⟩)
      rw [h2, Finset.range_add_one, g, Finset.erase_insert (by simp), Finset.erase_eq_of_notMem (by simp)]
  · rintro it it' r e h
    simp only [points.basis_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    rw [max_eq_right (by simp)] at h
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem add_times_mod (a b : Slice Poly) (w : U32) (hw : w.val < q) {n g f} (ha : Has a.val n g) (hb : Has b.val n f) :
    points.add_times a w b ⦃ r => Has r.val n fun e => g e + w.val * f e ⦄ := by
  unfold points.add_times points.add_times_loop0
  have la : a.len.val = n := by simp [ha.1]
  refine index_loop _ (fun j (r : Slice Poly) => Has r.val n fun e => if e < 256 * j then g e + w.val * f e else g e) _ _ _ _ (by simp)
    (ha.congr fun _ _ => by simp) ?_ ?_
  · rintro j it it' r hj e h
    rw [la] at hj
    simp only [points.add_times_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    have : points.add_times_loop0_loop0 ⟨0#usize, 256#usize⟩ r w b j ⦃ s => Has s.val n fun e => if e < 256 * (j.val + 1) then g e + w.val * f e else g e ⦄ := by
      unfold points.add_times_loop0_loop0
      refine index_loop _ (fun c (s : Slice Poly) => Has s.val n fun e => if e < 256 * j.val + c then g e + w.val * f e else g e) _ _ _ _ (by simp) h ?_ ?_
      · rintro c it it' s hc e h
        have hc : c.val < 256 := hc
        simp only [points.add_times_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
        step with sget s j (by rw [h.1]; exact hj) as ⟨x, ex⟩
        step with aget x c hc as ⟨y, ey⟩
        step with sget b j (by rw [hb.1]; exact hj) as ⟨x', ex'⟩
        step with aget x' c hc as ⟨y', ey'⟩
        have p := h.at hj hc
        have p' := hb.at hj hc
        rw [cell, ← ex, ← ey] at p
        rw [cell, ← ex', ← ey'] at p'
        step with Mldsa.mul_spec w y' hw p'.1 as ⟨m, m1, m2⟩
        step with Mldsa.add_spec y m p.1 m1 as ⟨z, z1, z2⟩
        have ls : j.val < s.val.length := by rw [h.1]; exact hj
        step as ⟨o, back, eo, eb⟩
        step as ⟨o', eo'⟩
        refine ⟨_, rfl, by simp [eb, h.1], fun t ht => ?_⟩
        have : (back o').val = s.val.set j.val ((s.val[j.val]!).set c z) := by rw [eb, eo', eo, list_at _ _ ls]; simp
        rw [this, cell_set _ _ _ ls hc]
        split
        · rename_i k
          obtain rfl : t = 256 * j.val + c.val := by omega
          exact ⟨z1, by rw [z2, m2, p.2, p'.2, if_neg (by omega)]; exact (if_pos (by omega)).symm⟩
        · exact ⟨(h.2 t ht).1, (h.2 t ht).2.trans (if_congr (by omega) rfl rfl)⟩
      · rintro it it' s e h
        simp only [points.add_times_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
        exact (spec_ok _).2 ⟨_, rfl, h⟩
    step with this as ⟨s, hs⟩
    exact ⟨_, rfl, hs⟩
  · rintro it it' r e h
    simp only [points.add_times_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h.congr fun _ he => if_pos (la ▸ he)⟩
theorem through_spec (v : Slice (Vec Poly)) (t : Usize) (x : U32) (n : ℕ) (y : ℕ → ℕ → Fq) (ht : 1 ≤ t.val ∧ t.val ≤ v.length ∧ t.val ≤ 25)
    (hx : x.val ≤ 26) (hv : ∀ j < v.length, Has (v.val[j]!).val n (y j)) :
    points.through v t x ⦃ r => Has r.val n fun e => through t.val (y · e) x.val ⦄ := by
  unfold points.through points.through_loop
  have lv : t.val ≤ v.val.length := ht.2.1
  step with sget v 0#usize (by simp; omega) as ⟨a, ea⟩
  step with grid_spec (inst := core.clone.CloneU32) (fun _ => rfl) 0#u32 a.len as ⟨o, lo, zo⟩
  have ln : a.len.val = n := by rw [ea]; simpa using (hv 0 (by simp; omega)).1
  have ct := Pingo.Sto.cast_small (b := .U32) t (by omega) (by simp)
  refine index_loop _ (fun m (r : Vec Poly) => Has r.val n fun e => ∑ u ∈ Finset.range m,
    (∏ w ∈ (Finset.range t.val).erase u, ((x.val : Fq) - (w + 1)) * ((u : Fq) - w)⁻¹) * y u e) _ _ _ _ (by simp)
    ⟨lo.trans ln, fun c hc => by rw [zo _ (by omega) _ (Nat.mod_lt _ (by decide))]; simp [q]⟩ ?_ ?_
  · rintro u it it' r hu e h
    have cu := Pingo.Sto.cast_small (b := .U32) u (by omega) (by simp)
    simp only [points.through_loop.body, e, bind_tc_ok, lift, uncurry_apply_pair, alloc.vec.Vec.deref_mut]
    step with basis_spec (UScalar.cast .U32 t) (UScalar.cast .U32 u) x (by omega) (by omega) hx as ⟨w, w1, w2⟩
    step with sget v u (by omega) as ⟨b, eb⟩
    have hb : Has b.deref.val n (y u.val) := by rw [Gauss.deref_val, eb]; exact hv u.val (by simp; omega)
    step with add_times_mod r.slice b.deref w w1 h hb as ⟨s, hs⟩
    exact ⟨_, rfl, hs.congr fun c _ => by rw [Finset.sum_range_succ, w2, ct, cu]⟩
  · rintro it it' r e h
    simp only [points.through_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem image_spec (hw : Words64) {x s} (h : IsSetup x s) (rho) (v : Slice Poly) {g} (hv : Has v.val s.c.polys g) :
    run.image x rho v ⦃ r => Has r.val.val s.c.par.k (s.c.image (bytes rho.val) g) ⦄ := by
  have F := h.cls.facts
  have r0 : x.class.rows.val[0]? = some s.c.first := by rw [h.cls.rows.1, ← List.head?_eq_getElem?, List.head?_map]; exact F.first.1
  obtain ⟨l0, r0⟩ := List.getElem?_eq_some_iff.1 r0
  have lv : v.val.length = s.c.par.l + s.c.par.k := hv.1
  have sz := F.sizes.2.2.2.2.2.2
  have pl : s.c.polys = s.c.par.l + s.c.par.k := rfl
  unfold run.image
  refine spec_bind h.cls.parts ?_
  rintro ⟨l, k⟩ ⟨(el : l.val = _), (ek : k.val = _)⟩
  simp only [uncurry_apply_pair, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok, lift, alloc.vec.Vec.deref_mut]
  step with grid_spec (inst := core.clone.CloneU32) (fun _ => rfl) 0#u32 k as ⟨o, lo, _⟩
  step as ⟨r, er⟩
  obtain rfl : r = s.c.first := er.trans r0
  rw [Glaze.Comb.format_set, bind_tc_ok]
  step with Mldsa.expand_a_exact (Glaze.setOf s.c.first.format) rho as ⟨m, hm, _⟩
  step as ⟨t, ht, _⟩
  have tj (j : ℕ) (hj : j < s.c.par.l) : t.val[j]! = v.val[j]! := by
    rw [ht, getElem!_pos _ j (by simp; omega), getElem!_pos _ j (by omega)]; simp
  refine spec_bind (Mldsa.times_spec m (s.c.matrix (bytes rho.val)) t o.slice hm ⟨by show s.c.par.l ≤ _; simp [ht]; omega, fun j (hj : j < s.c.par.l) => tj j hj ▸ hv.red (by omega)⟩
    (by rw [← ek]; exact lo.ge)) fun r ⟨r1, r2, r3⟩ => ?_
  rw [Fips204.matrixVectorNTT_intt] at r2
  have e1 : Mldsa.vq t.val s.c.par.l = .ofFn fun j => .ofFn fun i => g (256 * j + i) := by
    ext j hj i hi
    simp only [Mldsa.vq, Mldsa.rq, Vector.getElem_ofFn, tj j hj]
    exact (hv.at (by unfold Class.polys; omega) hi).2
  let G (e : ℕ) : Fq := ((Mldsa.vq r.val s.c.par.k)[e / 256]!)[e % 256]!
  have h0 : Has r.val s.c.par.k G := ⟨r3.1.trans (lo.trans ek), fun c hc => ⟨r1.2 _ (show _ < s.c.par.k by omega) _ (Nat.mod_lt _ (by decide)), by
    simp only [G]; rw [vec_at _ (c / 256) (by omega), vec_at _ _ (Nat.mod_lt _ (by decide))]; simp only [Mldsa.vq, Mldsa.rq, cell, Vector.getElem_ofFn]⟩⟩
  unfold run.image_loop
  refine index_loop _ (fun n (z : Z (Vec Poly)) => Has z.val.val s.c.par.k fun c => if c / 256 < n then G c + g (256 * s.c.par.l + c) else G c)
    _ _ _ _ (by simp) (h0.congr fun _ _ => (if_neg (Nat.not_lt_zero _)).symm) ?_ ?_
  · rintro n it it' z hn e p
    rw [ek] at hn
    simp only [run.image_loop.body, e, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
    refine spec_bind (vmut z.val n (by rw [p.1]; exact hn)) ?_
    rintro ⟨a, back⟩ ⟨rfl, hb⟩
    simp only [uncurry_apply_pair]
    step as ⟨i, hi⟩
    step with sget v i (by omega) as ⟨b, eb⟩
    have hb' : i.val < s.c.polys := by unfold Class.polys; omega
    step with Mldsa.add_assign_spec _ b (p.red hn) (eb ▸ hv.red hb') as ⟨u, u1, u2⟩
    refine ⟨_, rfl, hb u ▸ Has.row' (· + ·) _ hn p b u (fun c hc => ?_) u1 u2⟩
    rw [eb]; exact (hv.at hb' hc).2.trans (by rw [hi, el]; congr 1; omega)
  · rintro it it' z e p
    simp only [run.image_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, p.congr fun c hc => ?_⟩
    have m : c % 256 < 256 := Nat.mod_lt _ (by decide)
    rw [if_pos (by omega)]
    simp only [G, r2, e1, Class.image]
    have d : c / 256 < s.c.par.k := by omega
    rw [vec_at _ _ d, vec_at _ _ m, vec_at _ _ d, vec_at _ _ m]
    simp only [Fips204.add, Vector.getElem_zipWith, Vector.getElem_ofFn]
    congr 2; omega

end Refine.GlazeKeygen
