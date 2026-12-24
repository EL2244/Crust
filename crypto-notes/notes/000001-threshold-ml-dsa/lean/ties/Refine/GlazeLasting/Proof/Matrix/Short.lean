import Refine.GlazeLasting.Proof.Matrix.Base
import Refine.Glaze.Proof.Fixed
/-! # K2: the factor and the test of its rest -/
noncomputable section
namespace Refine.GlazeLasting.Matrix
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar glaze_lasting Classical Finset
open Glaze.Rotation (bmod_small shl128)

theorem Sq.set {l L} (h : Sq l L) {i j} (hi : i < 48) (hj : j < 48) (x : I128) :
    Sq (l.set (48 * i + j) x) fun a k => if a = i ∧ k = j then x.val else L a k := by
  refine ⟨by simp [h.1], fun a ha k hk => ?_⟩
  have := h.1
  dsimp only
  split
  · next c => rw [c.1, c.2, getElem!_pos _ _ (by simp; omega), List.getElem_set_self]
  · next c => rw [← h.2 a ha k hk, getElem!_pos _ _ (by simp; omega), List.getElem_set_ne (by omega), getElem!_pos _ _ (by omega)]
theorem Sq.congr {l L L'} (h : Sq l L) (e : ∀ i < 48, ∀ k < 48, L i k = L' i k) : Sq l L' := ⟨h.1, fun i hi k hk => (h.2 i hi k hk).trans (e i hi k hk)⟩
@[step] theorem room_spec : matrix.ROOM ⦃ r => r.val = 2 ^ 42 ⦄ := by
  unfold matrix.ROOM; step as ⟨x, h⟩; rw [h, shl128 (by norm_num)]; norm_num
@[step] theorem largest_spec : matrix.LARGEST ⦃ r => r.val = 2 ^ 36 ⦄ := by
  unfold matrix.LARGEST; step as ⟨x, h⟩; rw [h, shl128 (by norm_num)]; norm_num
@[step] theorem bound_spec : matrix.BOUND ⦃ r => r.val = 6 * 2 ^ 28 ⦄ := by
  have : (UScalar.hcast .I128 params.MOST_SLOTS).val = 16384 := by rw [UScalar.hcast_val_eq, most_slots_val]; rfl
  unfold matrix.BOUND; simp only [lift, bind_tc_ok]; step*
/-- The factor after the rows below i of column j. -/
def upto (L : Square) (j i : ℕ) (root : ℤ) (e : ℕ → ℤ) : Square := fun a k => if k = j ∧ j ≤ a ∧ a < i then (if a = j then root else e a) else L a k
theorem column_spec (a l : Slice I128) {A L} (ha : Sq a.val A) (hl : Sq l.val L) (uA : Under (2 ^ 77) A) (uL : Under (2 ^ 39) L) (j : Usize) (hj : j.val < 48) :
    matrix.column a l j ⦃ r => match column A L j.val with
      | some L' => r.1 = true ∧ Sq r.2.val L' ∧ Under (2 ^ 39) L'
      | none => r.1 = false ⦄ := by
  have := usize_big; have := masks_val; have := hl.1
  unfold matrix.column
  refine at_spec a ha j j hj hj _ _ fun x hx => ?_
  have b1 := abs_le.1 (uA _ hj _ hj)
  have b2 := abs_le.1 (sum_prod_le uL hj hj hj.le)
  have sq : ∑ k ∈ range j.val, L j.val k * L j.val k = ∑ k ∈ range j.val, L j.val k ^ 2 := sum_congr rfl fun _ _ => (pow_two _).symm
  have pos : 0 ≤ ∑ k ∈ range j.val, L j.val k ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  step as ⟨r, hr⟩
  step as ⟨y, hy⟩
  step with product_spec l hl uL j j j hj hj hj.le as ⟨p, hp⟩
  step as ⟨d, hd⟩
  unfold column
  rw [← sq, show A j.val j.val - 2 ^ 42 - ∑ k ∈ range j.val, L j.val k * L j.val k = d.val by omega]
  split
  · next c => rw [if_neg fun h => by scalar_tac]; simp
  next c =>
  have c : 0 < d.val := by scalar_tac
  have small : d.val ≤ 2 ^ 77 := by omega
  have e6 : (IScalar.hcast .U128 d).val = d.val.toNat := by
    have := IScalar.hcast_val_eq .U128 d; simp only [UScalarTy.numBits] at this; omega
  have s1 : 1 ≤ d.val.toNat.sqrt := by rw [Nat.le_sqrt]; omega
  have s2 : d.val.toNat.sqrt < 2 ^ 39 := by rw [Nat.sqrt_lt]; omega
  simp only [lift, bind_tc_ok, glaze.fixed.isqrt]
  step as ⟨s, hs⟩
  have er : (UScalar.hcast .I128 s).val = (d.val.toNat.sqrt : ℕ) := by
    rw [UScalar.hcast_val_eq, hs, e6]; simp only [zero_mul, zero_add]
    exact bmod_small (k := 127) (by rw [abs_of_nonneg (by positivity)]; omega)
  generalize UScalar.hcast .I128 s = root at er ⊢
  generalize d.val.toNat.sqrt = R at er s1 s2 ⊢
  step as ⟨i8, h8⟩
  step as ⟨i9, h9⟩
  rw [masks_val] at h8
  step as ⟨l1, h1⟩
  step as ⟨i0, h0⟩
  set e : ℕ → ℤ := fun i => (A i j.val - ∑ k ∈ range j.val, L i k * L j.val k).tdiv R with he
  unfold matrix.column_loop
  refine loop.spec_decr_nat (fun x => 48 - x.2.1.val) (fun x => j.val < x.2.1.val ∧ x.2.1.val ≤ 48 ∧
    if x.2.2 then Sq x.1.val (upto L j.val x.2.1.val R e) ∧ ∀ i ∈ Ioo j.val x.2.1.val, |e i| ≤ 2 ^ 36 else ∃ i ∈ Ioo j.val 48, ¬ |e i| ≤ 2 ^ 36) _ _ _ ?_ ?_
  · rintro ⟨m, i, fits⟩ ⟨i1, i2, I⟩
    dsimp only at i1 i2 I
    unfold matrix.column_loop.body
    cases fits
    · obtain ⟨i, m, n⟩ := I
      simp only [Bool.false_eq_true, if_false, spec_ok]
      rw [if_neg fun h => n (h.2 i m)]; trivial
    simp only [if_true] at I ⊢
    have un : Under (2 ^ 39) (upto L j.val i.val R e) := fun a ha k hk => by
      unfold upto; split_ifs with c1 c2
      · rw [abs_of_nonneg (by positivity)]; omega
      · exact (I.2 a (mem_Ioo.2 (by omega))).trans (by norm_num)
      · exact uL a ha k hk
    split
    swap
    · next c' =>
      have : i.val = 48 := by scalar_tac
      rw [this] at I un
      rw [spec_ok, if_pos ⟨c, I.2⟩]
      exact ⟨rfl, I.1, un⟩
    next c' =>
    have hi : i.val < 48 := by scalar_tac
    refine at_spec a ha i j hi hj _ _ fun z hz => ?_
    have b3 := abs_le.1 (uA _ hi _ hj)
    have b4 := abs_le.1 (sum_prod_le uL hi hj hj.le)
    step with product_spec m I.1 un i j j hi hj hj.le as ⟨q, hq⟩
    rw [sum_congr rfl (g := fun k => L i.val k * L j.val k) fun k hk => by
      have := mem_range.1 hk; simp only [upto]; rw [if_neg (by omega), if_neg (by omega)]] at hq
    step as ⟨w, hw⟩
    step as ⟨t, ht⟩
    have et : t.val = e i.val := by rw [ht, hw, hz, hq, er]
    step as ⟨g, hg⟩
    have turn : (if t > g then ok (m, false) else do
        let i7 ← matrix.LARGEST
        let i8 ← -. i7
        if t < i8 then ok (m, false) else
          let i9 ← params.MASKS * i
          let i10 ← i9 + j
          let s ← Slice.update m i10 t
          ok (s, true) : Result (Slice I128 × Bool)) ⦃ r => if r.2 then |e i.val| ≤ 2 ^ 36 ∧ r.1.val = m.val.set (48 * i.val + j.val) t else ¬ |e i.val| ≤ 2 ^ 36 ⦄ := by
      have := I.1.1
      rw [← et, abs_le]
      split
      · simp only [spec_ok, Bool.false_eq_true, if_false]; scalar_tac
      step as ⟨g', hg'⟩
      step as ⟨n, hn⟩
      split
      · simp only [spec_ok, Bool.false_eq_true, if_false]; scalar_tac
      step as ⟨u, hu⟩
      rw [masks_val] at hu
      step as ⟨v, hv⟩
      step as ⟨s', hs'⟩
      simp only [if_true]
      exact ⟨by scalar_tac, by scalar_tac, by rw [hs', Slice.set_val_eq, hv, hu]⟩
    step with turn as ⟨m', f', h'⟩
    step as ⟨i', hi'⟩
    refine ⟨by omega, by omega, ?_, by omega⟩
    cases f' <;> simp only [Bool.false_eq_true, if_false, if_true] at h' ⊢
    · exact ⟨i.val, mem_Ioo.2 ⟨i1, hi⟩, h'⟩
    · rw [h'.2, hi']
      refine ⟨(I.1.set hi hj t).congr fun a _ k _ => ?_, fun a m => ?_⟩
      · simp only [upto]; split_ifs <;> first | rfl | omega | simp_all
      · by_cases c : a = i.val
        · exact c ▸ h'.1
        · exact I.2 a (by rw [mem_Ioo] at m ⊢; omega)
  · refine ⟨by dsimp only; omega, by dsimp only; omega, ?_⟩
    simp only [if_true]
    rw [h1, Slice.set_val_eq, h9, h8, h0]
    refine ⟨(hl.set hj hj root).congr fun a _ k _ => ?_, fun a m => by rw [mem_Ioo] at m; omega⟩
    simp only [upto]; split_ifs <;> first | rfl | omega | simp_all

theorem factor_spec (a : Slice I128) {A} (ha : Sq a.val A) (uA : Under (2 ^ 77) A) : matrix.factor a ⦃ r => match (List.range 48).foldlM (column A) 0 with
      | some L => ∃ l, r = some l ∧ Sq l.val L ∧ Under (2 ^ 39) L
      | none => r = none ⦄ := by
  have := usize_big; have := masks_val
  unfold matrix.factor matrix.factor_loop
  step as ⟨n, hn⟩
  step as ⟨l, hl⟩
  have z : Sq l.val 0 := by
    rw [masks_val] at hn
    refine ⟨by rw [hl, List.length_replicate, hn], fun i hi k hk => ?_⟩
    rw [hl, getElem!_pos _ _ (by rw [List.length_replicate]; omega), List.getElem_replicate]; rfl
  refine spec_bind (loop.spec_decr_nat (fun x => 48 - x.2.1.val) (fun x => x.2.1.val ≤ 48 ∧ match (List.range x.2.1.val).foldlM (column A) 0 with
      | some L => x.2.2 = true ∧ Sq x.1.val L ∧ Under (2 ^ 39) L
      | none => x.2.2 = false) (fun r => match (List.range 48).foldlM (column A) 0 with
      | some L => r.2 = true ∧ Sq r.1.val L ∧ Under (2 ^ 39) L
      | none => r.2 = false) _ _ ?_ ⟨by simp, by simpa using ⟨z, fun _ _ _ _ => by simp⟩⟩) ?_
  · rintro ⟨m, j, fits⟩ ⟨j1, I⟩
    dsimp only at j1 I
    unfold matrix.factor_loop.body
    cases hf : (List.range j.val).foldlM (column A) 0 <;> simp only [hf] at I
    · subst I
      simp only [Bool.false_eq_true, if_false, spec_ok]
      rw [show 48 = j.val + (48 - j.val) by omega, List.range_add, List.foldlM_append, hf]; trivial
    obtain ⟨rfl, I1, I2⟩ := I
    simp only [if_true]
    split
    swap
    · have : j.val = 48 := by scalar_tac
      rw [spec_ok, ← this, hf]; exact ⟨rfl, I1, I2⟩
    have hj : j.val < 48 := by scalar_tac
    simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
    step with column_spec a _ ha I1 uA I2 j hj as ⟨f, s, hs⟩
    step as ⟨j', hj'⟩
    refine ⟨by omega, ?_, by omega⟩
    rw [hj', List.range_succ, List.foldlM_append, hf]
    simpa using hs
  · rintro ⟨m, f⟩ h
    cases hf : (List.range 48).foldlM (column A) 0 <;> simp only [hf] at h ⊢
    · subst h; simp
    · obtain ⟨rfl, h⟩ := h; simpa using h

theorem size_spec (x : I128) (h : |x.val| < 2 ^ 100) : matrix.size x ⦃ r => r.val = |x.val| ⦄ := by
  unfold matrix.size
  rw [abs_lt] at h
  split
  · step as ⟨y, hy⟩; rw [hy, abs_of_neg (by scalar_tac)]
  · rw [spec_ok, abs_of_nonneg (by scalar_tac)]
theorem dominant_spec (a l : Slice I128) {A L} (ha : Sq a.val A) (hl : Sq l.val L) (uA : Under (2 ^ 77) A) (uL : Under (2 ^ 39) L) :
    matrix.dominant a l ⦃ b => b = true ↔ ∀ i < 48, ∑ j ∈ (range 48).erase i, |A i j - ∑ k ∈ range 48, L i k * L j k| ≤ A i i - ∑ k ∈ range 48, L i k * L i k ⦄ := by
  set R : Square := fun i j => A i j - ∑ k ∈ range 48, L i k * L j k with hR
  have bR i (hi : i < 48) j (hj : j < 48) : |R i j| ≤ 2 ^ 85 := by
    have := abs_le.1 (uA i hi j hj); have := abs_le.1 (sum_prod_le uL hi hj le_rfl); simp only [hR]; rw [abs_le]; omega
  unfold matrix.dominant matrix.dominant_loop0
  refine spec_mono (all_loop _ (fun i => ∑ j ∈ (range 48).erase i, |R i j| ≤ R i i) _ _ _ (by simp) ?_ ?_) fun b h => by simpa using h
  · intro i it it' x _ hi e
    rw [masks_val] at hi
    simp only [matrix.dominant_loop0.body, e, bind_tc_ok]
    have room : matrix.dominant_loop0_loop0 ⟨0#usize, params.MASKS⟩ a l i 0#i128 ⦃ r => r.val = ∑ j ∈ range 48, if i.val = j then R i.val j else -|R i.val j| ⦄ := by
      unfold matrix.dominant_loop0_loop0
      refine index_loop _ (fun k (s : I128) => s.val = ∑ j ∈ range k, if i.val = j then R i.val j else -|R i.val j|) _ _ _ _ (by simp) (by simp) ?_ ?_
      · intro j it it' s hj e hs
        rw [masks_val] at hj
        simp only [matrix.dominant_loop0_loop0.body, e, bind_tc_ok]
        refine at_spec a ha i j hi hj _ _ fun z hz => ?_
        step with product_spec l hl uL i j params.MASKS hi hj (by simp) as ⟨p, hp⟩
        rw [masks_val] at hp
        have b := bR _ hi _ hj
        have b' := abs_le.1 b
        simp only [hR, ← hp, ← hz] at b'
        step as ⟨r, hr⟩
        have er : r.val = R i.val j.val := by simp only [hR, hr, hz, hp]
        have one : (if i = j then ok r else do let i5 ← matrix.size r; -. i5 : Result I128) ⦃ t => t.val = if i.val = j.val then R i.val j.val else -|R i.val j.val| ⦄ := by
          split
          · next c => rw [spec_ok, if_pos (by rw [c]), er]
          · next c =>
            step with size_spec r (by rw [er]; omega) as ⟨t, ht⟩
            rw [er] at ht
            have := abs_nonneg (R i.val j.val)
            step as ⟨u, hu⟩
            rw [if_neg fun h => c (UScalar.eq_of_val_eq h), hu, ht]
        step with one as ⟨t, ht⟩
        have u := abs_le.1 (sum_le (f := fun j => if i.val = j then R i.val j else -|R i.val j|) (b := 2 ^ 85) (n := j.val + 1) fun k hk => by
          have := bR _ hi k (by omega); split <;> simpa using this)
        rw [sum_range_succ, ← hs, ← ht] at u
        step as ⟨o, ho⟩
        exact ⟨_, rfl, by rw [sum_range_succ, ho, hs, ht]⟩
      · intro it it' s e h
        simp only [matrix.dominant_loop0_loop0.body, e, bind_tc_ok, spec_ok]
        exact ⟨_, rfl, by simpa using h⟩
    step with room as ⟨r, hr⟩
    refine ⟨_, rfl, ?_⟩
    rw [← add_sum_erase _ _ (mem_range.2 hi), if_pos rfl, sum_congr rfl (g := fun j => -|R i.val j|) fun j m => if_neg (ne_of_mem_erase m).symm, sum_neg_distrib] at hr
    simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, IScalar.le_equiv, hr]
    exact and_congr_right fun _ => by simp [hR]
  · intro it it' x e
    simp [matrix.dominant_loop0.body, e]

theorem short_spec {m n G} (h : Is m n G) : m.short ⦃ b => b = true ↔ Short G ⦄ := by
  have := usize_big; have := masks_val
  have sym i j (hi : i < 48) (hj : j < 48) : shifted G i j = shifted G j i := by
    have len (k : ℕ) (hk : k < 48) : G[k]!.length = n := by
      rw [getElem!_pos G _ (by rw [h.rows.1]; exact hk)]; exact (h.rows.2 _ (List.getElem_mem _)).1
    simp only [shifted, inner, len i hi, len j hj, eq_comm (a := i)]
    rw [sum_congr rfl fun _ _ => mul_comm _ _]
  unfold matrix.Matrix.short matrix.Matrix.short_loop0
  step as ⟨c, hc⟩
  step as ⟨a, ha⟩
  rw [masks_val] at hc
  refine spec_bind (index_loop _ (fun i (a : alloc.vec.Vec I128) => a.val.length = 2304 ∧
      ∀ x < 48, ∀ y < 48, x < i → y < i → a.val[48 * x + y]!.val = shifted G x y ∧ |shifted G x y| ≤ 2 ^ 77)
    (fun a => Sq a.val (shifted G) ∧ Under (2 ^ 77) (shifted G)) _ _ _ (by simp) ⟨by rw [ha, List.length_replicate, hc], by simp⟩ ?_ ?_) ?_
  · intro i it it' a hi e ⟨la, I⟩
    rw [masks_val] at hi
    simp only [matrix.Matrix.short_loop0.body, e, bind_tc_ok]
    step as ⟨i1, h1⟩
    unfold matrix.Matrix.short_loop0_loop0
    refine spec_bind (index_loop _ (fun j (a : alloc.vec.Vec I128) => a.val.length = 2304 ∧ ∀ x < 48, ∀ y < 48,
        x < i.val ∧ y < i.val ∨ x = i.val ∧ y < j ∨ y = i.val ∧ x < j → a.val[48 * x + y]!.val = shifted G x y ∧ |shifted G x y| ≤ 2 ^ 77)
      (fun a => a.val.length = 2304 ∧ ∀ x < 48, ∀ y < 48, x < i.val + 1 → y < i.val + 1 → a.val[48 * x + y]!.val = shifted G x y ∧ |shifted G x y| ≤ 2 ^ 77)
      _ _ _ (by simp) ⟨la, fun x hx y hy c => I x hx y hy (by simp at c; omega) (by simp at c; omega)⟩ ?_ ?_) fun a ha => (spec_ok _).2 ⟨_, rfl, ha⟩
    · intro j it it' a hj e ⟨la, I⟩
      simp only [matrix.Matrix.short_loop0_loop0.body, e, bind_tc_ok]
      have first : (if i = j then matrix.BOUND else ok 0#i128 : Result I128) ⦃ t => t.val = if i.val = j.val then 6 * 2 ^ 28 else 0 ⦄ := by
        split
        · next c => rw [if_pos (by rw [c])]; exact bound_spec
        · next c => rw [if_neg fun h => c (UScalar.eq_of_val_eq h), spec_ok]; rfl
      step with first as ⟨t, ht⟩
      step with row_spec h i hi as ⟨s, hs⟩
      step with row_spec h j (by omega) as ⟨s', hs'⟩
      step with inner_spec hs hs' as ⟨p, hp⟩
      have b := abs_le.1 (inner_le hs hs')
      have t' : 0 ≤ t.val ∧ t.val ≤ 6 * 2 ^ 28 := by rw [ht]; split <;> omega
      step as ⟨q, hq⟩
      step as ⟨d, hd⟩
      have sc : matrix.SCALE.val = 40 := by simp [matrix.SCALE]
      step as ⟨w, hw⟩
      have ew : w.val = shifted G i.val j.val := by
        rw [hw, sc, shl128 (by rw [abs_lt]; omega), shifted, hd, hq, ht, hp, mul_comm]
      have bw : |shifted G i.val j.val| ≤ 2 ^ 77 := by rw [shifted, ← ht, ← hp, abs_le]; omega
      step as ⟨u, hu⟩
      step as ⟨v, hv⟩
      rw [masks_val] at hu
      step as ⟨_, back, _, hb⟩
      step as ⟨u', hu'⟩
      step as ⟨v', hv'⟩
      rw [masks_val] at hu'
      subst hb
      step as ⟨_, back', _, hb'⟩
      subst hb'
      refine ⟨_, rfl, by simpa using la, fun x hx y hy c => ?_⟩
      simp only [alloc.vec.Vec.set_val_eq, hv, hv', hu, hu']
      rw [getElem!_pos _ _ (by simp; omega), List.getElem_set, List.getElem_set]
      split_ifs with c1 c2
      · obtain ⟨rfl, rfl⟩ : x = j.val ∧ y = i.val := by omega
        rw [sym _ _ hx hy]; exact ⟨ew, bw⟩
      · obtain ⟨rfl, rfl⟩ : x = i.val ∧ y = j.val := by omega
        exact ⟨ew, bw⟩
      · have := I x hx y hy (by omega); rwa [getElem!_pos _ _ (by omega)] at this
    · intro it it' a e ⟨la, I⟩
      simp only [matrix.Matrix.short_loop0_loop0.body, e, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, la, fun x hx y hy c c' => I x hx y hy (by omega)⟩
  · intro it it' a e ⟨la, I⟩
    rw [masks_val] at I
    simp only [matrix.Matrix.short_loop0.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, ⟨la, fun x hx y hy => (I x hx y hy hx hy).1⟩, fun x hx y hy => (I x hx y hy hx hy).2⟩
  · intro a ⟨s, u⟩
    step with factor_spec a.deref (by simpa using s) u as ⟨o, ho⟩
    unfold Short
    cases hf : (List.range 48).foldlM (column (shifted G)) 0 <;> simp only [hf] at ho ⊢
    · subst ho; simp
    · obtain ⟨l, rfl, s', u'⟩ := ho
      exact spec_mono (dominant_spec _ _ (by simpa using s) (by simpa using s') u u') fun b hb => by simpa using hb
end Refine.GlazeLasting.Matrix
