import Refine.GlazeLevers.Proof.Matrix.Base
import Refine.Glaze.Proof.Fixed
/-! # The factor of K2 -/
noncomputable section
namespace Refine.GlazeLevers.Matrix
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar glaze_lasting_levers Classical Finset
open GlazeLasting.Matrix (Square)
open Glaze.Rotation (bmod_small shl128)

theorem Sq.set {m l L} (h : Sq m l L) {i j} (hi : i < m) (hj : j < m) (x : I128) :
    Sq m (l.set (m * i + j) x) fun a k => if a = i ∧ k = j then x.val else L a k := by
  refine ⟨by simp [h.1], fun a ha k hk => ?_⟩
  have := h.1; have := place_lt hi hj; have := place_lt ha hk
  dsimp only
  split
  · next c => rw [c.1, c.2, getElem!_pos _ _ (by simp; omega), List.getElem_set_self]
  · next c => rw [← h.2 a ha k hk, getElem!_pos _ _ (by simp; omega), List.getElem_set_ne fun e => c (by have := place_inj hj hk e; omega), getElem!_pos _ _ (by omega)]
theorem Sq.congr {m l L L'} (h : Sq m l L) (e : ∀ i < m, ∀ k < m, L i k = L' i k) : Sq m l L' := ⟨h.1, fun i hi k hk => (h.2 i hi k hk).trans (e i hi k hk)⟩
@[step] theorem room_spec : matrix.ROOM ⦃ r => r.val = 2 ^ 45 ⦄ := by
  unfold matrix.ROOM; step as ⟨x, h⟩; rw [h, shl128 (by norm_num)]; norm_num
@[step] theorem largest_spec : matrix.LARGEST ⦃ r => r.val = 2 ^ 38 ⦄ := by
  unfold matrix.LARGEST; step as ⟨x, h⟩; rw [h, shl128 (by norm_num)]; norm_num
/-- The factor after the rows below i of column j. -/
def upto (L : Square) (j i : ℕ) (root : ℤ) (e : ℕ → ℤ) : Square := fun a k => if k = j ∧ j ≤ a ∧ a < i then (if a = j then root else e a) else L a k
theorem column_spec (a l : Slice I128) (m : Usize) (hm : m.val ≤ 99) {A L} (ha : Sq m.val a.val A) (hl : Sq m.val l.val L) (uA : Under m.val (2 ^ 80) A) (uL : Under m.val (2 ^ 40) L) (j : Usize) (hj : j.val < m.val) :
    matrix.column a l m j ⦃ r => match column m.val A L j.val with
      | some L' => r.1 = true ∧ Sq m.val r.2.val L' ∧ Under m.val (2 ^ 40) L'
      | none => r.1 = false ⦄ := by
  have := usize_big; have := hl.1; have : m.val * m.val ≤ 99 * 99 := Nat.mul_le_mul hm hm; have := place_lt hj hj
  unfold matrix.column
  refine at_spec a m hm ha j j hj hj _ _ fun x hx => ?_
  have b1 := abs_le.1 (uA _ hj _ hj)
  have b2 := abs_le.1 (sum_prod_le hm uL hj hj hj.le)
  have sq : ∑ k ∈ range j.val, L j.val k * L j.val k = ∑ k ∈ range j.val, L j.val k ^ 2 := sum_congr rfl fun _ _ => (pow_two _).symm
  have pos : 0 ≤ ∑ k ∈ range j.val, L j.val k ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  step as ⟨r, hr⟩
  step as ⟨y, hy⟩
  step with product_spec l m hm hl uL j j j hj hj hj.le as ⟨p, hp⟩
  step as ⟨d, hd⟩
  unfold column
  rw [← sq, show A j.val j.val - 2 ^ 45 - ∑ k ∈ range j.val, L j.val k * L j.val k = d.val by omega]
  split
  · next c => rw [if_neg fun h => by scalar_tac]; simp
  next c =>
  have c : 0 < d.val := by scalar_tac
  have small : d.val ≤ 2 ^ 80 := by omega
  have e6 : (IScalar.hcast .U128 d).val = d.val.toNat := by
    have := IScalar.hcast_val_eq .U128 d; simp only [UScalarTy.numBits] at this; omega
  have s1 : 1 ≤ d.val.toNat.sqrt := by rw [Nat.le_sqrt]; omega
  have s2 : d.val.toNat.sqrt < 2 ^ 40 := by rw [Nat.sqrt_lt]; omega
  simp only [lift, bind_tc_ok, glaze.fixed.isqrt]
  step as ⟨s, hs⟩
  have er : (UScalar.hcast .I128 s).val = (d.val.toNat.sqrt : ℕ) := by
    rw [UScalar.hcast_val_eq, hs, e6]; simp only [zero_mul, zero_add]
    exact bmod_small (k := 127) (by rw [abs_of_nonneg (by positivity)]; omega)
  generalize UScalar.hcast .I128 s = root at er ⊢
  generalize d.val.toNat.sqrt = R at er s1 s2 ⊢
  step as ⟨i8, h8⟩
  step as ⟨i9, h9⟩
  step as ⟨l1, h1⟩
  step as ⟨i0, h0⟩
  set e : ℕ → ℤ := fun i => (A i j.val - ∑ k ∈ range j.val, L i k * L j.val k).tdiv R with he
  unfold matrix.column_loop
  refine loop.spec_decr_nat (fun x => m.val - x.2.1.val) (fun x => j.val < x.2.1.val ∧ x.2.1.val ≤ m.val ∧
    if x.2.2 then Sq m.val x.1.val (upto L j.val x.2.1.val R e) ∧ ∀ i ∈ Ioo j.val x.2.1.val, |e i| ≤ 2 ^ 38 else ∃ i ∈ Ioo j.val m.val, ¬ |e i| ≤ 2 ^ 38) _ _ _ ?_ ?_
  · rintro ⟨mm, i, fits⟩ ⟨i1, i2, I⟩
    dsimp only at i1 i2 I
    unfold matrix.column_loop.body
    cases fits
    · obtain ⟨i, mm, n⟩ := I
      simp only [Bool.false_eq_true, if_false, spec_ok]
      rw [if_neg fun h => n (h.2 i mm)]; trivial
    simp only [if_true] at I ⊢
    have un : Under m.val (2 ^ 40) (upto L j.val i.val R e) := fun a ha k hk => by
      unfold upto; split_ifs with c1 c2
      · rw [abs_of_nonneg (by positivity)]; omega
      · exact (I.2 a (mem_Ioo.2 (by omega))).trans (by norm_num)
      · exact uL a ha k hk
    split
    swap
    · next c' =>
      have : i.val = m.val := by scalar_tac
      rw [this] at I un
      rw [spec_ok, if_pos ⟨c, I.2⟩]
      exact ⟨rfl, I.1, un⟩
    next c' =>
    have hi : i.val < m.val := by scalar_tac
    have := place_lt hi hj
    refine at_spec a m hm ha i j hi hj _ _ fun z hz => ?_
    have b3 := abs_le.1 (uA _ hi _ hj)
    have b4 := abs_le.1 (sum_prod_le hm uL hi hj hj.le)
    step with product_spec mm m hm I.1 un i j j hi hj hj.le as ⟨q, hq⟩
    rw [sum_congr rfl (g := fun k => L i.val k * L j.val k) fun k hk => by
      have := mem_range.1 hk; simp only [upto]; rw [if_neg (by omega), if_neg (by omega)]] at hq
    step as ⟨w, hw⟩
    step as ⟨t, ht⟩
    have et : t.val = e i.val := by rw [ht, hw, hz, hq, er]
    step as ⟨g, hg⟩
    have turn : (if t > g then ok (mm, false) else do
        let i7 ← matrix.LARGEST
        let i8 ← -. i7
        if t < i8 then ok (mm, false) else
          let i9 ← m * i
          let i10 ← i9 + j
          let s ← Slice.update mm i10 t
          ok (s, true) : Result (Slice I128 × Bool)) ⦃ r => if r.2 then |e i.val| ≤ 2 ^ 38 ∧ r.1.val = mm.val.set (m.val * i.val + j.val) t else ¬ |e i.val| ≤ 2 ^ 38 ⦄ := by
      have := I.1.1
      rw [← et, abs_le]
      split
      · simp only [spec_ok, Bool.false_eq_true, if_false]; scalar_tac
      step as ⟨g', hg'⟩
      step as ⟨n, hn⟩
      split
      · simp only [spec_ok, Bool.false_eq_true, if_false]; scalar_tac
      step as ⟨u, hu⟩
      step as ⟨v, hv⟩
      step as ⟨s', hs'⟩
      simp only [if_true]
      exact ⟨by scalar_tac, by scalar_tac, by rw [hs', Slice.set_val_eq, hv, hu]⟩
    step with turn as ⟨mm', f', h'⟩
    step as ⟨i', hi'⟩
    refine ⟨by omega, by omega, ?_, by omega⟩
    cases f' <;> simp only [Bool.false_eq_true, if_false, if_true] at h' ⊢
    · exact ⟨i.val, mem_Ioo.2 ⟨i1, hi⟩, h'⟩
    · rw [h'.2, hi']
      refine ⟨(I.1.set hi hj t).congr fun a _ k _ => ?_, fun a mm => ?_⟩
      · simp only [upto]; split_ifs <;> first | rfl | omega | simp_all
      · by_cases c : a = i.val
        · exact c ▸ h'.1
        · exact I.2 a (by rw [mem_Ioo] at mm ⊢; omega)
  · refine ⟨by dsimp only; omega, by dsimp only; omega, ?_⟩
    simp only [if_true]
    rw [h1, Slice.set_val_eq, h9, h8, h0]
    refine ⟨(hl.set hj hj root).congr fun a _ k _ => ?_, fun a mm => by rw [mem_Ioo] at mm; omega⟩
    simp only [upto]; split_ifs <;> first | rfl | omega

theorem factor_spec (a : Slice I128) (m : Usize) (hm : m.val ≤ 99) {A} (ha : Sq m.val a.val A) (uA : Under m.val (2 ^ 80) A) : matrix.factor a m ⦃ r => match (List.range m.val).foldlM (column m.val A) 0 with
      | some L => ∃ l, r = some l ∧ Sq m.val l.val L ∧ Under m.val (2 ^ 40) L
      | none => r = none ⦄ := by
  have := usize_big; have : m.val * m.val ≤ 99 * 99 := Nat.mul_le_mul hm hm
  unfold matrix.factor matrix.factor_loop
  step as ⟨n, hn⟩
  step as ⟨l, hl⟩
  have z : Sq m.val l.val 0 := by
    refine ⟨by rw [hl, List.length_replicate, hn], fun i hi k hk => ?_⟩
    rw [hl, getElem!_pos _ _ (by rw [List.length_replicate, hn]; exact place_lt hi hk), List.getElem_replicate]; rfl
  refine spec_bind (loop.spec_decr_nat (fun x => m.val - x.2.1.val) (fun x => x.2.1.val ≤ m.val ∧ match (List.range x.2.1.val).foldlM (column m.val A) 0 with
      | some L => x.2.2 = true ∧ Sq m.val x.1.val L ∧ Under m.val (2 ^ 40) L
      | none => x.2.2 = false) (fun r => match (List.range m.val).foldlM (column m.val A) 0 with
      | some L => r.2 = true ∧ Sq m.val r.1.val L ∧ Under m.val (2 ^ 40) L
      | none => r.2 = false) _ _ ?_ ⟨by simp, by simpa using ⟨z, fun _ _ _ _ => by simp⟩⟩) ?_
  · rintro ⟨mm, j, fits⟩ ⟨j1, I⟩
    dsimp only at j1 I
    unfold matrix.factor_loop.body
    cases hf : (List.range j.val).foldlM (column m.val A) 0 <;> simp only [hf] at I
    · subst I
      simp only [Bool.false_eq_true, if_false, spec_ok]
      rw [show List.range m.val = List.range (j.val + (m.val - j.val)) by congr 1; omega, List.range_add, List.foldlM_append, hf]; trivial
    obtain ⟨rfl, I1, I2⟩ := I
    simp only [if_true]
    split
    swap
    · have : j.val = m.val := by scalar_tac
      rw [this] at hf
      rw [spec_ok, hf]; exact ⟨rfl, I1, I2⟩
    have hj : j.val < m.val := by scalar_tac
    simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
    step with column_spec a _ m hm ha I1 uA I2 j hj as ⟨f, s, hs⟩
    step as ⟨j', hj'⟩
    refine ⟨by omega, ?_, by omega⟩
    rw [hj', List.range_succ, List.foldlM_append, hf]
    simpa using hs
  · rintro ⟨mm, f⟩ h
    cases hf : (List.range m.val).foldlM (column m.val A) 0 <;> simp only [hf] at h ⊢
    · subst h; simp
    · obtain ⟨rfl, h⟩ := h; simpa using h

end Refine.GlazeLevers.Matrix
