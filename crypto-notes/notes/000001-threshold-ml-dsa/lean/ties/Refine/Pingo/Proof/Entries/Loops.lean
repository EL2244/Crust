import Refine.Pingo.Statement.Relation
import Refine.Pingo.Proof.Fold
import Refine.Pingo.Proof.Squares
import Refine.Pingo.Proof.Rows
/-! # The loops of entries -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open ControlFlow Rust.Scalar Finset
namespace En

/-- l has 311 places, and under C it holds G at the places that D marks. -/
def Ag (C : Prop) (G : ℕ → ℤ) (l : List I128) (D : ℕ → Prop) : Prop := l.length = 311 ∧ (C → ∀ j, D j → (l[j]!).val = G j)
variable {C : Prop} {G : ℕ → ℤ} {l : List I128} {D D' : ℕ → Prop}
theorem Ag.mono (h : Ag C G l D) (e : ∀ j, D' j → D j) : Ag C G l D' := ⟨h.1, fun c j hj => h.2 c j (e j hj)⟩
theorem Ag.set (h : Ag C G l D) (i : ℕ) (x : I128) (hi : i < 311) (hx : C → x.val = G i) : Ag C G (l.set i x) fun j => D j ∨ j = i := by
  refine ⟨by simp [h.1], fun c j hj => ?_⟩
  by_cases e : j = i
  · subst e; rw [getElem!_pos _ _ (by simp [h.1, hi]), List.getElem_set_self]; exact hx c
  · rw [← h.2 c j (hj.resolve_right e)]
    simp only [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm e)]
theorem Ag.splice (h : Ag C G l D) (p : ℕ) (y : List I128) (hp : p + y.length ≤ 311) (hy : C → ∀ k < y.length, (y[k]!).val = G (p + k)) :
    Ag C G (l.take p ++ y ++ l.drop (p + y.length)) fun j => D j ∨ (p ≤ j ∧ j < p + y.length) := by
  have hl := h.1
  refine ⟨by simp; omega, fun c j hj => ?_⟩
  have lt : (l.take p).length = p := by simp; omega
  have h2 := h.2 c j
  simp only [List.getElem!_eq_getElem?_getD] at *
  by_cases a : j < p
  · rw [List.append_assoc, List.getElem?_append_left (by omega), List.getElem?_take_of_lt a]
    exact h2 (hj.resolve_right (by omega))
  · by_cases b : j < p + y.length
    · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by omega), lt, hy c _ (by omega)]
      congr 1; omega
    · rw [List.getElem?_append_right (by simp; omega), List.length_append, lt, List.getElem?_drop, show p + y.length + (j - (p + y.length)) = j by omega]
      exact h2 (hj.resolve_right (by omega))
theorem Ag.write {v : alloc.vec.Vec I128} (h : Ag C G v.val D) (i : Usize) (hi : i.val < 311) :
    v.index_mut_usize i ⦃ _ back => ∀ x, (C → x.val = G i.val) → Ag C G (back x).val fun j => D j ∨ j = i.val ⦄ := by
  have := h.1
  step as ⟨r, back, _, hb⟩
  rename_i x hx
  subst hb
  simpa using h.set i.val x hi hx

theorem c128 (x : I64) : (IScalar.cast .I128 x).val = x.val := by
  have := x.hBounds
  rw [IScalar.cast_val_eq]; simp only [IScalarTy.numBits] at *; exact Sq.b64 (by omega) (by omega)
theorem b128 {x : ℤ} (h : -2 ^ 127 ≤ x) (h' : x < 2 ^ 127) : x.bmod (2 ^ 128) = x := Int.bmod_eq_of_le (by omega) (by omega)
theorem mul_abs {a b A B : ℤ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B := by
  rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

theorem long_spec (kc : Std.Array I64 256#usize) (h : ∀ j < 256, |(kc.val[j]!).val| ≤ 2 ^ 28) :
    relation.entries_loop0 ⟨0#usize, 256#usize⟩ kc 0#i128 ⦃ r => r.val = ∑ j ∈ range 256, (kc.val[j]!).val ^ 2 ⦄ := by
  unfold relation.entries_loop0
  refine index_loop _ (fun k (y : I128) => y.val = ∑ j ∈ range k, (kc.val[j]!).val ^ 2 ∧ |y.val| ≤ k * 2 ^ 56) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' y hi e ⟨h1, h2⟩
    have hi : i.val < 256 := by simpa using hi
    simp only [relation.entries_loop0.body, e, bind_tc_ok, lift]
    step with Sq.get_spec kc i (by simpa using hi) as ⟨a, ha⟩
    step with Sq.get_spec kc i (by simpa using hi) as ⟨b, hb⟩
    have b1 := mul_abs (h _ hi) (h _ hi)
    rw [abs_le] at b1 h2
    have pr : (IScalar.cast .I128 a).val * (IScalar.cast .I128 b).val = (kc.val[i.val]!).val * (kc.val[i.val]!).val := by
      rw [c128, c128, ha, hb]
    step as ⟨m, hm⟩
    rw [pr] at hm
    step as ⟨s, hs⟩
    exact ⟨_, rfl, by rw [sum_range_succ, hs, h1, hm, pow_two], by rw [abs_le]; push_cast; omega⟩
  · rintro it it' y e ⟨h1, -⟩
    simp only [relation.entries_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h1⟩

theorem turned_spec (a : Std.Array I64 257#usize) (row : Slice I32) (lr : row.length = 257) (ha : ∀ j < 257, |(a.val[j]!).val| ≤ 2 ^ 14)
    (hr : ∀ j < 257, |(row.val[j]!).val| ≤ 2 ^ 25) : relation.entries_loop1_loop0 ⟨0#usize, params.DIM⟩ a row 0#i64 ⦃ r =>
      r.val = ∑ j ∈ range 257, (row.val[j]!).val * (a.val[j]!).val ∧ |r.val| ≤ 2 ^ 48 ⦄ := by
  unfold relation.entries_loop1_loop0
  have n : params.DIM.val = 257 := by simp [params.DIM]
  refine index_loop _ (fun k (y : I64) => y.val = ∑ j ∈ range k, (row.val[j]!).val * (a.val[j]!).val ∧ |y.val| ≤ k * 2 ^ 39) _ _ _ _
    (by simp) (by simp) ?_ ?_
  · rintro i it it' y hi e ⟨h1, h2⟩
    rw [n] at hi
    simp only [relation.entries_loop1_loop0.body, e, bind_tc_ok, lift]
    step as ⟨u, hu⟩
    rw [← getElem!_pos row.val] at hu
    step with Sq.get_spec a i (by simpa using hi) as ⟨b, hb⟩
    have b1 := mul_abs (hr _ hi) (ha _ hi)
    rw [abs_le] at b1 h2
    have c : (IScalar.cast .I64 u).val = u.val := by
      have := u.hBounds
      rw [IScalar.cast_val_eq]; simp only [IScalarTy.numBits] at *; exact Sq.b32 (by omega) (by omega)
    have v : (core.num.I64.wrapping_add y (core.num.I64.wrapping_mul (IScalar.cast .I64 u) b)).val =
        y.val + (row.val[i.val]!).val * (a.val[i.val]!).val := by
      rw [core.num.I64.wrapping_add_val_eq, core.num.I64.wrapping_mul_val_eq, c, hu, hb]
      show (_ + Int.bmod _ (2 ^ 64)).bmod (2 ^ 64) = _
      rw [Sq.b64 (x := _ * _) (by omega) (by omega), Sq.b64 (by omega) (by omega)]
    exact ⟨_, rfl, by rw [sum_range_succ, v, h1], by rw [v, abs_le]; push_cast; omega⟩
  · rintro it it' y e ⟨h1, h2⟩
    simp only [relation.entries_loop1_loop0.body, e, bind_tc_ok]
    rw [n] at h1 h2
    exact (spec_ok _).2 ⟨_, rfl, h1, by omega⟩

theorem product_spec (m : Slice I32) (a : Std.Array I64 257#usize) (kc : Std.Array I64 256#usize) (pad : I128) (out) (K : ℕ → ℤ)
    (lm : m.length = 257 * 257) (hm : ∀ i < 257, ∀ j < 257, |(m.val[i * 257 + j]!).val| ≤ 2 ^ 25) (ha : ∀ j < 257, |(a.val[j]!).val| ≤ 2 ^ 14)
    (hk : ∀ j < 256, (kc.val[j]!).val = K j) (hp : pad.val = K 256) (bk : ∀ j < 257, |K j| ≤ 2 ^ 28) (hG : ∀ j < 257, (a.val[j]!).val = G j)
    (h : Ag C G out.val D) : relation.entries_loop1 ⟨0#usize, params.DIM⟩ m a out kc 0#i64 pad 0#i128 ⦃ o norm product =>
      Ag C G o.val (fun j => D j ∨ j < 257) ∧ norm.val = ∑ j ∈ range 257, (a.val[j]!).val ^ 2 ∧ |norm.val| ≤ 2 ^ 37 ∧
      product.val = ∑ i ∈ range 257, K i * ∑ j ∈ range 257, (m.val[i * 257 + j]!).val * (a.val[j]!).val ∧ |product.val| ≤ 2 ^ 85 ⦄ := by
  unfold relation.entries_loop1
  have n : params.DIM.val = 257 := by simp [params.DIM]
  have := @usize_big
  refine index_loop _ (fun k (y : alloc.vec.Vec I128 × I64 × I128) => Ag C G y.1.val (fun j => D j ∨ j < k) ∧
    y.2.1.val = ∑ j ∈ range k, (a.val[j]!).val ^ 2 ∧ |y.2.1.val| ≤ k * 2 ^ 28 ∧
    y.2.2.val = ∑ i ∈ range k, K i * ∑ j ∈ range 257, (m.val[i * 257 + j]!).val * (a.val[j]!).val ∧ |y.2.2.val| ≤ k * 2 ^ 76) _ _ _ _
    (by simp) ⟨h.mono fun j hj => hj.resolve_right (by simp), by simp⟩ ?_ ?_
  · rintro i it it' ⟨o, nm, pr⟩ hi e ⟨h0, h1, h2, h3, h4⟩
    rw [n] at hi
    dsimp only at h0 h1 h2 h3 h4
    simp only [relation.entries_loop1.body, e, bind_tc_ok, lift]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    rw [n] at e1 e3
    step as ⟨row, hr, lr⟩
    have er : ∀ p < 257, (row.val[p]!).val = (m.val[i.val * 257 + p]!).val := fun p hp => by
      rw [hr, List.getElem!_slice _ _ _ _ (by scalar_tac), e1]
    step with turned_spec a row (by omega) ha (fun j hj => er j hj ▸ hm _ hi j hj) as ⟨t, ht, bt⟩
    have key : (if i < 256#usize then Array.index_usize kc i else ok (IScalar.cast .I64 pad)) ⦃ r => r.val = K i.val ⦄ := by
      split
      · have : i.val < 256 := by scalar_tac
        exact spec_mono (Sq.get_spec kc i (by simpa using this)) fun r hr => hr ▸ hk _ this
      · have : i.val = 256 := by scalar_tac
        have b := abs_le.1 (bk 256 (by norm_num))
        rw [spec_ok, IScalar.cast_val_eq, hp, this]; exact Sq.b64 (by omega) (by omega)
    step with key as ⟨k, ek⟩
    have b1 := abs_le.1 (mul_abs bt (bk _ hi))
    rw [abs_le] at h2 h4
    have pr : (IScalar.cast .I128 t).val * (IScalar.cast .I128 k).val = t.val * K i.val := by rw [c128, c128, ek]
    step as ⟨p, ep⟩
    rw [pr] at ep
    step as ⟨s, es⟩
    step with Sq.get_spec a i (by simpa using hi) as ⟨b, hb⟩
    step with h0.write i (by omega) as ⟨_, back, hback⟩
    step with Sq.get_spec a i (by simpa using hi) as ⟨b', hb'⟩
    step with Sq.get_spec a i (by simpa using hi) as ⟨b'', hb''⟩
    have b2 := abs_le.1 (mul_abs (ha _ hi) (ha _ hi))
    have v : (core.num.I64.wrapping_add nm (core.num.I64.wrapping_mul b' b'')).val = nm.val + (a.val[i.val]!).val * (a.val[i.val]!).val := by
      rw [core.num.I64.wrapping_add_val_eq, core.num.I64.wrapping_mul_val_eq, hb', hb'']
      show (_ + Int.bmod _ (2 ^ 64)).bmod (2 ^ 64) = _
      rw [Sq.b64 (x := _ * _) (by omega) (by omega), Sq.b64 (by omega) (by omega)]
    refine ⟨_, rfl, (hback _ fun _ => by rw [c128, hb, hG _ hi]).mono fun j hj => by by_cases d : D j <;> simp only [d, true_or, false_or] at hj ⊢; omega, ?_, ?_, ?_, ?_⟩ <;> dsimp only
    · rw [sum_range_succ, v, h1, pow_two]
    · rw [v, abs_le]; push_cast; omega
    · rw [sum_range_succ, es, h3, ep, ht, mul_comm _ (K _)]
      congr 2; exact sum_congr rfl fun j hj => by rw [er j (mem_range.1 hj)]
    · rw [abs_le]; push_cast; omega
  · rintro it it' ⟨o, nm, pr⟩ e ⟨h0, h1, h2, h3, h4⟩
    simp only [relation.entries_loop1.body, e, bind_tc_ok]
    rw [n] at h0 h1 h2 h3 h4
    exact (spec_ok _).2 ⟨_, rfl, h0, h1, by dsimp only at h2 ⊢; omega, h3, by dsimp only at h4 ⊢; omega⟩

theorem same (s l : Usize) (hs : s.val < 16) (hl : l.val < 16) :
    ¬ ((UScalar.hcast .I64 (s ^^^ l) ||| (⟨-(UScalar.hcast .I64 (s ^^^ l)).bv⟩ : I64)).val < 0) ↔ s.val = l.val := by
  have x16 : (s ^^^ l).val < 2 ^ 4 := by rw [UScalar.val_xor]; exact Nat.xor_lt_two_pow hs hl
  have x0 : (s ^^^ l).val = 0 ↔ s.val = l.val := by rw [UScalar.val_xor, Nat.xor_eq_zero_iff]
  generalize s ^^^ l = z at x16 x0 ⊢
  have vo : (UScalar.hcast .I64 z).val = z.val := by rw [UScalar.hcast_val_eq]; exact Sq.b64 (by omega) (by omega)
  generalize UScalar.hcast .I64 z = ot at vo ⊢
  have vn : (⟨-ot.bv⟩ : I64).val = -ot.val := by
    show (-ot.bv).toInt = _
    rw [BitVec.toInt_neg]; exact Sq.b64 (by show _ ≤ -ot.val; omega) (by show -ot.val < _; omega)
  rw [Sq.or_neg, vn, vo, ← x0]; omega

theorem shells_spec (s : Usize) (hs : s.val < 16) (out) (hG : ∀ l < 15, G (259 + l) = if s.val = l + 1 then 1 else 0) (h : Ag C G out.val D) :
    relation.entries_loop2 ⟨0#usize, params.SHELLS⟩ s out 0#i64 0#i64 0#i64 ⦃ o bound last named =>
      Ag C G o.val (fun j => D j ∨ (259 ≤ j ∧ j < 274)) ∧ bound.val = (Scores.start s.val : ℤ) - 1 ∧ last.val = Scores.ends s.val ∧
      named.val = -1 ⦄ := by
  unfold relation.entries_loop2
  have n : params.SHELLS.val = 16 := by simp [params.SHELLS]
  have sh : params.at.SHELL.val = 259 := by simp [params.at.SHELL]
  have := @usize_big
  refine index_loop _ (fun k (y : alloc.vec.Vec I128 × I64 × I64 × I64) => Ag C G y.1.val (fun j => D j ∨ (259 ≤ j ∧ j + 1 < 259 + k)) ∧
    y.2.1.val = (if s.val < k then (Scores.start s.val : ℤ) - 1 else 0) ∧ y.2.2.1.val = (if s.val < k then (Scores.ends s.val : ℤ) else 0) ∧
    y.2.2.2.val = if s.val < k then -1 else 0) _ _ _ _ (by simp) ⟨h.mono fun j hj => hj.resolve_right (by simp; omega), by simp⟩ ?_ ?_
  · rintro l it it' ⟨o, bd, en, nd⟩ hl e ⟨h0, h1, h2, h3⟩
    rw [n] at hl
    dsimp only at h0 h1 h2 h3
    simp only [relation.entries_loop2.body, e, bind_tc_ok, lift, core.num.I64.wrapping_neg]
    step with Sq.sign64 as ⟨i4, e4⟩
    have e5 := Sq.sign_not e4
    step as ⟨here, eh⟩
    have vh : here.val = if s.val = l.val then -1 else 0 := by
      rw [eh, e5]; congr 1; exact propext (same s l hs hl)
    step with tails_spec as ⟨tl, htl⟩
    step with Sq.get_spec tl l (by simpa using hl) as ⟨t, ht⟩
    have bt : Scores.start l.val ≤ 2 ^ 32 := by have : ∀ l < 16, Scores.start l ≤ 2 ^ 32 := by decide +kernel
                                                exact this _ hl
    have vt : (UScalar.hcast .I64 t).val = Scores.start l.val := by
      rw [UScalar.hcast_val_eq, ht, htl _ hl]; exact Sq.b64 (by omega) (by omega)
    step as ⟨t1, ht1⟩
    step with Sq.get_spec params.ENDS l (by simpa using hl) as ⟨u, hu⟩
    have vu : u.val = Scores.ends l.val := by rw [hu]; exact ends_val _ hl
    have pick (y x : I64) (v : ℤ) (hy : y.val = if s.val < l.val then v else 0) (hx : s.val = l.val → x.val = v) :
        (y ||| here &&& x).val = if s.val < l.val + 1 then v else 0 := by
      have a := (sign_and vh x).1
      by_cases c : s.val = l.val
      · rw [(Sq.zero_or (x := y) (by rw [hy, if_neg (by omega)]) _).1, a, if_pos c, if_pos (by omega), hx c]
      · rw [(Sq.zero_or (x := here &&& x) (by rw [a, if_neg c]) y).2, hy]; congr 1; apply propext; omega
    have p1 := pick bd t1 _ h1 fun c => by rw [ht1, vt, c]
    have p2 := pick en u _ h2 fun c => by rw [vu, c]
    have p3 : (nd ||| here).val = if s.val < l.val + 1 then -1 else 0 := by
      rw [Sq.sign_or h3 vh]; congr 1; apply propext; omega
    split
    · have : 0 < l.val := by scalar_tac
      step as ⟨j, hj⟩
      step as ⟨j1, hj1⟩
      step with h0.write j1 (by omega) as ⟨_, back, hback⟩
      refine ⟨_, rfl, (hback _ fun _ => ?_).mono fun j hj => by by_cases d : D j <;> simp only [d, true_or, false_or] at hj ⊢; omega, p1, p2, p3⟩
      rw [c128, (sign_and vh _).1, show j1.val = 259 + (l.val - 1) by omega, hG _ (by omega), show l.val - 1 + 1 = l.val by omega]
      split <;> rfl
    · have : l.val = 0 := by scalar_tac
      exact (spec_ok _).2 ⟨_, rfl, h0.mono fun j hj => by by_cases d : D j <;> simp only [d, true_or, false_or] at hj ⊢; omega, p1, p2, p3⟩
  · rintro it it' ⟨o, bd, en, nd⟩ e ⟨h0, h1, h2, h3⟩
    simp only [relation.entries_loop2.body, e, bind_tc_ok]
    rw [n] at h0 h1 h2 h3
    rw [if_pos hs] at h1 h2 h3
    exact (spec_ok _).2 ⟨_, rfl, h0.mono fun j hj => by by_cases d : D j <;> simp only [d, true_or, false_or] at hj ⊢; omega, h1, h2, h3⟩

theorem halves_spec (a : Std.Array U16 13#usize) (out) (hG : ∀ l < 13, G (278 + l) = ((a.val[l]!).val : ℤ) / 2) (h : Ag C G out.val D) :
    relation.entries_loop3 ⟨0#usize, params.SCORE_BITS⟩ a out ⦃ o => Ag C G o.val fun j => D j ∨ (278 ≤ j ∧ j < 291) ⦄ := by
  unfold relation.entries_loop3
  have n : params.SCORE_BITS.val = 13 := by simp [params.SCORE_BITS]
  have sh : params.at.HALVES.val = 278 := by simp [params.at.HALVES]
  have := @usize_big
  refine index_loop _ (fun k (y : alloc.vec.Vec I128) => Ag C G y.val fun j => D j ∨ (278 ≤ j ∧ j < 278 + k)) _ _ _ _ (by simp)
    (h.mono fun j hj => hj.resolve_right (by simp)) ?_ ?_
  · intro l it it' o hl e h0
    rw [n] at hl
    simp only [relation.entries_loop3.body, e, bind_tc_ok, lift]
    step with Sq.get_spec a l (by simpa using hl) as ⟨u, hu⟩
    step as ⟨v, hv, _⟩
    step as ⟨j, hj⟩
    step with h0.write j (by omega) as ⟨_, back, hback⟩
    refine ⟨_, rfl, (hback _ fun _ => ?_).mono fun j hj => by by_cases d : D j <;> simp only [d, true_or, false_or] at hj ⊢; omega⟩
    have : v.val < 2 ^ 16 := v.hBounds
    rw [UScalar.hcast_val_eq, show j.val = 278 + l.val by omega, hG _ hl, ← hu]
    refine (b128 (by omega) (by omega)).trans ?_
    rw [hv, Nat.shiftRight_eq_div_pow]; simp
  · intro it it' o e h0
    simp only [relation.entries_loop3.body, e, bind_tc_ok]
    rw [n] at h0
    exact (spec_ok _).2 ⟨_, rfl, h0⟩
end En

end Refine.Pingo
