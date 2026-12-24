import Refine.PingoHelped.Proof.Dealt.Rows
import Refine.Pingo.Proof.Fold.Turn
import Refine.Pingo.Proof.Fold.Maps
/-! # Products with the challenge and with the matrix -/
noncomputable section
namespace Refine.PingoHelped.Dealt
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_helped Refine.Pingo
open pingo (Abort)
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
open AdjoinRoot (of)
open dealt ControlFlow

namespace Pt
theorem vint_get {ty} (x : alloc.vec.Vec (IScalar ty)) (i : Usize) (hi : i.val < x.length) :
    alloc.vec.Vec.index_usize x i ⦃ r => r = x.val[i.val]! ⦄ := by
  step as ⟨r, hr⟩
  rw [hr, getElem!_pos]
/-- The term that coefficient e of the challenge adds at place i. -/
def term (y : Fin 256 → ℤ) (a : List Fp) (i e : ℕ) : Fp :=
  if h : e < 256 then (if e ≤ i then (y ⟨e, h⟩ : Fp) else -y ⟨e, h⟩) * a[(i + 256 - e) % 256]! else 0
theorem term_sum (y : Fin 256 → ℤ) (a : Fin 256 → Fp) (i : Fin 256) : ∑ e ∈ Finset.range 256, term y (List.ofFn a) i e = Relation.spin y a i := by
  rw [Relation.spin, ← Fin.sum_univ_eq_sum_range (term y _ i) 256, ← Equiv.sum_comp (Equiv.subLeft i)]
  refine Finset.sum_congr rfl fun e _ => ?_
  have v : (i - e).val = (256 - e.val + i.val) % 256 := Fin.val_sub i e
  have w : (i.val + 256 - (i - e).val) % 256 = e.val := by omega
  simp only [term, Equiv.subLeft_apply, dif_pos (i - e).isLt, w, Fin.eta]
  rw [getElem!_pos (List.ofFn a) _ (by rw [List.length_ofFn]; exact e.isLt), List.getElem_ofFn]
  by_cases c : e ≤ i
  · rw [if_pos c, if_pos (by rw [Fin.le_def] at c; omega)]
  · rw [if_neg c, if_neg (by rw [Fin.le_def] at c; omega)]; simp
/-- A loop that appends the residues g 0, g 1, and so on. -/
theorem append_loop {γ : Type} (body : Span × zeroize.Zeroizing (alloc.vec.Vec fp.Fp) → Result (ControlFlow (Span × zeroize.Zeroizing (alloc.vec.Vec fp.Fp)) γ))
    (g : ℕ → Fp) (post : γ → Prop) (n : Usize) (o : zeroize.Zeroizing (alloc.vec.Vec fp.Fp)) (h0 : o.val.val = [])
    (hs : ∀ (i : Usize) it it' (o : zeroize.Zeroizing (alloc.vec.Vec fp.Fp)), i.val < n.val → nextOf it = ok (some i, it') →
      AreFp o.val.val ((List.range i.val).map g) → body (it, o) ⦃ r => ∃ o', r = cont (it', o') ∧ AreFp o'.val.val ((List.range i.val).map g ++ [g i.val]) ⦄)
    (hd : ∀ it it' o, nextOf it = ok (none, it') → AreFp o.val.val ((List.range n.val).map g) → body (it, o) ⦃ r => ∃ y, r = .done y ∧ post y ⦄) :
    loop body (⟨0#usize, n⟩, o) ⦃ post ⦄ :=
  index_loop _ (fun k o => AreFp o.val.val ((List.range k).map g)) _ _ _ _ (by simp) (by rw [h0]; exact .nil)
    (fun i it it' o hi e h => by simpa [List.range_succ] using hs i it it' o hi e h) hd

variable (hw : Words64)
include hw
theorem spin_spec (x : Slice fp.Fp) (c : Std.Array I64 256#usize) (n : Usize) {a y} (hx : AreFp x.val (List.ofFn a)) (hc : IntsAre c.val y)
    (hy : ∀ k, |y k| ≤ 1) (hn : n.val ≤ 256) : relation.spin x c n ⦃ r => AreFp r.val.val ((List.ofFn (Relation.spin y a)).take n.val) ⦄ := by
  unfold relation.spin
  have fin : (List.ofFn (Relation.spin y a)).take n.val = (List.range n.val).map fun j => ∑ e ∈ Finset.range 256, term y (List.ofFn a) j e :=
    List.ext_getElem (by rw [List.length_take, List.length_ofFn, List.length_map, List.length_range]; omega) fun j h1 h2 => by
      rw [List.getElem_take, List.getElem_ofFn, List.getElem_map, List.getElem_range]; exact (term_sum y a ⟨j, _⟩).symm
  have lA : (List.ofFn a).length = 256 := List.length_ofFn
  rw [fin]
  clear fin
  generalize List.ofFn a = A at hx lA ⊢
  obtain ⟨N, hN⟩ : ∃ N, N = 256 := ⟨_, rfl⟩
  have := @usize_big
  step as ⟨v, hv, lv⟩
  simp only [zeroize.Zeroizing.new, bind_tc_ok]
  let I (k : ℕ → ℕ) (s : zeroize.Zeroizing (alloc.vec.Vec I128)) := s.val.length = n.val ∧ ∀ j < n.val,
    ((s.val.val[j]!).val : Fp) = ∑ e ∈ Finset.range (k j), term y A j e ∧ |(s.val.val[j]!).val| ≤ k j * 2 ^ 80
  refine spec_bind (Pₘ := I fun _ => N) ?_ fun s ⟨ls, hs⟩ => ?_
  · unfold relation.spin_loop0
    refine index_loop _ (fun k => I fun _ => k) _ _ _ _ (by simp) ⟨lv, fun j hj => by simp [hv, hj]⟩ ?_ ?_
    · intro e it it' s he en ⟨ls, hs⟩
      have he : e.val < 256 := he
      simp only [relation.spin_loop0.body, en, bind_tc_ok, uncurry_apply_pair]
      step as ⟨z, hz⟩
      have vz : z.val = y ⟨e.val, he⟩ := hz ▸ intsAre_get hc _ he _
      have b1 := abs_le.1 (hy ⟨e.val, he⟩)
      split
      · rename_i nz
        have nz : z.val ≠ 0 := by simpa using nz
        refine spec_bind (Pₘ := I fun _ => e.val + 1) ?_ fun s1 h1 => (spec_ok _).2 ⟨_, rfl, h1⟩
        unfold relation.spin_loop0_loop0
        refine index_loop _ (fun k => I fun j => if j < k then e.val + 1 else e.val) _ _ _ _ (by simp) ⟨ls, by simpa using hs⟩ ?_ ?_
        · intro j jt jt' w hj ej ⟨lw, hw'⟩
          have hj : j.val < n.val := hj
          simp only [relation.spin_loop0_loop0.body, ej, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
            zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift]
          step as ⟨j1, e1⟩
          step as ⟨j2, e2⟩
          step as ⟨j3, e3⟩
          step with slice_get hx j3 _ rfl (by omega) as ⟨f, hf⟩
          step with fvalue hf as ⟨u, u1, u2⟩
          step as ⟨z', hz'⟩
          have vz' : z'.val = y ⟨e.val, he⟩ := hz' ▸ intsAre_get hc _ he _
          have vu := hc128 u (by omega)
          obtain ⟨o1, o2⟩ := hw' j.val hj
          simp only [lt_irrefl, if_false] at o1 o2
          have o3 := abs_le.1 o2
          refine spec_bind (Pₘ := fun g : I128 => (g.val : Fp) = ∑ e' ∈ Finset.range (e.val + 1), term y A j.val e' ∧
            |g.val| ≤ (e.val + 1 : ℕ) * 2 ^ 80) ?_ ?_
          · rw [Finset.sum_range_succ, ← o1, term, dif_pos he, ← e1, ← e2, ← e3, ← u2]
            split
            · rename_i q
              step with vint_get w.val j (by omega) as ⟨t, ht⟩
              rw [add128 _ _ (by rw [ht, vu, abs_lt]; omega), ht, vu]
              refine ⟨?_, by rw [abs_le]; push_cast; omega⟩
              have q : (0 < z'.val) = (e.val ≤ j.val) := by simpa using q
              by_cases c : e.val ≤ j.val
              · rw [if_pos c, show y ⟨e.val, he⟩ = 1 by have := q.mpr c; omega]; simp
              · rw [if_neg c, show y ⟨e.val, he⟩ = -1 by have := mt q.mp c; omega]; simp
            · rename_i q
              step with vint_get w.val j (by omega) as ⟨t, ht⟩
              rw [sub128 _ _ (by rw [ht, vu, abs_lt]; omega), ht, vu]
              refine ⟨?_, by rw [abs_le]; push_cast; omega⟩
              have q : ¬ ((0 < z'.val) ↔ (e.val ≤ j.val)) := by simpa using q
              by_cases c : e.val ≤ j.val
              · rw [if_pos c, show y ⟨e.val, he⟩ = -1 by have : ¬ 0 < z'.val := fun h => q (iff_of_true h c); omega]; simp [sub_eq_add_neg]
              · rw [if_neg c, show y ⟨e.val, he⟩ = 1 by have : 0 < z'.val := by_contra fun h => q (iff_of_false h c); omega]; simp [sub_eq_add_neg]
          intro g ⟨g1, g2⟩
          step as ⟨_, back, _, eb⟩
          refine ⟨_, rfl, by simpa [eb] using lw, fun i hi => ?_⟩
          simp only [eb, alloc.vec.Vec.set_val_eq]
          by_cases c : i = j.val
          · subst c
            rw [List.set_getElem!_eq _ _ _ _ ⟨by simpa [lw] using hi, rfl⟩, if_pos (by omega)]; exact ⟨g1, g2⟩
          · rw [List.set_getElem!_ne _ _ _ _ (by omega)]
            have := hw' i hi
            by_cases d : i < j.val
            · simpa [d, show i < j.val + 1 by omega] using this
            · simpa [d, show ¬ i < j.val + 1 by omega] using this
        · intro jt jt' w ej ⟨lw, hw'⟩
          simp only [relation.spin_loop0_loop0.body, ej, bind_tc_ok, uncurry_apply_pair, spec_ok]
          exact ⟨_, rfl, lw, fun j hj => by simpa [hj] using hw' j hj⟩
      · rename_i nz
        have nz : y ⟨e.val, he⟩ = 0 := by rw [← vz]; simpa using nz
        refine (spec_ok _).2 ⟨_, rfl, ls, fun j hj => ?_⟩
        obtain ⟨o1, o2⟩ := hs j hj
        exact ⟨by rw [Finset.sum_range_succ, o1, term, dif_pos he, nz]; simp, by push_cast at o2 ⊢; omega⟩
    · intro it it' s en h
      simp only [relation.spin_loop0.body, en, bind_tc_ok, uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, hN ▸ h⟩
  step as ⟨i, _⟩
  unfold relation.spin_loop1
  refine append_loop _ (fun j => ∑ e ∈ Finset.range N, term y A j e) _ n _ rfl ?_ ?_
  · intro i it it' o hi en ho
    simp only [relation.spin_loop1.body, en, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
    step with vint_get s.val i (by omega) as ⟨t, ht⟩
    obtain ⟨o1, o2⟩ := hs _ hi
    step with fsigned hw t _ rfl (by rw [ht]; dsimp only at o2; omega) as ⟨f, hf⟩
    step with vec_push ho hf (by simp; omega) as ⟨o', h'⟩
    exact ⟨_, rfl, by rwa [ht, o1] at h'⟩
  · intro it it' o en ho
    simp only [relation.spin_loop1.body, en, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, hN ▸ ho⟩

omit hw in
abbrev Sums := zeroize.Zeroizing (Std.Array (Std.Array I64 257#usize) 3#usize)
omit hw in
def at2 (s : Sums) (l q : ℕ) : ℤ := ((s.val.val[l]!).val[q]!).val
omit hw in
/-- One limb times a row is added to one list of sums. -/
theorem limb_add (s : Sums) (row : Slice I32) (l : Usize) (limb : I64) (hl : l.val < 3) (lr : row.length = 257) (B : ℤ)
    (hb : ∀ q < 257, |at2 s l.val q| ≤ B ∧ |limb.val * (row.val[q]!).val| ≤ 2 ^ 52) (hB : B < 2 ^ 62) :
    relation.turn_loop0_loop0_loop0 ⟨0#usize, pingo.params.DIM⟩ s row l limb ⦃ r => ∀ m < 3, ∀ q < 257,
      at2 r m q = at2 s m q + if m = l.val then limb.val * (row.val[q]!).val else 0 ⦄ := by
  have n : pingo.params.DIM.val = 257 := by simp [pingo.params.DIM]
  unfold relation.turn_loop0_loop0_loop0
  refine index_loop _ (fun k (r : Sums) => ∀ m < 3, ∀ q < 257, at2 r m q = at2 s m q + if m = l.val ∧ q < k then limb.val * (row.val[q]!).val else 0)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' r hi en hr
    rw [n] at hi
    simp only [relation.turn_loop0_loop0_loop0.body, en, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift]
    step with arr_get r.val l (by simpa using hl) as ⟨a, ha⟩
    step with arr_get a i (by simpa using hi) as ⟨x, hx⟩
    step as ⟨w, hw⟩
    step as ⟨a3, back, e3, eb⟩
    step as ⟨a4, e4⟩
    have vx : x.val = at2 s l.val i.val := by have := hr _ hl _ hi; simp only [lt_irrefl, and_false, if_false, add_zero] at this; rw [← this, hx, ha]; rfl
    have vw : (IScalar.cast .I64 w).val = (row.val[i.val]!).val := by rw [hw, getElem!_pos row.val i.val (by simp only [Slice.length] at lr; omega)]; simp
    obtain ⟨b1, b2⟩ := hb _ hi
    have u := abs_add_le (at2 s l.val i.val) (limb.val * (row.val[i.val]!).val)
    have m1 := mul64 limb (IScalar.cast .I64 w) (by rw [vw]; omega)
    have m2 := add64 x (core.num.I64.wrapping_mul limb (IScalar.cast .I64 w)) (by rw [m1, vw, vx]; omega)
    refine ⟨_, rfl, fun m hm q hq => ?_⟩
    have old := hr m hm q hq
    simp only [at2, eb, e4, e3, Array.set_val_eq] at old ⊢
    by_cases c : m = l.val
    · subst c
      rw [List.set_getElem!_eq _ _ _ _ ⟨by simpa using hm, rfl⟩, Array.set_val_eq]
      by_cases d : q = i.val
      · subst d
        rw [List.set_getElem!_eq _ _ _ _ ⟨by simpa using hq, rfl⟩, m2, m1, vw, vx, if_pos ⟨rfl, by omega⟩]; rfl
      · rw [List.set_getElem!_ne _ _ _ _ (by omega), ← getElem!_pos r.val.val, old]
        exact congrArg _ (if_congr (by omega) rfl rfl)
    · rw [List.set_getElem!_ne _ _ _ _ (by omega), old, if_neg (by omega), if_neg (by omega)]
  · intro it it' r en hr
    simp only [relation.turn_loop0_loop0_loop0.body, en, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, fun m hm q hq => by simpa [n, hq] using hr m hm q hq⟩
theorem turn_spec (k : Slice fp.Fp) (m : Slice I32) {a : List Fp} {M : Fin 257 → Fin 257 → ℤ} (hk : AreFp k.val a) (la : a.length = 257)
    (hm : ints m.val = (List.ofFn fun i => List.ofFn (M i)).flatten) (hb : ∀ i j, |M i j| < 2 ^ 25) :
    relation.turn k m ⦃ r => AreFp r.val.val (List.ofFn fun t => ∑ i : Fin 257, a[i.val]! * M i t) ⦄ := by
  unfold relation.turn
  have n : pingo.params.DIM.val = 257 := by simp [pingo.params.DIM]
  have lk : k.val.length = 257 := hk.length_eq.trans la
  obtain ⟨lm, em⟩ := flat_get M hm
  let E (i q : ℕ) : ℤ := (m.val[i * 257 + q]!).val
  have bE : ∀ i < 257, ∀ q < 257, |E i q| < 2 ^ 25 := fun i hi q hq => by rw [show E i q = _ from em ⟨i, hi⟩ ⟨q, hq⟩]; exact hb ..
  let W (i l : ℕ) : ℤ := (UScalar.val (k.val.getD i fp.Fp.ZERO) / 2 ^ (27 * l) % 2 ^ 27 : ℕ)
  have bW (i l) : 0 ≤ W i l ∧ W i l < 2 ^ 27 := ⟨Int.natCast_nonneg _, by simp only [W]; omega⟩
  have := @usize_big
  simp only [zeroize.Zeroizing.new, bind_tc_ok]
  refine spec_bind (Pₘ := fun s => ∀ l < 3, ∀ q < 257, at2 s l q = ∑ i ∈ Finset.range 257, W i l * E i q ∧ |at2 s l q| ≤ 257 * 2 ^ 52) ?_ fun s hs => ?_
  · unfold relation.turn_loop0
    refine index_loop _ (fun j (s : Sums) => ∀ l < 3, ∀ q < 257, at2 s l q = ∑ i ∈ Finset.range j, W i l * E i q ∧ |at2 s l q| ≤ j * 2 ^ 52)
      _ _ _ _ (by simp) (fun l hl q _ => ?_) ?_ ?_
    · rw [at2, Array.repeat_val, getElem!_pos (List.replicate _ _) _ (by simpa), List.getElem_replicate, zeros64]; simp
    · intro i it it' s hi e hs
      rw [n] at hi
      simp only [relation.turn_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
      step as ⟨i1, h1⟩
      step as ⟨i2, h2⟩
      step as ⟨i3, h3⟩
      rw [n] at h1 h3
      step as ⟨row, hr, lr⟩
      have er : ∀ q < 257, (row.val[q]!).val = E i.val q := fun q hq => by
        rw [hr, List.getElem!_slice _ _ _ _ (by omega), h1]
      have b1 (l q) (hq : q < 257) : |W i.val l * E i.val q| ≤ 2 ^ 52 := by
        have := mul_le_mul (show |W i.val l| ≤ 2 ^ 27 by rw [abs_of_nonneg (bW _ _).1]; exact (bW _ _).2.le) (bE _ hi q hq).le (abs_nonneg _) (by norm_num)
        rw [abs_mul]; omega
      refine spec_bind (Pₘ := fun r => ∀ l < 3, ∀ q < 257, at2 r l q = at2 s l q + W i.val l * E i.val q) ?_ fun r hr' => (spec_ok _).2 ⟨_, rfl, fun l hl q hq => ?_⟩
      · unfold relation.turn_loop0_loop0
        refine index_loop _ (fun j (r : Sums) => ∀ l < 3, ∀ q < 257, at2 r l q = at2 s l q + if l < j then W i.val l * E i.val q else 0)
          _ _ _ _ (by simp) (by simp) ?_ ?_
        · intro l lt lt' r hl el hr'
          have hl : l.val < 3 := hl
          simp only [relation.turn_loop0_loop0.body, el, bind_tc_ok, uncurry_apply_pair, fp.Fp.value, lift]
          step as ⟨f, hf⟩
          step as ⟨j2, g2⟩
          step as ⟨j3, g3⟩
          step as ⟨j5, g5⟩
          have v5 : j5.val = 2 ^ 27 := by rw [g5]; simp [I32.size, I32.numBits]; decide
          step as ⟨j6, g6⟩
          have vl : (IScalar.cast .I64 (UScalar.hcast .I32 j3 &&& j6)).val = W i.val l.val := by
            have : (UScalar.hcast .I32 j3 &&& j6).val = W i.val l.val := by
              rw [Scalar.i32_and_low _ _ (k := 27) (by norm_num) (by omega), UScalar.hcast_val_eq, g3, g2, Nat.shiftRight_eq_div_pow, hf]
              simp only [W, List.getD_eq_getElem _ _ (show i.val < k.val.length by omega)]
              refine Eq.trans (Int.ModEq.of_dvd (n := (2 ^ 32 : ℕ)) (m := 2 ^ 27) (by norm_num) Int.bmod_emod) ?_
              push_cast; rfl
            rw [← this]; simp
          step with limb_add r row l _ hl (by omega) (257 * 2 ^ 52) (fun q hq => ⟨by
            have := hr' _ hl q hq
            rw [if_neg (lt_irrefl _), add_zero] at this
            have b := (hs _ hl q hq).2
            rw [this]; omega, by rw [vl, er q hq]; exact b1 _ q hq⟩) (by norm_num) as ⟨r1, w1⟩
          refine ⟨_, rfl, fun u hu q hq => ?_⟩
          rw [w1 u hu q hq, hr' u hu q hq, vl, er q hq]
          split_ifs <;> first | omega | (subst_vars; omega)
        · intro lt lt' r el hr'
          simp only [relation.turn_loop0_loop0.body, el, bind_tc_ok, uncurry_apply_pair, spec_ok]
          exact ⟨_, rfl, fun l hl q hq => by simpa [hl] using hr' l hl q hq⟩
      · have b2 := abs_add_le (at2 s l q) (W i.val l * E i.val q)
        have b3 := (hs l hl q hq).2
        have b4 := b1 l q hq
        rw [hr' l hl q hq]
        exact ⟨by rw [Finset.sum_range_succ, (hs l hl q hq).1], by push_cast; omega⟩
    · intro it it' s e hs
      simp only [relation.turn_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, fun l hl q hq => by simpa [n] using hs l hl q hq⟩
  unfold relation.turn_loop1
  refine append_loop _ (fun q => ∑ i ∈ Finset.range 257, a[i]! * E i q) _ _ _ rfl ?_ ?_
  · intro q it it' o hq en ho
    rw [n] at hq
    simp only [relation.turn_loop1.body, en, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift]
    obtain ⟨⟨p0, c0⟩, ⟨p1, c1⟩, p2, c2⟩ := And.intro (hs 0 (by omega) _ hq) (And.intro (hs 1 (by omega) _ hq) (hs 2 (by omega) _ hq))
    rw [abs_le] at c0 c1 c2
    have wide (x : I64) : (IScalar.cast .I128 x).val = x.val := by simp
    step with arr_get s.val 1#usize (by simp) as ⟨a1, e1⟩
    step with arr_get a1 q (by simpa using hq) as ⟨x1, f1⟩
    have v1 : x1.val = at2 s 1 q.val := by rw [f1, e1]; rfl
    step with shl128 (IScalar.cast .I128 x1) 27#i32 27 (by simp) (by norm_num) (by rw [wide, abs_lt]; omega) as ⟨y1, g1⟩
    step with arr_get s.val 0#usize (by simp) as ⟨a0, e0⟩
    step with arr_get a0 q (by simpa using hq) as ⟨x0, f0⟩
    have v0 : x0.val = at2 s 0 q.val := by rw [f0, e0]; rfl
    step with arr_get s.val 2#usize (by simp) as ⟨a2, e2⟩
    step with arr_get a2 q (by simpa using hq) as ⟨x2, f2⟩
    have v2 : x2.val = at2 s 2 q.val := by rw [f2, e2]; rfl
    step with shl128 (IScalar.cast .I128 x2) 54#i32 54 (by simp) (by norm_num) (by rw [wide, abs_lt]; omega) as ⟨y2, g2⟩
    rw [wide] at g1 g2
    have m1 := add128 y1 (IScalar.cast .I128 x0) (by rw [wide, abs_lt]; omega)
    rw [wide] at m1
    step with fsigned hw (core.num.I128.wrapping_add (core.num.I128.wrapping_add y1 (IScalar.cast .I128 x0)) y2) (x1.val * 2 ^ 27 + x0.val + x2.val * 2 ^ 54) (by rw [add128 _ _ (by rw [m1, abs_lt]; omega), m1, g1, g2])
      (by rw [abs_lt]; omega) as ⟨f, hf⟩
    suffices e : ((x1.val * 2 ^ 27 + x0.val + x2.val * 2 ^ 54 : ℤ) : Fp) = ∑ i ∈ Finset.range 257, a[i]! * E i q.val by
      step with vec_push ho (IsFp.eq hf e) (by simp; omega) as ⟨o', h'⟩
      exact ⟨_, rfl, h'⟩
    rw [v0, v1, v2, p0, p1, p2, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Int.cast_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi := Finset.mem_range.1 hi
    obtain ⟨w1, w2⟩ := forall_get hk i (by omega)
    have w1 : UScalar.val k.val[i] < 2 ^ 80 := w1.trans (by norm_num [p])
    have : W i 1 * 2 ^ 27 + W i 0 + W i 2 * 2 ^ 54 = (UScalar.val k.val[i] : ℕ) := by
      simp only [W, List.getD_eq_getElem _ _ (show i < k.val.length by omega)]; omega
    rw [← w2, show W i 1 * E i q.val * 2 ^ 27 + W i 0 * E i q.val + W i 2 * E i q.val * 2 ^ 54 =
      (W i 1 * 2 ^ 27 + W i 0 + W i 2 * 2 ^ 54) * E i q.val by ring, this]
    simp [fpOf]
  · intro it it' o en ho
    simp only [relation.turn_loop1.body, en, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, ?_⟩
    convert ho using 1
    refine List.ext_getElem (by rw [List.length_ofFn, List.length_map, List.length_range, n]) fun j h1 h2 => ?_
    rw [List.getElem_ofFn, List.getElem_map, List.getElem_range, Finset.sum_range]
    rw [List.length_ofFn] at h1
    exact Finset.sum_congr rfl fun i _ => congrArg (fun z : ℤ => a[i.val]! * (z : Fp)) (em i ⟨j, h1⟩).symm
end Pt

end Refine.PingoHelped.Dealt
