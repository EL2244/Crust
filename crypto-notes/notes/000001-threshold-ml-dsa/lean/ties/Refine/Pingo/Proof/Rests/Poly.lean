import Refine.Pingo.Proof.Rests.Keep
import Refine.Pingo.Proof.Shape
/-! # One polynomial of all rests -/
noncomputable section
namespace Refine.Pingo.Rs
open Aeneas Aeneas.Std Aeneas.Std.WP Rust Classical pingo Result
open Common (Bytes Dig Fq Pair)
open _root_.Pingo
open Finset

open Coin (Row)
abbrev Poly := Std.Array I32 256#usize
theorem rounded_spec (y : U64) (v : ℤ) (h : z y = v) (hv : |v| < 2 ^ 63 - 2 ^ 20) : ramp.rests.rounded y ⦃ r => r.val = -((2 ^ 19 - v) / 2 ^ 20) ⦄ := by
  have W : ramp.WEIGHT.val = 20 := by simp [ramp.WEIGHT]
  have b := abs_lt.1 hv
  have hy : (y.val : ℤ) % 2 ^ 64 = v % 2 ^ 64 := (ZMod.intCast_eq_intCast_iff' y.val v (2 ^ 64)).1 (by rw [Int.cast_natCast]; exact h)
  have : y.val < 2 ^ 64 := y.hBounds
  unfold ramp.rests.rounded
  simp only [lift, bind_tc_ok]
  step as ⟨a, ha⟩; step as ⟨c, hc, _⟩
  have ec : c.val = 2 ^ 19 := by rw [hc, show a.val = 19 by omega]; simp [U64.size, U64.numBits]
  step as ⟨q, hq, _⟩
  have eq : q.val = (2 ^ 19 - v) / 2 ^ 20 := by
    rw [hq, UScalar.hcast_val_eq, core.num.U64.wrapping_sub_val_eq, size64, ec, W]
    have e : (((2 ^ 19 + (2 ^ 64 - y.val)) % 2 ^ 64 : ℕ) : ℤ).bmod (2 ^ 64) = 2 ^ 19 - v :=
      (Int.bmod_eq_iff (by norm_num)).2 ⟨by omega, by omega, by omega⟩
    show Int.shiftRight (Int.bmod _ (2 ^ 64)) 20 = _
    rw [e]; exact Int.shiftRight_eq_div_pow _ _
  simp only [core.num.I64.wrapping_neg, spec_ok]
  show (-q.bv).toInt = _
  rw [BitVec.toInt_neg, show q.bv.toInt = q.val from rfl, eq]
  exact Int.bmod_eq_of_le (by omega) (by omega)

variable {N M E : ℕ} {t c : ℕ → Z}
theorem low_line (hw : Words64) (low : Shorts) (line : Line) (x : Usize) (hx : x.val + 16 ≤ low.val.length) :
    ramp.rests.Rests.polynomial_loop0_loop0_loop0 ⟨0#usize, ramp.rests.SIDE⟩ low line x ⦃ r => ln r = fun u => ((low.val.val[x.val + u.val]!).val : Z) ⦄ := by
  unfold ramp.rests.Rests.polynomial_loop0_loop0_loop0
  rw [side]
  have := low.val.property
  refine spec_mono (fill_loop _ (fun j v => z v = ((low.val.val[x.val + j]!).val : Z)) _ _ line (by simp) (by simp) ?_ ?_) fun r h => funext fun i => h.1 i (by simp) i.2
  · intro i it it' y _ hi e _ _
    simp only [ramp.rests.Rests.polynomial_loop0_loop0_loop0.body, e, bind_tc_ok, lift, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
    have : i.val < 16 := hi
    simp only [alloc.vec.Vec.length] at hx
    step as ⟨k, hk⟩; step as ⟨v, hv⟩; step as ⟨w, hw⟩
    exact ⟨IScalar.hcast .U64 v, by rw [z_hcast, hv, getElem!_pos _ _ (by omega)]; simp only [hk], by rw [hw]⟩
  · intro it it' y e
    simp [ramp.rests.Rests.polynomial_loop0_loop0_loop0.body, e]
theorem high_line (hw : Words64) (high : Shorts) (line : Line) (x : Usize) (hx : x.val + 16 ≤ high.val.length) :
    ramp.rests.Rests.polynomial_loop0_loop0_loop1 ⟨0#usize, ramp.rests.SIDE⟩ high line x ⦃ r =>
      ln r = ln line + fun u => ((high.val.val[x.val + u.val]!).val : Z) * 2 ^ 16 ⦄ := by
  unfold ramp.rests.Rests.polynomial_loop0_loop0_loop1
  rw [side]
  have := high.val.property
  refine spec_mono (fill_loop _ (fun j v => z v = z line.val[j]! + ((high.val.val[x.val + j]!).val : Z) * 2 ^ 16) _ _ line (by simp) (by simp) ?_ ?_)
    fun r h => funext fun i => by rw [Pi.add_apply]; exact h.1 i (by simp) i.2
  · intro i it it' y _ hi e _ h2
    simp only [ramp.rests.Rests.polynomial_loop0_loop0_loop1.body, e, bind_tc_ok, lift, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
    have : i.val < 16 := hi
    simp only [alloc.vec.Vec.length] at hx
    step as ⟨u, hu⟩; step as ⟨k, hk⟩; step as ⟨v, hv⟩; step as ⟨q, hq, _⟩; step as ⟨w, hw⟩
    refine ⟨_, ?_, by rw [hw]⟩
    have : z q = z (IScalar.hcast .U64 v) * 2 ^ 16 := by
      rw [z, hq, Nat.shiftLeft_eq, show U64.size = 2 ^ 64 by simp [U64.size, U64.numBits], ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow]; rfl
    rw [z_add, this, z_hcast, ← h2 i (.inr le_rfl), hu, hv, getElem!_pos y.val _ (by simpa), getElem!_pos high.val.val _ (by omega)]
    simp only [hk]
  · intro it it' y e
    simp [ramp.rests.Rests.polynomial_loop0_loop0_loop1.body, e]

/-- The places of the sets T a in the table for M among the parties but i. -/
structure Placed (i : Fin N) (M n : ℕ) (v : alloc.vec.Vec Usize) (T : ℕ → Finset (Fin N)) : Prop where
  len : v.length = n
  get : ∀ a < n, (tab (others i) M)[(v.val[a]!).val]? = some (T a)
  inj : ∀ a < n, ∀ b < n, T a = T b → a = b
theorem Holds.get {α : Type} [DecidableEq α] {s} {l : List α} {m f k T} (h : Holds s l m f) (e : (tab l m)[k]? = some T) :
    ∃ hk : k < s.length, ln s[k] = f T := by
  have hk : k < s.length := by rw [h.length, ← tab_length]; exact (List.getElem?_eq_some_iff.1 e).1
  have : (s.map ln)[k]? = _ := congrArg (fun l : List (Fin 16 → Z) => l[k]?) h
  exact ⟨hk, by simpa only [List.getElem?_map, e, Option.map_some, List.getElem?_eq_getElem hk, Option.some.injEq] using this⟩

theorem lay_spec (hw : Words64) {i : Fin N} {n v T} (hp : Placed i M n v T) (hn : n < 2 ^ 21) (n0 : 0 < n) (low high : Shorts) (wide : Prop)
    (l1 : low.val.length = 256 * n) (l2 : high.val.length = if wide then 256 * n else 0) (o : Usize) (ho : o.val + 16 ≤ 256) (X : ℕ → ℕ → ℤ)
    (hX : ∀ a < n, ∀ t < 256, (low.val.val[256 * a + t]!).val + (if wide then (high.val.val[256 * a + t]!).val * 2 ^ 16 else 0) = X a t)
    (table : Slice Line) (ht : Holds table.val (others i) M fun _ => 0) :
    ramp.rests.Rests.polynomial_loop0_loop0 ⟨0#usize, v.len⟩ v table low high o ⦃ y => Holds y.val (others i) M
      fun S => ∑ a ∈ range n, if T a = S then fun u : Fin 16 => (X a (o.val + u.val) : Z) else 0 ⦄ := by
  have big := hw.max
  have lv := hp.len
  unfold ramp.rests.Rests.polynomial_loop0_loop0
  refine index_loop _ (fun b (y : Slice Line) => Holds y.val (others i) M
    fun S => ∑ a ∈ range b, if T a = S then fun u : Fin 16 => (X a (o.val + u.val) : Z) else 0) _ _ _ _ (by simp) (by simpa using ht) ?_ ?_
  · intro a it it' y ha e hy
    simp only [ramp.rests.Rests.polynomial_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
      alloc.vec.Vec.is_empty]
    have ha : a.val < n := by simp at ha lv; omega
    have g := hp.get a ha
    rw [getElem!_pos v.val _ (by simp at lv; omega)] at g
    obtain ⟨hk, -⟩ := hy.get g
    step as ⟨k, ek⟩
    subst ek
    step as ⟨line, back, _, hb⟩; step as ⟨p, ep⟩; step as ⟨x, ex⟩
    step with low_line hw low line x (by omega) as ⟨w, ew⟩
    have fin (w : Line) (h : ln w = fun u : Fin 16 => (X a (o.val + u.val) : Z)) : Holds (back w).val (others i) M
        fun S => ∑ b ∈ range (a.val + 1), if T b = S then fun u : Fin 16 => (X b (o.val + u.val) : Z) else 0 := by
      rw [Holds, hb, Slice.set_val_eq, List.map_set, hy, set_map (tab_nodup (l := others i) (rem_nodup i 0) M) g]
      refine List.map_congr_left fun S _ => ?_
      rw [sum_range_succ]
      by_cases c : S = T a
      · rw [c, Function.update_self, if_pos rfl, h, sum_eq_zero fun b hb => if_neg fun x => ?_, zero_add]
        have := mem_range.1 hb; have := hp.inj b (by omega) a ha x; omega
      · rw [Function.update_of_ne c, if_neg (Ne.symm c), add_zero]
    have val (u : Fin 16) := hX a ha (o.val + u.val) (by omega)
    simp only [← Nat.add_assoc, ← ep, ← ex] at val
    split
    · next c =>
      have nw : ¬ wide := fun x => by rw [if_pos x] at l2; simp at c l2; rw [c] at l2; simp at l2; omega
      exact (spec_ok _).2 ⟨_, rfl, fin w (ew.trans (funext fun u => by rw [← val, if_neg nw, add_zero]))⟩
    · next c =>
      have wd : wide := by_contra fun x => c (by rw [if_neg x] at l2; simpa using l2)
      rw [if_pos wd] at l2
      step with high_line hw high w x (by omega) as ⟨w', ew'⟩
      exact ⟨_, rfl, fin w' (ew'.trans (funext fun u => by rw [← val, if_pos wd, ew, Int.cast_add, Int.cast_mul, Int.cast_pow]; rfl))⟩
  · intro it it' y e hy
    simp only [ramp.rests.Rests.polynomial_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [show v.val.length = n from lv] using hy⟩

def restOf (y : ℤ) : ℤ := -((2 ^ 19 - y) / 2 ^ 20)
def get (l : List Poly) (a t : ℕ) : ℤ := ((l[a]!).val[t]!).val
theorem read_spec {i : Fin N} {n v T} (hp : Placed i M n v T) (table : Slice Line) (F) (hF : Holds table.val (others i) M F) (o : Usize)
    (ho : o.val + 16 ≤ 256) (y : ℕ → ℕ → ℤ) (hy : ∀ a < n, ∀ u : Fin 16, F (T a) u = y a (o.val + u.val) ∧ |y a (o.val + u.val)| < 2 ^ 63 - 2 ^ 20)
    (most : I64) (m0 : 0 ≤ most.val) (m1 : most.val < 2 ^ 30) (out : Slice Poly) (lo : out.length = n) (w : I64) :
    ramp.rests.Rests.polynomial_loop0_loop1 ⟨0#usize, v.len⟩ v table out most w o ⦃ out' w' => out'.length = n ∧
      (∀ a < n, ∀ t < 256, get out'.val a t = if o.val ≤ t ∧ t < o.val + 16 then (restOf (y a t)).bmod (2 ^ 32) else get out.val a t) ∧
      (w'.val < 0 ↔ w.val < 0 ∨ ∃ a < n, ∃ u < 16, most.val < |restOf (y a (o.val + u))|) ⦄ := by
  have lv := hp.len
  unfold ramp.rests.Rests.polynomial_loop0_loop1
  refine index_loop _ (fun b (x : Slice Poly × I64) => x.1.length = n ∧
      (∀ a < n, ∀ t < 256, get x.1.val a t = if a < b ∧ o.val ≤ t ∧ t < o.val + 16 then (restOf (y a t)).bmod (2 ^ 32) else get out.val a t) ∧
      (x.2.val < 0 ↔ w.val < 0 ∨ ∃ a < b, ∃ u < 16, most.val < |restOf (y a (o.val + u))|)) _ _ _ _ (by simp) ⟨lo, by simp, by simp⟩ ?_ ?_
  · rintro a it it' ⟨p, q⟩ ha e ⟨h1, h2, h3⟩
    simp only [ramp.rests.Rests.polynomial_loop0_loop1.body, e, bind_tc_ok, uncurry_apply_pair, side]
    dsimp only at h1 h2 h3
    have ha : a.val < n := by simp at ha lv; omega
    have g := hp.get a ha
    rw [getElem!_pos v.val _ (by simp at lv; omega)] at g
    obtain ⟨hk, hl⟩ := hF.get g
    have inner : ramp.rests.Rests.polynomial_loop0_loop1_loop0 ⟨0#usize, 16#usize⟩ v table p most q o a ⦃ p' q' => p'.length = n ∧
        (∀ b < n, ∀ t < 256, get p'.val b t = if b = a.val ∧ o.val ≤ t ∧ t < o.val + 16 then (restOf (y b t)).bmod (2 ^ 32) else get p.val b t) ∧
        (q'.val < 0 ↔ q.val < 0 ∨ ∃ u < 16, most.val < |restOf (y a (o.val + u))|) ⦄ := by
      unfold ramp.rests.Rests.polynomial_loop0_loop1_loop0
      refine index_loop _ (fun c (x : Slice Poly × I64) => x.1.length = n ∧
        (∀ b < n, ∀ t < 256, get x.1.val b t = if b = a.val ∧ o.val ≤ t ∧ t < o.val + c then (restOf (y b t)).bmod (2 ^ 32) else get p.val b t) ∧
        (x.2.val < 0 ↔ q.val < 0 ∨ ∃ u < c, most.val < |restOf (y a (o.val + u))|)) _ _ _ _ (by simp)
        ⟨h1, fun b _ t _ => (if_neg (by simp)).symm, by simp⟩ ?_ ?_
      · rintro u it it' ⟨p', q'⟩ hu e ⟨g1, g2, g3⟩
        simp only [ramp.rests.Rests.polynomial_loop0_loop1_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift]
        dsimp only at g1 g2 g3
        have hu : u.val < 16 := hu
        obtain ⟨y1, y2⟩ := hy a ha ⟨u, hu⟩
        dsimp only at y1 y2
        simp only [Slice.length, alloc.vec.Vec.length] at g1 lv
        step as ⟨k, ek⟩
        subst ek
        step as ⟨line, el⟩; step as ⟨x, ex⟩
        step with rounded_spec x (y a (o.val + u.val)) (by rw [← y1, ← hl, ex, el, ln, getElem!_pos _ _ (by simpa)]) y2 as ⟨r, er⟩
        step as ⟨t', et⟩; step as ⟨row, back, er', hb⟩; step as ⟨row', er''⟩
        change r.val = restOf _ at er
        have rb : |r.val| < 2 ^ 44 := by have := abs_lt.1 y2; rw [er, restOf, abs_lt]; omega
        refine ⟨(_, _), rfl, by simpa [hb] using g1, fun b hb' t ht => ?_, ?_⟩
        · have := g2 b hb' t ht
          simp only [get, hb, Slice.set_val_eq] at this ⊢
          by_cases eb : b = a.val
          · subst eb
            rw [getElem!_pos (p'.val.set _ _) _ (by simp; omega), List.getElem_set_self, er'', Array.set_val_eq]
            rw [getElem!_pos p'.val _ (by omega), ← er'] at this
            by_cases c : t = t'.val
            · rw [c, getElem!_pos _ _ (by simp; omega), List.getElem_set_self, if_pos (by omega), IScalar.cast_val_eq, er, et]; rfl
            · simp only [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c)] at this ⊢
              rw [this]; simp only [show t < o.val + (u.val + 1) ↔ t < o.val + u.val by omega]
          · simpa [eb, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm eb)] using this
        · have := abs_lt.1 rb
          rw [Sq.or_neg, Sq.or_neg, g3, core.num.I64.wrapping_sub_val_eq, core.num.I64.wrapping_add_val_eq,
            Int.bmod_eq_of_le (by simp [I64.size, I64.numBits]; omega) (by simp [I64.size, I64.numBits]; omega),
            Int.bmod_eq_of_le (by simp [I64.size, I64.numBits]; omega) (by simp [I64.size, I64.numBits]; omega), Nat.exists_lt_succ_right, ← er, lt_abs, or_assoc]
          refine or_congr_right (or_congr_right ?_); omega
      · rintro it it' ⟨p', q'⟩ e g
        simp only [ramp.rests.Rests.polynomial_loop0_loop1_loop0.body, e, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, g⟩
    step with inner as ⟨p', q', g1, g2, g3⟩
    refine ⟨(_, _), rfl, g1, fun b hb t ht => ?_, by rw [g3, h3, Nat.exists_lt_succ_right (n := a.val), or_assoc]⟩
    rw [g2 b hb t ht, h2 b hb t ht]
    split_ifs <;> first | rfl | omega
  · rintro it it' ⟨p, q⟩ e ⟨h1, h2, h3⟩
    simp only [ramp.rests.Rests.polynomial_loop0_loop1.body, e, bind_tc_ok]
    have : v.len.val = n := by simpa using lv
    rw [this] at h2 h3
    exact (spec_ok _).2 ⟨_, rfl, h1, fun a ha t ht => by simpa [ha] using h2 a ha t ht, h3⟩

/-- What a pass gives at the set T a. -/
def passed (t c : ℕ → Z) (i : Fin N) (M n : ℕ) (T : ℕ → Finset (Fin N)) (l : Noises) (X : ℕ → ℕ → ℤ) (j o a : ℕ) : Fin 16 → Z :=
  spread (fun a _ => t a) (univ.erase i) M (fun S => ∑ a ∈ range n, if T a = S then fun u : Fin 16 => (X a (o + u.val) : Z) else 0)
    (fun S => ∑ a ∈ range l.length, if S ⊆ groupAt l i a then (fun _ => c #S) * noiseAt l j o a else 0) (T a)
theorem range_spec (j : Usize) (D : I64) (h0 : 0 ≤ D.val) (h1 : D.val < 2 ^ 22) :
    shape.range j D ⦃ r => r.val = (if j.val < 5 then 128 else 32) * D.val ⦄ := by
  simp only [shape.range, Dr.L_eq, bind_tc_ok, lift, shape.RANGE, core.convert.num.FromUsizeBool.from]
  split
  · next c =>
    step as ⟨x, hx⟩
    have : x.val = 32 := by rw [hx]; rfl
    step as ⟨y, hy⟩
    rw [if_neg (by scalar_tac), hy, this]
  · next c =>
    step as ⟨x, hx⟩
    have : x.val = 128 := by rw [hx]; rfl
    step as ⟨y, hy⟩
    rw [if_pos (by scalar_tac), hy, this]

theorem polynomial_spec (hw : Words64) (R : ramp.rests.Rests) (h : IsSums R.sums N M E t c) (i : Fin N) (hi : R.sums.party.val = i) {n T}
    (hp : Placed i M n R.at T) (hn : n < 2 ^ 21) (n0 : 0 < n) (wide : Prop) (js : ℕ → Prop) (hr : Room R wide n js) (j : Usize) (hj : j.val < 11) (jj : js j)
    (l : Noises) (hl : Fine l i E) (X y : ℕ → ℕ → ℤ) (hX : ∀ a < n, ∀ k < 256, cell R wide j (256 * a + k) = X a k)
    (hy : ∀ o, o + 16 ≤ 256 → ∀ a < n, ∀ u : Fin 16, passed t c i M n T l X j o a u = y a (o + u.val) ∧ |y a (o + u.val)| < 2 ^ 63 - 2 ^ 20)
    (h0 : 0 ≤ R.scale.val) (h1 : R.scale.val < 2 ^ 22) (table : Slice Line) (lt : table.length = lines (N - 1) M) (out : Slice Poly) (lo : out.length = n)
    (ex : Lines) (lx : ex.val.length = lines (N - 1) E) :
    ramp.rests.Rests.polynomial R j l table ex out ⦃ R' table' ex' out' => ex'.val.length = lines (N - 1) E ∧ R'.sums = R.sums ∧ R'.scale = R.scale ∧ R'.at = R.at ∧
      Room R' wide n (fun k => js k ∧ k ≠ j.val) ∧ (∀ k ≠ j.val, ∀ m, cell R' wide k m = cell R wide k m) ∧ table'.length = lines (N - 1) M ∧
      out'.length = n ∧ (∀ a < n, ∀ k < 256, get out'.val a k = (restOf (y a k)).bmod (2 ^ 32)) ∧
      (R'.outside.val.val < 0 ↔ R.outside.val.val < 0 ∨ ∃ a < n, ∃ k < 256, (if j.val < 5 then 128 else 32) * R.scale.val < |restOf (y a k)|) ⦄ := by
  obtain ⟨l1, l2, l3⟩ := hr
  obtain ⟨r1, r2⟩ := l3 j hj jj
  simp only [alloc.vec.Vec.length] at l1 l2
  simp only [ramp.rests.Rests.polynomial, zeroize.Zeroizing.new, bind_tc_ok, core.mem.replace, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
    core.iter.traits.iterator.Iterator.step_by.trait_default, core.iter.traits.iterator.Iterator.step_by.default, side]
  step as ⟨low, back, e1, b1⟩; step as ⟨high, back', e2, b2⟩
  rw [getElem!_pos R.low.val _ (by omega), ← e1] at r1
  rw [getElem!_pos R.high.val _ (by omega), ← e2] at r2
  step with range_spec j R.scale h0 h1 as ⟨most, hm⟩
  have lp : ramp.rests.Rests.polynomial_loop0 ⟨⟨0#usize, 256#usize⟩, 16#usize⟩ R.sums R.at j l table ex out low high most 0#i64 ⦃ table' ex' out' w =>
      ex'.val.length = lines (N - 1) E ∧ table'.length = lines (N - 1) M ∧ out'.length = n ∧ (∀ a < n, ∀ k < 256, get out'.val a k = (restOf (y a k)).bmod (2 ^ 32)) ∧
      (w.val < 0 ↔ ∃ a < n, ∃ k < 256, most.val < |restOf (y a k)|) ⦄ := by
    unfold ramp.rests.Rests.polynomial_loop0
    refine Sq.step_loop _ (fun o (x : Slice Line × Lines × Slice Poly × I64) => o % 16 = 0 ∧ x.2.1.val.length = lines (N - 1) E ∧
      x.1.length = lines (N - 1) M ∧ x.2.2.1.length = n ∧
      (∀ a < n, ∀ k < o, get x.2.2.1.val a k = (restOf (y a k)).bmod (2 ^ 32)) ∧ (x.2.2.2.val < 0 ↔ ∃ a < n, ∃ k < o, most.val < |restOf (y a k)|))
      _ _ _ _ _ (by simp) (by simp) ⟨rfl, lx, lt, lo, by simp, by simp⟩ ?_ ?_
    · rintro o it it' ⟨tb, xa, p, w⟩ ho e ⟨g0, gx, g1, g2, g3, g4⟩
      simp only [ramp.rests.Rests.polynomial_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
      dsimp only at gx g1 g2 g3 g4
      have ho : o.val + 16 ≤ 256 := by have : o.val < 256 := ho; omega
      step with core.slice.Slice.fill.spec (core.clone.CloneArray 16#usize core.clone.CloneU64) tb (Array.repeat 16#usize 0#u64)
        (by rw [clone_arr _ (fun _ => rfl)]; simp) as ⟨t1, _, e3⟩
      step with lay_spec hw hp hn n0 low high wide r1 r2 o ho X (fun a ha k hk => by
        rw [← hX a ha k hk, cell, at', at', getElem!_pos R.low.val _ (by omega), getElem!_pos R.high.val _ (by omega), ← e1, ← e2]) t1
        (by rw [e3, g1, ← others_length i]; exact holds_zero _ _) as ⟨t2, e4⟩
      step with pass_spec h i hi l hl j o hj ho t2 _ e4 xa gx as ⟨t3, xb, e5, e6⟩
      step with read_spec hp t3 _ e5 o ho y (hy o ho) most (by rw [hm]; split <;> omega) (by rw [hm]; split <;> omega) p g2 w as ⟨p', w', f1, f2, f3⟩
      rw [min_eq_left (by simpa using ho)]
      refine ⟨(_, _, _, _), rfl, by simp; omega, e6, by rw [← others_length i]; exact e5.length, f1, fun a ha k hk => ?_, ?_⟩
      · simp only [show (16#usize).val = 16 from rfl] at hk
        rw [f2 a ha k (by omega)]; split
        · rfl
        · exact g3 a ha k (by omega)
      · rw [f3, g4]
        refine ⟨?_, fun ⟨a, ha, k, hk, b⟩ => ?_⟩
        · rintro (⟨a, ha, k, hk, b⟩ | ⟨a, ha, k, hk, b⟩)
          exacts [⟨a, ha, k, by simp; omega, b⟩, ⟨a, ha, _, by simp; omega, b⟩]
        · by_cases c : k < o.val
          · exact .inl ⟨a, ha, k, c, b⟩
          · exact .inr ⟨a, ha, k - o.val, by simp at hk; omega, by rwa [Nat.add_sub_cancel' (by omega)]⟩
    · rintro it it' ⟨tb, xa, p, w⟩ e ⟨-, g⟩
      simp only [ramp.rests.Rests.polynomial_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, g⟩
  simp only [show ¬ (16#usize).val = 0 by simp, if_false, bind_tc_ok]
  step with lp as ⟨t', x', o', w, fx, f1, f2, f3, f4⟩
  have k1 (k) (hk : k ≠ j.val) : (back ⟨alloc.vec.Vec.new _⟩).val[k]! = R.low.val[k]! ∧ (back' ⟨alloc.vec.Vec.new _⟩).val[k]! = R.high.val[k]! := by
    simp [b1, b2, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hk)]
  refine ⟨fx, ⟨by simpa [b1] using l1, by simpa [b2] using l2, fun k hk q => ?_⟩, fun k hk m => ?_, f1, f2, f3, by rw [Sq.or_neg, f4, hm]⟩
  · dsimp only; rw [(k1 k q.2).1, (k1 k q.2).2]; exact l3 k hk q.1
  · simp only [cell, at', k1 k hk]
end Refine.Pingo.Rs
