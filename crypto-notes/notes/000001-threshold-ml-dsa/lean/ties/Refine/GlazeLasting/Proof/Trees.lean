import Refine.GlazeLasting.Proof.Trees.Grow
import Refine.GlazeLasting.Proof.Trees.Leaves
import Refine.GlazeLasting.Proof.Use.Code
/-! # Both ends expand their trees -/
noncomputable section
namespace Refine.GlazeLasting.Trees
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Rust.Scalar glaze_lasting Finset
open Common (Bytes)

theorem zeros_spec (n : Usize) : trees.zeros n ⦃ v => v.val.length = n.val ⦄ := by
  unfold trees.zeros
  step with alloc.vec.from_elem_spec zq.Zq.Insts.CoreCloneClone zq.Zq.ZERO n rfl as ⟨v, _, hv⟩
  rw [sec_new]; exact (spec_ok _).2 hv
/-- The first k columns of a table of n rows hold g. -/
def Upto (v : List zq.Zq) (n k : ℕ) (g : ℕ → ℕ → ZQ) : Prop := ∀ c < k, ∀ p < n, IsZ v[c * n + p]! (g c p)
theorem Upto.next {v w : List zq.Zq} {n k m g} (h : Upto v n k g) (hv : v.length = m * n) (hk : k < m) (hw : w.length = n) (e : ∀ p < n, IsZ w[p]! (g k p)) :
    Upto (v.setSlice! (k * n) w) n (k + 1) g := fun c hc p hp => by
  rcases Nat.lt_succ_iff_lt_or_eq.1 hc with lt | rfl
  · have := slot_lt (n := n) (i := p + 1) lt hp
    rw [List.getElem!_setSlice!_prefix _ _ _ _ (by omega)]; exact h c lt p hp
  · have := slot_lt (n := n) (i := p + 1) hk hp
    rw [List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by omega, by omega⟩, Nat.add_sub_cancel_left]; exact e p hp
theorem Upto.table {v : alloc.vec.Vec zq.Zq} {n : Usize} {g} (h : Upto v.val n.val 31 g) (hv : v.val.length = 31 * n.val) :
    IsTable ⟨n, v⟩ ((List.range n.val).map fun p (c : Fin 31) => g c p) := by
  refine ⟨by simp, by simpa using hv, fun c r hr => ?_⟩
  rw [List.length_map, List.length_range] at hr ⊢
  rw [getElem!_pos (List.map _ _) r (by simpa using hr)]
  simpa using h c c.2 r hr

variable [Arith.Laws] [Sponges.Laws]
theorem grower_spec (h64 : Glaze.Words64) {n N} (hn : IsNames n N) {x pre} (hx : IsPrefix x pre) (b : Usize) (b2 : 2 ≤ b.val) (b11 : b.val ≤ 11)
    (roots : Slice (Std.Array U8 32#usize)) (hr : roots.val.length = 31) (k : Usize) (hk : k.val ≤ 2 ^ 20) : trees.grower_sums n x b roots k ⦃ r =>
      let f (c y : ℕ) := residue pre b.val c y (node N c (bytes roots.val[c]!.val) b.val y)
      r.val[0]!.val.length = 31 * k.val ∧ (Upto r.val[0]!.val k.val 31 fun c p => ∑ y ∈ range (2 ^ b.val), f c y p) ∧
        r.val[1]!.val.length = 31 * k.val ∧ Upto r.val[1]!.val k.val 31 fun c p => ∑ y ∈ range (2 ^ b.val), y * f c y p ⦄ := by
  unfold trees.grower_sums trees.grower_sums_on
  have := big
  step with new_spec h64 b b11 as ⟨lv, room⟩
  step as ⟨four⟩
  step as ⟨i, hi⟩
  step with alloc.vec.from_elem_spec _ _ i (clone4 _) as ⟨v, _, hv⟩
  have ln : (Slice.len roots).val = 31 := by simpa using hr
  generalize Slice.len roots = m at ln
  simp only [zeroize.Zeroizing.new, bind_tc_ok]
  step as ⟨i2, h2⟩
  step with zeros_spec as ⟨u, hu⟩
  step as ⟨i4, h4⟩
  step with zeros_spec as ⟨t, ht⟩
  generalize hsz : max 16 (2 ^ b.val) = sz at room
  refine spec_bind (Pₘ := fun (r : alloc.vec.Vec zq.Zq × alloc.vec.Vec zq.Zq) =>
      let f (c y : ℕ) := residue pre b.val c y (node N c (bytes roots.val[c]!.val) b.val y)
      r.1.val.length = 31 * k.val ∧ (Upto r.1.val k.val 31 fun c p => ∑ y ∈ range (2 ^ b.val), f c y p) ∧
        r.2.val.length = 31 * k.val ∧ Upto r.2.val k.val 31 fun c p => ∑ y ∈ range (2 ^ b.val), y * f c y p) ?_ fun r hr => (spec_ok _).2 hr
  unfold trees.grower_sums_on_loop
  refine index_loop _ (fun j (r : trees.Level × lanes.Sponges 4#usize × zeroize.Zeroizing (alloc.vec.Vec W4) × alloc.vec.Vec zq.Zq × alloc.vec.Vec zq.Zq) =>
      let f (c y : ℕ) := residue pre b.val c y (node N c (bytes roots.val[c]!.val) b.val y)
      Room r.1 sz ∧ r.2.2.1.val.val.length = 10 * k.val ∧
      r.2.2.2.1.val.length = 31 * k.val ∧ (Upto r.2.2.2.1.val k.val j fun c p => ∑ y ∈ range (2 ^ b.val), f c y p) ∧
        r.2.2.2.2.val.length = 31 * k.val ∧ Upto r.2.2.2.2.val k.val j fun c p => ∑ y ∈ range (2 ^ b.val), y * f c y p) _ _ _ _ (by simp)
    ⟨room, hi ▸ hv, by rw [hu, h2, ln], fun _ h => by simp at h, by rw [ht, h4, ln], fun _ h => by simp at h⟩ ?_ ?_
  · rintro c it it' ⟨l0, f, s, u, t⟩ hc e ⟨r0, r1, r2, r3, r4, r5⟩
    dsimp only at r0 r1 r2 r3 r4 r5
    have bd := slot_lt (n := k.val) (m := 31) (i := k.val) (show c.val < 31 by omega) le_rfl
    simp only [trees.grower_sums_on_loop.body, e, uncurry_apply_pair, bind_tc_ok, sl_at _ _ (show c.val < roots.val.length by omega), lift]
    refine spec_bind (of_root_spec h64 b c r0 (by omega) f hn (by omega) _ (by simp)) ?_
    rintro ⟨l1, f1⟩ h1
    simp only [uncurry_apply_pair]
    step as ⟨i, e0⟩
    step as ⟨i1, e1⟩
    have : i1.val * k.val = c.val * k.val + k.val := by rw [e1, Nat.succ_mul]
    step as ⟨i2, e2⟩
    simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, alloc.vec.Vec.deref_mut, sec_mut, core.ops.range.Range.Insts.CoreCloneClone.clone,
      core.clone.impls.CloneUsize.clone, liftFun1, bind_tc_ok, uncurry_apply_pair]
    step with alloc.vec.Vec.index_mut_Range_spec u ⟨i, i2⟩ (by scalar_tac) (by show i2.val ≤ u.val.length; omega) as ⟨s2, back, _, l2, hb⟩
    step with alloc.vec.Vec.index_mut_Range_spec t ⟨i, i2⟩ (by scalar_tac) (by show i2.val ≤ t.val.length; omega) as ⟨s3, back', _, l3, hb'⟩
    have l2 : s2.val.length = i2.val - i.val := l2
    have l3 : s3.val.length = i2.val - i.val := l3
    have hh := r0.high
    refine spec_bind (add_leaves_spec h64 h1 (by omega) b2 (by omega) (fun p _ => (ix_lt (by simp) _ p).trans_le (by omega)) f1 hx s.val.slice s2 s3
      k.val hk r1 (by omega) (by omega)) ?_
    rintro ⟨f2, s4, s5, s6⟩ ⟨a1, a2, a3, a4⟩
    dsimp only at a1 a2 a3 a4
    have v1 : (back s5).val = u.val.setSlice! (c.val * k.val) s5.val := by rw [hb, e0]; simp [alloc.vec.Vec.setSlice!]; rfl
    have v2 : (back' s6).val = t.val.setSlice! (c.val * k.val) s6.val := by rw [hb', e0]; simp [alloc.vec.Vec.setSlice!]; rfl
    refine (spec_ok _).2 ⟨_, rfl, h1.toRoom, a1, by rw [v1]; simpa using r2, v1 ▸ r3.next r2 (by omega) a2 fun p hp => (a4 p hp).1.congr ?_,
      by rw [v2]; simpa using r4, v2 ▸ r5.next r4 (by omega) a3 fun p hp => (a4 p hp).2.congr ?_⟩
    · rw [to_slice_val]; exact sum_ix (by simp) _ fun y => residue pre b.val c.val y (node N c.val (bytes roots.val[c.val]!.val) b.val y) p
    · rw [to_slice_val]; exact sum_ix (by simp) _ fun y => (y : ZQ) * residue pre b.val c.val y (node N c.val (bytes roots.val[c.val]!.val) b.val y) p
  · rintro it it' ⟨l0, f, s, u, t⟩ e ⟨r0, r1, r2⟩
    simp only [trees.grower_sums_on_loop.body, e, uncurry_apply_pair, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, ln ▸ r2⟩

omit [Sponges.Laws] in
theorem weigh_loop (k c : Usize) (out w : alloc.vec.Vec zq.Zq) {d δ} (hd : IsZ d δ) (hc : c.val < 31) (hk : k.val ≤ 2 ^ 20) (ho : out.val.length = 31 * k.val)
    (hw : w.val.length = k.val) {g : ℕ → ℕ → ZQ} {A B : ℕ → ZQ} (h0 : Upto out.val k.val c.val g) (hA : ∀ p < k.val, IsZ out.val[c.val * k.val + p]! (A p))
    (hB : ∀ p < k.val, IsZ w.val[p]! (B p)) (e : ∀ p < k.val, δ * A p - B p = g c.val p) :
    trees.holder_sums_on_loop0_loop0 ⟨0#usize, k⟩ k out w c d ⦃ r => r.val.length = 31 * k.val ∧ Upto r.val k.val (c.val + 1) g ⦄ := by
  unfold trees.holder_sums_on_loop0_loop0
  refine index_loop _ (fun j (r : alloc.vec.Vec zq.Zq) => r.val.length = 31 * k.val ∧ Upto r.val k.val c.val g ∧ ∀ p < k.val,
    IsZ r.val[c.val * k.val + p]! (if p < j then g c.val p else A p)) _ _ _ _ (by simp) ⟨ho, h0, by simpa using hA⟩ ?_ ?_
  · rintro p it it' r hp nx ⟨r1, r2, r3⟩
    have bd := slot_lt (n := k.val) (m := 31) (i := p.val + 1) hc hp
    have := big
    simp only [trees.holder_sums_on_loop0_loop0.body, nx, uncurry_apply_pair, bind_tc_ok, sec_deref, sec_mut, vec_at _ _ (show p.val < w.val.length by omega)]
    step as ⟨i, e0⟩
    step as ⟨i1, e1⟩
    rw [vec_atu _ _ (by omega), bind_tc_ok, e1, e0]
    have a := r3 _ hp
    rw [if_neg (by omega)] at a
    step with Arith.Laws.mul hd a as ⟨z1, h1⟩
    step with Arith.Laws.sub h1 (hB _ hp) as ⟨z3, h3⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    rw [vec_mutu _ _ (by omega), bind_tc_ok, uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, by simpa using r1, fun c' hc' q hq => ?_, fun q hq => ?_⟩ <;> rw [alloc.vec.Vec.set_val_eq, get_set _ _ _ _ (by omega), e3, e2]
    · rw [if_neg (by rw [slot_inj hq hp]; omega)]; exact r2 c' hc' q hq
    · by_cases x : q = p.val
      · subst x; rw [if_pos rfl, if_pos (by omega), ← e _ hp]; exact h3
      · rw [if_neg (by omega)]; exact (r3 q hq).congr (if_congr (by omega) rfl rfl)
  · rintro it it' r nx ⟨r1, r2, r3⟩
    simp only [trees.holder_sums_on_loop0_loop0.body, nx, uncurry_apply_pair, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, r1, fun c' hc' q hq => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hc' with lt | rfl
    exacts [r2 c' lt q hq, (r3 q hq).congr (if_pos hq)]

omit [Arith.Laws] [Sponges.Laws] in
theorem weigh_sum {bit : ℕ → ℕ} (hb : ∀ l, bit l ≤ 1) (b d : ℕ) (g : ℕ → ZQ) :
    d * ∑ q ∈ range (2 ^ b), g (ix bit b q) - ∑ q ∈ range (2 ^ b), (ix bit b q : ZQ) * g (ix bit b q) = ∑ y ∈ (range (2 ^ b)).erase d, ((d : ZQ) - y) * g y := by
  rw [sum_ix hb b g, sum_ix hb b fun y => (y : ZQ) * g y, mul_sum, ← sum_sub_distrib, sum_erase _ (by rw [sub_self, zero_mul])]
  exact sum_congr rfl fun q _ => (sub_mul ..).symm
theorem holder_spec (h64 : Glaze.Words64) {n N} (hn : IsNames n N) {x pre} (hx : IsPrefix x pre) (b : Usize) (b2 : 2 ≤ b.val) (b11 : b.val ≤ 11)
    (held : trees.Punctured) (hr : held.digits.val.length = 31) (hd : ∀ c < 31, held.digits.val[c]!.val < 2 ^ b.val)
    (hp : held.paths.val.length = 32 * b.val * 31) (k : Usize) (hk : k.val ≤ 2 ^ 20) : trees.holder_sums n x b held k ⦃ r =>
      r.val.length = 31 * k.val ∧ Upto r.val k.val 31 fun c p => let Δ := held.digits.val[c]!.val
        ∑ y ∈ (range (2 ^ b.val)).erase Δ, ((Δ : ZQ) - y) * residue pre b.val c y (known N c b.val Δ ((bytes held.paths.val).drop (32 * b.val * c)) b.val y) p ⦄ := by
  unfold trees.holder_sums trees.holder_sums_on
  have := big
  step with new_spec h64 b b11 as ⟨lv, room⟩
  step as ⟨four⟩
  step as ⟨i, hi⟩
  step with alloc.vec.from_elem_spec _ _ i (clone4 _) as ⟨v, _, hv⟩
  simp only [zeroize.Zeroizing.new, bind_tc_ok, sec_deref]
  have ln : (alloc.vec.Vec.len held.digits).val = 31 := by simpa using hr
  generalize alloc.vec.Vec.len held.digits = m at ln
  step as ⟨i2, h2⟩
  step with zeros_spec as ⟨u, hu⟩
  step with zeros_spec as ⟨t, ht⟩
  generalize hsz : max 16 (2 ^ b.val) = sz at room
  unfold trees.holder_sums_on_loop0
  refine index_loop _ (fun j (r : trees.Level × lanes.Sponges 4#usize × zeroize.Zeroizing (alloc.vec.Vec W4) × alloc.vec.Vec zq.Zq × alloc.vec.Vec zq.Zq) =>
      Room r.1 sz ∧ r.2.2.1.val.val.length = 10 * k.val ∧ r.2.2.2.2.val.length = k.val ∧ r.2.2.2.1.val.length = 31 * k.val ∧
      Upto r.2.2.2.1.val k.val j fun c p => let Δ := held.digits.val[c]!.val
        ∑ y ∈ (range (2 ^ b.val)).erase Δ, ((Δ : ZQ) - y) * residue pre b.val c y (known N c b.val Δ ((bytes held.paths.val).drop (32 * b.val * c)) b.val y) p)
    _ _ _ _ (by simp) ⟨room, hi ▸ hv, ht, by rw [hu, h2, ln], fun _ h => by simp at h⟩ ?_ ?_
  · rintro c it it' ⟨l0, f, s, u, t⟩ hc e ⟨r0, r1, r4, r2, r3⟩
    dsimp only at r0 r1 r2 r4
    have bd := slot_lt (n := k.val) (m := 31) (i := k.val) (show c.val < 31 by omega) le_rfl
    have bp := slot_lt (n := b.val) (m := 31) (i := b.val) (show c.val < 31 by omega) le_rfl
    simp only [trees.holder_sums_on_loop0.body, e, uncurry_apply_pair, bind_tc_ok, lift]
    refine spec_bind (of_path_spec h64 b c r0 (by omega) f hn (by omega) held (by omega) (hd _ (by omega)) (by rw [hp, mul_comm b.val c.val]; omega)) ?_
    rintro ⟨l1, f1⟩ h1
    simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, alloc.vec.Vec.deref_mut, sec_mut, sec_deref, bind_tc_ok, uncurry_apply_pair,
      vec_at _ _ (show c.val < held.digits.val.length by omega)]
    step as ⟨i, e0⟩
    step as ⟨i1, e1⟩
    have : i1.val * k.val = c.val * k.val + k.val := by rw [e1, Nat.succ_mul]
    step as ⟨i2, e2⟩
    step with alloc.vec.Vec.index_mut_Range_spec u ⟨i, i2⟩ (by scalar_tac) (by show i2.val ≤ u.val.length; omega) as ⟨s2, back, _, l2, hb⟩
    have l2 : s2.val.length = i2.val - i.val := l2
    have hh := r0.high
    refine spec_bind (add_leaves_spec h64 h1 (by omega) b2 (by omega) (fun p _ => (ix_lt (bitOf_le _ _) _ p).trans_le (by omega)) f1 hx s.val.slice s2 t.slice
      k.val hk r1 (by omega) r4) ?_
    rintro ⟨f2, s4, s5, s6⟩ ⟨a1, a2, a3, a4⟩
    dsimp only at a1 a2 a3 a4
    simp only [uncurry_apply_pair]
    step as ⟨d, hdg⟩
    have v1 : (back s5).val = u.val.setSlice! (c.val * k.val) s5.val := by rw [hb, e0]; simp [alloc.vec.Vec.setSlice!]; rfl
    refine spec_bind (weigh_loop k c (back s5) ⟨s6⟩ hdg (by omega) hk (by rw [v1]; simpa using r2) a3 (fun c' hc' p hp => ?_)
      (fun p hp => by rw [v1, List.getElem!_setSlice!_middle _ _ _ _ ⟨by omega, by omega, by omega⟩, Nat.add_sub_cancel_left]; exact (a4 p hp).1)
      (fun p hp => (a4 p hp).2) fun p hp => ?_) fun r hr => (spec_ok _).2 ⟨_, rfl, h1.toRoom, a1, a3, hr⟩
    · have := slot_lt (n := k.val) (i := p + 1) hc' hp
      rw [v1, List.getElem!_setSlice!_prefix _ _ _ _ (by omega)]; exact r3 c' hc' p hp
    · have cast : (UScalar.cast .U64 held.digits.val[c.val]!).val = held.digits.val[c.val]!.val := by simp
      rw [cast]
      exact weigh_sum (bitOf_le _ _) _ _ fun y => residue pre b.val c.val y (known N c.val b.val _ _ b.val y) p
  · rintro it it' ⟨l0, f, s, u, t⟩ e ⟨r0, r1, r4, r2⟩
    simp only [trees.holder_sums_on_loop0.body, e, uncurry_apply_pair, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, ln ▸ r2⟩

theorem drawn_text (h64 : Glaze.Words64) (p P x label) (n : Usize) (h : IsProver p P) (hx : IsPrefix x label) (hn : n.val ≤ 2 ^ 20) :
    columns.Prover.draw p x n ⦃ f => IsFresh f (text.drawn P label n.val) ⦄ := by
  unfold columns.Prover.draw
  obtain ⟨h1, ⟨d1, d2, d3⟩, ⟨t1, t2⟩, -⟩ := h
  have lr : p.roots.val.length = 32 * 31 := by rw [← t2, ← t1, bytes_length]
  step with alloc.vec.from_elem_spec (core.clone.CloneArray 32#usize core.clone.CloneU8) _ params.COLUMNS (array_clone _) as ⟨v, _, hv⟩
  simp only [zeroize.Zeroizing.new, bind_tc_ok]
  refine spec_bind (Pₘ := fun (r : columns.Prover × zeroize.Zeroizing (alloc.vec.Vec (Std.Array U8 32#usize))) => r.1 = p ∧ r.2.val.val.length = 31 ∧
    ∀ c < 31, bytes r.2.val.val[c]!.val = (P.roots.drop (32 * c)).take 32) ?_ ?_
  · unfold columns.Prover.draw_loop
    refine index_loop _ (fun j (r : zeroize.Zeroizing (alloc.vec.Vec (Std.Array U8 32#usize))) => r.val.val.length = 31 ∧
      ∀ c < j, bytes r.val.val[c]!.val = (P.roots.drop (32 * c)).take 32) _ _ _ _ (by simp) ⟨by simpa using hv, by simp⟩ ?_ ?_
    · rintro c it it' r hc e ⟨r1, r2⟩
      rw [columns_val] at hc
      have := big
      simp only [columns.Prover.draw_loop.body, e, uncurry_apply_pair, bind_tc_ok, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
        vec_mut _ _ (show c.val < r.val.val.length by omega), Array.to_slice_mut, sec_deref]
      step as ⟨i, e0⟩
      step as ⟨i1, e1⟩
      step as ⟨i2, e2⟩
      step with alloc.vec.Vec.index_Range_spec p.roots ⟨i, i2⟩ (by scalar_tac) (by show i2.val ≤ p.roots.val.length; omega) as ⟨s, s1, s2⟩
      have s2 : s.val.length = 32 := by have : s.val.length = i2.val - i.val := s2; omega
      step as ⟨s', e'⟩
      refine ⟨_, rfl, by simpa using r1, fun c' hc' => ?_⟩
      rw [alloc.vec.Vec.set_val_eq, get_set _ _ _ _ (by omega)]
      split
      · subst c'
        rw [e', Array.from_slice, dif_pos (show s.val.length = (32#usize).val from s2), Array.from_val, s1, ← t1, List.slice, bytes_take, bytes_drop, e0,
          show i2.val - 32 * c.val = 32 by omega]
      · exact r2 c' (by omega)
    · rintro it it' r e ⟨r1, r2⟩
      simp only [columns.Prover.draw_loop.body, e, uncurry_apply_pair, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, rfl, r1, columns_val ▸ r2⟩
  rintro ⟨p', r⟩ ⟨e, r1, r2⟩
  dsimp only at e r1 r2
  subst p'
  simp only [uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  refine spec_bind (grower_spec h64 h1 hx _ (by omega) (by omega) _ (by simpa using r1) n hn) ?_
  rintro s ⟨a1, a2, a3, a4⟩
  simp (disch := decide) only [arr_mut, sec_new, bind_tc_ok, uncurry_apply_pair, core.mem.replace]
  have e : (s.set 0#usize (alloc.vec.Vec.new zq.Zq)).val[(1#usize).val]! = s.val[1]! := by
    rw [Array.set_val_eq, get_set _ _ _ _ (by simp)]; rfl
  rw [e]
  refine (spec_ok _).2 ⟨(a2.table a1).congr ?_, (a4.table a3).congr ?_⟩ <;>
    exact List.map_congr_left fun q _ => funext fun c => by simp only [deref_val, r2 c c.2, d1]

theorem keyed_text (h64 : Glaze.Words64) (v V x label) (n : Usize) (h : IsVerifier v V) (hx : IsPrefix x label) (hn : n.val ≤ 2 ^ 20) :
    columns.Verifier.draw v x n ⦃ k => IsTable k.keys (text.keyed V label n.val) ⦄ := by
  unfold columns.Verifier.draw
  obtain ⟨h1, ⟨d1, d2, d3⟩, ⟨t1, t2, t3⟩, ⟨p1, p2⟩, -⟩ := h
  have lr : v.held.digits.val.length = 31 := by rw [← t2, ← t1, nats_length]
  have at' (c : ℕ) (hc : c < 31) : v.held.digits.val[c]!.val = V.digits[c]! := by
    rw [← t1, getElem!_pos v.held.digits.val c (by omega), getElem!_pos (nats _) c (by simp; omega)]; simp [nats]
  refine spec_bind (holder_spec h64 h1 hx _ (by omega) (by omega) v.held lr
    (fun c hc => by rw [at' c hc, d1, getElem!_pos _ c (by omega)]; exact t3 _ (List.getElem_mem _)) (by rw [d1, ← p2, ← p1, bytes_length]) n hn) ?_
  rintro s ⟨a1, a2⟩
  refine (spec_ok _).2 ((a2.table a1).congr ?_)
  exact List.map_congr_left fun q _ => funext fun c => by simp only [at' c c.2, p1, d1]

omit [Arith.Laws] [Sponges.Laws] in
theorem expands : Sums := fun h64 _ _ =>
  ⟨fun p P x l n h hx hn => spec_mono (drawn_text h64 p P x l n h hx hn) fun _ r => ⟨r, by simp [text], by simp [text]⟩,
    fun v V x l n h hx hn => spec_mono (keyed_text h64 v V x l n h hx hn) fun _ r => ⟨r, by simp [text]⟩⟩
end Refine.GlazeLasting.Trees
