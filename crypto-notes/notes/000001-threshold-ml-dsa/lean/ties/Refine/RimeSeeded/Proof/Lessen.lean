import Refine.RimeSeeded.Abs
import Refine.Rime.Proof.Arith
import Refine.Rime.Proof.Keycheck
import Refine.Rime.Proof.Lessen
/-! # estimate.rs: the weighted sum of the estimates leaves the share -/
namespace Rime.Tie.Seeded
attribute [local instance] flagsForm
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust rime

abbrev Acc := Array I64 256#usize
def ac (a : Acc) (k : ℕ) : ℤ := (a.val[k]!).val
/-- Coefficient k of polynomial l, among the five of the first part and then the six of the second. -/
def whole (x : arith.Pair) (l k : ℕ) : ℤ := if l < 5 then co1 x.one.val[l]! k else co1 x.two.val[l - 5]! k
theorem whole_le {x : arith.Pair} {y : Pair} {b : ℕ} (h : IsPair b x y) {l k : ℕ} (hl : l < 11) (hk : k < 256) : |whole x l k| ≤ b := by
  unfold whole
  split
  · have := h.2.2.1 _ (get_mem (by rw [h.1.1]; omega : l < _)) k hk; rw [abs_le]; omega
  · have := h.2.2.2 _ (get_mem (by rw [h.1.2]; omega : l - 5 < _)) k hk; rw [abs_le]; omega
theorem add_wide (w : I64) (p : Poly) (acc : Acc) (h : ∀ k < 256, |w.val * co1 p k| < 2 ^ 62 ∧ |ac acc k| < 2 ^ 62) :
    estimate.add_poly w p acc ⦃ r => ∀ k < 256, ac r k = ac acc k + w.val * co1 p k ⦄ := by
  unfold estimate.add_poly estimate.add_poly_loop
  refine spec_mono (fill_loop _ (fun k (u : I64) => u.val = ac acc k + w.val * co1 p k) _ _ _ (by simp) (by simp) ?_ ?_)
    fun r hr k hk => hr.1 k (Nat.zero_le _) hk
  · intro i it it' a _ hi e _ h2
    have b := h i hi
    rw [abs_lt, abs_lt] at b
    unfold estimate.add_poly_loop.body
    simp only [e, bind_tc_ok, lift]
    refine spec_bind (array_index p i (by simpa using hi)) fun y hy => ?_
    have hc : (IScalar.cast .I64 y).val = co1 p i := by rw [Kern.cast_32_64, hy]; rfl
    generalize IScalar.cast .I64 y = y' at hc
    refine spec_bind (Key.mul64 (by rw [hc]; omega)) fun m hm => spec_bind (array_index a i (by simpa using hi)) fun z hz => ?_
    have ez : z.val = ac acc i := by rw [hz, h2 _ (.inr le_rfl)]; rfl
    refine spec_bind (Key.add64 (by rw [ez, hm, hc]; omega)) fun t ht => ?_
    step as ⟨r, hr⟩
    exact ⟨t, by rw [ht, ez, hm, hc], by rw [hr]⟩
  · intro it it' x e
    unfold estimate.add_poly_loop.body
    simp [e]
theorem lessen_wide (acc : Acc) (p : Poly) (h : ∀ k < 256, |ac acc k| ≤ 2 ^ 46 ∧ |co1 p k| ≤ 2 ^ 29) :
    estimate.lessen_poly acc p ⦃ r => ∀ k < 256, co1 r k = co1 p k - ac acc k / 2 ^ 16 ⦄ := by
  unfold estimate.lessen_poly estimate.lessen_poly_loop
  refine spec_mono (fill_loop _ (fun k (u : I32) => u.val = co1 p k - ac acc k / 2 ^ 16) _ _ _ (by simp) (by simp) ?_ ?_)
    fun r hr k hk => hr.1 k (Nat.zero_le _) hk
  · intro i it it' a _ hi e _ h2
    have b := h i hi
    rw [abs_le, abs_le] at b
    unfold estimate.lessen_poly_loop.body
    simp only [e, bind_tc_ok, lift]
    refine spec_bind (array_index acc i (by simpa using hi)) fun y hy => spec_bind (Key.shr_val y _ 16 rfl (by decide)) fun c hc => ?_
    have ey : y.val = ac acc i := by rw [hy]; rfl
    have hc' : (IScalar.cast .I32 c).val = ac acc i / 2 ^ 16 := by rw [Kern.cast_64_32 c (by omega), hc, ey]
    generalize IScalar.cast .I32 c = c' at hc'
    refine spec_bind (array_index a i (by simpa using hi)) fun z hz => ?_
    have ez : z.val = co1 p i := by rw [hz, h2 _ (.inr le_rfl)]; rfl
    refine spec_bind (I32.sub_spec (by scalar_tac) (by scalar_tac)) fun t ht => ?_
    step as ⟨r, hr⟩
    exact ⟨t, by rw [ht, ez, hc'], by rw [hr]⟩
  · intro it it' x e
    unfold estimate.lessen_poly_loop.body
    simp [e]
theorem vec_put {T : Type} [Inhabited T] (v : alloc.vec.Vec T) (i : Usize) (hi : i.val < v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) v i
      ⦃ r => r.1 = v.val[i.val]! ∧ ∀ y, (r.2 y).val = v.val.set i.val y ⦄ := by
  step as ⟨y, h1, h2⟩
  exact ⟨by rw [h1, getElem!_pos], fun z => by simp [h2]⟩

variable {row : params.Row} (hl : Is65 row.level)
include hl
/-- One estimate joins the sum. -/
theorem add_estimate (acc : alloc.vec.Vec Acc) (ha : acc.val.length = 11) (w : I64) (est : arith.Pair) (hs : Sized est)
    (h : ∀ l < 11, ∀ k < 256, |w.val * whole est l k| < 2 ^ 62 ∧ |ac acc.val[l]! k| < 2 ^ 62) :
    (do let (acc1, e) ← estimate.lessen_loop0_loop0 ⟨0#usize, row.level.l⟩ acc w est
        estimate.lessen_loop0_loop1 row ⟨0#usize, row.level.k⟩ acc1 w e) ⦃ r => r.val.length = 11 ∧
      ∀ l < 11, ∀ k < 256, ac r.val[l]! k = ac acc.val[l]! k + w.val * whole est l k ⦄ := by
  have k6 := hl.k; have l5 := hl.l'; have s1 := hs.1; have s2 := hs.2
  unfold estimate.lessen_loop0_loop0 estimate.lessen_loop0_loop1
  let I (m : ℕ) (x : alloc.vec.Vec Acc) : Prop := x.val.length = 11 ∧
    ∀ l < 11, ∀ k < 256, ac x.val[l]! k = ac acc.val[l]! k + if l < m then w.val * whole est l k else 0
  have put (m : Usize) (hm : m.val < 11) (x : alloc.vec.Vec Acc) (hx : I m x) (p : Poly) (hp : ∀ k, co1 p k = whole est m k)
      {β : Type} (f : alloc.vec.Vec Acc → β) (Q : β → Prop) (hQ : ∀ y, I (m + 1) y → Q (f y)) :
      (do let (a1, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Acc) x m
          let a2 ← estimate.add_poly w p a1
          ok (f (back a2))) ⦃ Q ⦄ := by
    refine spec_bind (vec_put x m (by rw [hx.1]; exact hm)) ?_
    rintro ⟨a1, back⟩ ⟨h1, h2⟩
    have e1 (k) (hk : k < 256) : ac a1 k = ac acc.val[m.val]! k := by
      have := hx.2 m hm k hk; rwa [if_neg (lt_irrefl _), add_zero, ← show a1 = _ from h1] at this
    refine spec_bind (add_wide w p a1 fun k hk => by rw [hp, e1 k hk]; exact h m hm k hk) fun a2 h3 => (spec_ok _).2 (hQ _ ⟨?_, fun l hl' k hk => ?_⟩)
    · rw [show (back a2).val = _ from h2 a2, List.length_set, hx.1]
    · rw [show (back a2).val = _ from h2 a2, get_set _ _ _ _ (by rw [hx.1]; exact hm)]
      split_ifs with c c' c'
      · rw [h3 k hk, e1 k hk, hp, c]
      · omega
      · rw [hx.2 l hl' k hk, if_pos (by omega)]
      · rw [hx.2 l hl' k hk, if_neg (by omega)]
  refine spec_bind (index_loop _ I (fun y => I 5 y.1 ∧ y.2 = est) _ _ _ (by simp) ⟨ha, fun l _ k _ => by simp⟩ ?_ ?_) ?_
  · intro i it it' x hi e hx
    unfold estimate.lessen_loop0_loop0.body
    simp only [e, bind_tc_ok]
    refine spec_bind (vec_index _ i (by omega)) fun p hp => ?_
    exact put i (by omega) x hx p (fun k => by rw [hp, whole, if_pos (by omega)]) (fun y => cont (it', y)) _ fun y hy => ⟨y, rfl, hy⟩
  · intro it it' x e hx
    unfold estimate.lessen_loop0_loop0.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, l5 ▸ hx, rfl⟩
  rintro ⟨x, est'⟩ ⟨hx, he⟩
  obtain rfl : est = est' := he.symm
  refine index_loop _ (fun m => I (5 + m)) _ _ _ _ (by simp) hx ?_ ?_
  · intro i it it' x hi e hx
    unfold estimate.lessen_loop0_loop1.body
    simp only [e, bind_tc_ok]
    refine spec_bind (vec_index _ i (by omega)) fun p hp => spec_bind (Usize.add_spec (by scalar_tac)) fun j hj => ?_
    have ej : j.val = 5 + i.val := by omega
    exact put j (by omega) x (ej ▸ hx) p (fun k => by rw [hp, whole, if_neg (by omega), ej, Nat.add_sub_cancel_left])
      (fun y => cont (it', y)) _ fun y hy => ⟨y, rfl, by rwa [ej] at hy⟩
  · intro it it' x e hx
    unfold estimate.lessen_loop0_loop1.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hx.1, fun l h1 k h2 => by rw [hx.2 l h1 k h2, if_pos (by omega)]⟩
/-- The weight wt j is that of the estimate with party j. -/
def Weighs (row : params.Row) (i s : U16) (wt : U16 → ℤ) (j : U16) : Prop := ∃ b, sets.has s j = ok b ∧
  2 + b.toNat + 3 * (decide (j = i)).toNat < 7 ∧ (row.estimate.val[2 + b.toNat + 3 * (decide (j = i)).toNat]!).val = wt j ∧ |wt j| ≤ 2 ^ 20
theorem lessen_spec (a : share.Share) (s : U16) (wt : U16 → ℤ) (hn : a.estimates.val.length ≤ 16)
    (hw : ∀ e ∈ a.estimates.val, Weighs row a.i s wt e.1 ∧ ∃ y, IsPair (2 ^ 17) e.2 y) (x : arith.Pair) {N : Pair} (hx : IsPair (2 ^ 21) x N) :
    estimate.lessen row a s x ⦃ r => Sized r ∧ ∀ l < 11, ∀ k < 256,
      whole r l k = whole x l k - (a.estimates.val.map fun e => wt e.1 * whole e.2 l k).sum / 2 ^ 16 ⦄ := by
  have k6 := hl.k; have l5 := hl.l'; have s1 := hx.1.1; have s2 := hx.1.2
  unfold estimate.lessen
  step as ⟨n, hn'⟩
  obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneI64 (Array.repeat 256#usize 0#i64) fun _ _ => rfl)
  refine spec_bind (alloc.vec.from_elem_spec _ _ n e) fun v hv => ?_
  have z : ∀ j < 11, ∀ k < 256, ac v.val[j]! k = 0 := fun j hj k hk => by
    rw [ac, hv.1, getElem!_pos (List.replicate ..) j (by simp; omega), List.getElem_replicate,
      Array.repeat_val, List.getElem!_eq_getElem?_getD, List.getElem?_replicate, if_pos (by simpa using hk)]; rfl
  have hlen : v.val.length = 11 := by rw [hv.1, List.length_replicate]; omega
  simp only [wipe.Wiped.new, bind_tc_ok]
  unfold estimate.lessen_loop0 estimate.lessen_loop1 estimate.lessen_loop2
  let S (m l k : ℕ) : ℤ := ((a.estimates.val.take m).map fun e => wt e.1 * whole e.2 l k).sum
  let I (m : ℕ) (y : alloc.vec.Vec Acc) : Prop := y.val.length = 11 ∧ ∀ l < 11, ∀ k < 256, ac y.val[l]! k = S m l k ∧ |S m l k| ≤ m * 2 ^ 37
  refine spec_bind (index_loop _ I (I a.estimates.val.length) _ _ _ (by simp) ⟨hlen, fun l h1 k h2 => ⟨z l h1 k h2, by simp [S]⟩⟩ ?_ ?_) ?_
  · intro i it it' y hi e hy
    have hi : i.val < a.estimates.val.length := by simpa using hi
    obtain ⟨⟨j, est⟩, ex, hj⟩ := spec_imp_exists (alloc.vec.Vec.index_usize_spec a.estimates i hi)
    obtain ⟨⟨b, hb, b1, b2, b3⟩, Y, hY⟩ := hw (j, est) (hj ▸ List.getElem_mem hi)
    have prod (l) (h1 : l < 11) (k) (h2 : k < 256) : |wt j * whole est l k| ≤ 2 ^ 37 := by
      rw [abs_mul]; exact (mul_le_mul b3 (whole_le hY h1 h2) (abs_nonneg _) (by norm_num)).trans (by norm_num)
    unfold estimate.lessen_loop0.body
    simp only [e, bind_tc_ok, alloc.vec.Vec.index_slice_index, ex, ct.open, hb, lift, uncurry_apply_pair]
    have f1 : (core.convert.num.FromUsizeBool.from b).val = b.toNat := by cases b <;> rfl
    have f2 : (core.convert.num.FromUsizeBool.from (decide (j = a.i))).val = (decide (j = a.i)).toNat := by cases decide (j = a.i) <;> rfl
    dsimp only at b1 b2 b3
    refine spec_bind (Usize.add_spec (by scalar_tac)) fun t1 h1 => spec_bind (Usize.mul_spec (by scalar_tac)) fun t2 h2 =>
      spec_bind (Usize.add_spec (by scalar_tac)) fun t3 h3 => ?_
    have e3 : t3.val = 2 + b.toNat + 3 * (decide (j = a.i)).toNat := by scalar_tac
    refine spec_bind (array_index _ t3 (by simp; omega)) fun w hw' => ?_
    have ew : w.val = wt j := by rw [hw', e3, b2]
    have := add_estimate hl y hy.1 w est hY.1 fun l h1 k h2 => by
      have p := prod l h1 k h2; have q := (hy.2 l h1 k h2).2
      rw [ew, (hy.2 l h1 k h2).1]; constructor <;> omega
    obtain ⟨r, er, hr⟩ := spec_imp_exists this
    have er' := congrArg (· >>= fun z => ok (cont (it', z) : ControlFlow (Span × alloc.vec.Vec Acc) (alloc.vec.Vec Acc))) er
    simp only [LawfulMonad.bind_assoc, bind_tc_ok] at er'
    refine Eq.mpr (congrArg (fun x => x ⦃ _ ⦄) er') ((spec_ok _).2 ⟨r, rfl, hr.1, fun l h1 k h2 => ?_⟩)
    have eS : S (i.val + 1) l k = S i.val l k + wt j * whole est l k := by
      simp only [S, List.take_succ_eq_append_getElem hi, List.map_append, List.sum_append, ← hj]; simp
    have p := prod l h1 k h2; have q := (hy.2 l h1 k h2).2
    refine ⟨by rw [hr.2 l h1 k h2, (hy.2 l h1 k h2).1, ew, eS], ?_⟩
    rw [eS, abs_le] at *; push_cast; omega
  · intro it it' y e hy
    unfold estimate.lessen_loop0.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using hy⟩
  rintro acc ⟨ha, hS⟩
  simp only [S, List.take_length] at hS
  obtain ⟨T, hT⟩ : ∃ T : ℕ → ℕ → ℤ, ∀ l k, (a.estimates.val.map fun e => wt e.1 * whole e.2 l k).sum = T l k := ⟨_, fun _ _ => rfl⟩
  simp only [hT] at hS ⊢
  replace hS : ∀ l < 11, ∀ k < 256, ac acc.val[l]! k = T l k ∧ |T l k| ≤ 2 ^ 46 := fun l h1 k h2 =>
    ⟨(hS l h1 k h2).1, (hS l h1 k h2).2.trans (by omega)⟩
  let J (m : ℕ) (y : arith.Pair × alloc.vec.Vec Acc) : Prop := y.2 = acc ∧ Sized y.1 ∧
    ∀ l < 11, ∀ k < 256, whole y.1 l k = whole x l k - if l < m then T l k / 2 ^ 16 else 0
  have near (m) (hm : m < 11) (y : arith.Pair) (hy : J m (y, acc)) (k) (hk : k < 256) : |ac acc.val[m]! k| ≤ 2 ^ 46 ∧ |whole y m k| ≤ 2 ^ 29 := by
    rw [(hS m hm k hk).1, hy.2.2 m hm k hk, if_neg (lt_irrefl _), sub_zero]
    exact ⟨(hS m hm k hk).2, (whole_le hx hm hk).trans (by norm_num)⟩
  refine spec_bind (index_loop _ J (J 5) _ _ _ (by simp) ⟨rfl, hx.1, fun l _ k _ => by simp⟩ ?_ ?_) ?_
  · rintro i it it' ⟨y, acc'⟩ hi e hy
    obtain rfl : acc = acc' := hy.1.symm
    have y1 : y.one.val.length = 5 := hy.2.1.1
    unfold estimate.lessen_loop1.body
    simp only [e, bind_tc_ok]
    refine spec_bind (vec_index _ i (by omega)) fun w hw => spec_bind (vec_put y.one i (by omega)) ?_
    rintro ⟨p, back⟩ ⟨h1, h2⟩
    have ep (k) : co1 p k = whole y i k := by rw [show p = _ from h1, whole, if_pos (by omega)]
    refine spec_bind (lessen_wide w p fun k hk => by rw [hw, ep]; exact near i (by omega) y hy k hk) fun p' hp =>
      (spec_ok _).2 ⟨_, rfl, rfl, ⟨by rw [show (back p').val = _ from h2 p', List.length_set, y1], hy.2.1.2⟩, fun l hl' k hk => ?_⟩
    have old := hy.2.2 l hl' k hk
    by_cases c : l = i.val
    · subst c
      rw [if_neg (lt_irrefl _), sub_zero] at old
      rw [if_pos (by omega), ← old, ← ep, ← (hS _ hl' k hk).1, ← hw, ← hp k hk, whole, if_pos (by omega)]
      dsimp only
      rw [show (back p').val = _ from h2 p', get_set _ _ _ _ (by omega), if_pos rfl]
    · unfold whole at old ⊢
      dsimp only at old ⊢
      rw [show (back p').val = _ from h2 p', get_set _ _ _ _ (by omega)]
      split_ifs at old ⊢ <;> first | exact old | omega
  · rintro it it' ⟨y, _⟩ e hy
    unfold estimate.lessen_loop1.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, l5 ▸ hy⟩
  rintro ⟨y0, acc'⟩ hy0
  obtain rfl : acc = acc' := hy0.1.symm
  refine index_loop _ (fun m => J (5 + m)) _ _ _ _ (by simp) hy0 ?_ ?_
  · rintro i it it' ⟨y, acc'⟩ hi e hy
    obtain rfl : acc = acc' := hy.1.symm
    have y2 : y.two.val.length = 6 := hy.2.1.2
    unfold estimate.lessen_loop2.body
    simp only [e, bind_tc_ok]
    refine spec_bind (Usize.add_spec (by scalar_tac)) fun j hj => ?_
    have ej : j.val = 5 + i.val := by omega
    refine spec_bind (vec_index _ j (by omega)) fun w hw => spec_bind (vec_put y.two i (by omega)) ?_
    rintro ⟨p, back⟩ ⟨h1, h2⟩
    have ep (k) : co1 p k = whole y (5 + i) k := by rw [show p = _ from h1, whole, if_neg (by omega), Nat.add_sub_cancel_left]
    refine spec_bind (lessen_wide w p fun k hk => by rw [hw, ep, ej]; exact near _ (by omega) y hy k hk) fun p' hp =>
      (spec_ok _).2 ⟨_, rfl, rfl, ⟨hy.2.1.1, by rw [show (back p').val = _ from h2 p', List.length_set, y2]⟩, fun l hl' k hk => ?_⟩
    have old := hy.2.2 l hl' k hk
    by_cases c : l = 5 + i.val
    · subst c
      rw [if_neg (lt_irrefl _), sub_zero] at old
      rw [if_pos (by omega), ← old, ← ep, ← (hS _ hl' k hk).1, ← ej, ← hw, ← hp k hk, whole, if_neg (by omega)]
      dsimp only
      rw [show (back p').val = _ from h2 p', get_set _ _ _ _ (by omega), if_pos (by omega)]
    · unfold whole at old ⊢
      dsimp only at old ⊢
      rw [show (back p').val = _ from h2 p', get_set _ _ _ _ (by omega)]
      split_ifs at old ⊢ <;> first | exact old | omega
  · rintro it it' ⟨y, _⟩ e hy
    unfold estimate.lessen_loop2.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hy.2.1, fun l h1 k h2 => by rw [hy.2.2 l h1 k h2, if_pos (by omega)]⟩
end Rime.Tie.Seeded
