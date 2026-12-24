import Refine.PingoHelped.Statement.DealtProofs
import Refine.PingoHelped.Proof.Dealt.Prime
import Refine.Glaze.Proof.Draw.Stream
/-! # Single steps in both prime fields, and lists of values -/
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
theorem forall_get {α β : Type} [Inhabited β] {R : α → β → Prop} {l : List α} {v : List β} (h : List.Forall₂ R l v) (i : ℕ) (hi : i < l.length) :
    R l[i] v[i]! := by
  rw [getElem!_pos v i (h.length_eq ▸ hi)]; exact List.forall₂_iff_get.1 h |>.2 i hi _
theorem forall_snoc {α β : Type} {R : α → β → Prop} {l : List α} {v : List β} {a b} (h : List.Forall₂ R l v) (hr : R a b) :
    List.Forall₂ R (l ++ [a]) (v ++ [b]) := List.rel_append h (.cons hr .nil)
theorem slice_get {α β : Type} [Inhabited β] {R : α → β → Prop} {x : Slice α} {v : List β} (h : List.Forall₂ R x.val v) (i : Usize) (k : ℕ)
    (e : i.val = k) (hk : k < v.length) : Slice.index_usize x i ⦃ r => R r v[k]! ⦄ := by
  subst e
  have := h.length_eq
  step as ⟨r, hr⟩
  rw [hr]; exact forall_get h _ _
theorem vec_get {α β : Type} [Inhabited β] {R : α → β → Prop} {x : alloc.vec.Vec α} {v : List β} (h : List.Forall₂ R x.val v) (i : Usize) (k : ℕ)
    (e : i.val = k) (hk : k < v.length) : alloc.vec.Vec.index_usize x i ⦃ r => R r v[k]! ⦄ := by
  subst e
  have := h.length_eq
  step as ⟨r, hr⟩
  rw [hr]; exact forall_get h _ _
theorem arr_get {α : Type} [Inhabited α] {N : Usize} (a : Std.Array α N) (i : Usize) (h : i.val < N.val) : Std.Array.index_usize a i ⦃ x => x = a.val[i.val]! ⦄ := by
  step as ⟨x, hx⟩
  rw [hx, getElem!_pos]
theorem vec_push {α β : Type} {R : α → β → Prop} {x : alloc.vec.Vec α} {v : List β} {a b} (h : List.Forall₂ R x.val v) (hr : R a b)
    (hl : v.length < 2 ^ 31) : alloc.vec.Vec.push x a ⦃ r => List.Forall₂ R r.val (v ++ [b]) ⦄ := by
  have := h.length_eq; have := @usize_big
  step as ⟨r, e⟩
  rw [e]; exact forall_snoc h hr
theorem fzero : IsFp fp.Fp.ZERO 0 := by unfold fp.Fp.ZERO; exact ⟨by simp [p], by simp [fpOf]⟩
theorem fone : IsFp fp.Fp.ONE 1 := by unfold fp.Fp.ONE; exact ⟨by simp [p], by simp [fpOf]⟩
theorem kzero : IsK fp.Ext.ZERO 0 := ⟨[0, 0, 0], by
  unfold fp.Ext.ZERO
  show List.Forall₂ _ [_, _, _] _
  exact .cons fzero (.cons fzero (.cons fzero .nil)), by simp [kAt, ofK]⟩
theorem IsFp.eq {a x y} (h : IsFp a x) (e : x = y) : IsFp a y := e ▸ h
theorem IsK.eq {a x y} (h : IsK a x) (e : x = y) : IsK a y := e ▸ h
theorem fvalue {a x} (h : IsFp a x) : fp.Fp.value a ⦃ r => r.val < 2 ^ 80 ∧ (r.val : Fp) = x ⦄ :=
  (spec_ok _).2 ⟨h.1.trans (by norm_num [p]), h.2⟩

variable (hw : Words64) {a b : fp.Fp} {x y : Fp} {c d : fp.Ext} {u v : K}
include hw
theorem fadd (ha : IsFp a x) (hb : IsFp b y) : fp.Fp.Insts.CoreOpsArithAddFpFp.add a b ⦃ r => IsFp r (x + y) ⦄ := ((residue_calls hw).1 a b x y ha hb).1
theorem fsub (ha : IsFp a x) (hb : IsFp b y) : fp.Fp.Insts.CoreOpsArithSubFpFp.sub a b ⦃ r => IsFp r (x - y) ⦄ := ((residue_calls hw).1 a b x y ha hb).2.1
theorem fmul (ha : IsFp a x) (hb : IsFp b y) : fp.Fp.Insts.CoreOpsArithMulFpFp.mul a b ⦃ r => IsFp r (x * y) ⦄ := ((residue_calls hw).1 a b x y ha hb).2.2.1
theorem fneg (ha : IsFp a x) : fp.Fp.Insts.CoreOpsArithNegFp.neg a ⦃ r => IsFp r (-x) ⦄ := ((residue_calls hw).1 a a x x ha ha).2.2.2.1
theorem fsmall (n : U64) (k : ℤ) (e : (n.val : ℤ) = k) : fp.Fp.small n ⦃ r => IsFp r (k : Fp) ⦄ :=
  spec_mono ((residue_calls hw).2.1 n) fun _ h => IsFp.eq h (by rw [← e]; simp)
theorem fsigned (n : I128) (k : ℤ) (e : n.val = k) (h : |k| < 2 ^ 120) : fp.Fp.signed n ⦃ r => IsFp r (k : Fp) ⦄ :=
  e ▸ (residue_calls hw).2.2.1 n (e ▸ h)
theorem kadd (hc : IsK c u) (hd : IsK d v) : fp.Ext.Insts.CoreOpsArithAddExtExt.add c d ⦃ r => IsK r (u + v) ⦄ := ((elements hw).1 c d u v hc hd).1
theorem ksub (hc : IsK c u) (hd : IsK d v) : fp.Ext.Insts.CoreOpsArithSubExtExt.sub c d ⦃ r => IsK r (u - v) ⦄ := ((elements hw).1 c d u v hc hd).2.1
theorem kneg (hc : IsK c u) : fp.Ext.Insts.CoreOpsArithNegExt.neg c ⦃ r => IsK r (-u) ⦄ := ((elements hw).1 c c u u hc hc).2.2.2.1
theorem kscale (hc : IsK c u) (ha : IsFp a x) : fp.Ext.scale c a ⦃ r => IsK r (u * of _ x) ⦄ := ((elements hw).1 c c u u hc hc).2.2.2.2.1 a x ha
theorem kof (ha : IsFp a x) : fp.Ext.of a ⦃ r => IsK r (of _ x) ⦄ := (elements hw).2.1 a x ha
theorem kat {s : Slice fp.Fp} {w} (h : AreFp s.val w) (i : Usize) (k : ℕ) (e : i.val = k) (hk : k + 2 < w.length) : fp.Ext.at s i ⦃ r => IsK r (kAt w k) ⦄ :=
  e ▸ (elements hw).2.2.1 s w i h (by have := h.length_eq; simp only [Slice.length]; omega)
theorem kdraw {s f i} (h : Gives s f i) : Runs (fp.Ext.draw s) (drawK f i) (Drew IsK f) := (elements hw).2.2.2.2 s f i h

/-! ## Claims before their last place -/

omit hw in
/-- c holds these places and Z. -/
def Has (c : fold.Claim) (places : List (Fp × K)) (z : K) : Prop :=
  AreK c.x.val (places.map (of _ ·.1)) ∧ AreK c.y.val (places.map (·.2)) ∧ IsK c.z z
variable {e : fold.Claim} {places : List (Fp × K)} {z : K}
omit hw in
theorem Has.eq {q z'} (h : Has e places z) (e1 : places = q) (e2 : z = z') : Has e q z' := e1 ▸ e2 ▸ h
theorem new_spec (n : Usize) (hn : n.val < 32) : fold.Claim.new n ⦃ r => Has r [] 0 ⦄ := by
  have w : System.Platform.numBits = 64 := hw
  unfold fold.Claim.new
  step as ⟨i, _⟩
  step as ⟨j, _⟩
  exact ⟨.nil, .nil, kzero⟩
theorem push_spec (h : Has e places z) (ha : IsFp a x) (hc : IsK c u) (hl : places.length < 2 ^ 31) :
    fold.Claim.push e a c ⦃ r => Has r (places ++ [(x, u)]) z ⦄ := by
  unfold fold.Claim.push
  step with kof hw ha as ⟨t, ht⟩
  step with vec_push h.1 ht (by simpa using hl) as ⟨v1, h1⟩
  step with vec_push h.2.1 hc (by simpa using hl) as ⟨v2, h2⟩
  exact ⟨by simpa [AreK] using h1, by simpa [AreK] using h2, h.2.2⟩
omit hw in
theorem close_spec (h : Has e places z) (hc : IsK c u) (hl : places.length < 2 ^ 31) :
    fold.Claim.close e c ⦃ r => IsClaim r (.on places u z) ⦄ := by
  unfold fold.Claim.close
  step with vec_push h.1 hc (by simpa using hl) as ⟨v1, h1⟩
  step with vec_push h.2.1 kzero (by simpa using hl) as ⟨v2, h2⟩
  exact ⟨h1, h2, h.2.2⟩
theorem bit_spec (h : Has e places z) (hc : IsK c u) (ha : IsFp a x) (hl : places.length < 2 ^ 31) :
    relation.bit c a e ⦃ r => Has r (places ++ [(x, u * of _ x)]) (z + u * of _ x) ⦄ := by
  unfold relation.bit
  step with kscale hw hc ha as ⟨t, ht⟩
  step with push_spec hw h ha ht hl as ⟨c1, h1⟩
  step with kadd hw h1.2.2 ht as ⟨t1, h2⟩
  exact ⟨h1.1, h1.2.1, h2⟩
theorem less_spec {y : Claim} (h : IsClaim e y) {b : Slice fp.Ext} {g : Slice fp.Fp} {γ w} (hb : AreK b.val γ) (hg : AreFp g.val w)
    (hl : w.length ≤ γ.length) : relation.less e b g ⦃ r => IsClaim r (y.less γ w) ⦄ := by
  unfold relation.less relation.less_loop
  have lg := hg.length_eq
  refine index_loop _ (fun k (r : fold.Claim) => IsClaim r (y.less γ (w.take k))) _ _ _ _ (by simp) (by simpa [Claim.less] using h) ?_ ?_
  · intro i it it' r hi en hr
    have hi : i.val < w.length := by simpa [lg] using hi
    simp only [relation.less_loop.body, en, bind_tc_ok, uncurry_apply_pair]
    step with slice_get hb i _ rfl (by omega) as ⟨t, ht⟩
    step with slice_get hg i _ rfl hi as ⟨f, hf⟩
    step with kscale hw ht hf as ⟨t1, h1⟩
    step with ksub hw hr.2.2 h1 as ⟨t2, h2⟩
    refine ⟨_, rfl, hr.1, hr.2.1, IsK.eq h2 ?_⟩
    have s (k : ℕ) (hk : k ≤ w.length) : (List.zipWith (fun u v => u * of _ v) γ (w.take k)).sum = ∑ j ∈ Finset.range k, γ[j]! * of _ w[j]! := by
      rw [Finset.sum_range, ← List.sum_ofFn]
      congr 1
      refine List.ext_getElem (by simp; omega) fun j h1 h2 => ?_
      simp only [List.length_ofFn] at h2
      simp [List.getElem?_eq_getElem (show j < γ.length by omega), List.getElem?_eq_getElem (show j < w.length by omega)]
    simp only [Claim.less, s _ hi.le, s _ hi, Finset.sum_range_succ]; ring
  · intro it it' r en hr
    simp only [relation.less_loop.body, en, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by rwa [List.take_of_length_le (by simp [lg])] at hr⟩
end Pt

end Refine.PingoHelped.Dealt
