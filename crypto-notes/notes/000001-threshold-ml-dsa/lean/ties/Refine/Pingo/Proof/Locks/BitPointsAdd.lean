import Refine.Pingo.Statement.Relation
import Refine.Pingo.Proof.Seeds
/-! # The halves of the weights, added lane by lane -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
namespace Sd
open Finset

def word4 (x : Lanes) (l : ℕ) : ℤ := ((x.val[l]!).val : ℕ)
/-- v' is v with g added to each word, modulo 2^64. -/
def Adds (v v' : List Lanes) (g : ℕ → ℕ → ℤ) : Prop :=
  v'.length = v.length ∧ ∀ c : ℕ, ∀ l < 4, word4 v'[c]! l % (2 : ℤ) ^ 64 = (word4 v[c]! l + g c l) % 2 ^ 64
theorem Adds.refl (v) {g} (h : ∀ c l, g c l = 0) : Adds v v g := ⟨rfl, fun c l _ => by rw [h, add_zero]⟩
theorem Adds.trans {u v w g g' g''} (h : Adds u v g) (h' : Adds v w g') (e : ∀ c, ∀ l < 4, g'' c l = g c l + g' c l) : Adds u w g'' :=
  ⟨h'.1.trans h.1, fun c l hl => by rw [h'.2 c l hl, ← Int.emod_add_emod, h.2 c l hl, Int.emod_add_emod, e c l hl, add_assoc]⟩
theorem Adds.set {v : List Lanes} {c : ℕ} (hc : c < v.length) {x : Lanes} {g : ℕ → ℤ}
    (h : ∀ l < 4, word4 x l % 2 ^ 64 = (word4 v[c]! l + g l) % 2 ^ 64) : Adds v (v.set c x) fun c' l => if c' = c then g l else 0 :=
  ⟨by simp, fun c' l hl => by
    rw [set_get _ _ _ _ hc]
    dsimp only
    split
    · rename_i e; rw [e]; exact h l hl
    · rw [add_zero]⟩

/-- Bit i of lane l. -/
def bitOf (bits : Lanes) (i l : ℕ) : ℤ := (((bits.val[l]!).val.testBit i).toNat : ℕ)
theorem masked_add (x y m : U64) {c : Prop} [Decidable c] (hm : Scalar.Mask m c) :
    (((core.num.U64.wrapping_add x (m &&& y)).val : ℕ) : ℤ) % 2 ^ 64 = (x.val + if c then (y.val : ℤ) else 0) % 2 ^ 64 := by
  rw [core.num.U64.wrapping_add_val_eq, Scalar.size_eq, hm.and_left]
  show (((_ + _) % 2 ^ 64 : ℕ) : ℤ) % _ = _
  split <;> omega

theorem halves_spec (w : Std.Array I64 4#usize) (bits : Lanes) (i : Usize) (hi : i.val < 64) (lo hi' : Lanes) :
    seeds.Seeds.bit_points_loop0_loop0_loop0_loop0 ⟨0#usize, stream.LANES⟩ w bits i lo hi' ⦃ a b => ∀ l < 4,
      word4 a l % 2 ^ 64 = (word4 lo l + bitOf bits i.val l * ((w.val[l]!).val % 2 ^ 32)) % 2 ^ 64 ∧
      word4 b l % 2 ^ 64 = (word4 hi' l + bitOf bits i.val l * ((w.val[l]!).val / 2 ^ 32)) % 2 ^ 64 ⦄ := by
  unfold seeds.Seeds.bit_points_loop0_loop0_loop0_loop0
  have e := lanes_val
  refine index_loop _ (fun k (y : Lanes × Lanes) => ∀ l < 4,
    word4 y.1 l % 2 ^ 64 = (word4 lo l + if l < k then bitOf bits i.val l * ((w.val[l]!).val % 2 ^ 32) else 0) % 2 ^ 64 ∧
    word4 y.2 l % 2 ^ 64 = (word4 hi' l + if l < k then bitOf bits i.val l * ((w.val[l]!).val / 2 ^ 32) else 0) % 2 ^ 64) _ _ _ _ (by simp)
    (fun l _ => by simp) ?_ ?_
  · rintro k it it' ⟨a, b⟩ hk hn h
    have hk : k.val < 4 := by omega
    simp only [seeds.Seeds.bit_points_loop0_loop0_loop0_loop0.body, hn, lift, bind_tc_ok] at *
    step as ⟨p, hp⟩
    step as ⟨q, hq⟩
    step as ⟨m, hm⟩
    have vp : bits.val[k.val]! = p := by rw [bang _ _ (by simpa using hk), hp]
    have mk : Scalar.Mask m (p.val.testBit i.val = true) := by
      refine Scalar.Mask.of_val ?_
      have o : (q &&& 1#u64).val = (p.val.testBit i.val).toNat := by
        rw [UScalar.val_and, hq, Nat.toNat_testBit, Nat.shiftRight_eq_div_pow]; exact Nat.and_one_is_mod _
      rw [hm, o]
      cases p.val.testBit i.val <;> rfl
    step as ⟨x, hx⟩
    step as ⟨u, hu⟩
    step as ⟨a', ha⟩
    step as ⟨y, hy⟩
    step as ⟨u', hu'⟩
    step with I64.ShiftRight_IScalar_spec as ⟨z, hz, _⟩
    step as ⟨b', hb⟩
    have vu : w.val[k.val]! = u := by rw [bang _ _ (by simpa using hk), hu]
    obtain rfl : u' = u := hu'.trans hu.symm
    refine ⟨_, rfl, fun l hl => ?_⟩
    have := h l hl
    simp only [word4, ha, hb, set_four _ _ _ hk] at this ⊢
    by_cases d : l = k.val
    · subst d
      rw [if_neg (lt_irrefl _), if_neg (lt_irrefl _), bang a.val _ (by simpa using hk), bang b.val _ (by simpa using hk), ← hx, ← hy] at this
      rw [if_pos rfl, if_pos rfl, if_pos (Nat.lt_succ_self _), if_pos (Nat.lt_succ_self _), masked_add _ _ _ mk, masked_add _ _ _ mk,
        bitOf, vp, vu]
      have c1 : (((UScalar.cast .U64 (IScalar.hcast .U32 u')).val : ℕ) : ℤ) = u'.val % 2 ^ 32 := by
        rw [show (UScalar.cast .U64 (IScalar.hcast .U32 u')).val = (IScalar.hcast .U32 u').val by simp, IScalar.hcast_val_eq]
        exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))
      have c2 : (((IScalar.hcast .U64 z).val : ℕ) : ℤ) = (u'.val / 2 ^ 32) % 2 ^ 64 := by
        rw [IScalar.hcast_val_eq, hz, Int.shiftRight_eq_div_pow]
        exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))
      rw [c1, c2]
      cases p.val.testBit i.val <;> simp only [Bool.toNat_false, Bool.toNat_true, if_true, if_false, Bool.false_eq_true] <;> omega
    · rw [if_neg d, if_neg d]
      simpa only [show l < k.val + 1 ↔ l < k.val by omega] using this
  · rintro it it' ⟨a, b⟩ hn h
    simp only [seeds.Seeds.bit_points_loop0_loop0_loop0_loop0.body, hn, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun l hl => by simpa [e, hl] using h l hl⟩

theorem score_bits : params.SCORE_BITS.val = 13 := by simp [params.SCORE_BITS]
theorem thirteen_spec (v u : alloc.vec.Vec Lanes) (a : Usize) (w : Std.Array I64 4#usize) (bits : Lanes)
    (hv : 13 * a.val + 13 ≤ v.length) (hu : 13 * a.val + 13 ≤ u.length) :
    seeds.Seeds.bit_points_loop0_loop0_loop0 ⟨0#usize, params.SCORE_BITS⟩ v u a w bits ⦃ v' u' =>
      Adds v.val v'.val (fun c l => if c / 13 = a.val then bitOf bits (c % 13) l * ((w.val[l]!).val % 2 ^ 32) else 0) ∧
      Adds u.val u'.val (fun c l => if c / 13 = a.val then bitOf bits (c % 13) l * ((w.val[l]!).val / 2 ^ 32) else 0) ⦄ := by
  unfold seeds.Seeds.bit_points_loop0_loop0_loop0
  have e := score_bits
  have := v.property
  have hv : 13 * a.val + 13 ≤ v.val.length := hv
  have hu : 13 * a.val + 13 ≤ u.val.length := hu
  refine index_loop _ (fun k (y : alloc.vec.Vec Lanes × alloc.vec.Vec Lanes) =>
    Adds v.val y.1.val (fun c l => if c / 13 = a.val ∧ c % 13 < k then bitOf bits (c % 13) l * ((w.val[l]!).val % 2 ^ 32) else 0) ∧
    Adds u.val y.2.val (fun c l => if c / 13 = a.val ∧ c % 13 < k then bitOf bits (c % 13) l * ((w.val[l]!).val / 2 ^ 32) else 0))
    _ _ _ _ (by simp) ⟨Adds.refl _ (by simp), Adds.refl _ (by simp)⟩ ?_ ?_
  · rintro i it it' ⟨x, y⟩ hi hn ⟨h1, h2⟩
    have hi : i.val < 13 := by omega
    have l1 : x.val.length = v.val.length := h1.1
    have l2 : y.val.length = u.val.length := h2.1
    simp only [seeds.Seeds.bit_points_loop0_loop0_loop0.body, hn, bind_tc_ok] at *
    step as ⟨p, hp⟩
    step as ⟨c, hc⟩
    step as ⟨lo, back, hlo, hback⟩
    step as ⟨p', hp'⟩
    step as ⟨c', hc'⟩
    step as ⟨hi', back', hhi, hback'⟩
    step with halves_spec w bits i (by omega) lo hi' as ⟨a', b', hab⟩
    have vc : c.val = 13 * a.val + i.val := by rw [hc, hp, e]
    have vc' : c'.val = 13 * a.val + i.val := by rw [hc', hp', e]
    have key (c0 : ℕ) (f : ℕ → ℤ) : (if c0 / 13 = a.val ∧ c0 % 13 < i.val + 1 then f (c0 % 13) else 0) =
        (if c0 / 13 = a.val ∧ c0 % 13 < i.val then f (c0 % 13) else 0) + if c0 = 13 * a.val + i.val then f i.val else 0 := by
      by_cases d : c0 = 13 * a.val + i.val
      · rw [if_pos (by omega), if_neg (by omega), if_pos d, zero_add, show c0 % 13 = i.val by omega]
      · rw [if_neg d, add_zero]; exact if_congr (by omega) rfl rfl
    refine ⟨_, rfl, ?_, ?_⟩
    · rw [hback, alloc.vec.Vec.set_val_eq]
      refine h1.trans (Adds.set (c := c.val) (x := a') (by omega) fun l hl => by
        rw [bang _ _ (by omega), ← hlo]; exact (hab l hl).1) (fun c0 l _ => ?_)
      rw [vc]; exact key c0 fun t => bitOf bits t l * ((w.val[l]!).val % 2 ^ 32)
    · rw [hback', alloc.vec.Vec.set_val_eq]
      refine h2.trans (Adds.set (c := c'.val) (x := b') (by omega) fun l hl => by
        rw [bang _ _ (by omega), ← hhi]; exact (hab l hl).2) (fun c0 l _ => ?_)
      rw [vc']; exact key c0 fun t => bitOf bits t l * ((w.val[l]!).val / 2 ^ 32)
  · rintro it it' ⟨x, y⟩ hn h
    simp only [seeds.Seeds.bit_points_loop0_loop0_loop0.body, hn, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    simp only [e, Nat.mod_lt _ (show 0 < 13 by norm_num), and_true] at h
    exact h

end Sd
end Refine.Pingo
