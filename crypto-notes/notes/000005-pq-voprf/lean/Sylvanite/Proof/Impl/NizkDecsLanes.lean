import Sylvanite.Proof.Impl.Pack
import Sylvanite.Proof.Impl.ZqVec
import Sylvanite.Proof.Impl.Ext
import Sylvanite.Gen.NizkDecs
/-! Packing four leaves at once is `pack` in every lane. -/
open Aeneas Aeneas.Std sylvanite_core

namespace Sylvanite.Impl.Lanes

abbrev X4 := Array U64 4#usize

/-- Lane `l` as a number. -/
def ln (a : X4) (l : ℕ) : ℕ := a.val[l]!.val

theorem or_add {nb acc x : ℕ} (h : nb < 64) (ha : acc < 2 ^ nb) :
    acc ||| x <<< nb % U64.size = acc + x * 2 ^ nb % 2 ^ 64 := by
  have e : 2 ^ 64 = 2 ^ (64 - nb) * 2 ^ nb := by rw [← pow_add]; congr 1; omega
  rw [Pack.size64, Nat.shiftLeft_eq, e, Nat.mul_mod_mul_right, ← Nat.shiftLeft_eq, Nat.or_comm,
    ← Nat.shiftLeft_add_eq_or_of_lt ha, add_comm]

theorem or_shl_spec (a v : X4) (s : U32) (hs : s.val < 64) (ha : ∀ l < 4, ln a l < 2 ^ s.val) :
    nizk_decs.or_shl a v s ⦃ r => ∀ l < 4, ln r l = ln a l + ln v l * 2 ^ s.val % 2 ^ 64 ⦄ := by
  unfold nizk_decs.or_shl
  iterate 4
    step with aidx_spec as ⟨_, _⟩
    step with aidx_spec as ⟨_, _⟩
    step as ⟨_, _, _⟩
    step as ⟨_, _, _⟩
  intro l hl
  rw [← or_add hs (ha l hl)]
  interval_cases l <;> simp_all [ln, Array.make]

theorem shr_spec (v : X4) (s : U32) (hs : s.val < 64) :
    nizk_decs.shr v s ⦃ r => ∀ l < 4, ln r l = ln v l / 2 ^ s.val ⦄ := by
  unfold nizk_decs.shr
  iterate 4
    step with aidx_spec as ⟨_, _⟩
    step as ⟨_, _, _⟩
  intro l hl
  interval_cases l <;> simp_all [ln, Array.make, Nat.shiftRight_eq_div_pow]

theorem ofDigits_range_succ (b n : ℕ) (f : ℕ → ℕ) :
    Nat.ofDigits b ((List.range (n + 1)).map f) = Nat.ofDigits b ((List.range n).map f) + b ^ n * f n := by
  rw [List.range_succ, List.map_append, Nat.ofDigits_append]; simp

theorem set_get' {α} [Inhabited α] (a : List α) (i : ℕ) (x : α) (h : i < a.length) (k : ℕ) :
    (a.set i x)[k]! = if k = i then x else a[k]! := by
  split_ifs with e
  · subst e; simp [h]
  · simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm e)]

theorem pack_lanes_loop_spec (bits : U32) (buf : Slice (alloc.vec.Vec X4)) (x : Usize) (out : Slice X4)
    (h1 : 1 ≤ bits.val) (h2 : bits.val < 64) (hx : ∀ r < buf.length, x.val < buf.val[r]!.val.length)
    (hv : ∀ r < buf.length, ∀ l < 4, ln buf.val[r]!.val[x.val]! l < 2 ^ bits.val)
    (hl : out.length = packedWords bits.val buf.length) :
    nizk_decs.pack_lanes_loop bits buf x out (Array.repeat 4#usize 0#u64) 0#u32 0#usize 0#usize
      ⦃ o acc nb w => o.length = out.length ∧ 64 * w.val + nb.val = bits.val * buf.length ∧ nb.val < 64 ∧
        ∀ l < 4, ln acc l < 2 ^ nb.val ∧
          Nat.ofDigits (2 ^ 64) ((List.range w.val).map fun k => ln o.val[k]! l) + (2 ^ 64) ^ w.val * ln acc l =
          Nat.ofDigits (2 ^ bits.val) ((List.range buf.length).map fun r => ln buf.val[r]!.val[x.val]! l) ⦄ := by
  unfold nizk_decs.pack_lanes_loop
  apply loop.spec_decr_nat (fun (p : Slice X4 × X4 × U32 × Usize × Usize) => buf.length - p.2.2.2.2.val)
    (fun p => p.2.2.2.2.val ≤ buf.length ∧ p.1.length = out.length ∧
      64 * p.2.2.2.1.val + p.2.2.1.val = bits.val * p.2.2.2.2.val ∧ p.2.2.1.val < 64 ∧
      ∀ l < 4, ln p.2.1 l < 2 ^ p.2.2.1.val ∧
        Nat.ofDigits (2 ^ 64) ((List.range p.2.2.2.1.val).map fun k => ln p.1.val[k]! l) +
          (2 ^ 64) ^ p.2.2.2.1.val * ln p.2.1 l =
        Nat.ofDigits (2 ^ bits.val) ((List.range p.2.2.2.2.val).map fun r => ln buf.val[r]!.val[x.val]! l))
  · rintro ⟨o, acc, nb, w, r⟩ ⟨a1, a2, a3, a4, a5⟩
    dsimp only at a1 a2 a3 a4 a5 ⊢
    unfold nizk_decs.pack_lanes_loop.body
    dsimp only
    split
    · have hi : r.val < buf.length := by scalar_tac
      step with idx_spec as ⟨v, hv0⟩
      have hx0 : x.val < v.length := by rw [hv0]; exact hx _ hi
      step with vidx_spec as ⟨v1, hv1⟩
      have e1 : v1 = buf.val[r.val]!.val[x.val]! := by rw [hv1, hv0]
      step with or_shl_spec acc v1 nb a4 (fun l h => (a5 l h).1) as ⟨acc1, hacc1⟩
      step as ⟨nb1, hnb1⟩
      have tk : ∀ l < 4, Nat.ofDigits (2 ^ bits.val)
          ((List.range (r.val + 1)).map fun r => ln buf.val[r]!.val[x.val]! l) =
          Nat.ofDigits (2 ^ 64) ((List.range w.val).map fun k => ln o.val[k]! l) +
            (2 ^ 64) ^ w.val * (ln acc l + ln v1 l * 2 ^ nb.val) := fun l h => by
        rw [ofDigits_range_succ, ← (a5 l h).2, ← e1, ← pow_mul _ bits.val, ← a3, pow_add, pow_mul]; ring
      have hm : bits.val * (r.val + 1) ≤ buf.length * bits.val := by
        rw [mul_comm]; exact Nat.mul_le_mul_right _ hi
      rw [mul_add, mul_one] at hm
      have bx : ∀ l < 4, ln v1 l < 2 ^ bits.val := fun l h => e1 ▸ hv _ hi l h
      split
      · have c : 64 ≤ nb1.val := by scalar_tac
        have hw : w.val < o.length := by rw [a2, hl]; unfold packedWords; omega
        step with upd_spec as ⟨o2, ho2⟩
        step as ⟨w2, hw2⟩
        step as ⟨nb3, hnb3⟩
        step as ⟨i1, hi1⟩
        step with shr_spec v1 i1 (by omega) as ⟨acc3, hacc3⟩
        step as ⟨r1, hr1⟩
        refine ⟨by omega, by simp [Slice.length, ho2, ← a2], by rw [hr1, mul_add]; omega, by omega,
          fun l h => ⟨?_, ?_⟩, by omega⟩
        · rw [hacc3 l h, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
          convert bx l h using 2; omega
        · obtain ⟨s1, s2⟩ := Pack.spill (x := ln v1 l) a4 (a5 l h).1
          have e2 : ln v1 l / 2 / 2 ^ (63 - nb.val) = ln acc3 l := by
            rw [hacc3 l h, Nat.div_div_eq_div_mul, ← pow_succ']; congr 2; omega
          have e3 : ((List.range w.val).map fun k => ln o2.val[k]! l) =
              (List.range w.val).map fun k => ln o.val[k]! l := by
            apply List.map_congr_left; intro k hk
            rw [ho2, set_get' _ _ _ hw, if_neg (by simp at hk; omega)]
          rw [hr1, tk l h, hw2, ofDigits_range_succ, e3, ho2, set_get' _ _ _ hw, if_pos rfl, s2, e2,
            ← hacc1 l h, pow_succ]
          ring
      · have c : nb1.val < 64 := by scalar_tac
        step as ⟨r1, hr1⟩
        have b1 : ∀ l < 4, ln acc l + ln v1 l * 2 ^ nb.val < 2 ^ nb1.val := fun l h => by
          have := (a5 l h).1; have := bx l h
          rw [hnb1, pow_add]; nlinarith
        have b2 : 2 ^ nb1.val < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) c
        have e2 : ∀ l < 4, ln acc1 l = ln acc l + ln v1 l * 2 ^ nb.val := fun l h => by
          have := b1 l h; rw [hacc1 l h, Nat.mod_eq_of_lt (by omega)]
        refine ⟨by omega, a2, by rw [hr1, mul_add]; omega, c, fun l h => ⟨?_, ?_⟩, by omega⟩
        · rw [e2 l h]; exact b1 l h
        · rw [hr1, tk l h, e2 l h]
    · have hi : r.val = buf.length := by scalar_tac
      simp only [WP.spec_ok]
      exact ⟨a2, hi ▸ a3, a4, hi ▸ a5⟩
  · refine ⟨by simp, rfl, by simp, by simp, fun l h => ?_⟩
    have : ln (Array.repeat 4#usize 0#u64) l = 0 := by unfold ln; rw [rep_get _ _ (by simpa using h)]; rfl
    simp [this]

theorem pack_lanes_spec (bits : U32) (buf : Slice (alloc.vec.Vec X4)) (x : Usize) (out : Slice X4)
    (h1 : 1 ≤ bits.val) (h2 : bits.val < 64) (hx : ∀ r < buf.length, x.val < buf.val[r]!.val.length)
    (hv : ∀ r < buf.length, ∀ l < 4, ln buf.val[r]!.val[x.val]! l < 2 ^ bits.val)
    (hl : out.length = packedWords bits.val buf.length) :
    nizk_decs.pack_lanes bits buf x out ⦃ o => o.length = out.length ∧ ∀ l < 4,
      o.val.map (ln · l) = pack bits.val ((List.range buf.length).map fun r => ln buf.val[r]!.val[x.val]! l) ⦄ := by
  unfold nizk_decs.pack_lanes
  dsimp only
  step with pack_lanes_loop_spec bits buf x out h1 h2 hx hv hl as ⟨o, acc, nb, w, a2, a3, a4, a5⟩
  have key : ∀ (o : Slice X4) l, o.length = out.length →
      Nat.ofDigits (2 ^ 64) ((List.range o.length).map fun k => ln o.val[k]! l) =
        Nat.ofDigits (2 ^ bits.val) ((List.range buf.length).map fun r => ln buf.val[r]!.val[x.val]! l) →
      o.val.map (ln · l) = pack bits.val ((List.range buf.length).map fun r => ln buf.val[r]!.val[x.val]! l) := by
    intro o l e h
    have e1 : o.val.map (ln · l) = (List.range o.length).map fun k => ln o.val[k]! l := by
      apply List.ext_getElem (by simp)
      intro i h1 h2
      simp at h1
      simp [h1]
    have := digitsN_ofDigits (b := 2 ^ 64) (l := (List.range o.length).map fun k => ln o.val[k]! l) (by
      intro y hy; obtain ⟨k, -, rfl⟩ := List.mem_map.1 hy; exact UScalar.hBounds _)
    rw [List.length_map, List.length_range] at this
    rw [e1, pack, ← h, List.length_map, List.length_range, ← hl, ← e, this]
  rw [mul_comm bits.val] at a3
  unfold packedWords at hl
  split
  · have c : 0 < nb.val := by scalar_tac
    have hw : w.val + 1 = o.length := by omega
    step with upd_spec as ⟨o2, ho2⟩
    have l2 : o2.length = o.length := by simp [Slice.length, ho2]
    refine ⟨by omega, fun l h => key o2 l (by omega) ?_⟩
    have e3 : ((List.range w.val).map fun k => ln o2.val[k]! l) =
        (List.range w.val).map fun k => ln o.val[k]! l := by
      apply List.map_congr_left; intro k hk
      rw [ho2, set_get' _ _ _ (by simp [Slice.length] at hw; omega), if_neg (by simp at hk; omega)]
    rw [l2, ← hw, ofDigits_range_succ, e3, ho2, set_get' _ _ _ (by simp [Slice.length] at hw; omega),
      if_pos rfl, (a5 l h).2]
  · have c : nb.val = 0 := by scalar_tac
    simp only [WP.spec_ok]
    refine ⟨a2, fun l h => key o l a2 ?_⟩
    have : ln acc l = 0 := by have := (a5 l h).1; rw [c] at this; omega
    rw [← (a5 l h).2, this, show o.length = w.val by omega]; simp

end Sylvanite.Impl.Lanes
