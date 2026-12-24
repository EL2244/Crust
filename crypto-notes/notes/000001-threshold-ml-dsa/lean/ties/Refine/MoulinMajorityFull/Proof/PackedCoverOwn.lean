import Refine.MoulinMajorityFull.Proof.PointsSpecMixAll
import Refine.MoulinMajorityFull.Proof.PointsSpecSmall
import Rust.MoulinMajorityFull.Funs.PackedCover
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full Finset Refine.MoulinMajorityFull
variable {K : Type} [_root_.Field K]

def fillL (N c : ℕ) (T : ℕ → K) : List K := (List.range N).map fun n => if n < c then T n else 0
theorem fillL_length (N c : ℕ) (T : ℕ → K) : (fillL N c T).length = N := by simp [fillL]
theorem fillL_set (N c : ℕ) (T : ℕ → K) : (fillL N c T).set c (T c) = fillL N (c + 1) T := by
  apply List.ext_getElem (by simp [fillL])
  intro n h1 h2
  simp only [fillL, List.getElem_set, List.getElem_map, List.getElem_range]
  by_cases e : c = n
  · subst e; simp
  · rw [if_neg e]
    by_cases h : n < c
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega)]
theorem fillL_all (N : ℕ) (T : ℕ → K) : fillL N N T = (List.range N).map T := by
  unfold fillL; apply List.map_congr_left; intro n hn; simp at hn; simp [hn]

def toldAt (P M T : List K) (O : ℕ → K) (k n : ℕ) : K := let g := n / (k - 1); let s := n % (k - 1) + 1
  P.getD (k * g + s) 0 + M.getD s 0 * O g - T.getD (k * g + s) 0
def ownAt (P T : List K) (ov : K) (k g : ℕ) : K := ov * (T.getD (k * g) 0 - P.getD (k * g) 0)

theorem toldAt_place {k g s : ℕ} (hs1 : 1 ≤ s) (hs : s < k) :
    (k - 1) * g + s - 1 = (k - 1) * g + (s - 1) ∧ ((k - 1) * g + (s - 1)) / (k - 1) = g ∧
      ((k - 1) * g + (s - 1)) % (k - 1) + 1 = s := by
  have hk : 0 < k - 1 := by omega
  refine ⟨by omega, ?_, ?_⟩
  · rw [Nat.mul_add_div hk, Nat.div_eq_of_lt (by omega : s - 1 < k - 1)]; simp
  · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : s - 1 < k - 1)]; omega

variable [X : Rust.Ext] {F : Type} {I : field.Scalar F} {m : ℕ} [Fact m.Prime]

omit [X : Rust.Ext] in
theorem cover_told_spec (L : Laws I m) (ties : Slice F) (k : Usize) (mine parts own told : alloc.vec.Vec F) (g : Usize)
    (D : ℕ) (O : ℕ → ZMod m) (hk : 1 ≤ k.val) (hg : g.val < D) (hP : Goods L parts.val)
    (hPl : k.val * D ≤ parts.val.length) (hM : Goods L mine.val) (hMl : mine.val.length = k.val) (hT : Goods L ties.val)
    (hTl : k.val * D ≤ ties.val.length) (hO : Goods L own.val) (hOg : g.val < own.val.length)
    (hOv : L.val (own.val[g.val]'hOg) = O g.val) (htg : Goods L told.val)
    (htl : told.val.map L.val = fillL ((k.val - 1) * D) ((k.val - 1) * g.val)
      (toldAt (parts.val.map L.val) (mine.val.map L.val) (ties.val.map L.val) O k.val)) :
    packed.cover.cover_loop2_loop0 I ⟨1#usize, k⟩ ties k mine parts own told g ⦃ r => Goods L r.val ∧
      r.val.map L.val = fillL ((k.val - 1) * D) ((k.val - 1) * (g.val + 1))
        (toldAt (parts.val.map L.val) (mine.val.map L.val) (ties.val.map L.val) O k.val) ⦄ := by
  unfold packed.cover.cover_loop2_loop0
  have hkD : k.val * (g.val + 1) ≤ k.val * D := Nat.mul_le_mul_left _ hg
  refine Turns.span_loop _ (fun p (r : alloc.vec.Vec F) => 1 ≤ p ∧ Goods L r.val ∧ r.val.map L.val =
    fillL ((k.val - 1) * D) ((k.val - 1) * g.val + (p - 1))
      (toldAt (parts.val.map L.val) (mine.val.map L.val) (ties.val.map L.val) O k.val)) _ _ _ _ (by simpa using hk)
    ⟨by simp, htg, by simpa using htl⟩ ?_ ?_
  · intro s it it' r hs en ⟨I0, I1, I2⟩
    have hsk : s.val < k.val := hs
    obtain ⟨e0, e1, e2⟩ := toldAt_place (g := g.val) I0 hsk
    have hidx : k.val * g.val + s.val < parts.val.length := by
      have : k.val * g.val + s.val < k.val * (g.val + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
      omega
    have hidt : k.val * g.val + s.val < ties.val.length := by
      have : k.val * g.val + s.val < k.val * (g.val + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
      omega
    have hc : (k.val - 1) * g.val + (s.val - 1) < (k.val - 1) * D := by
      have : (k.val - 1) * (g.val + 1) ≤ (k.val - 1) * D := Nat.mul_le_mul_left _ hg
      rw [Nat.mul_add, Nat.mul_one] at this; omega
    have hrl : r.val.length = (k.val - 1) * D := by
      have := congrArg List.length I2; simpa [fillL_length] using this
    simp only [packed.cover.cover_loop2_loop0.body, en, bind_tc_ok, secret.Secret.Insts.CoreOpsDerefDeref.deref]
    have hkg : k.val * g.val ≤ Usize.max := by scalar_tac
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨t, ht⟩
    step as ⟨t1, ht1⟩
    step as ⟨t2, ht2⟩
    have gt : L.good t := hP t (by rw [ht]; exact List.getElem_mem _)
    have gt1 : L.good t1 := hM t1 (by rw [ht1]; exact List.getElem_mem _)
    have gt2 : L.good t2 := hO t2 (by rw [ht2]; exact List.getElem_mem _)
    step with L.mul t1 t2 gt1 gt2 as ⟨t3, g3, e3⟩
    step with L.add t t3 gt g3 as ⟨t4, g4, e4⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    step as ⟨t5, ht5⟩
    have gt5 : L.good t5 := hT t5 (by rw [ht5]; exact List.getElem_mem _)
    step with L.sub t4 t5 g4 gt5 as ⟨t6, g6, e6⟩
    step as ⟨i4, hi4⟩
    step as ⟨i5, hi5⟩
    step as ⟨i6, hi6⟩
    step as ⟨i7, hi7⟩
    step as ⟨x, back, hx, hback⟩
    have hi7' : i7.val = (k.val - 1) * g.val + (s.val - 1) := by rw [hi7, hi6, hi5, hi4]; omega
    refine ⟨_, rfl, by omega, ?_, ?_⟩
    · intro z hz
      rw [hback, alloc.vec.Vec.set_val_eq] at hz
      rcases List.mem_or_eq_of_mem_set hz with hz | hz
      · exact I1 z hz
      · exact hz ▸ g6
    · have hv : L.val t6 = toldAt (parts.val.map L.val) (mine.val.map L.val) (ties.val.map L.val) O k.val
          ((k.val - 1) * g.val + (s.val - 1)) := by
        unfold toldAt
        simp only [e1, e2]
        have hs' : s.val < mine.val.length := by omega
        have e13 : i3 = i1 := by apply UScalar.eq_of_val_eq; rw [hi3, hi2, hi1, hi]
        subst e13
        have a1 : k.val * g.val + s.val = i3.val := by rw [hi1, hi]
        rw [e6, e4, e3, ht, ht1, ht2, hOv, ht5, a1]
        have b1 : i3.val < parts.val.length := by omega
        have b2 : i3.val < ties.val.length := by omega
        simp [List.getD_eq_getElem?_getD, b1, b2, hs']
      rw [hback, alloc.vec.Vec.set_val_eq, List.map_set, I2, hi7', hv, fillL_set]
      congr 1; omega
  · intro it it' r en ⟨I0, I1, I2⟩
    simp only [packed.cover.cover_loop2_loop0.body, en, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, I1, ?_⟩
    rw [I2, Nat.mul_add, Nat.mul_one]
end Refine.MoulinMajorityFull.Packed
