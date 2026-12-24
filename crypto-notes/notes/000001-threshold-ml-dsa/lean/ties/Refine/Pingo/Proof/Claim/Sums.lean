import Refine.Pingo.Proof.Claim.Loops
import Refine.Pingo.Proof.Rows
/-! # The loops of the claim over shells and bits -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open field ControlFlow Finset
namespace Cl
variable {b x : Slice Fe} {W X : ℕ → F} (hb : Upto b.val 37 W) (hx : Upto x.val 311 X)

include hx in
theorem loop5 : relation.claim_loop5 ⟨1#usize, params.SHELLS⟩ x Fe.ONE ⦃ r => Is r (1 - ∑ l ∈ range 15, X (259 + l)) ⦄ := by
  unfold relation.claim_loop5
  have := @usize_big
  have d : params.SHELLS.val = 16 := by simp [params.SHELLS]
  have p : params.at.SHELL.val = 259 := by simp [params.at.SHELL]
  refine index_loop _ (fun k (s : Fe) => 1 ≤ k ∧ Is s (1 - ∑ l ∈ range (k - 1), X (259 + l))) _ _ _ _ (by simp [d])
    ⟨le_rfl, by simpa using one_is⟩ ?_ ?_
  · intro i it it' s hi e ⟨h1, h2⟩
    rw [d] at hi
    simp only [relation.claim_loop5.body, e, bind_tc_ok]
    step as ⟨j, hj⟩
    step as ⟨k, hk⟩
    step with hx.slice k (by omega) as ⟨f, hf⟩
    step with sub_is h2 hf as ⟨g, hg⟩
    refine ⟨_, rfl, by omega, hg.congr ?_⟩
    rw [show i.val + 1 - 1 = i.val - 1 + 1 by omega, sum_range_succ, show k.val = 259 + (i.val - 1) by omega]; ring
  · intro it it' s e h
    simp only [relation.claim_loop5.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [d] using h.2⟩

variable {xs ys : V} {A B : List F} (hA : Holds xs.val A) (hB : Holds ys.val B) (lA : A.length < 2 ^ 10) (lB : B.length < 2 ^ 10)
include hb hx hA hB lA lB

theorem loop6 {z Z f} {E : ℕ → F} (hz : Is z Z) (hf : Is f (E 0)) (hE : ∀ l, 0 < l → E l = X (258 + l)) :
    relation.claim_loop6 ⟨0#usize, params.SHELLS⟩ b x xs ys z f Fe.ZERO Fe.ZERO ⦃ u v z' p q =>
      Holds u.val (A ++ (List.range 16).map E) ∧ Holds v.val (B ++ (List.range 16).map fun l => W (8 + l) * E l) ∧
      Is z' (Z + ∑ l ∈ range 16, W (8 + l) * E l) ∧ Is p (∑ l ∈ range 16, E l * (Scores.start l - 1)) ∧
      Is q (∑ l ∈ range 16, E l * Scores.ends l) ⦄ := by
  unfold relation.claim_loop6
  have := @usize_big
  have d : params.SHELLS.val = 16 := by simp [params.SHELLS]
  have p : params.at.SHELL.val = 259 := by simp [params.at.SHELL]
  have p' : relation.rule.SHELL.val = 8 := by simp [relation.rule.SHELL]
  refine index_loop _ (fun k (s : V × V × Fe × Fe × Fe) => Holds s.1.val (A ++ (List.range k).map E) ∧
    Holds s.2.1.val (B ++ (List.range k).map fun l => W (8 + l) * E l) ∧ Is s.2.2.1 (Z + ∑ l ∈ range k, W (8 + l) * E l) ∧
    Is s.2.2.2.1 (∑ l ∈ range k, E l * (Scores.start l - 1)) ∧ Is s.2.2.2.2 (∑ l ∈ range k, E l * Scores.ends l)) _ _ _ _ (by simp)
    (by simpa using ⟨hA, hB, hz, zero_is⟩) ?_ ?_
  · intro l it it' ⟨u, v, z, p, q⟩ hl e ⟨h1, h2, h3, h4, h5⟩
    rw [d] at hl
    dsimp only at h1 h2 h3 h4 h5
    simp only [relation.claim_loop6.body, e, bind_tc_ok]
    have he : (if l = 0#usize then ok f else do
        let i ← params.at.SHELL + l
        let i1 ← i - 1#usize
        Slice.index_usize x i1) ⦃ r => Is r (E l.val) ⦄ := by
      split
      · rename_i c; subst c; exact (spec_ok _).2 hf
      · rename_i c
        have c : l.val ≠ 0 := fun h => c (by scalar_tac)
        step as ⟨j, hj⟩
        step as ⟨k, hk⟩
        exact spec_mono (hx.slice k (by omega)) fun r hr => hr.congr (by rw [hE _ (by omega)]; congr 1; omega)
    step with he as ⟨y, hy⟩
    step as ⟨i, hi⟩
    step with hb.slice i (by omega) as ⟨w, hw⟩
    rw [hi, p'] at hw
    step with mul_is hw hy as ⟨g, hg⟩
    step with push_is h1 (by simp; omega) hy as ⟨u1, hu⟩
    step with push_is h2 (by simp; omega) hg as ⟨v1, hv⟩
    step with add_is h3 hg as ⟨z1, hz1⟩
    step with tabled.2.2.2.1 as ⟨a, ha⟩
    step as ⟨t, ht⟩
    have vt : t.val = Scores.start l.val := by rw [← ha _ hl, ht, getElem!_pos]
    have pos : 1 ≤ Scores.start l.val := (by decide : ∀ k < 16, 1 ≤ Scores.start k) _ hl
    step as ⟨t1, ht1⟩
    step with small_is t1 _ rfl as ⟨f1, hf1⟩
    step with mul_is hf1 hy as ⟨f2, hf2⟩
    step with add_is h4 hf2 as ⟨p1, hp1⟩
    step as ⟨n, hn⟩
    have vn : n.val = Scores.ends l.val := by rw [← tabled.2.2.2.2.1 _ hl, hn, getElem!_pos]
    step as ⟨n1, hn1⟩
    have vn1 : n1.val = Scores.ends l.val := by
      have := n.hBounds
      rw [hn1, IScalar.hcast_val_eq, vn]
      rw [vn] at this
      simp only [IScalarTy.numBits, UScalarTy.numBits] at *
      omega
    step with small_is n1 _ vn1 as ⟨f3, hf3⟩
    step with mul_is hf3 hy as ⟨f4, hf4⟩
    step with add_is h5 hf4 as ⟨q1, hq1⟩
    refine ⟨_, rfl, grow .. ▸ hu, grow _ (fun l => W (8 + l) * E l) _ ▸ hv, hz1.congr ?_, hp1.congr ?_, hq1.congr ?_⟩
    · rw [sum_range_succ, add_assoc]
    · rw [sum_range_succ, ht1, vt, Nat.cast_sub pos]; push_cast; ring
    · rw [sum_range_succ]; ring
  · intro it it' ⟨u, v, z, p, q⟩ e h
    simp only [relation.claim_loop6.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, d ▸ h⟩

theorem loop7 {s : Slice Fe} {S} (hs : Upto s.val 13 S) {z Z c C} (hz : Is z Z) (hc : Is c C) :
    let β l := S l - 2 * X (278 + l)
    relation.claim_loop7 ⟨0#usize, params.SCORE_BITS⟩ b x s xs ys z c ⦃ u v z' c' =>
      Holds u.val (A ++ (List.range 13).map β) ∧ Holds v.val (B ++ (List.range 13).map fun l => W (24 + l) * β l) ∧
      Is z' (Z + ∑ l ∈ range 13, W (24 + l) * β l) ∧ Is c' (C + ∑ l ∈ range 13, 2 ^ l * β l) ⦄ := by
  intro β
  unfold relation.claim_loop7
  have := @usize_big
  have d : params.SCORE_BITS.val = 13 := by simp [params.SCORE_BITS]
  have p : params.at.HALVES.val = 278 := by simp [params.at.HALVES]
  have p' : relation.rule.BIT.val = 24 := by simp [relation.rule.BIT]
  refine index_loop _ (fun k (s : V × V × Fe × Fe) => Holds s.1.val (A ++ (List.range k).map β) ∧
    Holds s.2.1.val (B ++ (List.range k).map fun l => W (24 + l) * β l) ∧ Is s.2.2.1 (Z + ∑ l ∈ range k, W (24 + l) * β l) ∧
    Is s.2.2.2 (C + ∑ l ∈ range k, 2 ^ l * β l)) _ _ _ _ (by simp) (by simpa using ⟨hA, hB, hz, hc⟩) ?_ ?_
  · intro l it it' ⟨u, v, z, c⟩ hl e ⟨h1, h2, h3, h4⟩
    rw [d] at hl
    dsimp only at h1 h2 h3 h4
    simp only [relation.claim_loop7.body, e, bind_tc_ok]
    step with hs.slice l hl as ⟨f, hf⟩
    step as ⟨i, hi⟩
    step with hx.slice i (by omega) as ⟨f1, hf1⟩
    step with sub_is hf hf1 as ⟨f2, hf2⟩
    step as ⟨i1, hi1⟩
    step with hx.slice i1 (by omega) as ⟨f3, hf3⟩
    step with sub_is hf2 hf3 as ⟨y, hy⟩
    replace hy : Is y (β l.val) := hy.congr (by rw [hi, hi1, p]; simp only [β]; ring)
    step as ⟨i2, hi2⟩
    step with hb.slice i2 (by omega) as ⟨w, hw⟩
    rw [hi2, p'] at hw
    step with mul_is hw hy as ⟨g, hg⟩
    step with push_is h1 (by simp; omega) hy as ⟨u1, hu⟩
    step with push_is h2 (by simp; omega) hg as ⟨v1, hv⟩
    step with add_is h3 hg as ⟨z1, hz1⟩
    step as ⟨t, ht⟩
    have vt : t.val = 2 ^ l.val := by
      have : 2 ^ l.val < 2 ^ 13 := Nat.pow_lt_pow_right (by norm_num) hl
      rw [ht, Nat.shiftLeft_eq, U64.size, U64.numBits]; simp only [UScalarTy.numBits]; simp; omega
    step with small_is t _ vt as ⟨f5, hf5⟩
    step with mul_is hf5 hy as ⟨f6, hf6⟩
    step with add_is h4 hf6 as ⟨c1, hc1⟩
    refine ⟨_, rfl, grow .. ▸ hu, grow _ (fun l => W (24 + l) * β l) _ ▸ hv, hz1.congr ?_, hc1.congr ?_⟩
    · rw [sum_range_succ, add_assoc]
    · rw [sum_range_succ, add_assoc]; push_cast; rfl
  · intro it it' ⟨u, v, z, c⟩ e h
    simp only [relation.claim_loop7.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, d ▸ h⟩

omit hb hx hA hB lA lB in
theorem adjoint_is (c : Std.Array I64 256#usize) {y} (hc : IntsAre c.val y) (hy : ∀ k, |y k| ≤ 1) :
    glaze.ring.adjoint_int c ⦃ r => IntsAre r.val (Relation.adjoint y) ⦄ := by
  have hN : glaze.ring.N.val = 256 := by simp [glaze.ring.N]
  have get (j : ℕ) (hj : j < 256) : (c.val[j]!).val = y ⟨j, hj⟩ := by
    rw [getElem!_pos _ _ (by simpa)]; exact intsAre_get hc j hj _
  unfold glaze.ring.adjoint_int glaze.ring.adjoint_int_loop
  step as ⟨u, eu⟩
  step as ⟨a, ea⟩
  refine spec_mono (fill_loop _ (fun j (v : I64) => v.val = -(c.val[256 - j]!).val) _ _ _ (by simp [hN]) (by simp [hN]) ?_ ?_) ?_
  · intro i it it' z h1 hi e _ _
    have h1 : 1 ≤ i.val := h1
    simp only [glaze.ring.adjoint_int_loop.body, e, bind_tc_ok]
    step as ⟨n, en, _⟩
    step as ⟨w, ew⟩
    have vw : w.val = (c.val[n.val]!).val := by rw [ew, getElem!_pos]
    have := abs_le.1 (hy ⟨n.val, by omega⟩)
    rw [← get, ← vw] at this
    step as ⟨v, ev⟩
    step as ⟨t, et⟩
    exact ⟨v, by rw [ev, vw, en, hN], by rw [et]⟩
  · intro it it' z e; simp [glaze.ring.adjoint_int_loop.body, e]
  · rintro r ⟨h1, h2⟩
    refine intsAre_of (by simp) fun m => ?_
    unfold Relation.adjoint
    split
    · rename_i c0
      subst c0
      rw [h2 _ (.inl (by simp)), ea, show y 0 = _ from (get 0 (by omega)).symm, Fin.val_zero]
      generalize Array.repeat 256#usize 0#i64 = z
      rw [getElem!_pos c.val 0 (by simp), ← eu]
      simp
    · rename_i c0
      have c0 : m.val ≠ 0 := fun h => c0 (Fin.ext h)
      rw [h1 _ (by simp; omega) (by rw [hN]; exact m.2), get _ (by omega)]
      congr 2
      refine Fin.ext ?_
      rw [Fin.val_neg, if_neg (fun h => c0 (by simp [h]))]
end Cl

end Refine.Pingo
