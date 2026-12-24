import Refine.GlazeLasting.Proof.Arith.Reduce
/-! # Lanes back to residues, groups and inner products -/
noncomputable section
namespace Refine.GlazeLasting.Arith.Own
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical Finset
open MoulinUnaided.Ring (big three lt64)

theorem carry_limbs (x : zq.four.Four) (k : Usize) (hk : k.val < (4#usize).val) (s) :
    zq.four.Four.residues_loop0_loop0 ⟨0#usize, 5#usize⟩ x k s 0#u64 ⦃ r => x = r.1 ∧ (∀ i < 5, at' r.2.1 i < 2 ^ 27) ∧ r.2.2.val ≤ 2 ^ 5 ∧
      weighed 5 (at' r.2.1) + 2 ^ (27 * 5) * r.2.2.val = weighed 5 (cell x · k.val) ⦄ := by
  unfold zq.four.Four.residues_loop0_loop0
  refine index_loop _ (fun m (r : zq.four.Four × Array U64 5#usize × U64) => x = r.1 ∧ (∀ i < m, at' r.2.1 i < 2 ^ 27) ∧ r.2.2.val ≤ 2 ^ 5 ∧
      weighed m (at' r.2.1) + 2 ^ (27 * m) * r.2.2.val = weighed m (cell x · k.val)) _ _ _ _ (by simp) ⟨rfl, by simp, by simp, by simp [weighed]⟩ ?_ ?_
  · rintro i it it' ⟨_, s, c⟩ hi e ⟨rfl, h1, h2, h3⟩
    simp (disch := first | assumption | decide) only [zq.four.Four.residues_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, idx, upd, lift, low27_eq, srl27]
    have b := cell_lt32 x i.val k.val
    have w : (core.num.U64.wrapping_add (UScalar.cast .U64 x.val[i.val]!.val[k.val]!) c).val = cell x i.val k.val + c.val := by
      rw [wadd, up64]; unfold cell at *; dsimp only at h2; omega
    refine (spec_ok _).2 ⟨_, rfl, rfl, fun j hj => ?_, ?_, carry_step h3 w (and27 _) (srl_val _ _) rfl (fun j hj => ?_) ?_⟩
    · rw [at_set _ _ hi]; split
      · rw [and27]; omega
      · exact h1 _ (by omega)
    · rw [srl_val, w]; dsimp only at h2; omega
    · rw [at_set _ _ hi, if_neg (by omega)]
    · rw [at_set _ _ hi, if_pos rfl]
  · rintro it it' ⟨_, s, c⟩ e h
    simp only [zq.four.Four.residues_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa only [show (5#usize).val = 5 by simp] using h⟩
theorem fold_limbs {s0 s1 s2 s3 s4 c T a b d : ℕ} (h0 : s0 < 2 ^ 27) (h1 : s1 < 2 ^ 27) (h2 : s2 < 2 ^ 27) (h3 : s3 < 2 ^ 27) (h4 : s4 < 2 ^ 27) (hc : c ≤ 2 ^ 5)
    (hT : T = (s4 / 2 ^ 24 ||| c * 2 ^ 3 % 2 ^ 64) % 2 ^ 32) (ha : a = ((s0 ||| s1 % 2 ^ 17 * 2 ^ 27 % 2 ^ 64) + T * 10239 % 2 ^ 64) % 2 ^ 64)
    (hb : b = ((s1 / 2 ^ 17 ||| s2 * 2 ^ 10 % 2 ^ 64 ||| s3 % 2 ^ 7 * 2 ^ 37 % 2 ^ 64) + a / 2 ^ 44) % 2 ^ 64)
    (hd : d = ((s3 / 2 ^ 7 ||| s4 % 2 ^ 24 * 2 ^ 20 % 2 ^ 64) + b / 2 ^ 44) % 2 ^ 64) :
    d < 2 ^ 45 ∧ a % 2 ^ 44 + 2 ^ 44 * (b % 2 ^ 44) + 2 ^ 88 * d < 2 * (2 ^ 132 - 10239) ∧
      ((a % 2 ^ 44 + 2 ^ 44 * (b % 2 ^ 44) + 2 ^ 88 * d : ℕ) : ZQ) = (s0 + 2 ^ 27 * s1 + 2 ^ 54 * s2 + 2 ^ 81 * s3 + 2 ^ 108 * s4 + 2 ^ 135 * c : ℕ) := by
  rw [mod64 (by omega), or_up (by omega), mod32 (by omega)] at hT
  rw [mod64 (a := _ * 2 ^ 27) (by omega), or_up h0, mod64 (a := T * _) (by omega), mod64 (by omega)] at ha
  rw [mod64 (a := _ * 2 ^ 10) (by omega), mod64 (a := _ * 2 ^ 37) (by omega), or_up (lo := s1 / _) (by omega), or_up (by omega), mod64 (by omega)] at hb
  rw [mod64 (a := _ * 2 ^ 20) (by omega), or_up (by omega), mod64 (by omega)] at hd
  exact ⟨by omega, by omega, cast_eq (k := T) (l := 0) (by omega)⟩
/-- What the first pass leaves in lane l: the choice under the mask gives the least residue. -/
def Chosen (x y : Grid .U64 3#usize) (m : Array U64 4#usize) (l : ℕ) (v : ZQ) : Prop :=
  let g (i : ℕ) := cell x i l ^^^ (at' m l &&& (cell x i l ^^^ cell y i l))
  g 0 < 2 ^ 44 ∧ g 1 < 2 ^ 44 ∧ g 2 < 2 ^ 44 ∧ g 0 + 2 ^ 44 * g 1 + 2 ^ 88 * g 2 = v.val
theorem low_bits (x : U64) : (x &&& 131071#u64).val = x.val % 2 ^ 17 ∧ (x &&& 127#u64).val = x.val % 2 ^ 7 ∧ (x &&& 16777215#u64).val = x.val % 2 ^ 24 :=
  ⟨Scalar.and_low rfl, Scalar.and_low rfl, Scalar.and_low rfl⟩
theorem residues_spec {x w} (hx : IsFour (2 ^ 32) x w) : zq.four.Four.residues x ⦃ r => ∀ l < 4, IsZ r.val[l]! (w l) ⦄ := by
  unfold zq.four.Four.residues zq.four.Four.residues_loop0
  rw [lanes_eq]
  have z0 : (0#usize).val = 0 := rfl
  have z1 : (1#usize).val = 1 := by simp
  have z2 : (2#usize).val = 2 := by simp
  have z3 : (3#usize).val = 3 := by simp
  refine spec_bind (index_loop _ (fun m (σ : zq.four.Four × Grid .U64 3#usize × Grid .U64 3#usize × Array U64 4#usize) => x = σ.1 ∧
    ∀ l < m, Chosen σ.2.1 σ.2.2.1 σ.2.2.2 l (w l)) (fun σ => ∀ l < 4, Chosen σ.1 σ.2.1 σ.2.2 l (w l)) _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_) ?_
  · rintro k it it' ⟨_, p, q, m⟩ hk e ⟨rfl, h1⟩
    have hk' : k.val < 4 := by simpa using hk
    simp only [zq.four.Four.residues_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (carry_limbs x k hk _) ?_
    rintro ⟨_, s, c⟩ ⟨rfl, a1, a2, a3⟩
    simp (disch := first | assumption | decide) only [bind_tc_ok, uncurry_apply_pair, idx, imut, upd, lift, low44_eq, srl_7, srl_17, srl_24, srl_44, sll_3, sll_10, sll_20, sll_27, sll_37,
      core.num.U64.wrapping_neg]
    generalize hA : core.num.U64.wrapping_add (s.val[(0#usize).val]! ||| _) _ = A
    generalize hB : core.num.U64.wrapping_add (_ ||| _ ||| _) (srl A 44) = B
    generalize hD : core.num.U64.wrapping_add (_ ||| _) (srl B 44) = D
    generalize hp : Std.Array.set (Std.Array.set _ 1#usize _) 2#usize _ = p'
    have cp (i l) : cell p' i l = if l = k.val then (if i = 2 then D.val else if i = 1 then B.val % 2 ^ 44 else if i = 0 then A.val % 2 ^ 44 else cell p i l) else cell p i l := by
      rw [← hp]; simp (disch := first | assumption | decide) only [cell_set]
      by_cases c : l = k.val <;> simp only [z0, z1, z2, and44, c, and_true, and_false, if_true, if_false]
    have f := fold_limbs (a1 0 (by omega)) (a1 1 (by omega)) (a1 2 (by omega)) (a1 3 (by omega)) (a1 4 (by omega)) a2 rfl (a := A.val) (b := B.val) (d := D.val) ?_ ?_ ?_
    rotate_left
    · rw [← hA]; simp only [wadd, wmul, up64, to32, UScalar.val_or, sll_val, srl_val, (low_bits _).1, fold_val, z0, z1, four_val, at']
    · rw [← hB]; simp only [wadd, UScalar.val_or, sll_val, srl_val, (low_bits _).2.1, z1, z2, z3, at']
    · rw [← hD]; simp only [wadd, UScalar.val_or, sll_val, srl_val, (low_bits _).2.2, z3, four_val, at']
    clear hA hB hD hp
    refine (spec_ok _).2 ⟨_, rfl, rfl, fun l hl => ?_⟩
    unfold Chosen
    simp (disch := first | assumption | decide) only [cell_set, at_set]
    simp only [z0, z1, z2]
    by_cases c : l = k.val
    · subst c
      have c0 := cp 0 k.val; have c1 := cp 1 k.val; have c2 := cp 2 k.val
      simp only [if_true, if_false, Nat.reduceEqDiff] at c0 c1 c2
      have v : (w k.val).val = (A.val % 2 ^ 44 + 2 ^ 44 * (B.val % 2 ^ 44) + 2 ^ 88 * D.val) % Q := by
        rw [← ZMod.val_natCast, f.2.2, ← (hx _ hk').2, show ∑ i ∈ range 5, 2 ^ (27 * i) * (x.val[i]!.val[k.val]!).val = weighed 5 (cell x · k.val) from rfl, ← a3]
        simp only [weighed, sum_range_succ, range_zero, sum_empty, zero_add, Nat.reduceMul, pow_zero, one_mul]
      rw [v]
      refine settle_nat (by omega) (by omega) f.1 f.2.1 rfl rfl rfl rfl ?_ ?_ ?_
      all_goals
        have neg (u : U64) : (⟨-u.bv⟩ : U64).val = (2 ^ 64 - u.val) % 2 ^ 64 := BitVec.toNat_neg u.bv
        unfold cell at c0 c1 c2
        simp only [and_true, if_true, if_false, Nat.reduceEqDiff, cell, c0, c1, c2, neg, and44, wadd, srl_val, fold_val]
    · have := h1 l (by omega)
      simp only [c, and_false, if_false, cp]
      exact this
  · rintro it it' ⟨_, p, q, m⟩ e ⟨rfl, h1⟩
    simp only [zq.four.Four.residues_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rw [four_val] at h1; exact h1⟩
  · rintro ⟨p, q, m⟩ h
    simp only [uncurry_apply_pair, core.hint.black_box, bind_tc_ok]
    unfold zq.four.Four.residues_loop1
    refine index_loop _ (fun n (o : Array zq.Zq 4#usize) => ∀ l < n, IsZ o.val[l]! (w l)) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro k it it' o hk e h1
      have hk' : k.val < 4 := by simpa using hk
      simp only [zq.four.Four.residues_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
      unfold zq.four.Four.residues_loop1_loop0
      let g (i : ℕ) := cell p i k.val ^^^ (at' m k.val &&& (cell p i k.val ^^^ cell q i k.val))
      refine spec_bind (index_loop _ (fun n (o' : Array zq.Zq 4#usize) => (∀ l, l ≠ k.val → o'.val[l]! = o.val[l]!) ∧ ∀ i < n, at' o'.val[k.val]! i = g i)
        (fun o' => (∀ l, l ≠ k.val → o'.val[l]! = o.val[l]!) ∧ ∀ i < 3, at' o'.val[k.val]! i = g i) _ _ _ (by simp) ⟨by simp, by simp⟩ ?_ ?_) ?_
      · intro i it it' o' hi e ⟨h2, h3⟩
        simp (disch := first | assumption | decide) only [zq.four.Four.residues_loop1_loop0.body, e, bind_tc_ok, uncurry_apply_pair, idx, imut, upd, lift]
        refine (spec_ok _).2 ⟨_, rfl, fun l hl => ?_, fun j hj => ?_⟩
        · rw [Array.set_val_eq, get_set _ _ _ _ (by simpa using hk), if_neg hl, h2 l hl]
        · rw [Array.set_val_eq, get_set _ _ _ _ (by simpa using hk), if_pos rfl, at_set _ _ hi]
          split
          · next c => subst c; rw [UScalar.val_xor, UScalar.val_and, UScalar.val_xor]; rfl
          · exact h3 j (by omega)
      · intro it it' o' e h2
        simp only [zq.four.Four.residues_loop1_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
        exact (spec_ok _).2 ⟨_, rfl, by rw [z3] at h2; exact h2⟩
      · intro o' ⟨h2, h3⟩
        refine (spec_ok _).2 ⟨_, rfl, fun l hl => ?_⟩
        by_cases c : l = k.val
        · subst c
          obtain ⟨a, b, d, ez⟩ := three o'.val[k.val]!
          obtain ⟨g0, g1, g2, g3⟩ := h _ hk'
          have e0 := h3 0 (by omega); have e1 := h3 1 (by omega); have e2 := h3 2 (by omega)
          rw [ez] at e0 e1 e2 ⊢
          replace e0 : a.val = g 0 := e0
          replace e1 : b.val = g 1 := e1
          replace e2 : d.val = g 2 := e2
          refine IsZ.to (isZ_make (n := (w k.val).val) (e0 ▸ g0) (e1 ▸ g1) (e2 ▸ g2) ?_) (cast_val _)
          rw [Nat.mod_eq_of_lt (ZMod.val_lt _), e0, e1, e2]; exact g3
        · rw [h2 l c]; exact h1 l (by omega)
    · intro it it' o e h1
      simp only [zq.four.Four.residues_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, by rw [four_val] at h1; exact h1⟩
end Refine.GlazeLasting.Arith.Own
