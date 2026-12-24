import Refine.Pingo.Proof.Rests.Model
import Refine.Pingo.Proof.Shape.Load
/-! # The check of all rests -/
noncomputable section
namespace Refine.Pingo.Rs
open Aeneas Aeneas.Std Aeneas.Std.WP Rust Classical pingo Result
open Common (Bytes Dig Fq Pair)
open _root_.Pingo
open Finset

open Coin (Row)
open _root_.Pingo.Relation (spin adjoint)
abbrev Half := Std.Array I128 128#usize
theorem square_value {a : Poly} {x : Fin 256 → ℤ} (ha : ∀ k : Fin 256, (a.val[k.val]!).val = x k) (bx : ∀ i, |x i| ≤ 330301440) {out : Half} {o : Fin 128 → ℤ}
    (ho : ∀ k : Fin 128, (out.val[k.val]!).val = o k) (bo : ∀ t, |o t| ≤ 2 ^ 100) :
    shape.add_square a out ⦃ r => ∀ t : Fin 128, (r.val[t.val]!).val = o t + spin x (adjoint x) (t.castLE (by omega)) ⦄ :=
  Sh.add_square_spec ha bx ho bo
theorem square_total (a : Poly) (out : Half) : shape.add_square a out ⦃ _ => True ⦄ := by
  have K : params.KAPPA = 128#usize := by simp [params.KAPPA]
  unfold shape.add_square
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.new, bind_tc_ok, lift, K]
  step as ⟨s, back, s1, s2, s3⟩
  step as ⟨s', hs'⟩
  have one (x) : shape.add_square_loop0 ⟨0#usize, 128#usize⟩ a x ⦃ _ => True ⦄ := by
    unfold shape.add_square_loop0
    refine index_loop _ (fun _ _ => True) _ _ _ _ (by simp) trivial ?_ ?_
    · rintro i it it' y hi e -
      have hi : i.val < 128 := hi
      simp only [shape.add_square_loop0.body, e, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, core.num.I32.wrapping_neg]
      step as ⟨u, hu⟩; step as ⟨j, hj⟩; step as ⟨w, hw⟩
      exact ⟨_, rfl⟩
    · rintro it it' y e -
      simp [shape.add_square_loop0.body, e]
  step with one as ⟨long⟩
  unfold shape.add_square_loop1
  refine index_loop _ (fun _ _ => True) _ _ _ _ (by simp) trivial ?_ ?_
  · rintro t it it' y ht e -
    have ht : t.val < 128 := ht
    simp only [shape.add_square_loop1.body, e, bind_tc_ok, uncurry_apply_pair, core.iter.traits.iterator.Iterator.step_by.trait_default,
      core.iter.traits.iterator.Iterator.step_by.default, show ¬ (64#usize).val = 0 by simp, if_false]
    have row : shape.add_square_loop1_loop0 ⟨⟨0#usize, 256#usize⟩, 64#usize⟩ a y long t ⦃ _ => True ⦄ := by
      unfold shape.add_square_loop1_loop0
      refine Sq.step_loop _ (fun n _ => n % 64 = 0) _ _ _ _ _ (by simp) (by simp) rfl ?_ ?_
      · rintro f it it' r hf e f0
        have hf : f.val < 256 := hf
        have f1 : f.val ≤ 192 := by omega
        simp only [shape.add_square_loop1_loop0.body, e, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, lift]
        step as ⟨i, hi⟩; step as ⟨u, _, lu⟩; step as ⟨i1, h1⟩; step as ⟨i2, h2⟩; step as ⟨i3, h3⟩; step as ⟨v, _, lv⟩
        have inner : shape.add_square_loop1_loop0_loop0 ⟨0#usize, 64#usize⟩ u v 0#i64 ⦃ _ => True ⦄ := by
          unfold shape.add_square_loop1_loop0_loop0
          refine index_loop _ (fun _ _ => True) _ _ _ _ (by simp) trivial ?_ ?_
          · rintro c it it' w hc e -
            have hc : c.val < 64 := hc
            simp only [shape.add_square_loop1_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift]
            step as ⟨p, hp⟩; step as ⟨q, hq⟩
            exact ⟨_, rfl⟩
          · rintro it it' w e -
            simp [shape.add_square_loop1_loop0_loop0.body, e]
        step with inner as ⟨w⟩; step as ⟨p, hp⟩; step as ⟨q, hq⟩
        exact ⟨_, rfl, by simp; omega⟩
      · rintro it it' r e -
        simp [shape.add_square_loop1_loop0.body, e]
    step with row as ⟨r⟩
    exact ⟨_, rfl⟩
  · rintro it it' y e -
    simp [shape.add_square_loop1.body, e]

variable {N M E : ℕ} {t c : ℕ → Z}
def most (D : ℤ) (j : ℕ) : ℤ := (if j < 5 then 128 else 32) * D
def polyOf (y : ℕ → ℕ → ℕ → ℤ) (a j : ℕ) : Fin 256 → ℤ := fun k => restOf (y j a k)
def squares (y : ℕ → ℕ → ℕ → ℤ) (lo hi a : ℕ) (t : Fin 128) : ℤ := ∑ j ∈ Ico lo hi, spin (polyOf y a j) (adjoint (polyOf y a j)) (t.castLE (by omega))
theorem part_spec (hw : Words64) (R : ramp.rests.Rests) (h : IsSums R.sums N M E t c) (i : Fin N) (hi : R.sums.party.val = i) {n T}
    (hp : Placed i M n R.at T) (hn : n < 2 ^ 21) (n0 : 0 < n) (wide : Prop) (js : ℕ → Prop) (hr : Room R wide n js) (lo hi' : Usize) (l1 : lo.val ≤ hi'.val)
    (l2 : hi'.val ≤ 11) (jj : ∀ j, lo.val ≤ j → j < hi'.val → js j) (l : Noises) (hl : Fine l i E) (X y : ℕ → ℕ → ℕ → ℤ)
    (hX : ∀ j, lo.val ≤ j → j < hi'.val → ∀ a < n, ∀ k < 256, cell R wide j (256 * a + k) = X j a k)
    (hy : ∀ j < 11, ∀ o, o + 16 ≤ 256 → ∀ a < n, ∀ u : Fin 16, passed t c i M n T l (X j) j o a u = y j a (o + u.val) ∧ |y j a (o + u.val)| < 2 ^ 63 - 2 ^ 20)
    (h0 : 0 ≤ R.scale.val) (h1 : R.scale.val ≤ 2580480) :
    ramp.rests.Rests.part R lo hi' l ⦃ r R' => ∃ out, r = .Ok out ∧ R'.sums = R.sums ∧ R'.scale = R.scale ∧ R'.at = R.at ∧
      Room R' wide n (fun k => js k ∧ ¬ (lo.val ≤ k ∧ k < hi'.val)) ∧ (∀ k, ¬ (lo.val ≤ k ∧ k < hi'.val) → ∀ m, cell R' wide k m = cell R wide k m) ∧
      (R'.outside.val.val < 0 ↔ R.outside.val.val < 0 ∨ ∃ j ∈ Ico lo.val hi'.val, ∃ a < n, ∃ k < 256, most R.scale.val j < |restOf (y j a k)|) ∧
      out.val.length = n ∧ ((∀ j ∈ Ico lo.val hi'.val, ∀ a < n, ∀ k < 256, |restOf (y j a k)| ≤ most R.scale.val j) →
        ∀ a < n, ∀ t : Fin 128, ((out.val.val[a]!).val[t.val]!).val = squares y lo.val hi'.val a t) ⦄ := by
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := h.sizes
  have lv : R.at.len.val = n := hp.len
  unfold ramp.rests.Rests.part
  step as ⟨r, hr'⟩
  refine h.read r R.sums.idle (by omega) s2.le fun k hk => ?_
  step with room_spec _ _ k (Array.repeat 16#usize 0#u64) (clone_arr core.clone.CloneU64 (fun _ => rfl) _) as ⟨tb, _, e1, v1⟩
  simp only [e1, branch_ok, bind_tc_ok]
  step as ⟨r2, hr2⟩
  refine h.read r2 R.sums.members (by omega) (by omega) fun k2 hk2 => ?_
  step with room_spec _ _ k2 (Array.repeat 16#usize 0#u64) (clone_arr core.clone.CloneU64 (fun _ => rfl) _) as ⟨ex, _, ex1, vx⟩
  simp only [ex1, branch_ok, bind_tc_ok]
  step with room_spec _ _ R.at.len (Array.repeat 256#usize 0#i32) (clone_arr core.clone.CloneI32 (fun _ => rfl) _) as ⟨rs, _, e2, v2⟩
  simp only [e2, branch_ok, bind_tc_ok]
  step with room_spec _ _ R.at.len (Array.repeat 128#usize 0#i128) (clone_arr core.clone.CloneI128 (fun _ => rfl) _) as ⟨ou, _, e3, v3⟩
  simp only [e3, branch_ok, bind_tc_ok]
  let Good (b : ℕ) := ∀ j ∈ Ico lo.val b, ∀ a < n, ∀ k < 256, |restOf (y j a k)| ≤ most R.scale.val j
  have lp : ramp.rests.Rests.part_loop0 ⟨lo, hi'⟩ R l R.at.len tb ex rs ou ⦃ R' out => R'.sums = R.sums ∧ R'.scale = R.scale ∧ R'.at = R.at ∧
      Room R' wide n (fun k => js k ∧ ¬ (lo.val ≤ k ∧ k < hi'.val)) ∧ (∀ k, ¬ (lo.val ≤ k ∧ k < hi'.val) → ∀ m, cell R' wide k m = cell R wide k m) ∧
      (R'.outside.val.val < 0 ↔ R.outside.val.val < 0 ∨ ∃ j ∈ Ico lo.val hi'.val, ∃ a < n, ∃ k < 256, most R.scale.val j < |restOf (y j a k)|) ∧
      out.val.length = n ∧ (Good hi'.val → ∀ a < n, ∀ t : Fin 128, ((out.val.val[a]!).val[t.val]!).val = squares y lo.val hi'.val a t) ⦄ := by
    unfold ramp.rests.Rests.part_loop0
    refine index_loop _ (fun b (x : ramp.rests.Rests × Lines × Lines × zeroize.Zeroizing (alloc.vec.Vec Poly) × zeroize.Zeroizing (alloc.vec.Vec Half)) =>
      lo.val ≤ b ∧ x.2.2.1.val.length = lines (N - 1) E ∧ x.1.sums = R.sums ∧ x.1.scale = R.scale ∧ x.1.at = R.at ∧ Room x.1 wide n (fun k => js k ∧ ¬ (lo.val ≤ k ∧ k < b)) ∧
      (∀ k, ¬ (lo.val ≤ k ∧ k < b) → ∀ m, cell x.1 wide k m = cell R wide k m) ∧
      (x.1.outside.val.val < 0 ↔ R.outside.val.val < 0 ∨ ∃ j ∈ Ico lo.val b, ∃ a < n, ∃ k < 256, most R.scale.val j < |restOf (y j a k)|) ∧
      x.2.1.val.length = lines (N - 1) M ∧ x.2.2.2.1.val.length = n ∧ x.2.2.2.2.val.length = n ∧
      (Good b → ∀ a < n, ∀ t : Fin 128, ((x.2.2.2.2.val.val[a]!).val[t.val]!).val = squares y lo.val b a t ∧ |squares y lo.val b a t| ≤ b * 2 ^ 66))
      _ _ _ _ l1 ⟨le_rfl, by simp [vx, hk2, s3, ← s1, hr2], rfl, rfl, rfl, ⟨hr.1, hr.2.1, fun j hj q => hr.2.2 j hj q.1⟩, fun _ _ _ => rfl, by simp, by simp [v1, hk, s2, ← s1, hr'],
        by simp [v2, ← lv], by simp [v3, ← lv], fun _ a ha t => ?_⟩ ?_ ?_
    · dsimp only
      rw [v3, getElem!_pos _ a (by simpa [← lv] using ha), List.getElem_replicate, getElem!_pos _ _ (by simp)]
      simp only [Array.repeat_val, List.getElem_replicate, squares, Ico_self, sum_empty, abs_zero]
      exact ⟨rfl, by positivity⟩
    · rintro j it it' ⟨S, tb, xa, rs, ou⟩ hj e ⟨g0, gx, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩
      simp only [ramp.rests.Rests.part_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
        alloc.vec.Vec.deref_mut]
      dsimp only at gx g1 g2 g3 g4 g5 g6 g7 g8 g9 g10
      step with polynomial_spec hw S (g1 ▸ h) i (g1 ▸ hi) (g3 ▸ hp) hn n0 wide _ g4 j (by omega) ⟨jj j g0 hj, by omega⟩ l hl (X j) (y j)
        (fun a ha k hk => by rw [g5 j (by omega), hX j g0 hj a ha k hk]) (hy j (by omega)) (g2 ▸ h0) (by rw [g2]; omega) tb.val.slice g7 rs.val.slice g8 xa gx
        as ⟨S', tb', xb, rs', fx, f1, f2, f3, f4, f5, f6, f7, f8, f9⟩
      have sq : ramp.rests.Rests.part_loop0_loop0 ⟨0#usize, R.at.len⟩ ⟨⟨rs'⟩⟩ ou ⦃ o => o.val.length = n ∧ (Good (j.val + 1) →
          ∀ a < n, ∀ t : Fin 128, ((o.val.val[a]!).val[t.val]!).val = squares y lo.val (j.val + 1) a t) ⦄ := by
        unfold ramp.rests.Rests.part_loop0_loop0
        refine index_loop _ (fun b (o : zeroize.Zeroizing (alloc.vec.Vec Half)) => o.val.length = n ∧ (Good (j.val + 1) → ∀ a < n, ∀ t : Fin 128,
          ((o.val.val[a]!).val[t.val]!).val = squares y lo.val (if a < b then j.val + 1 else j.val) a t)) _ _ _ _ (by simp)
          ⟨g9, fun q a ha t => by simpa using (g10 (fun j' m => q j' (by simp at m ⊢; omega)) a ha t).1⟩ ?_ ?_
        · rintro a it it' o ha e ⟨q1, q2⟩
          simp only [ramp.rests.Rests.part_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
            zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
          have ha : a.val < n := lv ▸ ha
          step with Sto.uget (⟨rs'⟩ : alloc.vec.Vec Poly) a (by show _ < rs'.length; omega) as ⟨p, ep⟩
          step with Sto.umut o.val a (by show _ < o.val.length; omega) as ⟨w, back, ew, hb⟩
          have both : shape.add_square p w ⦃ r => Good (j.val + 1) → ∀ t : Fin 128, (r.val[t.val]!).val = squares y lo.val (j.val + 1) a t ⦄ := by
            by_cases q : Good (j.val + 1)
            · have b (k : Fin 256) : |polyOf y a j k| ≤ 330301440 := (q j (by simp; omega) a ha k k.2).trans (by unfold most; split <;> omega)
              refine spec_mono (square_value (x := polyOf y a j) (o := squares y lo.val j.val a) (fun k => ?_) b (fun t => by rw [ew, q2 q a ha t, if_neg (lt_irrefl _)])
                fun t => ?_) fun r hr _ t => by rw [hr, squares, squares, sum_Ico_succ_top g0]
              · have := abs_le.1 (b k)
                rw [ep]; exact (f8 a ha k k.2).trans (Int.bmod_eq_of_le (by unfold polyOf at this; omega) (by unfold polyOf at this; omega))
              · have := (g10 (fun j' m => q j' (by simp at m ⊢; omega)) a ha t).2; omega
            · exact spec_mono (square_total p w) fun _ _ c => absurd c q
          step with both as ⟨r, hr⟩
          refine ⟨_, rfl, by simpa [hb] using q1, fun q b hb' t => ?_⟩
          rw [hb, Sto.bang_set _ _ _ _ (by show _ < o.val.length; omega)]
          split
          · next c => rw [c, if_pos (by omega), hr q]
          · rw [q2 q b hb' t]; simp only [show b < a.val + 1 ↔ b < a.val by omega]
        · rintro it it' o e ⟨q1, q2⟩
          simp only [ramp.rests.Rests.part_loop0_loop0.body, e, bind_tc_ok]
          exact (spec_ok _).2 ⟨_, rfl, q1, fun q a ha t => by rw [q2 q a ha t, if_pos (lv ▸ ha)]⟩
      step with sq as ⟨o, o1, o2⟩
      refine ⟨(_, _, _, _, _), rfl, by omega, fx, f1.trans g1, f2.trans g2, f3.trans g3, ⟨f4.1, f4.2.1, fun k hk q => f4.2.2 k hk ⟨q.1, by omega, by omega⟩⟩,
        fun k hk m => by rw [f5 k (by omega), g5 k (by omega)], ?_, f6, f7, o1, fun q a ha t => ⟨o2 q a ha t, ?_⟩⟩
      · rw [f9, g6, g2, or_assoc, Nat.Ico_succ_right_eq_insert_Ico g0]
        simp only [mem_insert, exists_eq_or_imp, most]
        exact or_congr_right or_comm
      · have b (k : Fin 256) : |polyOf y a j k| ≤ 330301440 := (q j (by simp; omega) a ha k k.2).trans (by unfold most; split <;> omega)
        have := Dr.spin_le b (y := adjoint (polyOf y a j)) (B := 330301440) (fun k => by unfold adjoint; split; exacts [b _, by rw [abs_neg]; exact b _])
          (t.castLE (by omega))
        have p := (g10 (fun j' m => q j' (by simp at m ⊢; omega)) a ha t).2
        rw [squares, sum_Ico_succ_top g0]
        refine (abs_add_le _ _).trans ?_
        unfold squares at p; push_cast; omega
    · rintro it it' ⟨S, tb, xa, rs, ou⟩ e ⟨-, -, g1, g2, g3, g4, g5, g6, -, -, g9, g10⟩
      simp only [ramp.rests.Rests.part_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, g1, g2, g3, g4, g5, g6, g9, fun q a ha t => (g10 q a ha t).1⟩
  step with lp as ⟨R', out, q1, q2, q3, q4, q5, q6, q7, q8⟩
  exact ⟨_, rfl, q1, q2, q3, q4, q5, q6, q7, q8⟩

theorem check_all [Keys] (hw : Words64) {d ρ} (hd : OnRow d ρ) (R : ramp.rests.Rests) (h : IsSums R.sums N M E t c) (i : Fin N) (hi : R.sums.party.val = i) {n T}
    (hp : Placed i M n R.at T) (hn : n < 2 ^ 21) (n0 : 0 < n) (wide : Prop) (hr : Room R wide n fun _ => True) (l : Noises) (hl : Fine l i E)
    (X y : ℕ → ℕ → ℕ → ℤ) (hX : ∀ j < 11, ∀ a < n, ∀ k < 256, cell R wide j (256 * a + k) = X j a k)
    (hy : ∀ j < 11, ∀ o, o + 16 ≤ 256 → ∀ a < n, ∀ u : Fin 16, passed t c i M n T l (X j) j o a u = y j a (o + u.val) ∧ |y j a (o + u.val)| < 2 ^ 63 - 2 ^ 20)
    (hs : R.scale.val = scaleOf ρ) (ho : R.outside.val.val = 0) :
    ramp.rests.Rests.check R d l ⦃ r => ∃ b, r = .Ok b ∧ (b = true ↔ ∀ a < n, (checked ρ fun j => polyOf y a j).isOk) ⦄ := by
  obtain ⟨-, -, -, -, -, -, -, z1, z2, -⟩ := Rp.sizes_of ρ hd.2
  have h0 : 0 ≤ R.scale.val := by rw [hs, scaleOf]; omega
  have h1 : R.scale.val ≤ 2580480 := by rw [hs, scaleOf]; omega
  simp only [ramp.rests.Rests.check, Dr.L_eq, Dr.K_eq, Dr.eleven, bind_tc_ok]
  step with part_spec hw R h i hi hp hn n0 wide _ hr 5#usize 11#usize (by simp) (by simp) (fun _ _ _ => trivial) l hl X y (fun j _ b => hX j b) hy h0 h1
    as ⟨_, R1, two, e, a1, a2, a3, a4, a5, a6, a7, a8⟩
  simp only [e, branch_ok, bind_tc_ok]
  step with part_spec hw R1 (a1 ▸ h) i (a1 ▸ hi) (a3 ▸ hp) hn n0 wide _ a4 0#usize 5#usize (by simp) (by simp) (fun _ _ b => by simp at b ⊢; omega) l hl X y
    (fun j _ b a ha k hk => by simp at b; rw [a5 j (by simp; omega), hX j (by omega) a ha k hk]) hy (a2 ▸ h0) (a2 ▸ h1) as ⟨_, R2, one, e', b1, b2, b3, _, _, b6, b7, b8⟩
  simp only [e', branch_ok, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, show ∀ x : I64, pingo.core.hint.black_box x = ok x from fun _ => rfl, ct.open]
  rw [a2, hs] at b6 b8; rw [hs] at a6 a8
  have out : R2.outside.val.val < 0 ↔ ∃ a < n, ¬ Ranged ρ fun j => polyOf y a j := by
    rw [b6, a6, ho]
    simp only [lt_self_iff_false, false_or, Ranged, not_forall, not_le, mem_Ico]
    refine ⟨?_, fun ⟨a, ha, j, k, b⟩ => ?_⟩
    · rintro (⟨j, hj, a, ha, k, hk, b⟩ | ⟨j, hj, a, ha, k, hk, b⟩) <;> exact ⟨a, ha, ⟨j, by omega⟩, ⟨k, hk⟩, b⟩
    · by_cases c : j.val < 5
      exacts [.inr ⟨j, by omega, a, ha, k, k.2, b⟩, .inl ⟨j, by omega, a, ha, k, k.2, b⟩]
  split
  · next c =>
    obtain ⟨a, ha, b⟩ := out.1 (by simpa using c)
    exact (spec_ok _).2 ⟨_, rfl, by simp only [Bool.false_eq_true, false_iff, not_forall]; exact ⟨a, ha, by simp [checked, b, Except.isOk, Except.toBool]⟩⟩
  · next c =>
    have ok (a) (ha : a < n) : Ranged ρ fun j => polyOf y a j := by_contra fun x => c (by simpa using out.2 ⟨a, ha, x⟩)
    have v1 := b8 fun j hj a ha k hk => ok a ha ⟨j, by simp at hj; omega⟩ ⟨k, hk⟩
    have v2 := a8 fun j hj a ha k hk => ok a ha ⟨j, by simp at hj; omega⟩ ⟨k, hk⟩
    have lv : R2.at.len.val = n := by rw [b3, a3]; exact hp.len
    have lp : ramp.rests.Rests.check_loop ⟨0#usize, R2.at.len⟩ R2.scale d two one ⦃ b => (b = true ↔ ∀ a < n, (checked ρ fun j => polyOf y a j).isOk) ⦄ := by
      unfold ramp.rests.Rests.check_loop
      refine span_scan stepsSize _ (fun b => ∀ a < b, (checked ρ fun j => polyOf y a j).isOk) _ _ _ (by simp) ?_ ?_
      · intro a it it' _ ha e q
        simp only [ramp.rests.Rests.check_loop.body, e, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
        have ha : a.val < n := lv ▸ ha
        step with Sto.uget one.val a (by show _ < one.val.length; omega) as ⟨p, ep⟩
        step with Sto.uget two.val a (by show _ < two.val.length; omega) as ⟨p', ep'⟩
        step with (shapes hw d ρ hd R2.scale (fun j => polyOf y a j) (by rw [b2, a2, hs])).2 (Array.make 2#usize [p, p']) (ok a ha) (fun s => by
          cases s
          · refine Rp.ints_of p.property fun t => (ep ▸ v1 a ha t).trans ?_
            simp [squares, Squares.energy, sum_filter, Fin.sum_univ_succ, sum_range_succ, add_assoc]
          · refine Rp.ints_of p'.property fun t => (ep' ▸ v2 a ha t).trans ?_
            simp [squares, Squares.energy, sum_filter, Fin.sum_univ_succ, sum_Ico_eq_sum_range, sum_range_succ, add_assoc]) as ⟨r, hr⟩
        cases r <;> simp only [core.result.Result.is_err, bind_tc_ok, Bool.false_eq_true, if_false, if_true]
        · exact (spec_ok _).2 (.inl ⟨rfl, fun b hb => by
            rcases Nat.lt_succ_iff_lt_or_eq.1 hb with c | rfl; exacts [q b c, hr.1 rfl]⟩)
        · exact (spec_ok _).2 (.inr ⟨_, rfl, by simp only [Bool.false_eq_true, false_iff]; exact fun x => by simpa using hr.2 (x a ha)⟩)
      · intro it it' e q
        simp only [ramp.rests.Rests.check_loop.body, e, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, by simpa [lv] using q⟩
    step with lp as ⟨b, hb⟩
    exact ⟨_, rfl, hb⟩

end Refine.Pingo.Rs
