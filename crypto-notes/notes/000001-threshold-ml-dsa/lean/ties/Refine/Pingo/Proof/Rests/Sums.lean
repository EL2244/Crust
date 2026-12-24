import Refine.Pingo.Proof.Rests.Pass
import Refine.Glaze.Proof.Rotation.Loops
import Mathlib.Algebra.Group.ForwardDiff
/-! # The lines and terms of a party -/
noncomputable section
namespace Refine.Pingo.Rs
open Aeneas Aeneas.Std Aeneas.Std.WP Rust Classical pingo Result
open Common (Bytes Dig Fq Pair)
open _root_.Pingo
open Finset

open Coin (Row)
def diff (w : ℕ → Z) (a j : ℕ) : Z := (fwdDiff 1)^[a] w j
theorem diff_succ (w : ℕ → Z) (a j : ℕ) : diff w (a + 1) j = diff w a (j + 1) - diff w a j := by
  rw [diff, Function.iterate_succ_apply']; rfl
theorem diff_terms (w : ℕ → Z) (n : ℕ) : Terms (diff w · 0) w n := fun j _ => by
  have := shift_eq_sum_fwdDiff_iter 1 w j 0
  simp only [zero_add, smul_eq_mul, mul_one, nsmul_eq_mul] at this
  exact this.symm

theorem terms_spec (v : alloc.vec.Vec U64) (w : ℕ → Z) (h0 : 0 < v.length) (hw : ∀ j < v.length, z v.val[j]! = w j) :
    ramp.rests.terms v ⦃ u => u.length = v.length ∧ ∀ a < v.length, z u.val[a]! = diff w a 0 ⦄ := by
  unfold ramp.rests.terms ramp.rests.terms_loop0
  refine index_loop _ (fun a (u : alloc.vec.Vec U64) => 0 < a ∧ u.length = v.length ∧ ∀ j < v.length, z u.val[j]! = diff w (min j (a - 1)) (j - min j (a - 1)))
    _ _ _ _ (by simp at h0 ⊢; omega) ⟨by simp, rfl, by simpa [diff] using hw⟩ ?_ ?_
  · rintro a it it' u ha e ⟨a0, h1, h2⟩
    simp only [ramp.rests.terms_loop0.body, e, bind_tc_ok, uncurry_apply_pair, core.iter.traits.iterator.Iterator.rev.trait_default,
      core.iter.traits.iterator.Iterator.rev.default]
    have ha : a.val < v.length := by simpa using ha
    have inner : ramp.rests.terms_loop0_loop0 ⟨⟨a, u.len⟩⟩ u ⦃ y => y.length = v.length ∧
        ∀ j < v.length, z y.val[j]! = diff w (min j a.val) (j - min j a.val) ⦄ := by
      unfold ramp.rests.terms_loop0_loop0
      refine loop.spec_decr_nat (fun x => x.1.iter.end.val) (fun x => x.1.iter.start = a ∧ a.val ≤ x.1.iter.end.val ∧ x.1.iter.end.val ≤ v.length ∧
        x.2.length = v.length ∧ ∀ j < v.length, z x.2.val[j]! = if x.1.iter.end.val ≤ j then diff w a.val (j - a.val) else
          diff w (min j (a.val - 1)) (j - min j (a.val - 1))) _ _ _ ?_
        ⟨rfl, by simp at h1 ha ⊢; omega, by simp at h1 ⊢; omega, h1, fun j hj => by rw [if_neg (by simp at h1 hj ⊢; omega)]; exact h2 j hj⟩
      rintro ⟨it, y⟩ ⟨g1, g2, g3, g4, g5⟩
      dsimp only at g1 g2 g3 g4 g5
      obtain ⟨⟨o, it2⟩, e, c', c⟩ := spec_imp_exists (Glaze.Rotation.next_down it)
      simp only [ramp.rests.terms_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift]
      rw [g1] at c c'
      split at c
      · obtain ⟨rfl, c⟩ := c
        simp only [alloc.vec.Vec.length] at g3 g4 g5 ha
        step as ⟨x, hx⟩; step as ⟨k, hk⟩; step as ⟨x', hx'⟩; step as ⟨_, back, _, hb⟩
        refine ⟨c', by omega, by simp only [alloc.vec.Vec.length]; omega, by simpa [hb] using g4, fun j hj => ?_, by omega⟩
        by_cases ej : j = it2.iter.end.val
        · have p1 := g5 j hj; have p2 := g5 (j - 1) (by omega)
          rw [if_neg (by omega), getElem!_pos y.val _ (by omega)] at p1 p2
          rw [if_pos ej.ge, hb]
          simp only [alloc.vec.Vec.set_val_eq, ← ej]
          rw [getElem!_pos _ _ (by simp; omega), List.getElem_set_self, z_sub, hx, hx']
          simp only [← ej, show k.val = j - 1 by omega, p1, p2]
          obtain ⟨b, hb⟩ : ∃ b, a.val = b + 1 := ⟨a.val - 1, by omega⟩
          rw [hb, diff_succ, Nat.add_sub_cancel, min_eq_right (by omega), min_eq_right (by omega)]
          congr 2 <;> omega
        · have := g5 j hj
          simp only [hb, alloc.vec.Vec.set_val_eq, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm ej)] at this ⊢
          rw [this]; simp only [show it2.iter.end.val ≤ j ↔ it.iter.end.val ≤ j by omega]
      · subst c
        refine (spec_ok _).2 ⟨g4, fun j hj => ?_⟩
        rw [g5 j hj]
        split
        · rw [min_eq_right (by omega)]
        · rw [min_eq_left (by omega), min_eq_left (by omega)]
    step with inner as ⟨y, y1, y2⟩
    exact ⟨_, rfl, by omega, y1, y2⟩
  · rintro it it' u e ⟨-, h1, h2⟩
    simp only [ramp.rests.terms_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, h1, fun a ha => ?_⟩
    rw [h2 a ha, min_eq_left (by simp at ha ⊢; omega), Nat.sub_self]

variable {d : params.Derived} {ρ : Row} {g : ramp.Ramp}
theorem small_of : ∀ ρ ∈ Coin.rows.take 10, (∀ a < 4, (rampOf ρ).beta.getD a 0 < 2 ^ 20) ∧ ∀ k ≤ Ramp.holders ρ, 0 < k → (rampOf ρ).weight ρ k < 2 ^ 20 := by
  decide +kernel
theorem number_at (r : IsRamp g ρ) (a : ℕ) (ha : a < 4) : (g.numbers.val[7 + a]!).val = (rampOf ρ).beta.getD a 0 := by
  have := congrArg (fun l : List ℕ => l[7 + a]!) r.numbers
  rw [nats, getElem!_pos _ _ (by simp; omega), List.getElem_map] at this
  rw [getElem!_pos _ _ (by simp; omega), this]
  interval_cases a <;> rfl
theorem size_at (r : IsRamp g ρ) : (g.numbers.val[2]!).val = (rampOf ρ).s ∧ (g.numbers.val[3]!).val = (rampOf ρ).piece.1 := by
  have a := congrArg (fun l : List ℕ => l[2]!) r.numbers
  have b := congrArg (fun l : List ℕ => l[3]!) r.numbers
  rw [nats, getElem!_pos _ _ (by simp), List.getElem_map] at a b
  exact ⟨by rw [getElem!_pos _ _ (by simp), a]; rfl, by rw [getElem!_pos _ _ (by simp), b]; rfl⟩
variable (h : OnRow d ρ) (hg : ramp.Ramp.new d.row = ok (some g))
include h hg
theorem weight_spec (k : Usize) (k0 : 0 < k.val) (hk : k.val ≤ Ramp.holders ρ) : ramp.Ramp.weight g k ⦃ x => x.val = (rampOf ρ).weight ρ k.val ⦄ := by
  have r := is_ramp h hg
  obtain ⟨-, -, -, s0, s4, -, g9, -⟩ := Rp.sizes_of ρ h.2
  obtain ⟨b1, -⟩ := small_of ρ h.2
  have big := @usize_big
  unfold ramp.Ramp.weight
  step with g_spec h hg as ⟨n, hn⟩
  step as ⟨y, hy⟩
  have ey : y.val = (rampOf ρ).s := by rw [← (size_at r).1, hy, getElem!_pos _ _ (by simp)]
  simp only [lift, bind_tc_ok]
  have es : (UScalar.cast .Usize y).val = (rampOf ρ).s := by rw [UScalar.cast_val_eq, ey]; exact Nat.mod_eq_of_lt (by scalar_tac)
  generalize UScalar.cast .Usize y = size at es
  step as ⟨beta, hb, lb⟩
  unfold ramp.Ramp.weight_loop
  refine index_loop _ (fun a (x : I64) => x.val = (∑ b ∈ range a, (rampOf ρ).beta.getD b 0 * (k.val - 1).choose b *
    (Ramp.holders ρ - k.val).choose ((rampOf ρ).s - 1 - b) : ℕ) ∧ x.val ≤ a * 2 ^ 40) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro a it it' x ha e ⟨h1, h2⟩
    simp only [ramp.Ramp.weight_loop.body, e, bind_tc_ok, lift, uncurry_apply_pair]
    split
    · step as ⟨i, hi⟩; step as ⟨i1, hi1⟩; step as ⟨i2, hi2⟩
      split
      · step as ⟨i3, hi3⟩
        step with choose_spec i3 a (by scalar_tac) (by omega) as ⟨c1, hc1⟩
        step as ⟨i5, hi5⟩; step as ⟨i6, hi6⟩; step as ⟨i7, hi7⟩
        step with choose_spec i5 i7 (by scalar_tac) (by omega) as ⟨c2, hc2⟩
        have m1 : c1.val ≤ 2 ^ 8 := hc1 ▸ (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by omega) (by omega))
        have m2 : c2.val ≤ 2 ^ 8 := hc2 ▸ (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by omega) (by omega))
        have m3 := Nat.mul_le_mul m1 m2
        step as ⟨c, hc⟩; step as ⟨b, hb'⟩
        have eb : b.val = (rampOf ρ).beta.getD a.val 0 := by
          rw [← number_at r a (by omega), hb', getElem!_pos _ _ (by simp; omega)]; simp [hb]
        have ec : (UScalar.cast .U64 c).val = c.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
        generalize UScalar.cast .U64 c = c' at ec
        have m4 : b.val * c'.val ≤ 2 ^ 20 * 2 ^ 16 := Nat.mul_le_mul (by have := b1 a (by omega); omega) (by omega)
        step as ⟨p, hp⟩
        have ep : (UScalar.hcast .I64 p).val = p.val := by
          rw [UScalar.hcast_val_eq]; exact Int.bmod_eq_of_le (by simp [IScalarTy.numBits]) (by simp [IScalarTy.numBits]; omega)
        generalize UScalar.hcast .I64 p = p' at ep
        step as ⟨o, ho⟩
        refine ⟨_, rfl, ?_, by push_cast; omega⟩
        rw [sum_range_succ, ho, h1, ep, hp, ec, hc, eb, hc1, hc2, show i3.val = k.val - 1 by omega, show i5.val = Ramp.holders ρ - k.val by omega,
          show i7.val = (rampOf ρ).s - 1 - a.val by omega]
        push_cast; ring
      · refine (spec_ok _).2 ⟨_, rfl, ?_, by push_cast; omega⟩
        rw [sum_range_succ, Nat.choose_eq_zero_of_lt (n := Ramp.holders ρ - k.val) (by scalar_tac), h1]; simp
    · refine (spec_ok _).2 ⟨_, rfl, ?_, by push_cast; omega⟩
      rw [sum_range_succ, Nat.choose_eq_zero_of_lt (n := k.val - 1) (by scalar_tac), h1]; simp
  · rintro it it' x e ⟨h1, -⟩
    simp only [ramp.Ramp.weight_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [h1, es]; rfl⟩

omit h hg in
/-- The weight of a piece with j idle holders, and of a noise with j idle members. -/
def onPiece (ρ : Row) (j : ℕ) : ℤ := let k := Ramp.holders ρ - j
  if k ≤ ρ.active then (Ramp.scale ρ / k : ℕ) * 2 ^ 20 - Ramp.scale ρ * (rampOf ρ).weight ρ k else 0
omit h hg in
def onNoise (ρ : Row) (j : ℕ) : ℤ := -(Ramp.scale ρ * (rampOf ρ).beta.getD ((rampOf ρ).s - 1 - j) 0)
theorem sums_spec (i : Usize) (hi : i.val < ρ.N) : ramp.rests.Sums.new g i ⦃ s => s.party = i ∧
    IsSums s ρ.N (Ramp.holders ρ - 1) ((rampOf ρ).s - 1) (diff (onPiece ρ ·) · 0) (diff (onNoise ρ ·) · 0) ⦄ := by
  have r := is_ramp h hg
  obtain ⟨a0, a1, n25, s0, s4, sg, g9, l0, l1, -⟩ := Rp.sizes_of ρ h.2
  obtain ⟨b1, b2⟩ := small_of ρ h.2
  have big := @usize_big
  have rn := r.n; have ra := r.active; have rl := r.lcm
  unfold ramp.rests.Sums.new
  step with g_spec h hg as ⟨n, hn⟩
  step as ⟨y, hy⟩
  have ey : y.val = (rampOf ρ).s := by rw [← (size_at r).1, hy, getElem!_pos _ _ (by simp)]
  simp only [lift, bind_tc_ok]
  have es : (UScalar.cast .Usize y).val = (rampOf ρ).s := by rw [UScalar.cast_val_eq, ey]; exact Nat.mod_eq_of_lt (by scalar_tac)
  generalize UScalar.cast .Usize y = size at es
  step with alloc.vec.from_elem_spec core.clone.CloneUsize 1#usize n rfl as ⟨v, hv, lv⟩
  have cl : (core.clone.CloneallocvecVec core.clone.CloneUsize).clone v = ok v := by
    obtain ⟨s', e, q⟩ := spec_imp_exists (Slice.clone_spec (clone := core.clone.CloneUsize.clone) (s := v.slice) fun _ _ => rfl)
    show alloc.vec.CloneVec.clone _ v = _
    simp [alloc.vec.CloneVec.clone, e, ← q]
  step with alloc.vec.from_elem_spec _ v g.n cl as ⟨L, hL, lL⟩
  have one : ramp.rests.Sums.new_loop0 ⟨0#usize, g.n⟩ n L ⦃ L => L.length = ρ.N ∧ ∀ r < ρ.N, (L.val[r]!).length = n.val ∧
      ∀ k < n.val, ((L.val[r]!).val[k]!).val = lines r k ⦄ := by
    unfold ramp.rests.Sums.new_loop0
    refine index_loop _ (fun a (L : alloc.vec.Vec (alloc.vec.Vec Usize)) => L.length = ρ.N ∧ ∀ r < ρ.N, (L.val[r]!).length = n.val ∧
      ((L.val[r]!).val[0]!).val = 1 ∧ (r < a → ∀ k < n.val, ((L.val[r]!).val[k]!).val = lines r k)) _ _ _ _ (by simp)
      ⟨by omega, fun r hr => by
        rw [hL, getElem!_pos _ _ (by simp; omega), List.getElem_replicate, hv]; exact ⟨lv, by rw [getElem!_pos _ _ (by simp; omega)]; simp, nofun⟩⟩ ?_ ?_
    · rintro a it it' L ha e ⟨h1, h2⟩
      simp only [ramp.rests.Sums.new_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
      have inner : ramp.rests.Sums.new_loop0_loop0 ⟨1#usize, n⟩ L a ⦃ L' => ∃ u : alloc.vec.Vec Usize, L'.val = L.val.set a.val u ∧ u.length = n.val ∧
          ∀ k < n.val, (u.val[k]!).val = lines a.val k ⦄ := by
        unfold ramp.rests.Sums.new_loop0_loop0
        have la : a.val < L.val.length := by simp at h1; omega
        refine index_loop _ (fun m (L' : alloc.vec.Vec (alloc.vec.Vec Usize)) => 0 < m ∧ ∃ u : alloc.vec.Vec Usize, L'.val = L.val.set a.val u ∧
          u.length = n.val ∧ ∀ k < m, (u.val[k]!).val = lines a.val k) _ _ _ _ (by simp; omega)
          ⟨by simp, L.val[a.val]!, by simp [la], (h2 a (by omega)).1, fun k hk => by
            rw [show k = 0 by simp at hk; omega, (h2 a (by omega)).2.1]; simp [lines]⟩ ?_ ?_
        · rintro m it it' L' hm e ⟨m0, u, u1, u2, u3⟩
          simp only [ramp.rests.Sums.new_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
          have la' : a.val < L'.val.length := by simpa [u1] using la
          simp only [alloc.vec.Vec.length] at u2
          step as ⟨w, hw⟩
          have ew : w = u := by rw [hw]; simp only [u1, List.getElem_set_self]
          subst ew
          step as ⟨j, hj⟩; step as ⟨x, hx⟩
          have ex : x.val = lines a.val (m.val - 1) := by rw [← u3 _ (by omega), hx, getElem!_pos _ _ (by omega)]; congr 2
          have ch : (if m ≤ a then params.choose a m else ok 0#usize) ⦃ c => c.val = a.val.choose m.val ⦄ := by
            split
            · next c => exact choose_spec a m c (by omega)
            · next c => exact (spec_ok _).2 (Nat.choose_eq_zero_of_lt (Nat.lt_of_not_le c)).symm
          step with ch as ⟨c, hc⟩
          have sm : lines a.val m.val = lines a.val (m.val - 1) + a.val.choose m.val := by
            rw [lines, lines, sum_range_succ, Nat.sub_add_cancel m0]
          have := (lines_le a.val m.val).trans (Nat.pow_le_pow_right (show 0 < 2 by omega) (show a.val ≤ 25 by omega))
          step as ⟨t, ht⟩; step as ⟨w', back, hw', hb⟩
          have ew : w' = w := by rw [hw']; simp only [u1, List.getElem_set_self]
          subst ew
          step as ⟨_, back', _, hb'⟩
          refine ⟨_, rfl, by omega, w'.set m t, by simp [hb, hb', u1], by simpa using u2, fun k hk => ?_⟩
          by_cases ek : k = m.val
          · subst ek; simp only [alloc.vec.Vec.set_val_eq]; rw [getElem!_pos _ _ (by simp; omega), List.getElem_set_self]; omega
          · simpa [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm ek)] using u3 k (by omega)
        · rintro it it' L' e ⟨-, u, u1⟩
          simp only [ramp.rests.Sums.new_loop0_loop0.body, e, bind_tc_ok]
          exact (spec_ok _).2 ⟨_, rfl, u, u1⟩
      step with inner as ⟨u, L', u1, u2, u3⟩
      refine ⟨_, rfl, by simpa [u1] using h1, fun r hr => ?_⟩
      by_cases er : r = a.val
      · subst er
        rw [u1, getElem!_pos _ _ (by simp at h1 ⊢; omega), List.getElem_set_self]
        exact ⟨u2, by rw [u3 0 (by omega)]; simp [lines], fun _ => u3⟩
      · have := h2 r hr
        simp only [u1, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm er)] at this ⊢
        exact ⟨this.1, this.2.1, fun x => this.2.2 (by omega)⟩
    · rintro it it' L e ⟨h1, h2⟩
      simp only [ramp.rests.Sums.new_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h1, fun r hr => ⟨(h2 r hr).1, (h2 r hr).2.2 (by omega)⟩⟩
  step with one as ⟨L', L1, L2⟩
  step with alloc.vec.from_elem_spec core.clone.CloneU64 0#u64 n rfl as ⟨P, hP, lP⟩
  step with alloc.vec.from_elem_spec core.clone.CloneU64 0#u64 size rfl as ⟨Q, hQ, lQ⟩
  step as ⟨m, hm⟩
  replace hm : m.val = min n.val g.active.val := by rw [hm]; simp
  step as ⟨m', hm'⟩
  have two : ramp.rests.Sums.new_loop1 ⟨1#usize, m'⟩ g.n g.active g.numbers g.lcm g.piece g.noise n P ⦃ P => P.length = n.val ∧
      ∀ j < n.val, z P.val[j]! = onPiece ρ j ⦄ := by
    unfold ramp.rests.Sums.new_loop1
    refine index_loop _ (fun k (P : alloc.vec.Vec U64) => 0 < k ∧ P.length = n.val ∧
      ∀ j < n.val, z P.val[j]! = if n.val - j < k then (onPiece ρ j : Z) else 0) _ _ _ _ (by simp; omega)
      ⟨by simp, lP, fun j hj => by rw [if_neg (by simp; omega), hP, getElem!_pos _ _ (by simpa)]; simp [z]⟩ ?_ ?_
    · rintro k it it' P hk e ⟨k0, p1, p2⟩
      simp only [ramp.rests.Sums.new_loop1.body, e, bind_tc_ok, uncurry_apply_pair, lift]
      have ek : (UScalar.hcast .I64 k).val = k.val := by
        rw [UScalar.hcast_val_eq]; exact Int.bmod_eq_of_le (by simp [IScalarTy.numBits]) (by simp [IScalarTy.numBits]; omega)
      generalize UScalar.hcast .I64 k = k' at ek
      have W : ramp.WEIGHT.val = 20 := by simp [ramp.WEIGHT]
      step as ⟨q, hq⟩
      have eq : q.val = (Ramp.scale ρ / k.val : ℕ) := by rw [hq, rl, ek, Int.tdiv_eq_ediv_of_nonneg (by omega)]; simp
      have q1 : Ramp.scale ρ / k.val ≤ 2520 := (Nat.div_le_self _ _).trans l1
      step as ⟨q', hq', _⟩
      have eq' : q'.val = q.val * 2 ^ 20 := by
        rw [hq', W, Int.shiftLeft_eq, eq]; generalize Ramp.scale ρ / k.val = y at q1; exact Int.bmod_eq_of_le (by simp [I64.size, I64.numBits]; omega) (by simp [I64.size, I64.numBits]; omega)
      step with weight_spec h hg k k0 (by omega) as ⟨w, hw⟩
      have := b2 k (by omega) k0
      have m5 : g.lcm.val * w.val ≤ 2520 * 2 ^ 20 := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
      have m6 : 0 ≤ g.lcm.val * w.val := Int.mul_nonneg (by omega) (by omega)
      step as ⟨x, hx⟩; step as ⟨x', hx'⟩; step as ⟨j', hj'⟩
      simp only [alloc.vec.Vec.length] at p1
      step as ⟨_, back, _, hb⟩
      refine ⟨_, rfl, by omega, by simpa [hb] using p1, fun j hj => ?_⟩
      by_cases ej : j = j'.val
      · rw [if_pos (by omega), hb]
        simp only [alloc.vec.Vec.set_val_eq, ej]
        rw [getElem!_pos _ _ (by simp; omega), List.getElem_set_self, z_hcast, hx', hx, eq', eq, hw, rl, onPiece,
          show Ramp.holders ρ - j'.val = k.val by omega, if_pos (by omega)]
      · have := p2 j hj
        simp only [hb, alloc.vec.Vec.set_val_eq, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm ej)] at this ⊢
        rw [this]; simp only [show n.val - j < k.val + 1 ↔ n.val - j < k.val by omega]
    · rintro it it' P e ⟨-, p1, p2⟩
      simp only [ramp.rests.Sums.new_loop1.body, e, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, p1, fun j hj => ?_⟩
      rw [p2 j hj]
      split
      · rfl
      · rw [onPiece, if_neg (by omega)]; simp
  step with two as ⟨P', P1, P2⟩
  have three : ramp.rests.Sums.new_loop2 ⟨0#usize, size⟩ g.numbers g.lcm size Q ⦃ Q => Q.length = size.val ∧
      ∀ j < size.val, z Q.val[j]! = onNoise ρ j ⦄ := by
    unfold ramp.rests.Sums.new_loop2
    refine index_loop _ (fun k (Q : alloc.vec.Vec U64) => Q.length = size.val ∧ ∀ j < k, z Q.val[j]! = onNoise ρ j) _ _ _ _ (by simp)
      ⟨lQ, nofun⟩ ?_ ?_
    · rintro k it it' Q hk e ⟨p1, p2⟩
      simp only [ramp.rests.Sums.new_loop2.body, e, bind_tc_ok, uncurry_apply_pair, lift]
      step as ⟨u, hu⟩; step as ⟨i2, h2⟩; step as ⟨i3, h3⟩; step as ⟨i4, h4⟩; step as ⟨b, hb⟩
      have eb : b.val = (rampOf ρ).beta.getD ((rampOf ρ).s - 1 - k.val) 0 := by
        rw [← number_at r _ (by omega), hb, getElem!_pos _ _ (by simp; omega)]; congr 2; omega
      have := b1 ((rampOf ρ).s - 1 - k.val) (by omega)
      have eb' : (UScalar.hcast .I64 b).val = b.val := by
        rw [UScalar.hcast_val_eq]; exact Int.bmod_eq_of_le (by simp [IScalarTy.numBits]) (by simp [IScalarTy.numBits]; omega)
      generalize UScalar.hcast .I64 b = b' at eb'
      have m5 : g.lcm.val * b'.val ≤ 2520 * 2 ^ 20 := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
      have m6 : 0 ≤ g.lcm.val * b'.val := Int.mul_nonneg (by omega) (by omega)
      have m7 : u.val * b'.val = -(g.lcm.val * b'.val) := by rw [hu]; ring
      step as ⟨x, hx⟩
      simp only [alloc.vec.Vec.length] at p1
      step as ⟨_, back, _, hb⟩
      refine ⟨_, rfl, by simpa [hb] using p1, fun j hj => ?_⟩
      by_cases ej : j = k.val
      · rw [hb]
        simp only [alloc.vec.Vec.set_val_eq, ej]
        rw [getElem!_pos _ _ (by simp; omega), List.getElem_set_self, z_hcast, hx, m7, eb', eb, rl, onNoise]
      · simpa [hb, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm ej)] using p2 j (by omega)
    · rintro it it' Q e q
      simp only [ramp.rests.Sums.new_loop2.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, q⟩
  step with three as ⟨Q', Q1, Q2⟩
  step with terms_spec P' (onPiece ρ ·) (by omega) (P1 ▸ P2) as ⟨T, T1, T2⟩
  step with terms_spec Q' (onNoise ρ ·) (by omega) (Q1 ▸ Q2) as ⟨U, U1, U2⟩
  step as ⟨i3, h3⟩; step as ⟨i4, h4⟩
  exact ⟨⟨rn, by simp; omega, by simp; omega, by omega, n25, hi⟩, ⟨L1, fun r hr => ⟨by have := (L2 r hr).1; dsimp only; omega, fun k hk => (L2 r hr).2 k (by omega)⟩⟩,
    ⟨by simp only; omega, fun a ha => T2 a (by omega)⟩, by simp only; omega, fun a ha => U2 a (by omega)⟩

end Refine.Pingo.Rs
