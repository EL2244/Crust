import MoulinUnaided.Proof.EngineWitness.CtlCore
import MoulinUnaided.Proof.EngineWitness.CtlJoin
import MoulinUnaided.Proof.EngineWitness.CtlQuad
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Witness.Ctl
open Classical Finset
open scoped ENNReal
attribute [local irreducible] Z co poly strand
namespace Half

theorem geom_comb : (Z ^ 128 - 1) * comb = -2 := by
  have e : comb = ∑ i ∈ range 128, (Z ^ 128) ^ i := by
    unfold comb poly
    exact Finset.sum_congr rfl fun i _ => by rw [one_smul, pow_mul]
  rw [e, mul_geom_sum, ← pow_mul, Z_pow_16384]; norm_num
theorem shift_comb (a : ℕ) : Cong 2 (Z ^ (128 * a) * comb) comb := by
  induction a with
  | zero => rw [mul_zero, pow_zero, one_mul]; exact Cong.refl _ _
  | succ a ih =>
    rw [mul_add, mul_one, pow_add, mul_assoc]
    refine ((Cong.refl 2 _).mul ((cong_iff_smul 2 _ comb).2 ⟨-1, ?_⟩)).trans ih
    rw [← geom_comb.trans (show (-2 : O) = ((2 : ℕ) : ℤ) • (-1 : O) by simp)]; ring
theorem gamma_comb (c : Coin3) : ∃ y, challenge c * comb = (2 : ℤ) • y ∧ size y ≤ 16 := by
  have h : Cong 2 (challenge c * comb) (∑ _i : Fin 32, comb) := by
    rw [challenge, Finset.sum_mul]
    refine Cong.sum _ fun i _ => ?_
    rw [smul_mul_assoc]
    refine ((shift_comb _).smul _).trans ((cong_smul_of_modEq (b := 1) ?_ _).trans (by rw [one_smul]; exact Cong.refl _ _))
    split_ifs <;> decide
  obtain ⟨z, hz⟩ := (cong_iff_smul 2 _ _).1 h
  have e : challenge c * comb = (2 : ℤ) • (z + (16 : ℤ) • comb) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, sub_eq_iff_eq_add] at hz
    rw [hz, smul_add, smul_smul, ← natCast_zsmul]; rfl
  refine ⟨_, e, ?_⟩
  have := (size_gamma_mul c comb).trans (Nat.mul_le_mul_left 32 size_comb)
  rw [e, size_smul] at this
  exact Nat.le_of_mul_le_mul_left (this.trans_eq (by norm_num)) (show 0 < (2 : ℤ).natAbs by norm_num)
theorem two_ne : (2 : Fq) ≠ 0 := fun h => Facts.ne_zero_4096 (by rw [show (16384 : Fq) = 2 * 8192 by norm_num, h, zero_mul])
theorem cell_comb : cell comb 0 ≠ 0 := fun h => by
  have := cell_mul (Z ^ 128 - 1) comb 0
  rw [geom_comb, h, mul_zero, show (-2 : O) = (-2 : ℤ) • (1 : O) by simp, cell_smul, cell_one, mul_one] at this
  exact two_ne (by simpa using this)
theorem half_two : invQ 2 * 2 ≡ 1 [ZMOD Q] :=
  invQ_mul (IsCoprime.of_mul_left_left (y := 2) (by simpa using coprime_four))

def halfRing (B : Scene four) : Moulin.Engine.Field four → O
  | .line (.ko _) => (29 * 2 ^ 53 + 2 ^ 44 : ℤ) • comb
  | .line (.cl e) => B.Ξ e 0 0 0 fun _ => invQ 2 • comb
  | _ => 0
def times (a : ℤ) (_ : Fin 192) : O := a • comb
def halfPlot : Plot four := ⟨fun B _ _ => halfRing B, fun _ => 0, Sum.elim (fun _ => 0) fun y =>
  cell (times 2 y.1) y.2 - cell (times 4 y.1) y.2, 0⟩
theorem stride_dvd (f : Moulin.Engine.Field four) : f.stride ∣ 16384 := by
  rcases f with l | _ | _ | _ | _ | _ | l | p
  any_goals cases l
  any_goals cases p
  all_goals simp only [Field.stride, Relation.stride, Part.stride]; norm_num
theorem half_mild : halfPlot.Mild where
  ring B γ m f := by
    have z := In_zero (stride_dvd f)
    rcases f with l | _ | _ | _ | _ | _ | _ | _
    · cases l with
      | ko r => exact ⟨In_all _, fun _ => False.elim⟩
      | cl e => exact ⟨In_Ξ B e _ _ _ _, fun _ => False.elim⟩
      | _ => exact ⟨z, fun _ _ => rfl⟩
    all_goals exact ⟨z, fun _ _ => rfl⟩
  zero _ _ _ := ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  ka _ _ _ _ := (len1_le 0).trans (by rw [size_eq_zero.2 rfl]; norm_num)
  apart B B' m m' f hf _ _ _ _ _ := by
    rcases f with l | _ | _ | _ | _ | _ | _ | _
    · cases l with
      | cl e => exact absurd hf (by simp [Field.step])
      | _ => rfl
    all_goals rfl
theorem size_times {a : ℤ} (ha : a.natAbs ≤ 4) : size (a • comb) ≤ 4 := by
  rw [size_smul]; exact Nat.mul_le_mul ha size_comb
theorem nth_nil {α : Type} [Zero α] {n : ℕ} (i : ℕ) : nth (0 : Fin n → α) i = 0 := by unfold nth; split_ifs <;> rfl

theorem half_tests (hO : OwnR) {D : Scene four} {τ : Tape four} {c : Coin3} (h : Last D 0 τ c (halfRing D)) :
    (∀ r, D.Ω r = τ.os r + τ.w (.lk r) + comb) ∧ D.E6 (τ.pr D + 0) ∧
    D.Binds D.t.old D.T (challenge c) D.V (D.answer (challenge c)) ∧ (∀ e, D.err (challenge c) D.V (D.answer (challenge c)) (.cl e) = 0) ∧
    ∀ r, size (D.answer (challenge c) (.lk r)) ≤ 27 * 2 ^ 45 * D.T ∧
      size (D.err (challenge c) D.V (D.answer (challenge c)) (.ko r)) ≤ 27 * 2 ^ 45 * D.T := by
  obtain ⟨y, hy, sy⟩ := gamma_comb c
  have calm : Calmly D (challenge c) (halfRing D) (onLk fun _ => y) :=
    ⟨fun _ _ => ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl, fun _ => rfl⟩, fun _ => slip_plain _ ⟨nofun, nofun⟩ ⟨rfl, rfl⟩,
      fun _ => slip_plain _ ⟨nofun, nofun⟩ ⟨rfl, rfl⟩⟩
  obtain ⟨ans, ko⟩ := h.answer hO calm fun r => ⟨sy.trans (by norm_num), (2 ^ 45 : ℤ) • y, by
    rw [size_smul]; exact (Nat.mul_le_mul_left _ sy).trans (by norm_num), by
    have e : slip D (challenge c) (halfRing D) (onLk fun _ => y) (.ko r) = 0 + challenge c * ((29 * 2 ^ 53 + 2 ^ 44 : ℤ) • comb) -
        (D.V (.kb r) * 0 + D.V (.ka r) * 0 + Γ • y) := rfl
    rw [e, mul_smul_comm, hy, smul_smul, mul_zero, mul_zero, zero_add, zero_add, zero_add, ← sub_smul]
    exact cong_smul_of_modEq (by norm_num [Int.ModEq]) _⟩
  refine ⟨fun r => ?_, h.t19 hO fun e he => ?_, h.binds hO calm ans rfl (fun _ _ => slip_plain _ ⟨nofun, nofun⟩ ⟨rfl, rfl⟩)
    (slip_plain _ ⟨nofun, nofun⟩ ⟨rfl, rfl⟩), h.claims hO ans fun e => slip_cl (In_gamma c) e rfl (fun _ => rfl) ?_ rfl
      fun p => ?_, ko⟩
  · obtain ⟨sA, B, sB, hB⟩ := h.ko_own hO r
    have sA' := (size_add_le _ _).trans (Nat.add_le_add sA size_comb)
    have sB' : size (B - (29 * 2 ^ 53 - 2 ^ 44 : ℤ) • comb) ≤ 54 * 2 ^ 37 + (29 * 2 ^ 53 - 2 ^ 44) * 1 := by
      refine (size_sub_le _ _).trans (Nat.add_le_add sB ?_)
      rw [size_smul]
      exact Nat.mul_le_mul (by norm_num) size_comb
    refine (Sum.gap_read ?_ sA' sB' (by norm_num) (by norm_num)).2
    rw [h.V]
    refine (hB.add (Cong.refl _ _)).trans ?_
    have e : Γ • (τ.os r + τ.w (.lk r)) + B + halfRing D (.line (.ko r)) =
        Γ • (τ.os r + τ.w (.lk r) + comb) + (B - (29 * 2 ^ 53 - 2 ^ 44 : ℤ) • comb) := by
      show _ + (29 * 2 ^ 53 + 2 ^ 44 : ℤ) • comb = _
      simp only [Γ, zsmul_eq_mul]; push_cast; ring
    rw [e]; exact Cong.refl _ _
  · show co (D.Ξ e 0 0 0 _) 0 ≡ _ [ZMOD _]
    simp only [Ξ_bridge D he, co_zero, nth_nil, Pi.zero_apply, mul_zero, Finset.sum_const_zero]; rfl
  · funext s; cases s <;> rfl
  · rw [← quad_mul D (In_all _)]
    refine quad_congr D p fun r => ?_
    have e : (challenge c • fun _ : Fin 1 => invQ 2 • comb) r = (invQ 2 * 2) • y := by
      rw [← smul_smul, ← hy, ← mul_smul_comm]; rfl
    rw [e]
    exact ((cong_smul_of_modEq half_two _).trans (by rw [one_smul]; exact Cong.refl _ _)).symm
end Half

open MoulinUnaided.Engine.Witness.Ctl.Half in
theorem needed_t14 (hG : Given) : Needed .e1 (1 / 2) := by
  obtain ⟨s, hs⟩ := exists_special
  have hX := half_mild
  refine needed_of hG hX hs.rings hs.binding hs.eighth fun τ k hτ hgo => ?_
  have last := Plot.last hG hX hs.rings hτ hgo
  have hΔ : halfPlot.diff τ k s = halfRing (halfPlot.end τ k s) := by
    funext f
    rcases f with l | _ | _ | _ | _ | _ | _ | _
    · cases l with
      | cl e =>
        have a := halfPlot.alike 0 τ k (first s) 6 (by norm_num)
        exact Ξ_lk_congr a.s a.L (a.c2 le_rfl).2 e _
      | _ => rfl
    all_goals rfl
  rw [hΔ] at last
  obtain ⟨hΩ, t19, binds, claims, ko⟩ := half_tests hG.own last
  have hκ : ∀ p ∈ (first s).pairs, Cong Q ((first s).quad p fun _ => comb) (times 4 p) ∧ size (times 4 p) ≤ 2 ^ 90 := fun p _ =>
    ⟨by rw [quad_four rfl hs.a]; exact Cong.refl _ _, (size_times (by norm_num)).trans (by norm_num)⟩
  refine ⟨Plot.fine hG hX hs.rings hτ hgo (.inl rfl) (.inr (last.two ▸ last.t16 hG.own)) ⟨.inr binds, .inr claims, .inr ko⟩
    (.inr t19) (.inr (Plot.t20 hG hX hs.rings hτ hgo (ω := fun _ => comb) (μ := fun _ => invQ 2 • comb) (δ := times 2) hΩ hκ
      (fun p _ => ⟨?_, (size_times (by norm_num)).trans (by norm_num)⟩) rfl fun e _ => ?_)),
    Plot.lost_moved hX (δ := times 2) (Plot.total_eq hG hX hs.rings hτ hgo (ω := fun _ => comb) hΩ hκ rfl) ?_⟩
  · have e : (4 : ℤ) • (comb - invQ 2 • comb) = (4 - 2 * (invQ 2 * 2)) • comb := by
      simp only [zsmul_eq_mul]; push_cast; ring
    rw [quad_four rfl hs.a, Pi.sub_apply, e]
    exact cong_smul_of_modEq ((Int.ModEq.refl 4).sub (half_two.mul_left 2)) _
  · rw [hΔ]
    have e0 : (fun l : Fin 3 => k.2.1.2 l (.inr 0) * halfPlot.ε) = 0 := funext fun _ => mul_zero _
    rw [e0, nth_nil, ZMod.val_zero, Nat.cast_zero, ite_self, add_zero]; rfl
  · rw [times, cell_smul, show halfPlot.ε = 0 from rfl, add_zero]
    exact mul_ne_zero (by simpa using two_ne) cell_comb
end MoulinUnaided.Engine.Witness.Ctl
