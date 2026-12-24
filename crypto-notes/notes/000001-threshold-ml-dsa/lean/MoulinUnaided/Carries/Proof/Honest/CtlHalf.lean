import MoulinUnaided.Carries.Proof.Honest.CtlCore
import MoulinUnaided.Carries.Proof.Honest.CtlJoin
import MoulinUnaided.Proof.EngineWitness.CtlHalf
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Witness.Ctl
open Classical Finset
open scoped ENNReal
attribute [local irreducible] Z co poly strand
namespace Half

theorem half_testsC (hO : OwnRC) {D : Scene four} {τ : Tape four} {c : Coin3} (h : LastC D 0 τ c (halfRing D)) :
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
theorem needed_t14C (hG : GivenC) : NeededC .e1 (1 / 2) := by
  obtain ⟨s, hs⟩ := exists_special
  have hX := half_mild
  refine needed_ofC hG hX hs.rings hs.binding hs.eighth fun τ k hτ hgo => ?_
  have last := Plot.lastC hG hX hs.rings hτ hgo
  have hΔ : halfPlot.diffC τ k s = halfRing (halfPlot.endC τ k s) := by
    funext f
    rcases f with l | _ | _ | _ | _ | _ | _ | _
    · cases l with
      | cl e =>
        have a := halfPlot.alikeC 0 τ k (first s) 6 (by norm_num)
        exact Ξ_lk_congr a.s a.L (a.c2 le_rfl).2 e _
      | _ => rfl
    all_goals rfl
  rw [hΔ] at last
  obtain ⟨hΩ, t19, binds, claims, ko⟩ := half_testsC hG.own last
  have hκ : ∀ p ∈ (first s).pairs, Cong Q ((first s).quad p fun _ => comb) (times 4 p) ∧ size (times 4 p) ≤ 2 ^ 90 := fun p _ =>
    ⟨by rw [quad_four rfl hs.a]; exact Cong.refl _ _, (size_times (by norm_num)).trans (by norm_num)⟩
  refine ⟨Plot.fineC hG hX hs.rings hτ hgo (.inl rfl) (.inr (last.two ▸ last.t16 hG.own)) ⟨.inr binds, .inr claims, .inr ko⟩
    (.inr t19) (.inr (Plot.t20C hG hX hs.rings hτ hgo (ω := fun _ => comb) (μ := fun _ => invQ 2 • comb) (δ := times 2) hΩ hκ
      (fun p _ => ⟨?_, (size_times (by norm_num)).trans (by norm_num)⟩) rfl fun e _ => ?_)),
    Plot.lost_movedC hX (δ := times 2) (Plot.total_eqC hG hX hs.rings hτ hgo (ω := fun _ => comb) hΩ hκ rfl) ?_⟩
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
