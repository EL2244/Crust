import MoulinUnaided.Proof.EngineWitness.CtlHalf
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Witness.Ctl
open Classical Finset
open scoped ENNReal
namespace Long

def big : O := ((2 ^ 27 : ℤ) : O)
def vb : Slot four → O | .e0 r => if r = 0 then big else 0 | _ => 0
def longRing (B : Scene four) : Moulin.Engine.Field four → O
  | .ka r => if r = 0 then big else 0
  | .line (.cl e) => if e.val < 12 then B.Ξ e 0 vb 0 0 else 0
  | _ => 0
def longPlot (proj : Bool) : Plot four :=
  ⟨fun B _ _ => longRing B, fun B => if proj then fun i r => B.proj vb i r else 0, 0, 0⟩

theorem len1_big : len1 big ≤ 2 ^ 27 := by
  unfold len1 big
  rw [Finset.sum_eq_single 0 (fun i _ hi => by rw [co_intCast, if_neg hi]; rfl) (fun h => absurd (by norm_num) h),
    co_intCast, if_pos rfl]
  norm_num
theorem long_mild (proj : Bool) : (longPlot proj).Mild where
  ring B γ m f := by
    have z := In_zero (Half.stride_dvd f)
    rcases f with l | _ | r | _ | _ | _ | _ | _
    · cases l with
      | cl e =>
        show In 128 (if e.val < 12 then _ else 0) ∧ _
        split_ifs
        · exact ⟨In_Ξ B e _ _ _ _, fun _ => False.elim⟩
        · exact ⟨In_zero (by norm_num), fun _ => False.elim⟩
      | _ => exact ⟨z, fun _ _ => rfl⟩
    · exact ⟨z, fun _ _ => rfl⟩
    · exact ⟨In_all _, fun _ => False.elim⟩
    all_goals exact ⟨z, fun _ _ => rfl⟩
  zero _ _ _ := ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  ka B γ m r := by
    show len1 (if r = 0 then big else 0) ≤ _
    split_ifs
    · exact len1_big
    · exact (len1_le 0).trans (by rw [size_eq_zero.2 rfl]; norm_num)
  apart B B' m m' f hf _ _ _ _ _ := by
    rcases f with l | _ | _ | _ | _ | _ | _ | _
    · cases l with
      | cl e => exact absurd hf (by simp [Field.step])
      | _ => rfl
    all_goals rfl
theorem Ξ_bridge_congr {D D' : Scene four} (ht : D.t = D'.t) (hL : D.L = D'.L) (h1 : D.c1 = D'.c1) (h2 : D.c2 = D'.c2)
    {e : Fin 36} (he : e.val < 12) (ym : Fin 6 → O) (v : Slot four → O) (sk : O) (lk : Fin 1 → O) :
    D.Ξ e ym v sk lk = D'.Ξ e ym v sk lk := by
  obtain ⟨s, t, L, V, c1, c2, lane⟩ := D
  obtain ⟨s', t', L', V', c1', c2', lane'⟩ := D'
  obtain rfl : t = t' := ht; obtain rfl : L = L' := hL; obtain rfl : c1 = c1' := h1; obtain rfl : c2 = c2' := h2
  unfold Scene.Ξ; rw [if_pos he, if_pos he]; rfl
theorem proj_congr {D D' : Scene four} (ht : D.t = D'.t) (hL : D.L = D'.L) (h1 : D.c1 = D'.c1) :
    D.proj = D'.proj := by
  obtain ⟨s, t, L, V, c1, c2, lane⟩ := D
  obtain ⟨s', t', L', V', c1', c2', lane'⟩ := D'
  obtain rfl : t = t' := ht; obtain rfl : L = L' := hL; obtain rfl : c1 = c1' := h1
  rfl
theorem sum_swap {A B C : Type} [Fintype C] (S : Finset A) (N : Finset B) (η : C → ℤ) (a : C → A → B → ℤ)
    (y : A → B → ℤ) : ∑ s ∈ S, ∑ n ∈ N, (∑ r, η r * a r s n) * y s n = ∑ r, η r * ∑ s ∈ S, ∑ n ∈ N, a r s n * y s n := by
  simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact (Finset.sum_congr rfl fun s _ => Finset.sum_comm).trans Finset.sum_comm
theorem co_Ξ_bridge (D : Scene four) {e : Fin 36} (he : e.val < 12) (v : Slot four → O) :
    co (D.Ξ e 0 v 0 0) 0 = ∑ r : Fin 256, D.η e r * nth (fun i : Fin 3 => D.proj v i) (e / 4) r := by
  have hi : e.val / 4 < 3 := by omega
  unfold Scene.Ξ
  rw [if_pos he, co_add, co_sum, co_sum]
  simp only [Pi.zero_apply, lift_nil, co_zero, Finset.sum_const_zero, zero_add, co_lift_zero]
  rw [Sound.nth_of_lt _ hi]
  exact sum_swap _ _ _ _ _
theorem shownSide_long (D : Scene four) : shownSide (longRing D) = vb := by
  funext s
  rcases s with k | _ | _ | r | r | _ | _ | _
  · show (π0 : ℤ) • (0 : O) = 0; rw [smul_zero]
  all_goals rfl
theorem Ξ_zero (D : Scene four) (e : Fin 36) : D.Ξ e 0 0 0 0 = 0 := by
  have := Ξ_add D e 0 0 0 0 0 0 0 0
  simpa using this
theorem quad_zero (D : Scene four) (p : Fin 192) : D.quad p 0 = 0 := by
  have := quad_add D p 0 0
  simpa using this
theorem long_tests (hO : OwnR) {D : Scene four} {τ : Tape four} {c : Coin3} (h : Last D 0 τ c (longRing D)) :
    D.E1 ∧ (∀ r, D.Ω r = τ.os r + τ.w (.lk r) + 0) ∧
    D.Binds D.t.old D.T (challenge c) D.V (D.answer (challenge c)) ∧ (∀ e, D.err (challenge c) D.V (D.answer (challenge c)) (.cl e) = 0) ∧
    ∀ r, size (D.answer (challenge c) (.lk r)) ≤ 27 * 2 ^ 45 * D.T ∧
      size (D.err (challenge c) D.V (D.answer (challenge c)) (.ko r)) ≤ 27 * 2 ^ 45 * D.T := by
  have calm : Calmly D (challenge c) (longRing D) (onLk 0) :=
    ⟨fun _ _ => ⟨rfl, rfl⟩, rfl, ⟨rfl, rfl, fun _ => rfl⟩, fun _ => slip_plain _ ⟨nofun, nofun⟩ ⟨rfl, rfl⟩,
      fun _ => slip_plain _ ⟨nofun, nofun⟩ ⟨rfl, rfl⟩⟩
  have z0 : size (0 : O) ≤ 27 * 2 ^ 45 := (size_eq_zero.2 rfl).trans_le (Nat.zero_le _)
  obtain ⟨ans, ko⟩ := h.answer hO calm fun r => ⟨z0, 0, z0, by
    have e : slip D (challenge c) (longRing D) (onLk 0) (.ko r) =
        0 + challenge c * 0 - (D.V (.kb r) * 0 + D.V (.ka r) * 0 + Γ • (0 : O)) := rfl
    rw [e]; simp only [mul_zero, smul_zero, add_zero, sub_zero]; exact Cong.refl _ _⟩
  obtain ⟨t14, hΩ⟩ := h.t14 hO fun _ => rfl
  refine ⟨t14, fun r => (hΩ r).trans (add_zero _).symm, h.binds hO calm ans rfl
    (fun _ _ => slip_plain _ ⟨nofun, nofun⟩ ⟨rfl, rfl⟩) (slip_plain _ ⟨nofun, nofun⟩ ⟨rfl, rfl⟩),
    h.claims hO ans fun e => ?_, ko⟩
  have e1 : slip D (challenge c) (longRing D) (onLk 0) (.cl e) = 0 + challenge c * ((if e.val < 12 then D.Ξ e 0 vb 0 0 else 0) - 0 -
      if e.val < 12 then D.Ξ e 0 (shownSide (longRing D)) 0 0 else 0) -
      (D.Ξ e (fun g => -D.hide (onLk 0) (g.castAdd 36)) (D.secret (onLk 0)) 0 0 - D.hide (onLk 0) (e.natAdd 6)) := rfl
  rw [e1, shownSide_long, secret_onLk]
  simp only [hide_onLk, neg_zero, sub_zero, sub_self, mul_zero, add_zero, zero_sub]
  rw [show (fun _ : Fin 6 => (0 : O)) = 0 from rfl, Ξ_zero, neg_zero]
  exact Cong.refl _ _
theorem elim_nil {A B : Type} (f : B → Fq) : (0 : A ⊕ B → Fq) = Sum.elim (fun _ => 0) fun y => f y - f y := by
  funext v; cases v <;> simp
theorem needed_long (hG : Given) (proj : Bool) : Needed (if proj then .e2 else .e6) (1 / 2) := by
  obtain ⟨s, hs, hB, hl⟩ := exists_string
  have hX := long_mild proj
  refine needed_of hG hX hs hB hl fun τ k hτ hgo => ⟨?_, Plot.lost_long fun _ _ =>
    show (if (0 : Fin 1) = 0 then big else 0) = big from if_pos rfl⟩
  have last := Plot.last hG hX hs hτ hgo
  have hΔ : (longPlot proj).diff τ k s = longRing ((longPlot proj).end τ k s) := by
    funext f
    rcases f with l | _ | _ | _ | _ | _ | _ | _
    · cases l with
      | cl e =>
        have a := (longPlot proj).alike 0 τ k (first s) 6 (by norm_num)
        exact if_ctx_congr Iff.rfl (fun he => Ξ_bridge_congr a.t a.L (a.c1 le_rfl) (a.c2 le_rfl).1 he _ _ _ _) fun _ => rfl
      | _ => rfl
    all_goals rfl
  rw [hΔ] at last
  obtain ⟨t14, hΩ, binds, claims, ko⟩ := long_tests hG.own last
  have hq (b : ℕ) : ∀ p ∈ (first s).pairs, Cong Q ((first s).quad p 0) ((0 : Fin 192 → O) p) ∧
      size ((0 : Fin 192 → O) p) ≤ b := fun p _ =>
    ⟨by rw [quad_zero]; exact Cong.refl _ _, (size_eq_zero.2 rfl).trans_le (Nat.zero_le _)⟩
  refine Plot.fine hG hX hs hτ hgo (.inr t14) ?_ ⟨.inr binds, .inr claims, .inr ko⟩ ?_
    (.inr (Plot.t20 hG hX hs hτ hgo (ω := 0) (μ := 0) (κ := 0) (δ := 0) hΩ (hq _) (by rw [sub_self]; exact hq _) ?_
      fun e he => ?_))
  · cases proj
    · exact .inr (last.two ▸ last.t16 hG.own)
    · exact .inl rfl
  · cases proj
    · exact .inl rfl
    · refine .inr (last.t19 hG.own fun e he => ?_)
      obtain ⟨-, ft, fL, f1, -⟩ := (longPlot true).fixed 0 τ k (first s)
      have hp := proj_congr (D := (longPlot true).end τ k s) (D' := (longPlot true).s2 0 τ k (first s)) ft fL f1
      show co (if e.val < 12 then _ else 0) 0 ≡ _ [ZMOD _]
      rw [if_pos he, co_Ξ_bridge _ he, hp]; rfl
  · exact elim_nil fun y : Fin 192 × Cell => cell 0 y.2
  · rw [hΔ]
    have e0 : (fun l : Fin 3 => k.2.1.2 l (.inr 0) * (longPlot proj).ε) = 0 := funext fun _ => mul_zero _
    rw [e0, Half.nth_nil, ZMod.val_zero, Nat.cast_zero, ite_self, add_zero, Ξ_zero]
    show co (if e.val < 12 then _ else 0) 0 ≡ _ [ZMOD _]
    rw [if_neg (by omega)]
end Long

open MoulinUnaided.Engine.Witness.Ctl.Long in
theorem needed_t16 (hG : Given) : Needed .e2 (1 / 2) := needed_long hG true
open MoulinUnaided.Engine.Witness.Ctl.Long in
theorem needed_t19 (hG : Given) : Needed .e6 (1 / 2) := needed_long hG false
end MoulinUnaided.Engine.Witness.Ctl
