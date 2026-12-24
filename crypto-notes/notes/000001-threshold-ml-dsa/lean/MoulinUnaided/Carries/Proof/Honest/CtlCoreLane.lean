import MoulinUnaided.Carries.Proof.Honest.CtlCoreKo
import MoulinUnaided.Proof.EngineWitness.CtlCoreLane
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Witness.Ctl
open Classical Finset
open scoped ENNReal
variable {G : Setup} {D : Scene G} {j : Party G} {τ : Tape G} {c : Coin3} {Δ : Moulin.Engine.Field G → O}

variable (hO : OwnRC) (h : LastC D j τ c Δ)
include hO h
theorem LastC.t20 {ω μ : Fin 1 → O} {δ : Fin 192 → O} {η : Fin 3 → Fq} {tot : Var → Fq}
    (hΩ : ∀ r, D.Ω r = τ.os r + τ.w (.lk r) + ω r)
    (hδ : ∀ p ∈ D.pairs, Cong Q (D.quad p (ω - μ)) (δ p) ∧ size (δ p) ≤ 2 ^ 10)
    (hcl : ∀ e : Fin 36, 12 ≤ e.val → co (Δ (.line (.cl e))) 0 ≡ co (D.Ξ e 0 0 0 μ) 0 +
      if (e.val - 12) % 8 = 0 then ((nth η ((e.val - 12) / 8)).val : ℤ) else 0 [ZMOD Q])
    (htot : ∀ v, InRun D.L v →
      tot v = D.L.exact (fun y => cell (D.phase τ.x y.1) y.2) v + Sum.elim (fun _ => 0) (fun y => cell (δ y.1) y.2) v)
    (hlane : ∀ l, (D.lane l).2 - (D.lane l).1.2 = (D.lane l).1.on tot + η l ∧ ∀ v, (D.lane l).1.1 v ≠ 0 → InRun D.L v) :
    D.E7 := by
  obtain ⟨-, -, -, -, h5, -, -, -, hlk⟩ := h.own hO
  set m := τ.sentC D j (challenge c)
  set k : Keys := ⟨τ.w .sk, τ.w .uk, fun e => τ.w (.rk j e)⟩
  let ln (l d : ℕ) := co (cen Q (nth (fun c => m (.line (.cl c)) - D.Ξ c 0 0 k.sk (lk D m k)) (12 + 8 * l + d))) 0
  let ad (l d : ℕ) : ℤ := if d = 0 then ((nth η l).val : ℤ) else 0
  have hw (l d : ℕ) : D.weigh l d (τ.ow D + δ) (D.phase τ.x) = D.weigh l d (τ.ow D) (D.phase τ.x) + D.weigh l d δ 0 := by
    rw [← weigh_add, add_zero]
  refine Sum.t20_of D (S := {()}) (τ.w .sk) ((fun r => τ.w (.lk r)) + μ) (D.phase τ.x) (τ.ow D + δ)
    (fun _ l d => ln l d + ad l d) (fun i hi => (h.phase hO hi).2)
    (fun p hp => (h.J_sum hO hΩ μ hp).trans ((Cong.refl _ _).add (hδ p hp).1)) (fun l d hd => ?_) (fun l d hd => ?_)
    (by rw [h.two]; norm_num) fun l => ?_
  · have lt : 12 + 8 * l.val + d < 36 := by omega
    have a := hcl ⟨_, lt⟩ (by simp only; omega)
    simp only [show (12 + 8 * l.val + d - 12) / 8 = l by omega, show (12 + 8 * l.val + d - 12) % 8 = d by omega] at a
    have b := (cong_iff _ _ _).1 (cong_cen Q (m (.line (.cl ⟨_, lt⟩)) - D.Ξ ⟨_, lt⟩ 0 0 k.sk (lk D m k))) 0
    have e := Ξ_add D ⟨_, lt⟩ 0 0 0 0 (τ.w .sk) 0 (fun r => τ.w (.lk r)) μ
    simp only [add_zero] at e
    rw [← Ξ_lane hd lt, e, sum_singleton, Sound.nth_of_lt _ lt, h.V, co_add, co_add]
    simp only [ln, ad]
    rw [Sound.nth_of_lt _ lt]
    rw [co_sub, show lk D m k = fun r => τ.w (.lk r) from funext hlk] at b
    rw [show lk D m k = fun r => τ.w (.lk r) from funext hlk]
    have := (b.symm.add_right (co (D.Ξ ⟨_, lt⟩ 0 0 k.sk fun r => τ.w (.lk r)) 0)).add a
    rw [sub_add_cancel] at this
    refine this.trans (Eq.subst (motive := fun y => _ ≡ y [ZMOD Q]) ?_ (Int.ModEq.refl _))
    ring
  · have a := Sum.lane_small D h.lay (T := 1) (by norm_num) (ph := D.phase τ.x)
      (fun i hi => by simpa using (h.phase hO hi).1) l d
    have b := weigh_short h.lay (fun p hp => (hδ p hp).2) l d
    have e := (h5 l).1 d hd
    have f : |ad l d| ≤ 2 ^ 44 := by
      have := ZMod.val_lt (nth η l)
      simp only [ad]
      split_ifs
      · rw [abs_of_nonneg (by positivity)]
        exact_mod_cast this.le.trans (by norm_num [q])
      · simp
    have g := abs_add_le (ln l d) (ad l d)
    have i := abs_add_le (co (D.weigh l d (τ.ow D) (D.phase τ.x)) 0) (co (D.weigh l d δ 0) 0)
    rw [sum_singleton, hw, co_add, h.two]
    change |co (D.weigh l d (τ.ow D) (D.phase τ.x)) 0| ≤ _ at a
    change |ln l d| ≤ _ at e
    push_cast at a ⊢
    omega
  · have a := const_weigh D l (τ.ow D + δ) (D.phase τ.x)
    have b := (h5 l).2
    change ((∑ d ∈ range 8, 45 ^ d * ln l d : ℤ) : Fq) = 0 at b
    have e : ((∑ d ∈ range 8, 45 ^ d * ad l d : ℤ) : Fq) = η l := by
      simp [ad, sum_range_succ, Sound.nth_fin]
    rw [(hlane l).1, on_cells (hlane l).2 (ph := D.phase τ.x) (W := τ.ow D + δ) (fun i hi x => ?_) fun p hp x => ?_]
    · rw [Sound.nth_fin] at a
      simp only [sum_singleton, mul_add, sum_add_distrib, Int.cast_add]
      rw [a, b, e, zero_add]
    · rw [htot (.inl (i, x)) (mem_filter.1 hi).2, Sum.elim_inl, add_zero, Layout.exact, Sum.elim_inl]
    · rw [htot (.inr (p, x)) (mem_filter.1 hp).2, Sum.elim_inr, Pi.add_apply, cell_add, cell_ow]
end MoulinUnaided.Engine.Witness.Ctl
