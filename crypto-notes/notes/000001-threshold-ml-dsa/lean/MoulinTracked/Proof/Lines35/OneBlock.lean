import MoulinTracked.Proof.Game.Cert
import MoulinTracked.Proof.Lines35.LowDefs
import MoulinTracked.Proof.Lines35.TightTop
import MoulinTracked.Proof.Lines35.ZeroTail
open MoulinTracked.Proof.Closing

open MeasureTheory Finset

namespace MoulinTracked.Proof.Lines35

open Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad MoulinTracked.Proof.Signs MoulinTracked.Proof.Signs35 Moulin.Proof.Outcomes

structure FitsF (D : Data 51) (sg mx : List (ℕ × ℕ × ℕ × ℕ)) (e : ℕ) (hi : ℕ × ℕ) : Prop where
  low : ∀ π : Fin 51, π.val < 49 → ∀ d ∈ D.tab.getD π [], d.1 ≠ 0 ∧ ∃ s ∈ sg, s.1 = π + 4 ∧ s.2.1 = 2 * d.1 ∧
    ∃ m ∈ mx, m.1 = π + 4 ∧ m.2.1 = 2 * d.1 ∧ Closing.dy m.2.2 * Closing.dy s.2.2 < Closing.dy d.2
  base : ∀ d ∈ D.tab.getD 49 [], d = (15, 632686, 41) ∨ d = (24, 799271, 40)
  tail : ∀ d ∈ D.tab.getD 50 [], d.1 = 1 ∧ D.NA ≤ Closing.dy d.2
  na : above hi e ∧ 0 < val hi ∧ val hi + 1 / 2 ^ 118 ≤ D.NA
  nb : ∀ K ∈ Closing.T2, Tight.gT K + Zero.zN K ^ 2 ≤ D.nb K

theorem block_fair {D : Data 51} {K : Consts} (h : D.OK K) (hn : K.n = 240) (hH : K.H = 675840)
    (hk : ∀ k ∈ K1, K.nk k = R1.nkPRO k) {sg mx : List (ℕ × ℕ × ℕ × ℕ)} {e : ℕ} {hi : ℕ × ℕ}
    (f : FitsF D sg mx e hi) {o : ℝ} (hs : ∀ s ∈ sg, SignBound o s.1 s.2.1 (dy s.2.2))
    (hm : ∀ m ∈ mx, MixBound o m.1 m.2.1 (dy m.2.2)) (hHi : NormLe high 2 e)
    {J V E : Type} [Fintype J] [DecidableEq J] [Countable V] [Fintype E] [Nonempty E] {Y : Layout (Fin H) J}
    {A : ActsD Y V E} {bb Smax cap : ℝ} (hJ : Fintype.card J = 240)
    (hG : GateD rho bb Smax cap K.gb K.cb K.r0 A) (hS : StepOK rho Smax cap K.gb K.r0 A.one K.step)
    (hvb : ∀ j b i, A.one.vt rho j b i ^ 2 ≤ K.vb2) :
    BlockAvg law rho Smax cap A (D.a2 + 2) (1 + D.s0m) (1 + D.sigm) D.eps := by
  have hNA : 0 < D.NA := h.signs.2.1
  have hr : NormLt rem 2 D.NA := by
    rw [rem_fun]
    exact NormLt.add tame_high (fun _ => tame_above52) f.na.2.1 (by norm_num) (hHi.lt two_ne_zero f.na.1) Zero.above_52
      f.na.2.2
  have d0 : ∀ p, (0 : ℝ) ≤ Closing.dy p := fun p => by unfold Closing.dy; positivity
  refine h.block rho_pos rho_lt (by rw [hH]; simp) short_tame short_sum (fun π d hd => ?_) V_flat
    (fun k hk' => by rw [hk k hk']; exact R1.hn1_PRO (Fintype.card_fin _) V_flat k hk') p2_hom p2_ev (second_tight f.nb) hr
    (hJ.trans hn.symm) (by rw [hn]; norm_num) hG hS hvb
  show NormLt (short π) (2 * d.1) (Closing.dy d.2)
  unfold short
  split_ifs with h1 h3
  · obtain ⟨h0, s, s0, s1, s2, m, m0, m1, m2, lt⟩ := f.low π h1 d hd
    have hs' := hs s s0
    have hm' := hm m m0
    rw [s1, s2] at hs'
    rw [m1, m2] at hm'
    refine (low_le (d0 _) hs' hm').trans_lt (pow_lt_pow_left₀ ?_ (mul_nonneg (d0 _) (d0 _)) (by omega))
    exact_mod_cast lt
  · rw [h3] at hd
    rcases f.base d hd with rfl | rfl
    exacts [Zero.base_30, Zero.base_48]
  · rw [show π.val = 50 by have := π.2; omega] at hd
    obtain ⟨e1, e2⟩ := f.tail d hd
    rw [e1]
    exact hr.mono hNA.le e2

end MoulinTracked.Proof.Lines35
