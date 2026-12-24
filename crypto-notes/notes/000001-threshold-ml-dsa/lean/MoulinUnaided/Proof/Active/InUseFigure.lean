import MoulinUnaided.Proof.Active.InUseTop
import MoulinUnaided.Proof.Active.Top
import MoulinUnaided.Proof.Active.GameCalls
/-! # The figure with encapsulations counted by use -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.Active
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined
open InUse (Laid slots_le)
open OneKey (Tools Stream tiny)
open EngineWire (Limits naming compileParts)
open IdealSigner (Oracle)

attribute [local irreducible] layout handed Engine.crs EngineWire.constants readGame logged board in
theorem game_further {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ} {T : Tools (Z.setup C R)} {L : Limits} {n : ℕ} {α K₀ X : Type} {κ : Capsule K₀}
    {σ : Slots} (win : Goal (heard Q T L n).onBoard α) (A : Player Q T L n κ σ X α) {o : Crossed.Asks (plan T) κ σ X → Bool} {m} (h : ∀ x, (A x).Calls (Sum.elim (fun _ => false) o) m) :
    (game win A).Calls (Sum.elim (Sum.elim (fun _ => false) o) fun _ => false) m := by
  have up (w) : (upward A w).Calls (Sum.elim (fun _ => false) o) m := by
    refine (Prog.Calls.via (k := 1) (fun y => ?_) (h w)).mono (one_mul m).le
    rcases y with x | y
    · exact Prog.Calls.via (o := fun _ => false) (k := 0) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) (.none _ 0)
    · exact ⟨(one_mul _).ge, fun _ => trivial⟩
  have := read_further (τ := τ) (board Q T L n) C (logged win) _ up
  rw [game]
  refine (Prog.Calls.via (k := 1) (fun y => ?_) this).mono (one_mul m).le
  rcases y with ((z | (_ | _) | ⟨i, x⟩) | y) | ⟨i, h, x⟩
  exacts [⟨le_rfl, fun _ => trivial⟩, trivial, trivial, ⟨le_rfl, fun _ => trivial⟩, ⟨(one_mul _).ge, fun _ => trivial⟩, ⟨le_rfl, fun _ => trivial⟩]
attribute [local irreducible] game in
theorem solvers_in_use (hC : InUse.Counted) : InUse.Solvers := fun Q Z C R T L n K₀ X κ σ _ _ _ party F₀ Ψ A k s m w p d b =>
  ⟨fun _ _ => game_further _ A, fun t sh op => hC _ _ _ _ _ _ _ (plan T) κ σ party F₀ Ψ.prf (flat T) _ (.random Oracle.law) t _ _
    ⟨game_further _ A sh, game_further _ A op⟩ (game_asks b).oracles (game_asks b).streams⟩
attribute [local irreducible] reduce forgery Law.Calls Sends reduction collisions Crossed.terms InUse.Hard Crossed.faults game plainly compileParts in
set_option exponentiation.threshold 600 in
theorem figure_in_use (hS : ToScheme) (hN : Counted) (hC : MoulinUnaided.Secure) (hs : JoinedReal.Small) (hP : InUse.Priced) : InUse.Figure := by
  intro Q Z C R T L n K₀ X κ σ _ _ _ party F₀ Ψ A k s m w p d₀ b t ε ε' ok inj ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, _, h11⟩ laid ht sh op hf hγ hard
  have hs' := b.caps.1
  obtain ⟨c, c', -⟩ := hN Q Z C R T L n K₀ X κ σ party F₀ Ψ A k s m w p d₀ b
  have h := scheme_le (C := C) (α := 4096) hC _ c c' h1 ⟨h4, by show 8 * Q.batches ≤ _; omega, by norm_num, by norm_num⟩ (by omega)
  have v₀ := hS Q Z C R T L n K₀ X κ σ party F₀ Ψ A k s m w p d₀ b ok inj
  have hU : σ.U ≤ 2 ^ 29 := by simpa using (Fintype.card_le_of_injective party inj).trans (show Fintype.card (Fin Z.n) ≤ 2 ^ 29 by simpa using h11)
  have hn : σ.n ≤ 2 ^ 29 * (2 ^ 62 + 2 ^ 55) := (slots_le laid).trans (Nat.mul_le_mul_right _ hU)
  have kt := hP _ _ _ _ _ _ _ (plan T) κ σ party F₀ Ψ.prf (flat T) _ _ t _ _ ε ε' ⟨game_further _ A sh, game_further _ A op⟩ laid hγ hard
  have kf : 5 * σ.n * κ.failure + (σ.n + 4 * t) * ((2 ^ 62 + 2 ^ 55 : ℕ) : ℝ) * (1 / 2 ^ 240) ≤ 1 / 2 ^ 79 := by
    have f0 : 0 ≤ κ.failure := ENNReal.toReal_nonneg
    have n' : (σ.n : ℝ) ≤ 2 ^ 29 * (2 ^ 62 + 2 ^ 55) := by exact_mod_cast hn
    have t' : (t : ℝ) ≤ 2 ^ 71 := by exact_mod_cast ht
    exact le_trans (b := 5 * (2 ^ 29 * (2 ^ 62 + 2 ^ 55)) * (1 / 2 ^ 174) + (2 ^ 29 * (2 ^ 62 + 2 ^ 55) + 4 * 2 ^ 71) * ((2 ^ 62 + 2 ^ 55 : ℕ) : ℝ) *
      (1 / 2 ^ 240)) (by gcongr) (by norm_num)
  have sm : ((s : ℝ) + 256 * m) / 2 ^ 256 ≤ 1 / 2 ^ 170 := by
    have a : (s : ℝ) ≤ 2 ^ 72 := by exact_mod_cast hs'
    have b : (m : ℝ) ≤ 2 ^ 72 := by exact_mod_cast h8
    exact (div_le_div_of_nonneg_right (add_le_add a (mul_le_mul_of_nonneg_left b (by norm_num))) (by positivity)).trans (by norm_num)
  generalize hM : 5 * s + 2 * m = M at h
  have M' : (M : ℝ) ≤ 2 ^ 75 := by exact_mod_cast (by omega : M ≤ 2 ^ 75)
  have k' : (k : ℝ) ≤ 2 ^ 180 := by exact_mod_cast h7
  have e0 : (0 : ℝ) ≤ hashed k M - 1 := by
    unfold hashed; have : (0 : ℝ) ≤ k + 462 * M + 64 * (96 * M) := by positivity
    linarith
  have e1 : hashed k M ≤ 2 ^ 181 := by unfold hashed; linarith
  have e3 : 0 ≤ Q.checks ∧ Q.checks ≤ (2 + 3 * 2 ^ 22 + 2 * 2 ^ 55 + 2 ^ 60) / (Moulin.P : ℝ) ^ 3 := by
    have a : (Q.resharings : ℝ) ≤ 2 ^ 22 := by exact_mod_cast h2
    have b : (Q.batches : ℝ) ≤ 2 ^ 55 := by exact_mod_cast h3
    have c : (Q.attempts : ℝ) ≤ 2 ^ 60 := by exact_mod_cast h4
    rw [Caps.checks, h1]; exact ⟨by positivity, div_le_div_of_nonneg_right (by push_cast; linarith) (by positivity)⟩
  have e4 : hashed k M * (hashed k M - 1) / 2 / 2 ^ 512 ≤ 2 ^ 181 * 2 ^ 181 / 2 / 2 ^ 512 := by gcongr; linarith
  have x0 : 0 ≤ Q.extra k M := add_nonneg (by have : 0 ≤ hashed k M := by linarith
                                              positivity) e3.1
  have x1 : Q.extra k M + 1 / 2 ^ 78 ≤ 1 / 2 ^ 71 := (add_le_add_left (add_le_add e4 e3.2) _).trans (by norm_num [Moulin.P])
  obtain ⟨s1, s2, s3⟩ := hs _ T.engine L n m (w + p) _ h6 h5 (card_octets 32) h8 h9 x1
  have f1 : 1 ≤ Engine.factor n := Real.one_le_exp (by positivity)
  have one : MoulinUnaided.forgery Q C (reduce party F₀ A) - Q.extra k M ≤ 1 := (sub_le_self _ x0).trans (Env.pr_le_one ..)
  have fin {Y W : ℝ} (y0 : 0 ≤ Y + 1 / 2 ^ 4000) (hW : Y + 1 / 2 ^ 4000 ≤ W)
      (hY : MoulinUnaided.forgery Q C (reduce party F₀ A) ≤ IdealSigner.bound Q.resharings Q.attempts 4096 Y + Q.extra k M) :
      forgery party F₀ Ψ A ≤ ε + 4 * t * ε' + lattices party F₀ A + collisions party F₀ A + 1 / 2 ^ 68 + 1.03 * W ^ (0.9978 : ℝ) := by
    have u := IdealSigner.bound_figure h2 h4 one y0 hW (by linarith)
    have w0 : 0 ≤ W ^ (0.9978 : ℝ) := Real.rpow_nonneg (y0.trans hW) _
    have v := v₀.trans (total_mono party F₀ Ψ A (y := 1.02 * W ^ (0.9978 : ℝ) + (Q.extra k M + 1 / 2 ^ 137)) (by linarith))
    have z : Engine.factor n * (1.02 * W ^ (0.9978 : ℝ)) ≤ 1.03 * W ^ (0.9978 : ℝ) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right s2 (by norm_num)).trans (by norm_num)) w0
    have g : Engine.factor n * (1 / 2 ^ 137) + (1 / 2 ^ 170 + 1 / 2 ^ 79) ≤ Engine.factor n * (1 / 2 ^ 78) := by
      have : (1 : ℝ) / 2 ^ 170 + 1 / 2 ^ 79 ≤ 1 * (1 / 2 ^ 78 - 1 / 2 ^ 137) := by norm_num
      nlinarith [mul_le_mul_of_nonneg_right f1 (show (0 : ℝ) ≤ 1 / 2 ^ 78 - 1 / 2 ^ 137 by norm_num)]
    simp only [total, lattices, keyTerms, mul_add, mul_sub] at v s1 ⊢
    linarith
  have t0 : 0 ≤ IdealSigner.toForgery Q.signer (reduction Q C (reduce party F₀ A)) := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have t1 : hashed k M / 2 ^ 512 + 1 / 2 ^ 4000 ≤ 1 / 2 ^ 300 :=
    (add_le_add (div_le_div_of_nonneg_right e1 (by positivity)) tiny).trans (by norm_num)
  have t2 : 0 ≤ hashed k M / 2 ^ 512 := div_nonneg (by linarith) (by positivity)
  exact ⟨s3, fin (IdealSigner.positive _ _) le_rfl h.1, fin (add_nonneg (add_nonneg t0 t2) (by positivity)) ((add_assoc ..).trans_le (add_le_add_right t1 _)) h.2⟩
end MoulinUnaided.Active
