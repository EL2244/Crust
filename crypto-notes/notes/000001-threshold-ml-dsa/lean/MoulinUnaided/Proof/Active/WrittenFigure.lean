import MoulinUnaided.Proof.Active.Written
import MoulinUnaided.Proof.Active.InUseFigure
/-! # The figures on inputs in the shape of the specification -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.Active
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined
open InUse (Laid slots_le)
open OneKey (Tools Stream tiny keyFor seat AtCaps)
open EngineWire (Limits naming compileParts)
open IdealSigner (Oracle)

theorem numbered : Written.Numbered := fun Z C R ok t i j e => by
  have g := setup_ok (R := R) ok
  have le (i : Fin Z.n) : 1 ≤ (Z.setup C R).point i ∧ (Z.setup C R).point i ≤ 128 := g.1 i
  have same (h : Z.home i = Z.home j) (e : (Z.setup C R).point i = (Z.setup C R).point j) : i = j :=
    (g.2 (Z.home j)).1.injOn (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩) (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩) e
  have a := le i; have b := le j
  dsimp only at a b same
  obtain ⟨_ | _ | _⟩ := t <;> simp only [Written.numbers] at e <;> split_ifs at e <;>
    first | exact same (by omega) (by omega) | exact Fin.ext (by omega) | omega
attribute [local irreducible] readGame in
theorem rises (hF : EngineWire.Forgets) : Written.Rises := fun Q Z C R T L n K₀ X κ σ _ _ _ _ _ _ A _ _ _ _ _ _ _ => by
  have early {h : EngineWire.Handle (Z.setup C R)} {k} (hk : (MadeKeys.plan T).root (.inl h) = some k) : k.1.2 = h.2 := by
    rcases h with ⟨⟨_, _⟩ | _, _⟩ <;> (cases hk; rfl)
  have later {h : T.suite.Handle} {k} (hk : (MadeKeys.plan T).root (keyFor T h) = some k) : k.1.2.1 ≤ k.1.2.2 := by
    rcases e₁ : seat (Z := Z) (C := C) (R := R) h.1.2 h.2.1 with _ | a
    · exact absurd hk (by simp only [keyFor, e₁]; nofun)
    rcases e₂ : seat (Z := Z) (C := C) (R := R) h.1.2 h.2.2 with _ | b
    · exact absurd hk (by simp only [keyFor, e₁, e₂]; nofun)
    obtain ⟨nm, e⟩ : ∃ nm, keyFor T h = .inl (nm, min a b, max a b) := ⟨_, by simp only [keyFor, e₁, e₂]; rfl⟩
    rw [early (e ▸ hk)]; exact min_le_max
  have fits := read_fits (Q := Q) (L := L) (n := n) hF (upward A) fun w => Prog.Calls.via (o := fun _ => false) (k := 0) (fun y => by
    rcases y with (_ | _ | _ | ⟨_, _ | _⟩) | _ <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | trivial) (.none _ 0)
  show Written.Rising (π := plan T) (game _ A)
  unfold Written.Rising game
  refine Prog.Calls.via (k := 1) (fun y => ?_) fits
  rcases y with ((z | (_ | _) | ⟨i, x⟩) | y) | ⟨i, h, x⟩
  · exact ⟨le_rfl, fun _ => trivial⟩
  · trivial
  · trivial
  · refine ⟨?_, fun _ => trivial⟩
    by_cases c : x.handle.2.1 < x.handle.2.2
    · refine le_trans (le_of_eq (congrArg Bool.toNat (@decide_eq_false _ (_) fun ⟨k, hk, q⟩ => ?_))) (Nat.zero_le _)
      have e := early (h := x.handle) hk
      exact lt_asymm c (by rw [← e]; exact q)
    · refine (Bool.toNat_le _).trans (le_of_eq ?_)
      rw [one_mul]
      exact (congrArg Bool.toNat (@decide_eq_true _ (_) fun q => c q.1)).symm
  · exact ⟨le_rfl, fun _ => trivial⟩
  · exact ⟨le_of_eq (congrArg Bool.toNat (@decide_eq_false _ (_) fun ⟨k, hk, q⟩ => not_lt.2 (later hk) q)), fun _ => trivial⟩
attribute [local irreducible] game in
theorem solvers_written (hC : Written.Counted) : Written.Solvers := fun Q Z C R T L n K₀ X κ σ _ _ _ party F₀ Ψ A k s m w p d b W G enc =>
  hC _ _ _ _ _ _ _ (plan T) κ σ party F₀ Ψ.prf (flat T) _ (.random Oracle.law) W G enc _ _ _ (game_asks b)
attribute [local irreducible] reduce forgery Law.Calls Sends reduction collisions Crossed.terms Crossed.faults game plainly compileParts in
set_option exponentiation.threshold 600 in
theorem figure_keys (hS : ToScheme) (hN : Counted) (hC : MoulinUnaided.Secure) (hs : JoinedReal.Small) :
    Always fun Q Z C _ _ L n _ _ _ _ _ _ _ party F₀ Ψ A k _ m w p _ => ∀ x : ℝ, Z.Ok C → Injective party → AtCaps Q Z L n k m w p →
      keyTerms party F₀ Ψ A ≤ x + 1 / 2 ^ 79 → let D := reduction Q C (reduce party F₀ A)
      let rest := x + lattices party F₀ A + collisions party F₀ A + 1 / 2 ^ 68
      forgery party F₀ Ψ A ≤ rest + 1.03 * (IdealSigner.toLattices Q.signer D + 1 / 2 ^ 4000) ^ (0.9978 : ℝ) ∧
      forgery party F₀ Ψ A ≤ rest + 1.03 * (IdealSigner.toForgery Q.signer D + 1 / 2 ^ 300) ^ (0.9978 : ℝ) := by
  intro Q Z C R T L n K₀ X κ σ _ _ _ party F₀ Ψ A k s m w p d₀ b x ok inj ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, _, _⟩ kt
  have hs' := b.caps.1
  obtain ⟨c, c', -⟩ := hN Q Z C R T L n K₀ X κ σ party F₀ Ψ A k s m w p d₀ b
  have h := scheme_le (C := C) (α := 4096) hC _ c c' h1 ⟨h4, by show 8 * Q.batches ≤ _; omega, by norm_num, by norm_num⟩ (by omega)
  have v₀ := hS Q Z C R T L n K₀ X κ σ party F₀ Ψ A k s m w p d₀ b ok inj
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
  obtain ⟨s1, s2, -⟩ := hs _ T.engine L n m (w + p) _ h6 h5 (card_octets 32) h8 h9 x1
  have f1 : 1 ≤ Engine.factor n := Real.one_le_exp (by positivity)
  have one : MoulinUnaided.forgery Q C (reduce party F₀ A) - Q.extra k M ≤ 1 := (sub_le_self _ x0).trans (Env.pr_le_one ..)
  have fin {Y W : ℝ} (y0 : 0 ≤ Y + 1 / 2 ^ 4000) (hW : Y + 1 / 2 ^ 4000 ≤ W)
      (hY : MoulinUnaided.forgery Q C (reduce party F₀ A) ≤ IdealSigner.bound Q.resharings Q.attempts 4096 Y + Q.extra k M) :
      forgery party F₀ Ψ A ≤ x + lattices party F₀ A + collisions party F₀ A + 1 / 2 ^ 68 + 1.03 * W ^ (0.9978 : ℝ) := by
    have u := IdealSigner.bound_figure h2 h4 one y0 hW (by linarith)
    have w0 : 0 ≤ W ^ (0.9978 : ℝ) := Real.rpow_nonneg (y0.trans hW) _
    have v := v₀.trans (total_mono party F₀ Ψ A (y := 1.02 * W ^ (0.9978 : ℝ) + (Q.extra k M + 1 / 2 ^ 137)) (by linarith))
    have z : Engine.factor n * (1.02 * W ^ (0.9978 : ℝ)) ≤ 1.03 * W ^ (0.9978 : ℝ) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right s2 (by norm_num)).trans (by norm_num)) w0
    have g : Engine.factor n * (1 / 2 ^ 137) + (1 / 2 ^ 170 + 1 / 2 ^ 79) ≤ Engine.factor n * (1 / 2 ^ 78) := by
      have : (1 : ℝ) / 2 ^ 170 + 1 / 2 ^ 79 ≤ 1 * (1 / 2 ^ 78 - 1 / 2 ^ 137) := by norm_num
      nlinarith [mul_le_mul_of_nonneg_right f1 (show (0 : ℝ) ≤ 1 / 2 ^ 78 - 1 / 2 ^ 137 by norm_num)]
    simp only [total, lattices, mul_add, mul_sub] at v s1 ⊢
    linarith
  have t0 : 0 ≤ IdealSigner.toForgery Q.signer (reduction Q C (reduce party F₀ A)) := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have t1 : hashed k M / 2 ^ 512 + 1 / 2 ^ 4000 ≤ 1 / 2 ^ 300 :=
    (add_le_add (div_le_div_of_nonneg_right e1 (by positivity)) tiny).trans (by norm_num)
  have t2 : 0 ≤ hashed k M / 2 ^ 512 := div_nonneg (by linarith) (by positivity)
  exact ⟨fin (IdealSigner.positive _ _) le_rfl h.1, fin (add_nonneg (add_nonneg t0 t2) (by positivity)) ((add_assoc ..).trans_le (add_le_add_right t1 _)) h.2⟩
/-- The faults on a large layout stay below `2^-79`. -/
theorem large_faults {K₀ : Type} {κ : Capsule K₀} {σ : Slots} {t : ℕ} (hU : σ.U ≤ 2 ^ 29) (laid : Laid σ (2 ^ 62 + 2 ^ 55)) (ht : t ≤ 2 ^ 71)
    (hf : κ.failure ≤ 1 / 2 ^ 174) : 5 * σ.n * κ.failure + (σ.n + 4 * t) * ((2 ^ 62 + 2 ^ 55 : ℕ) : ℝ) * (1 / 2 ^ 240) ≤ 1 / 2 ^ 79 := by
  have hn : σ.n ≤ 2 ^ 29 * (2 ^ 62 + 2 ^ 55) := (slots_le laid).trans (Nat.mul_le_mul_right _ hU)
  have f0 : 0 ≤ κ.failure := ENNReal.toReal_nonneg
  have n' : (σ.n : ℝ) ≤ 2 ^ 29 * (2 ^ 62 + 2 ^ 55) := by exact_mod_cast hn
  have t' : (t : ℝ) ≤ 2 ^ 71 := by exact_mod_cast ht
  exact le_trans (b := 5 * (2 ^ 29 * (2 ^ 62 + 2 ^ 55)) * (1 / 2 ^ 174) + (2 ^ 29 * (2 ^ 62 + 2 ^ 55) + 4 * 2 ^ 71) * ((2 ^ 62 + 2 ^ 55 : ℕ) : ℝ) *
    (1 / 2 ^ 240)) (by gcongr) (by norm_num)
attribute [local irreducible] reduce forgery reduction collisions lattices Crossed.terms Crossed.faults game Written.clash Written.Random in
theorem figure_written (hS : ToScheme) (hN : Counted) (hC : MoulinUnaided.Secure) (hs : JoinedReal.Small) (hP : Written.Priced) (hR : Written.Rises)
    (hF : Crossed.Numbers) : Written.Figure := by
  intro Q Z C R T L n K₀ Dg κ σ _ _ _ hash number party G Ψ A k s m w p d x₀ ε ε' φ F₀ E V N b ok inj good num caps hf hγ e0 e1 rnd D Holds
  have pr := hP _ _ _ _ _ _ (plan T) φ κ σ party G Ψ.prf (flat T) V E x₀ ⟨num, fun _ _ a b => Prod.ext a b, inj, good⟩
    (hR Q Z C R T L n K₀ _ κ σ party F₀ Ψ A k s m w p d b) ε ε' rnd
  have fig (x) := figure_keys hS hN hC hs Q Z C R T L n K₀ _ κ σ party F₀ Ψ A k s m w p d b x ok inj caps
  refine ⟨(hs _ T.engine L n m (w + p) 0 caps.2.2.2.2.2.1 caps.2.2.2.2.1 (card_octets 32) caps.2.2.2.2.2.2.2.1 caps.2.2.2.2.2.2.2.2.1
    (by positivity)).2.2, fun hn a => fig _ ?_, fun t laid ht u a => fig _ ?_⟩
  · have kf := (hF _ κ σ _ hγ).2 hn hf le_rfl
    have := mul_le_mul_of_nonneg_right (show (σ.n : ℝ) ≤ 2 ^ 38 by exact_mod_cast hn) (show 0 ≤ ε + 3 * ε' by positivity)
    have small : (1 : ℝ) / 2 ^ 134 ≤ 1 / 2 ^ 79 := by norm_num
    have := pr.1 a
    unfold keyTerms; linarith
  · have hU : σ.U ≤ 2 ^ 29 := by
      simpa using (Fintype.card_le_of_injective party inj).trans (show Fintype.card (Fin Z.n) ≤ 2 ^ 29 by simpa using caps.2.2.2.2.2.2.2.2.2.2)
    have := large_faults hU laid ht hf
    have := pr.2 t _ _ u laid hγ a
    unfold keyTerms; linarith
end MoulinUnaided.Active
