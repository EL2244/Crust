import Glaze.Game.Quantum.At228.Statement.All
import Glaze.Game.Quantum.At228.Proof.Seeded.Top
import Glaze.Game.Quantum.At228.Proof.Engine.WireTop
import Common.Hops.Proof.ExpandA.Exact
/-! # Seeds beside other draws, and the join of all parts -/
namespace Glaze.Game.At228.OnEngine
export Glaze.Game.OnEngine (draw rest root small total)
end Glaze.Game.At228.OnEngine
namespace Glaze.Game.At228.Seeding
export Glaze.Game.Seeding (Names blind_after calls_passing game_eq lacks)
end Glaze.Game.At228.Seeding
noncomputable section
namespace Glaze.Game.At228.All
open Common hiding Vec
open Common.Threshold Common.KeyOnly Common.Hop JointTest Classical Function Seeding OnEngine
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {D : Draws Γ.ρ Γ.R} {oneKey : Bool} {d q : ℕ} {C : Finset (Party Γ.ρ)}
  (M : Model (Draws.scheme D)) (E : Env (Bytes ⊕ (Ora Γ ⊕ Ora₂ Γ) ⊕ Ora₃ Γ) (Hashes₃ Γ))
  (A : Adversary (reseeded (Draws.scheme D) (dealer D oneKey d)) (Forgery (types Γ)))

/-- The chance of a forgery after the set-up. -/
def winning (C : Finset (Party Γ.ρ)) (x : Begin Γ) :=
  Seeding.after M Ora₄.law E C (M.unapproved 0) A (x.1, fun i => (x.2.1 i, {}), x.2.2)
theorem later (c : ∀ x, Law.Calls Move.isOracle (A x) q) : Seeding.Later C q (winning M E A C) :=
  ⟨fun _ => blind_after _ _ _ _ _ c _, fun x s s' e => by
    funext T; simp only [winning, Seeding.after]
    rw [show (fun i => if i ∈ C then some ((x.2.1 i, ({} : D.Store)), s i) else none) = fun i => if i ∈ C then some ((x.2.1 i, {}), s' i) else none from
      funext fun i => by split; exacts [by rw [e i ‹_›], rfl]]⟩
theorem real_eq : E.law (aside Ora₄.law ((sameModel M).game C ((sameModel M).unapproved 0) A)) True =
    looping (winning M E A C) oneKey d fun _ => none := by
  refine (game_eq ..).trans ?_
  simp only [dealer, mean_lawWith_map, setup₄, mean_lawWith_seq, mean_lawWith_pure, ora₄, lawWith_call]; rfl
theorem ideal_eq : E.law (M.game C (M.unapproved 0) (unseeded C A)) True =
    mean (given (deal Γ.ρ) Γ.Δ.pass) (made (winning M E A C) oneKey C) := by
  have draw {β : Type} (l : PMF β) (f) : E.law (sample l >>= f) True = mean l fun b => E.law (f b) True := by
    rw [Env.law_sample_seq, PMF.bind_apply, mean]
  have run (d : Deal Γ.ρ) (a : Rho × Mat) (K) : E.law (do
      let x := begin d a K
      let r ← (unseeded C A (x.1, fun i => if i ∈ C then some (x.2.1 i, {}) else none)).serve M.answer
        ⟨⟨x.1, C.toList.map .corrupt⟩, fun i => (x.2.1 i, {}), x.2.2⟩
      M.unapproved 0 r.1 r.2) True = mean (Common.unif (Names Γ.ρ)) fun b => winning M E A C (begin d a K)
        (handed oneKey b.2.1) (written oneKey C a (fun i => if i ∈ C then d.heldBy i else ⟨0, 0⟩) b.2.1 b.2.2.2) := by
    simp only [mean_unif_prod, mean_const, unseeded, serve_seq, serve_sample, serve_map, _root_.bind_map_left, LawfulMonad.bind_assoc,
      draw, winning, Seeding.after]
    refine congrArg _ (funext fun s => congrArg _ (funext fun κ => ?_))
    rw [show (fun i => (if i ∈ C then some ((begin d a K).2.1 i, ({} : D.Store)) else none).map (·, handed oneKey s i)) =
        fun i => if i ∈ C then some (((begin d a K).2.1 i, {}), handed oneKey s i) else none from funext fun i => by split <;> rfl,
      show (fun i => (if i ∈ C then some ((begin d a K).2.1 i, ({} : D.Store)) else none).elim (⟨0, 0⟩ : Deal Γ.ρ) (·.1.1.1.2.2.key)) =
        fun i => if i ∈ C then d.heldBy i else ⟨0, 0⟩ from funext fun i => by split <;> rfl]
    rfl
  simp only [Model.game, Model.play, _root_.map_bind, map_pure, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, draw]
  rw [mean_comm]
  refine congrArg _ (funext fun d => ?_)
  rw [made, mean_unif_prod, mean_unif_prod]
  exact congrArg _ (funext fun rho => (mean_comm ..).trans (congrArg _ (funext fun K => congrArg _ (funext fun A' => run d (rho, A') K))))
omit M E A in
theorem seeds : Seeds := by
  intro Γ D oneKey d C n Qr A row sound few c
  refine ⟨?_, fun x => ?_⟩
  · have fin {E : Set (Deal Γ.ρ)} : (deal Γ.ρ).toOuterMeasure E ≠ ⊤ := (mean_ind ..).symm.trans_ne (mean_ind_ne_top _ (· ∈ E))
    have fin' := fin (E := {d | ¬ Γ.Δ.pass d})
    have rate := sound.rate
    have l := later (C := C) ((Draws.model D) n.Qa n.Qs Qr) (world₃ Γ).env A fun x => (c x).1
    have pos : 0 < n.R := by
      by_contra z
      nlinarith [mul_nonneg (ENNReal.toReal_nonneg (a := (deal Γ.ρ).toOuterMeasure {d | Γ.Δ.pass d})) (neg_nonneg.2 (not_lt.1 z))]
    have rest : ((deal Γ.ρ).toOuterMeasure {d | ¬ Γ.Δ.pass d}).toReal = 1 - 1 / n.R := by
      rw [eq_div_of_mul_eq pos.ne' rate |>.symm]; exact toReal_event_compl _ {d | Γ.Δ.pass d}
    have := loop_le l (lacks row (by omega)) (lacks row (by simp)) (R := .ofReal n.R) (oneKey := oneKey) (by
      rw [← ENNReal.ofReal_toReal fin, ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, rate, ENNReal.ofReal_one]) d d le_rfl
    replace this := (real_eq ..).trans_le (this.trans_eq (congrArg (· + _) (ideal_eq ..).symm))
    have ν : (world₃ Γ).env = Env.random (glaze Γ).ν := congrArg Env.random (funext fun
      | .inl _ => rfl | .inr (.inl (.inl _)) => rfl | .inr (.inl (.inr _)) => rfl | .inr (.inr _) => rfl)
    have e (p : Prog _ _ Prop) : (Env.random (protocol D oneKey d).ν).law p = (world₃ Γ).env.law (aside Ora₄.law p) := by
      rw [ν]
      refine (Env.law_random ..).trans (.trans ?_ ((Env.law_random ..).trans (ExpandA.Swap.lazy_aside (glaze Γ).ν Ora₄.law p)).symm)
      exact congrArg (lazy · p fun _ => none) (funext fun | .inl _ => rfl | .inr _ => rfl)
    refine (congrArg (fun μ : PMF Prop => (μ True).toReal) (e _)).trans_le
      ((toReal_le_add (PMF.apply_ne_top _ _) (by finiteness) this).trans (le_of_eq (congrArg _ ?_)))
    rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_pow, rest, seedLoss]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal pos.le, ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_pow,
      ENNReal.toReal_ofNat, div_eq_mul_inv]
    push_cast; rfl
  · have map {o m} {p : Prog (Move (Draws.scheme D)) Move.Reply (Forgery (types Γ) × Tab (Ora₄.Ans (ρ := Γ.ρ)))} (h : Law.Calls o p m) :
        Law.Calls o (Prod.fst <$> p) m := calls_add (m := 0) h fun _ => trivial
    exact ⟨fun _ _ _ _ => map (calls_passing _ (fun _ => id) (fun _ _ _ => id) (fun _ _ => id) (c _).1 _),
      fun _ _ _ _ => map (calls_passing _ (fun _ => id) (fun _ _ _ => id) (fun _ _ => id) (c _).2 _)⟩
omit M E A
attribute [local irreducible] OnWire.reduce OnWire.total OnWire.forgery Law.Calls unseeded Draws.recast
/-- The two inner steps, for each adversary within the counts. -/
theorem inner_of (hS : Sampled) {Γ : Setting} (P : Routine Γ.ρ Γ.R) {e oneKey d C} {n : Numbers} (Qr) (A : Adversary (protocol P.draws oneKey d).scheme _)
    (row : Γ.ρ ∈ rows) (sound : Γ.Δ.Sound n.R) (few : #C < Γ.ρ.T) (e0 : 0 ≤ e) (e1 : e ≤ 2⁻¹ ^ 42) (meets : P.Meets e) (hA : Moves n.q n.qM A) :
    Counted₃ n ((Draws.recast P.draws) (unseeded C A)) ∧ ∀ x, advantage₃ C n Qr ((Draws.recast P.draws) (unseeded C A)) ≤ x →
      OnEngine.advantage (model P.draws oneKey d n Qr) C A ≤ seedLoss n d Γ.ρ.N + redrawn (n.Qa * honest C) (2⁻¹ ^ 209) 16384 (price e) x := by
  have s := seeds Γ P.draws oneKey d C n Qr A row sound few hA
  have a := hS Γ P e C n Qr _ row sound e0 e1 meets s.2
  refine ⟨a.2, fun x p => s.1.trans ((add_comm ..).trans_le (add_le_add_right (a.1.trans ?_) _))⟩
  have z : 0 ≤ advantage₃ C n Qr ((Draws.recast P.draws) (unseeded C A)) := ENNReal.toReal_nonneg
  unfold redrawn
  gcongr
theorem around_of (h : OnWire.ToCoins) (hS : Sampled) : Around := fun Γ P e oneKey d C R n Qr Φ r A m q row sound few e0 e1 meets hB hA => by
  have t := h Γ _ _ C R Φ r A m q row few hB
  have i := inner_of hS P Qr (OnWire.reduce r A) row sound few e0 e1 meets (t.2 _ _ hA)
  exact ⟨i.1, fun x p => t.1.trans (OnWire.total_mono (i.2 x p))⟩
theorem secure_of (h : Around) (hU : Unforgeable) (hP : At228.Printed) : Secure :=
  fun Γ P e oneKey d C R n Qr Φ r U j A m q sp e0 e1 meets sub hB hA cap => by
  have T : 2 ≤ Γ.ρ.T := by
    have := sp.row; revert this; generalize Γ.ρ = ρ; revert ρ; decide
  have a := h Γ P e oneKey d C R n Qr Φ r A m q sp.row sp.dealer ((card_le_card sub).trans_lt (by rw [U.2]; omega)) e0 e1 meets hB hA
  exact ⟨a.2 _ (hP Γ C n Qr U j _ sp sub a.1 cap), (hU Γ C n Qr U j _ sp sub a.1).2⟩
theorem printed_of (h : OnWire.ToCoins) (hS : SampledPrinted) : Printed := fun Γ P oneKey d C R n Qr Φ r U j A m q sp meets sub hB hA cap => by
  have T : 2 ≤ Γ.ρ.T := by
    have := sp.row; revert this; generalize Γ.ρ = ρ; revert ρ; decide
  have few : #C < Γ.ρ.T := (card_le_card sub).trans_lt (by rw [U.2]; omega)
  have t := h Γ _ _ C R Φ r A m q sp.row few hB
  have s := seeds Γ P.draws oneKey d C n Qr (OnWire.reduce r A) sp.row sp.dealer few (t.2 _ _ hA)
  exact t.1.trans (OnWire.total_mono (s.1.trans ((add_comm ..).trans_le (add_le_add_right ((hS Γ P C).1 meets n Qr U j _ sp sub s.2 cap) _))))
theorem continuous_of (h : Around) (hP : PrintedContinuous) : Continuous :=
  fun Γ P e oneKey d C R n Qr Φ r A m q row sound few e0 e1 meets hB hA U j sp sub cap lt =>
    have a := h Γ P e oneKey d C R n Qr Φ r A m q row sound few e0 e1 meets hB hA
    a.2 _ (hP Γ C n Qr U j _ sp sub a.1 cap lt)
set_option exponentiation.threshold 2400 in
set_option maxRecDepth 8000 in
theorem figure : Figure := fun G Φ n Qr r m q N hN total qa qr hr hm hq tag R1 R2 => by
  have small := OnWire.small G Φ r m q hr hm hq tag
  have f := (OnEngine.small r hr 0 (by norm_num)).1
  have total' : (n.total : ℝ) ≤ 2 ^ 128 := by exact_mod_cast total
  have qa' : (n.Qa : ℝ) ≤ 2 ^ 72 := by exact_mod_cast qa
  have qr' : (Qr : ℝ) ≤ 2 ^ 64 := by exact_mod_cast qr
  have root (a : ℝ) (k l : ℕ) (c : ℝ) (hc : 0 ≤ c) (e : a * 10 = l) (h : (c * 2 ^ k) ^ 10 ≤ 2 ^ l) : c * 2 ^ k ≤ 2 ^ a :=
    le_of_pow_le_pow_left₀ (n := 10) (by norm_num) (by positivity) (by
      rwa [← Real.rpow_natCast (2 ^ a), ← Real.rpow_mul (by norm_num), Nat.cast_ofNat, e, Real.rpow_natCast])
  have a := root 229.1 229 2291 1.07 (by norm_num) (by norm_num) (by
    rw [mul_pow, ← pow_mul, show 2291 = 1 + 229 * 10 from rfl, pow_add]; gcongr; norm_num)
  have b := root 130.7 130 1307 1.62 (by norm_num) (by norm_num) (by
    rw [mul_pow, ← pow_mul, show 1307 = 7 + 130 * 10 from rfl, pow_add]; gcongr; norm_num)
  have s : (n.total / 2 ^ (229.1 : ℝ) + Qr / 2 ^ (130.7 : ℝ) + n.Qa / 2 ^ 162 : ℝ) ≤ 0.62 / 2 ^ 66 :=
    (add_le_add (add_le_add (div_le_div₀ (by positivity) total' (by positivity) a) (div_le_div₀ (by positivity) qr' (by positivity) b))
      (div_le_div_of_nonneg_right qa' (by positivity))).trans (by norm_num)
  have p : (n.total / 2 ^ (229.1 : ℝ) + Qr / 2 ^ (130.7 : ℝ) + n.Qa / 2 ^ 162 : ℝ) ^ (1 - 1 / 16384 : ℝ) ≤ 0.63 / 2 ^ 66 := by
    have two : (0 : ℝ) < 2 := two_pos
    refine (Real.rpow_le_rpow (add_nonneg (add_nonneg (div_nonneg (Nat.cast_nonneg _) (Real.rpow_pos_of_pos two _).le)
      (div_nonneg (Nat.cast_nonneg _) (Real.rpow_pos_of_pos two _).le)) (div_nonneg (Nat.cast_nonneg _) (pow_pos two _).le)) s (by norm_num)).trans ?_
    rw [Real.rpow_sub (by positivity), Real.rpow_one, div_le_iff₀ (by positivity)]
    have : (0.99 : ℝ) ≤ (0.62 / 2 ^ 66 : ℝ) ^ (1 / 16384 : ℝ) := by
      refine le_trans ?_ (Real.rpow_le_rpow (x := 2 ^ (-67 : ℝ)) (by positivity) (by rw [Real.rpow_neg (by norm_num)]; norm_num) (by norm_num))
      rw [← Real.rpow_mul (by norm_num), Real.rpow_def_of_pos (by norm_num)]
      have := Real.log_two_lt_d9
      exact le_trans (by linarith) (Real.add_one_le_exp _)
    exact le_trans (by norm_num) (mul_le_mul_of_nonneg_left this (by positivity))
  have z : seedLoss n 256 N ≤ 1 / 2 ^ 120 := by
    have q' : (n.q : ℝ) ≤ 2 ^ 128 := by exact_mod_cast (show n.q ≤ n.total by unfold Numbers.total; omega).trans total
    have N' : (2 : ℝ) ^ (N + 2) ≤ 2 ^ 22 := pow_le_pow_right₀ one_le_two (by omega)
    have h1 : 1 / n.R ≤ 1 := (div_le_one (by linarith)).2 R1
    have h2 : 1 / 2 ≤ 1 / n.R := one_div_le_one_div_of_le (by linarith) R2
    unfold seedLoss
    exact (add_le_add (div_le_div_of_nonneg_right (mul_le_mul R2 (add_le_add q' (mul_le_mul_of_nonneg_left N' (by positivity))) (by positivity)
      (by norm_num)) (by positivity)) (pow_le_pow_left₀ (by linarith) (show 1 - 1 / n.R ≤ 1 / 2 by linarith) _)).trans (by norm_num)
  have y : (n.Qa / 2 ^ 204 : ℝ) ≤ 2 ^ 72 / 2 ^ 204 := div_le_div_of_nonneg_right qa' (by positivity)
  have w : Moulin.Engine.factor r * (seedLoss n 256 N + 2⁻¹ ^ 219 + n.Qa / 2 ^ 204 + 1.053 *
      (n.total / 2 ^ (229.1 : ℝ) + Qr / 2 ^ (130.7 : ℝ) + n.Qa / 2 ^ 162) ^ (1 - 1 / 16384 : ℝ)) ≤
      1.0003 * (1 / 2 ^ 120 + 2⁻¹ ^ 219 + 2 ^ 72 / 2 ^ 204 + 1.053 * (0.63 / 2 ^ 66)) :=
    (mul_le_mul_of_nonneg_left (by gcongr) (Real.exp_pos _).le).trans (mul_le_mul_of_nonneg_right f (by positivity))
  have v : (1 / 2 ^ 66 + 1 / 2 ^ 148 : ℝ) + 1.0003 * (1 / 2 ^ 120 + 2⁻¹ ^ 219 + 2 ^ 72 / 2 ^ 204 + 1.053 * (0.63 / 2 ^ 66)) ≤ 2⁻¹ ^ 65 := by norm_num
  refine le_trans (le_of_eq ?_) ((add_le_add small w).trans v)
  ring

end Glaze.Game.At228.All
