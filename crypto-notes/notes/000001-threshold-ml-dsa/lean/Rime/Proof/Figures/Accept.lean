import Common.Tools.Challenge
import Rime.Proof.Figures.Plan
import Rime.Proof.Figures.SampMask
import Rime.Proof.Functions
import Rime.Proof.Lemmas.Sampler.AccRows
import Rime.Proof.Lemmas.Sampler.JointVec
import Rime.Proof.Lemmas.Sampler.WAllMain
open Common Rime.Lemmas.Sampler
noncomputable section
namespace Rime.Constants
open Classical Finset Function Shared.Games Rime.Lemmas.Sampler Real
open scoped ENNReal

theorem powers_eq (Z : ℕ) : powers Z 64 192 = Rime.trials Z := by
  have f : ∀ a : ℤ, ∀ b : ℤ, 0 ≤ b → Int.fdiv a b = a / b := fun a b hb => Int.fdiv_eq_ediv_of_nonneg a hb
  have g : ∀ (a : ℤ) (i : ℕ), Int.fdiv a (Z * i) = a / (Z * i) := fun a i => f _ _ (by positivity)
  simp only [powers, Rime.trials, Rime.trialsP0, g, f _ (2 ^ 256) (by positivity), f _ (2 ^ 192) (by positivity)]

def word : B 8 ≃ Fin (2 ^ 64) := finFunctionFinEquiv.trans (finCongr (by norm_num))
theorem word_val (x : B 8) : (word x).val = le x := finFunctionFinEquiv_apply_val x

theorem accept_eq (Z D L : ℕ) (c : Challenge) (N x : Pair) (u : Fin 64 → B 8) : _root_.Rime.accept Z D L c N x u =
    Lemmas.Sampler.Rime.accept (Rime.trials Z) (2 * D * cross c N x + energy c N + L)
      fun j => if h : j < 64 then (word (u ⟨j, h⟩) : ℕ) else 0 := by
  unfold _root_.Rime.accept Lemmas.Sampler.Rime.accept
  rw [powers_eq]
  dsimp only
  generalize 2 * D * cross c N x + energy c N + L = E
  generalize Rime.trials Z = T
  refine congrArg (decide (E ≤ 0) || ·) ?_
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true', word_val]
  refine ⟨fun h j hj => ?_, fun h j hj => ?_⟩
  · rw [dif_pos hj]
    by_cases hb : E.toNat.testBit j
    · exact .inr (h ⟨j, hj⟩ hb)
    · exact .inl (eq_false_of_ne_true hb)
  · have := h j j.2
    rw [dif_pos j.2, hj] at this
    simpa using this

theorem accept_chance (Z D L : ℕ) (c : Challenge) (N x : Pair) : (unif (Fin 64 → B 8)).map (_root_.Rime.accept Z D L c N x) true =
    .ofReal (Rime.accProb (Rime.trials Z) (2 * D * cross c N x + energy c N + L)) := by
  let e : (Fin 64 → B 8) ≃ (Fin 64 → Fin (2 ^ 64)) := Equiv.piCongrRight fun _ => word
  have : _root_.Rime.accept Z D L c N x = (fun u : Fin 64 → Fin (2 ^ 64) => Lemmas.Sampler.Rime.accept (Rime.trials Z)
      (2 * D * cross c N x + energy c N + L) fun j => if h : j < 64 then (u ⟨j, h⟩ : ℕ) else 0) ∘ e :=
    funext fun u => (accept_eq Z D L c N x u).trans (by simp only [comp_apply, e, Equiv.piCongrRight_apply, Pi.map_apply])
  have hc : ∀ a b : ℕ, (Fintype.card (Fin a → Fin (2 ^ b)) : ℝ) = 2 ^ (b * a) := fun a b => by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [this, ← PMF.map_comp, unif_map_equiv, map_eq_count _ _ _ fun _ => Iff.rfl, hc]
  rfl

theorem rows_Z : ∀ ρ ∈ rows, 2 ^ 30 ≤ ρ.Z ∧ ρ.Z ≤ 2 ^ 50 := by decide +kernel

theorem flag_under (ρ : Row) (hρ : ρ ∈ rows) (c : Challenge) (N : Pair) :
    Under (ofRow ρ) ρ.L dMasked c N (flagLaw ρ c N · true) ∧
    ∀ x, 2 * ρ.L * cross c N x + energy c N + ρ.lnMZ ≤ 0 → flagLaw ρ c N x true = 1 := by
  obtain ⟨hZ, hZ'⟩ := rows_Z ρ hρ
  have cut : ∀ x, 2 * ρ.L * cross c N x + energy c N + ρ.lnMZ < 2 ^ 58 → flagLaw ρ c N x true =
      .ofReal (Rime.accProb (Rime.trials ρ.Z) (2 * ρ.L * cross c N x + energy c N + ρ.lnMZ)) := fun x h => by
    rw [← accept_chance, flagLaw]
    exact congrArg (PMF.map · _ true) (funext fun u => by simp only [acceptCut, h, decide_true, Bool.and_true])
  refine ⟨fun x => ?_, fun x h => ?_⟩
  · by_cases h : 2 * ρ.L * cross c N x + energy c N + ρ.lnMZ < 2 ^ 58
    · have := Rime.accept_claim ρ.Z hZ _ h
      simp only [cut x h]
      exact ⟨ENNReal.ofReal_le_ofReal this.2, ENNReal.ofReal_le_ofReal this.1⟩
    · have z : flagLaw ρ c N x true = 0 := by
        rw [flagLaw, show acceptCut ρ c N x = fun _ => false from funext fun u => by simp only [acceptCut, h, decide_false,
          Bool.and_false]]
        simp [PMF.map_apply]
      simp only [z]
      refine ⟨le_of_eq (ENNReal.ofReal_of_nonpos (sub_nonpos.2 ((min_le_right _ _).trans ?_))), zero_le⟩
      push Not at h
      simp only [ofRow]
      generalize 2 * ρ.L * cross c N x + energy c N + ρ.lnMZ = E at h
      have hE : (2 : ℝ) ^ 58 ≤ E := by exact_mod_cast h
      have h1 : (0 : ℝ) < ρ.Z := by exact_mod_cast (by omega : 0 < ρ.Z)
      have h2 : (ρ.Z : ℝ) ≤ 2 ^ 50 := by exact_mod_cast hZ'
      have h3 : -(E : ℝ) / ρ.Z ≤ (58 : ℕ) * -1 := by rw [div_le_iff₀ h1]; push_cast; nlinarith
      refine (exp_le_exp.2 h3).trans ?_
      rw [exp_nat_mul, dMasked, show (2 : ℝ) ^ (-58 : ℤ) = (1 / 2) ^ 58 by norm_num]
      exact pow_le_pow_left₀ (exp_pos _).le (by rw [exp_neg, one_div]; exact inv_anti₀ two_pos (by linarith [add_one_le_exp 1])) _
  · rw [flagLaw, show acceptCut ρ c N x = fun _ => true from funext fun u => by
      simp only [acceptCut, _root_.Rime.accept, h, decide_true, Bool.true_or, Bool.true_and, decide_eq_true_eq]; linarith]
    exact (congrArg (· true) (PMF.map_const _ true)).trans (PMF.pure_apply_self _)

theorem samp_bound {v₁ v₂ : ℕ × ℕ} (h₁ : BoundHolds v₁.1 v₁.2) (h₂ : BoundHolds v₂.1 v₂.2) {X : Strings} {x : Pair}
    (hx : x ∈ gaussianSample v₁ v₂ X) : (∀ i, |x.1 i| ≤ bound v₁.1 v₁.2) ∧ ∀ i, |x.2 i| ≤ bound v₂.1 v₂.2 := by
  have e : ∀ k < 2816, (sampleVec X.bit (blk v₁.1 v₁.2) (blk v₂.1 v₂.2)).1.getD k 0 =
      (value (X.bit (k % 256 % 64)) (blk v₁.1 v₁.2) (blk v₂.1 v₂.2) (4 * (k / 256) + k % 256 / 64)).1 := fun k hk => by
    unfold sampleVec
    rw [getD_out _ k hk]
  unfold gaussianSample at hx
  dsimp only at hx
  split_ifs at hx
  · cases hx
  obtain rfl := Option.some_injective _ hx
  refine ⟨fun i => ?_, fun i => ?_⟩ <;> dsimp only <;> rw [e _ (by omega)]
  · exact h₁ _ _ _ _ (if_pos (by omega))
  · exact h₂ _ _ _ _ (if_neg (by omega))

theorem rows_range : ∀ ρ ∈ rows, (1 ≤ 4 * ρ.V ∧ 32 * ρ.V ≤ 496 * 4 ^ 12) ∧ let w : ℤ := 49 * 2 ^ ρ.nb
    2 * ρ.L * (1280 * (bound (32 * ρ.V) 1 * w) + 8 * (1536 * (bound ρ.V 1 * w))) + (1280 * (w * w) + 2 * (1536 * (w * w))) + ρ.lnMZ
      < 2 ^ 58 := by decide +kernel

theorem accepts : Accepts := fun ρ hρ c N => ⟨flag_under ρ hρ c N, fun hc hN X x hx u => by
  obtain ⟨⟨r1, r2⟩, r3⟩ := rows_range ρ hρ
  obtain ⟨⟨o, rfl⟩, -⟩ := hc
  obtain ⟨b1, b2⟩ := samp_bound (WAll.exact_all _ _ one_pos (by omega) (by omega)).2
    (WAll.exact_all _ _ one_pos (by omega) (by omega)).2 hx
  have hr := of_decide_eq_true (Bool.and_eq_true_iff.1 hN).1
  have w1 := abs_scale_challenge o N.1 (2 ^ ρ.nb) fun i => abs_le.2 ⟨(hr.1 i).1, (hr.1 i).2.le⟩
  have w2 := abs_scale_challenge o N.2 (2 ^ ρ.nb) fun i => abs_le.2 ⟨(hr.2 i).1, (hr.2 i).2.le⟩
  have i1 := (le_abs_self _).trans (Rime.Rows.abs_inner_le _ _ _ _ b1 w1)
  have i2 := (le_abs_self _).trans (Rime.Rows.abs_inner_le _ _ _ _ b2 w2)
  have i3 := (le_abs_self _).trans (Rime.Rows.abs_inner_le _ _ _ _ w1 w1)
  have i4 := (le_abs_self _).trans (Rime.Rows.abs_inner_le _ _ _ _ w2 w2)
  have : 2 * ρ.L * cross (sampleInBall o) N x + energy (sampleInBall o) N + ρ.lnMZ < 2 ^ 58 := by
    refine lt_of_le_of_lt ?_ r3
    simp only [cross, energy, dot, sq]
    push_cast at i1 i2 i3 i4
    gcongr
  simp only [acceptCut, this, decide_true, Bool.and_true]⟩
end Rime.Constants
