import Graupel.Acyclic.Certificate.Proof.Tails
import Graupel.Acyclic.Proof.Counts
import Graupel.Proof.NoiseTailJoin
import Graupel.Proof.Top.NumRanged
/-! # Graupel with no key cycle: one draw of the dealer stays within its bounds -/
noncomputable section
namespace Graupel.Acyclic.Certificate
open Classical Finset Real Function Common Graupel.Proof Graupel.Proof.Rows Graupel.Proof.Noise Graupel.Proof.Noise.Tail
open Graupel.Proof.Games
open Graupel.Reshare.Range (chance_eq chance_mono chance_exists_le chance_or chance_exists)
open Graupel.Proof.Up.Sums.Wit (of_each)
open Common.Subgaussian (pi)
open scoped ENNReal
attribute [local irreducible] rowsUnder

/-- The dealer's draws, one after the other. -/
theorem keyGen_mean (φ : Keys → ℝ≥0∞) : mean keyGenDist φ = mean (unif Key) fun ρ => mean (unif Key) fun seed =>
    mean (unif Mat) fun A => mean (unif rowsSk.R) fun a => mean (unif rowsOk.R) fun a' => mean testedKey fun s =>
    mean (roundedGamma (gammaCentre s)) fun Γ => mean (each 5 fun _ => lockSecret) fun g => mean rowsSk.secret fun sk =>
    mean rowsOk.secret fun ok => mean (rowsSk.body a sk (payloadSk sk s Γ)) fun b =>
    mean (rowsOk.body a' ok (payloadOk sk s.1 g ok)) fun b' => φ ⟨⟨⟨ρ, image A s, seed, b, b'⟩, A, a, a'⟩, s, Γ, g, sk, ok⟩ := by
  unfold keyGenDist keyGen
  rw [Graupel.lazy_sample, mean_bind]
  refine congrArg _ (funext fun ρ => ?_)
  rw [Graupel.lazy_sample, mean_bind]
  refine congrArg _ (funext fun seed => ?_)
  refine (congrArg (mean · φ) (lazy_three Oracle.dist (x := .expandA ρ) (y := .halvesSk seed) (z := .halvesOk seed) _
    nofun nofun nofun)).trans ?_
  simp only [Graupel.lazy_sample, lazy_pure, mean_bind, mean_pure]
  rfl
theorem mean_body (T : Rows) (G : T.R → ℝ≥0∞) (a x m) : mean (T.body a x m) (fun b => G (b + a * T.into x - m)) = mean T.noise G := by
  rw [Rows.body, mean_map]
  exact congrArg _ (funext fun e => congrArg G (by ring))
theorem split_le {B : Keys → Prop} {S : Pair → Prop} {H : (Fin 5 → LockSecret) → Prop} {F : SkSecret → Prop}
    {F' : Coefficients → Prop} {G : rowsSk.R → Prop} {G' : rowsOk.R → Prop}
    (h : ∀ κ, B κ → S κ.s ∨ H κ.g ∨ F κ.sk ∨ F' κ.ok ∨ G (errorSk κ) ∨ G' (errorOk κ)) : Reshare.Range.chance keyGenDist B ≤
      Reshare.Range.chance testedKey S + Reshare.Range.chance (each 5 fun _ => lockSecret) H + Reshare.Range.chance rowsSk.secret F +
      Reshare.Range.chance rowsOk.secret F' + Reshare.Range.chance rowsSk.noise G + Reshare.Range.chance rowsOk.noise G' := by
  simp only [chance_eq]
  refine (mean_mono _ (g' := fun κ => ind (S κ.s) + ind (H κ.g) + ind (F κ.sk) + ind (F' κ.ok) + ind (G (errorSk κ)) +
    ind (G' (errorOk κ))) fun κ _ => ?_).trans (le_of_eq ?_)
  · by_cases b : B κ
    · refine (ind_le_one _).trans ?_
      have one {p : Prop} (k : p) : ind p = 1 := if_pos k
      rcases h κ b with k | k | k | k | k | k <;> rw [one k] <;>
        repeat first | exact le_rfl | exact le_add_self | apply le_add_right
    · simp [b, ind]
  · rw [keyGen_mean]
    simp only [errorSk, errorOk, mean_add, mean_const, mean_body rowsSk fun e => ind (G e), mean_body rowsOk fun e => ind (G' e)]

theorem loud (l : List Row) : Reshare.Range.chance (rowDraws Row.error l) (¬ Quiet l ·) ≤ l.length * .ofReal (2 ^ (-1000 : ℝ)) := by
  rw [rowDraws, Weights.chance_map]
  refine le_trans (chance_mono _ fun e m h => ?_) ((chance_exists_le _ (fun i (e : Fin l.length → Parts) => 42200 < Rows.size (e i))
    _ fun i => (chance_at (fun i : Fin l.length => l[i].error) i (42200 < Rows.size ·)).trans_le ?_).trans_eq
      (by rw [Fintype.card_fin]))
  · by_contra c
    refine h fun i => ⟨e i, not_lt.1 fun k => c ⟨i, k⟩, fun ⟨b, k⟩ => ?_, rfl⟩
    have := of_each m i
    rw [Row.error, k] at this
    exact (PMF.mem_support_pure_iff ..).1 this
  · unfold Row.error
    split
    · rw [chance_eq, mean_pure', ind, if_neg (by simp [Rows.size])]; exact zero_le
    · exact far.1
theorem pi_at {κ : Type} [Fintype κ] {B : κ → Type} (P : ∀ k, PMF (B k)) (j : κ) (f : B j → ℝ≥0∞) :
    mean (pi P) (fun y => f (y j)) = mean (P j) f := by
  let u := update (fun (k : κ) (_ : B k) => (1 : ℝ≥0∞)) j f
  have l : mean (pi P) (fun y => f (y j)) = ∑' y : ∀ k, B k, ∏ k, P k (y k) * u k (y k) := tsum_congr fun y => by
    rw [prod_mul_distrib, prod_eq_single (f := fun k => u k (y k)) j (fun k _ ne => by simp only [u, update_of_ne ne]) (by simp)]
    simp only [u, update_self]; rfl
  rw [l, Subgaussian.tsum_pi fun k b => P k b * u k b, prod_eq_single j (fun k _ ne => by
    simp only [u, update_of_ne ne, mul_one, (P k).tsum_coe]) (by simp)]
  simp only [u, update_self]; rfl
theorem short_tail {R : Type} (f : Coefficients → R) :
    Reshare.Range.chance ((coefficientsOf (gauss 4.53)).map f) (¬ Short f ·) ≤ .ofReal (2 ^ (-1000 : ℝ)) := by
  rw [Weights.chance_map]
  refine ((chance_mono _ fun e _ l => ?_).trans Keep.Noise.row_tail).trans (ENNReal.ofReal_le_ofReal ?_)
  · by_contra c
    have := (Bind.norm_sq e).ge.trans (pow_le_pow_left₀ (Bind.norm_nonneg' _) (not_lt.1 c) 2)
    exact l ⟨e, by exact_mod_cast this.trans (show _ ≤ (42200 : ℝ) ^ 2 by norm_num), rfl⟩
  · rw [rpow_def_of_pos two_pos, exp_le_exp]; linarith [log_two_lt_d9]

theorem secret_le : Reshare.Range.chance rowsSk.secret (fun x => (∃ j, ¬ Inside (RingSk.element (x.1 j))) ∨ ∃ b, Noise.prf < Rows.size (x.2 b)) ≤
    39 * (.ofReal (2 ^ (-137.3 : ℝ)) + (.ofReal (2 ^ (-142.1 : ℝ)) + .ofReal (2 ^ (-140.1 : ℝ)))) + 48 * .ofReal (2 ^ (-1000 : ℝ)) := by
  refine (chance_or ..).trans (add_le_add ?_ ?_)
  · have : Reshare.Range.chance rowsSk.secret (fun x => ∃ j, ¬ Inside (RingSk.element (x.1 j))) =
        Reshare.Range.chance chainKeys fun x => ∃ j, ¬ Inside (RingSk.element (x j)) := by
      simp only [chance_eq, skSecrets, mean_bind', mean_pure', mean_const]
    refine this.trans_le ((chance_exists_le _ _ _ fun j => (chance_at _ j fun v => ¬ Inside (RingSk.element v)).trans_le
      (le_trans (chance_mono _ fun v _ h => ?_) ((chance_or ..).trans (add_le_add peak ((chance_or ..).trans
        (add_le_add line heavy)))))).trans_eq (by simp))
    simpa only [Inside, not_and_or, not_forall, not_le] using h
  · have : Reshare.Range.chance rowsSk.secret (fun x => ∃ b, Noise.prf < Rows.size (x.2 b)) =
        Reshare.Range.chance (each 48 fun _ => partsOf (gauss 284.3)) fun w => ∃ b, Noise.prf < Rows.size (w b) := by
      simp only [chance_eq, skSecrets, mean_bind', mean_pure', mean_const]
    exact this.trans_le ((chance_exists_le _ _ _ fun b => (chance_at _ b (Noise.prf < Rows.size ·)).trans_le far.2).trans_eq (by simp))
theorem large_le : Reshare.Range.chance rowsSk.noise (fun e => ∃ j : Fin 39, ¬ Quiet (rowsUnder j) (e j)) ≤
    39 * (48 * .ofReal (2 ^ (-1000 : ℝ))) := by
  refine (chance_exists_le _ _ (48 * .ofReal (2 ^ (-1000 : ℝ))) fun j => ?_).trans_eq (by rw [Fintype.card_fin]; rfl)
  rw [chance_eq]
  refine (pi_at (fun j : Fin 39 => rowDraws Row.error (rowsUnder j)) j fun e => ind (¬ Quiet (rowsUnder j) e)).trans_le ?_
  rw [← chance_eq]
  exact (loud _).trans (mul_le_mul_left (by exact_mod_cast (counts_hold.2.2.2.2.2.2.2.2.1 j j.2).2.1) _)
theorem small_le : Reshare.Range.chance rowsOk.noise (fun e => ¬ Quiet (rowsUnder 39) e.1 ∨ ¬ Short ringElement e.2.1 ∨
    (∃ r, ¬ Short ringElement (e.2.2.1 r)) ∨ ∃ r, ¬ Short LockRing.element (e.2.2.2 r)) ≤
      18 * .ofReal (2 ^ (-1000 : ℝ)) + (.ofReal (2 ^ (-1000 : ℝ)) + (3 * .ofReal (2 ^ (-1000 : ℝ)) + 20 * .ofReal (2 ^ (-1000 : ℝ)))) := by
  refine (chance_or ..).trans (add_le_add ?_ ((chance_or ..).trans (add_le_add ?_ ((chance_or ..).trans (add_le_add ?_ ?_)))))
  · have : Reshare.Range.chance rowsOk.noise (fun e => ¬ Quiet (rowsUnder 39) e.1) =
        Reshare.Range.chance (rowDraws Row.error (rowsUnder 39)) (¬ Quiet (rowsUnder 39) ·) := by
      simp only [chance_eq, mean_bind', mean_pure', mean_const]
    exact this.trans_le ((loud _).trans_eq (by rw [counts_hold.2.2.2.2.2.1]; rfl))
  · refine le_of_eq_of_le ?_ (short_tail ringElement)
    simp only [chance_eq, mean_map, mean_bind', mean_pure', okErrors, mean_const]
  · refine (chance_exists_le _ _ _ fun r => le_of_eq_of_le ?_ (short_tail ringElement)).trans_eq (by simp)
    rw [← chance_at (fun _ : Fin 3 => (coefficientsOf (gauss 4.53)).map ringElement) r]
    simp only [chance_eq, mean_bind', mean_pure', okErrors, mean_const]
  · refine (chance_exists_le _ _ _ fun r => le_of_eq_of_le ?_ (short_tail LockRing.element)).trans_eq (by simp)
    rw [← chance_at (fun _ : Fin 20 => (coefficientsOf (gauss 4.53)).map LockRing.element) r]
    simp only [chance_eq, mean_bind', mean_pure', okErrors, mean_const]
set_option exponentiation.threshold 1100 in
theorem total : 2 ^ (-195 : ℝ) + 39 * (2 ^ (-137.3 : ℝ) + 2 ^ (-142.1 : ℝ) + 2 ^ (-140.1 : ℝ)) + 2 ^ (-133 : ℝ) +
    1962 * 2 ^ (-1000 : ℝ) ≤ (2 ^ (-130.9 : ℝ) : ℝ) := by
  have a := Flood.two_le (x := -137.3) (-138) 7 10 1.63 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have b := Flood.two_le (x := -142.1) (-143) 9 10 1.87 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have c := Flood.two_le (x := -140.1) (-141) 9 10 1.87 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have d := Flood.le_two (x := -130.9) (-131) 1 10 1.07 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e := Flood.two_small (k := 195) 195 (by norm_num)
  have f := Flood.two_small (k := 133) 133 (by norm_num)
  have g := Flood.two_small (k := 1000) 200 (by norm_num)
  norm_num at a b c d e f g ⊢
  linarith
theorem supported : Reshare.Range.chance keyGenDist (fun κ => ¬ ((∀ i, |κ.ok i| ≤ 1) ∧
    ∀ c, GoodChallenge c → |((∑ i, autocorrelation c i * κ.Γ i : ℤ) : ℝ)| ≤ 2 ^ (26.9 : ℝ))) = 0 := by
  have zero {α : Type} (p : PMF α) {f : α → ℝ≥0∞} (h : ∀ a ∈ p.support, f a = 0) : mean p f = 0 :=
    le_antisymm ((mean_mono _ fun a m => (h a m).le).trans (mean_const ..).le) zero_le
  rw [chance_eq, keyGen_mean]
  exact zero _ fun _ _ => zero _ fun _ _ => zero _ fun _ _ => zero _ fun _ _ => zero _ fun _ _ => zero _ fun s hs => zero _ fun Γ hΓ =>
    zero _ fun _ _ => zero _ fun _ _ => zero _ fun ok hok => zero _ fun _ _ => zero _ fun _ _ =>
      if_neg (not_not.2 ⟨fun i => Up.Sums.Wit.trit_small (of_each hok i), (short s hs).2 Γ hΓ⟩)
theorem rare : Rare := by
  refine (chance_mono _ (E' := fun κ => (¬ Drawn κ ∧ (∀ i, |κ.ok i| ≤ 1) ∧ ∀ c, GoodChallenge c →
      |((∑ i, autocorrelation c i * κ.Γ i : ℤ) : ℝ)| ≤ 2 ^ (26.9 : ℝ)) ∨ ¬ ((∀ i, |κ.ok i| ≤ 1) ∧ ∀ c, GoodChallenge c →
      |((∑ i, autocorrelation c i * κ.Γ i : ℤ) : ℝ)| ≤ 2 ^ (26.9 : ℝ)))
    fun κ _ bad => (Classical.em _).imp_left (⟨bad, ·⟩)).trans ((chance_or ..).trans ?_)
  rw [supported, add_zero]
  refine (split_le (S := fun s => ¬ ((∀ i, |s.1 i| ≤ 32) ∧ ∀ i, |s.2 i| ≤ 32)) (H := fun D => ¬ ∀ k, ∑ i, D k i ^ 2 ≤ 729)
    (F' := fun y => ∃ σ : Emb, s2max < ‖σ (RingSk.ofOk (RingOk.element y))‖) fun κ bad => ?_).trans
    ((add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (b := 0) ?_ Two.Actual.lanes_long) secret_le) second) large_le)
      small_le).trans (le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal total)))
  · by_contra c
    simp only [not_or, not_not, not_exists, not_lt] at c
    exact bad.1 ⟨c.2.2.1.1, c.2.2.2.1, c.2.2.1.2, c.2.2.2.2.1, c.2.2.2.2.2.1, c.2.2.2.2.2.2, c.1, c.2.1, bad.2.1, bad.2.2⟩
  · exact (chance_mono _ (E' := fun _ => False) fun s m h => h (short s m).1).trans (by simp [Reshare.Range.chance])
  · rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
    ring
end Graupel.Acyclic.Certificate
