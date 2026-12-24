import Gyre.Unfiltered.Proof.Base
open Gyre.Unfiltered Common Common.Coin

noncomputable section
attribute [local irreducible] Coin.unif setup game
namespace Gyre.Unfiltered.Top
open Classical Finset
open scoped ENNReal

variable {α : Type}

theorem prob_noAsk_le {p : Coin.P α} (hp : NoAsk p) {f g : α → Coin.P Bool} {T : Table} {ε : ℝ≥0∞}
    (h : ∀ a, prob (f a) T ≤ prob (g a) T + ε) : prob (p >>= f) T ≤ prob (p >>= g) T + ε := by
  refine prob_bind_le fun r hr => ?_
  rw [hp.run, PMF.support_map] at hr
  obtain ⟨a, -, rfl⟩ := hr
  exact h a

theorem game_le (ahead : HopAhead) (met : HopMet) {𝒜 : Attacker} {qH N : ℕ}
    (hc : ∀ rho A t v, Caps (𝒜 rho A t v) qH N) (A : Mat) {m : ℝ≥0∞} (hm : MassLe A m) :
    prob (game 𝒜 A (fun s1 t => (t, realFin A t s1)) false (wins A)) (fun _ => none) ≤
    prob (game 𝒜 A (fun s1 t => (t, draw A s1 (t - A.app s1) 0 (fun _ => none) fun _ => False)) false (wins A))
      (fun _ => none) + N * (qH + 3 * N + 4) * m := by
  rw [game_eq, game_eq]
  refine prob_noAsk_le (NoAsk.unif _) fun rho => prob_noAsk_le (NoAsk.setup A) fun r => ?_
  cases r.2 with
  | none => exact le_self_add
  | some key => exact (ahead ..).trans_le (met _ A rho key.2 key.1 qH N m (hc ..) hm)

theorem mean_le {β : Type} (μ : PMF β) {f g mass : β → ℝ≥0∞} {c e : ℝ≥0∞} (h : ∀ b, f b ≤ g b + c * mass b)
    (he : ∑' b, μ b * mass b ≤ e) : ∑' b, μ b * f b ≤ ∑' b, μ b * g b + c * e := by
  calc ∑' b, μ b * f b ≤ ∑' b, (μ b * g b + c * (μ b * mass b)) :=
        ENNReal.tsum_le_tsum fun b => by
          rw [mul_left_comm, ← mul_add]
          gcongr
          exact h b
    _ = ∑' b, μ b * g b + c * ∑' b, μ b * mass b := by rw [ENNReal.tsum_add, ENNReal.tsum_mul_left]
    _ ≤ _ := by gcongr

theorem prob_real_le (entropy : Entropy) (ahead : HopAhead) (met : HopMet) {𝒜 : Attacker} {qH N : ℕ}
    (hc : ∀ rho A t v, Caps (𝒜 rho A t v) qH N) :
    prob (real 𝒜) (fun _ => none) ≤
      prob (keyed 𝒜 fun _ => False) (fun _ => none) + N * (qH + 3 * N + 4) * 2⁻¹ ^ 1023 := by
  obtain ⟨mass, hmass, hmean⟩ := entropy
  unfold real keyed
  rw [prob_unif_bind, prob_unif_bind]
  exact mean_le _ (fun A => game_le ahead met hc A (hmass A)) hmean

theorem toReal_le {a b : ℝ≥0∞} (hb : b ≤ 1) {qH N k : ℕ} (h : a ≤ b + N * (qH + 3 * N + 4) * 2⁻¹ ^ k) :
    a.toReal ≤ b.toReal + N * (qH + 3 * N + 4) / 2 ^ k := by
  have hb' : b ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hb
  have hcost : (N * (qH + 3 * N + 4) * 2⁻¹ ^ k : ℝ≥0∞) = ENNReal.ofReal (N * (qH + 3 * N + 4) / 2 ^ k) := by
    rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num), div_eq_mul_inv,
      ENNReal.ofReal_ofNat, ENNReal.inv_pow]
    congr 1
    norm_cast
  rw [hcost] at h
  calc a.toReal ≤ (b + ENNReal.ofReal (N * (qH + 3 * N + 4) / 2 ^ k)).toReal :=
        ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hb', ENNReal.ofReal_ne_top⟩) h
    _ = _ := by rw [ENNReal.toReal_add hb' ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity)]

theorem real_le (entropy : Entropy) (ahead : HopAhead) (met : HopMet) {𝒜 : Attacker} {qH N : ℕ}
    (hc : ∀ rho A t v, Caps (𝒜 rho A t v) qH N) :
    Coin.Pr (real 𝒜) ≤ Coin.Pr (keyed 𝒜 (· < 0)) + N * (qH + 3 * N + 4) / 2 ^ 1023 := by
  have : (fun j : ℕ => j < 0) = fun _ => False := funext fun j => propext (iff_false_intro (Nat.not_lt_zero j))
  rw [this]
  exact toReal_le (prob_le_one ..) (prob_real_le entropy ahead met hc)

theorem keyed_le (mask : HopMask) (𝒜 : Attacker) (N : ℕ) : Coin.Pr (keyed 𝒜 (· < 0)) ≤ Coin.Pr (keyed 𝒜 (· < N))
    + ∑ τ ∈ range N, ∑ second, mlwe (box 5 (-16) 31) (box 6 (-64) 127) (toMasks 𝒜 τ second) := by
  induction N with
  | zero => rw [sum_range_zero, add_zero]
  | succ N ih =>
    rw [sum_range_succ]
    linarith [mask 𝒜 N]

theorem sample_le (s : Coin.P (Vec 5 Fq)) (e : Coin.P (Vec 6 Fq)) (D : Mat → Vec 6 Fq → Coin.P Bool) :
    Coin.Pr (do let A ← Coin.unif Mat; D A (A.app (← s) + (← e))) ≤ Coin.Pr (do D (← Coin.unif Mat) (← Coin.unif (Vec 6 Fq))) + mlwe s e D :=
  sub_le_iff_le_add'.1 (le_abs_self _)

end Gyre.Unfiltered.Top

namespace Gyre.Unfiltered
open Gyre.Unfiltered.Top

theorem top : Entropy → HopAhead → HopMet → HopMask → HopAll → HopKey → HopEnd → SisCalls → Unforgeable := by
  intro entropy ahead met mask all key ending calls 𝒜 qH N hc
  have hc : ∀ rho A t v, Caps (𝒜 rho A t v) qH N := hc
  refine ⟨?_, calls 𝒜 qH N hc⟩
  have h1 := real_le entropy ahead met hc
  have h2 := keyed_le mask 𝒜 N
  have h3 := (all 𝒜 qH N hc).trans (key 𝒜)
  have h4 := sample_le (box 5 (-4) 8) (box 6 (-4) 8) (toKey 𝒜)
  have h5 := ending 𝒜 qH N hc
  rw [h3] at h2
  generalize (N * (qH + 3 * N + 4) / 2 ^ 1023 : ℝ) = c1 at h1 ⊢
  generalize ((qH + 3 * N + 4) ^ 2 / 2 ^ 512 : ℝ) = c2 at h5 ⊢
  linarith

end Gyre.Unfiltered
