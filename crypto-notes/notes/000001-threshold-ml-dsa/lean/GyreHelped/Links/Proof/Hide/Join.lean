import GyreHelped.Links.Proof.Hide.Defs
/-! # From the steps to `Hides` -/
noncomputable section
namespace GyreHelped.Links.Hide
open Classical Finset Function Common Common.Channels Net
open scoped BigOperators ENNReal
variable [Slots] {N : Net} {κ : Capsule Key}

local instance : Fintype ((N.Link Slots.n) → Key) := @Pi.instFintype _ _ (fun _ _ => propDecidable _) _ _
theorem seeds_uniform (φ : Kem.Seeds κ (N.Pair Slots.n) (N.Link Slots.n) → ℝ≥0∞) : mean (Kem.seeds κ (N.host (S := Slots.n))) φ =
    mean (Kem.seeds κ (N.host (S := Slots.n))) fun z => mean (unif ((N.Link Slots.n) → Key)) fun u => φ { z with uniform := u } := by
  simp only [Kem.seeds, mean_bind', mean_pure', mean_const]
theorem run₃_uniform (z : Kem.Seeds κ (N.Pair Slots.n) (N.Link Slots.n)) (u f) (B : N.Client κ) : run₃ { z with uniform := u } f B = run₃ z f B := rfl
theorem mean_ix (φ : (Ix N → Key) → ℝ≥0∞) : mean (unif (Ix N → Key)) φ =
    mean (unif ((N.Link Slots.n) → Key)) fun u => mean (unif (N.R × Bool × N.P → Key)) fun o => φ (Sum.elim u o) := by
  rw [← mean_unif_prod (fun x : ((N.Link Slots.n) → Key) × (N.R × Bool × N.P → Key) => φ (Sum.elim x.1 x.2)),
    ← mean_unif_congr (Equiv.sumArrowEquivProdArrow _ _ _)]
  exact mean_congr _ fun ρ _ => congrArg φ (funext fun i => by cases i <;> rfl)
/-- With a link there are four: both passes in both directions. -/
theorem links_sq : 3 * Fintype.card (N.Link Slots.n) ≤ Fintype.card (N.Link Slots.n) ^ 2 := by
  rcases isEmpty_or_nonempty (N.Link Slots.n) with h | ⟨⟨⟨r, f, a, b⟩, ha, hb, ne⟩⟩
  · simp
  have : 2 < Fintype.card (N.Link Slots.n) := Fintype.two_lt_card_iff.2 ⟨⟨(r, false, a, b), ha, hb, ne⟩, ⟨(r, true, a, b), ha, hb, ne⟩,
    ⟨(r, false, b, a), hb, ha, ne.symm⟩, fun e => (by cases e), fun e => ne (congrArg (fun x : (N.Link Slots.n) => x.1.2.2.1) e), fun e => (by cases e)⟩
  nlinarith
theorem hides_of (h₁ : Opens) (h₂ : Moves) (h₃ : Scrubs) (h₄ : Guesses) (h₅ : Seldom) (h₆ : Erases) (N : Net) (κ : Capsule Key)
    (B : N.Client κ) (Q Nn : ℕ) (hN : N.honest ⊆ N.members) (hQ : ∀ e, (B e).Calls Net.Ask.guesses Q)
    (hD : ∀ e a, (B e).Calls (Net.Ask.draws a) Nn) :
    Kem.chance N.host true (Net.onKem Slots.n B) ≤ Net.chance Slots.n B +
      (4 * Q + (Fintype.card (N.Link Slots.n) : ℝ) ^ 2) / 2 ^ 256 + #N.honest * (Nn : ℝ) ^ 2 / 2 ^ 257 := by
  rw [h₁ N κ B hN, ← h₆ N κ B]
  let n : ℝ≥0∞ := Fintype.card (N.Link Slots.n)
  let G (z : Kem.Seeds κ (N.Pair Slots.n) (N.Link Slots.n)) (ρ : Ix N → Key) := mean (unif (GK N → Key)) fun k => mean (run₃ z true B) fun r =>
    ind (Parts ρ (r.2.2.1.2.fill k) ∧ ¬ r.2.1.1.Clash ∧ ¬ Repeats r.2.1.2)
  have step (z) (ρ : Ix N → Key) : mean (run₁ ρ z B) (fun r => ind r.1) ≤ mean (run₃ z true B) (fun r => ind (r.1 ∨ r.2.1.1.Clash)) +
      ((Q + n) * ε + #N.honest * (Nn : ℝ≥0∞) ^ 2 / 2 ^ 257) + G z ρ := by
    have := h₂ N κ _ ((B fun a => (z.keys (none, a)).1).serve (sym z false) (.empty, [])) ρ (·.1)
    simp only [mean_lawWith_serve] at this
    refine le_trans this ?_
    simp only [G]
    rw [add_comm _ (mean (unif (GK N → Key)) _), ← mean_add_const]
    refine mean_mono _ fun k _ => (h₃ N κ B Q z (fun y => y.1 ∨ Parts ρ (y.2.2.2.fill k)) hN hQ).trans ?_
    have : mean (run₃ z true B) (fun r => ind (r.1 ∨ Parts ρ (r.2.2.1.2.fill k))) ≤
        mean (run₃ z true B) (fun r => ind (r.1 ∨ r.2.1.1.Clash)) + #N.honest * (Nn : ℝ≥0∞) ^ 2 / 2 ^ 257 + mean (run₃ z true B) fun r =>
          ind (Parts ρ (r.2.2.1.2.fill k) ∧ ¬ r.2.1.1.Clash ∧ ¬ Repeats r.2.1.2) := by
      refine le_trans ?_ (add_le_add (add_le_add le_rfl (h₅ N κ B Nn z hD)) le_rfl)
      rw [← mean_add, ← mean_add]
      exact mean_mono _ fun r _ => (ind_mono fun h => by tauto).trans ((ind_or_le _ _).trans (add_le_add (ind_or_le _ _) le_rfl))
    refine (add_le_add this le_rfl).trans (le_of_eq (by ring))
  have guess : (mean (Kem.seeds κ (N.host (S := Slots.n))) fun z => mean (unif (N.R × Bool × N.P → Key)) fun o => G z (Sum.elim z.uniform o)) ≤
      (3 * Q + 2 * n) * ε := by
    rw [seeds_uniform]
    refine mean_le _ fun z _ => ?_
    simp only [G, run₃_uniform]
    rw [← mean_ix fun ρ => mean (unif (GK N → Key)) fun k => mean (run₃ z true B) fun r =>
      ind (Parts ρ (r.2.2.1.2.fill k) ∧ ¬ r.2.1.1.Clash ∧ ¬ Repeats r.2.1.2)]
    simp only [mean_comm (unif (GK N → Key)) (run₃ z true B)]
    rw [mean_comm]
    exact mean_le _ (h₄ N κ B Q z hN hQ)
  have all : (mean (Kem.seeds κ (N.host (S := Slots.n))) fun z => mean (unif (N.R × Bool × N.P → Key)) fun o =>
      mean (run₁ (Sum.elim z.uniform o) z B) fun r => ind r.1) ≤
      (mean (Kem.seeds κ (N.host (S := Slots.n))) fun z => mean (run₃ z true B) fun r => ind (r.1 ∨ r.2.1.1.Clash)) +
        ((4 * Q + n ^ 2) / 2 ^ 256 + #N.honest * (Nn : ℝ≥0∞) ^ 2 / 2 ^ 257) := by
    refine (mean_mono _ fun z _ => mean_mono _ fun o _ => step z _).trans ?_
    simp only [mean_add, mean_const]
    refine (add_le_add le_rfl guess).trans ?_
    have : 3 * n ≤ n ^ 2 := by simp only [n]; exact_mod_cast links_sq
    calc _ = (mean (Kem.seeds κ (N.host (S := Slots.n))) fun z => mean (run₃ z true B) fun r => ind (r.1 ∨ r.2.1.1.Clash)) +
          ((4 * Q + 3 * n) * ε + #N.honest * (Nn : ℝ≥0∞) ^ 2 / 2 ^ 257) := by ring
      _ ≤ _ := by rw [div_eq_mul_inv (_ + _)]; gcongr
  refine (toReal_le_add (mean_ne_top _ fun _ => mean_ind_le_one _ _) (by simp only [n]; finiteness) all).trans (le_of_eq ?_)
  rw [ENNReal.toReal_add (by simp only [n]; finiteness) (by finiteness), add_assoc]
  simp only [n, ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_ofNat]
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_ofNat]
end GyreHelped.Links.Hide
