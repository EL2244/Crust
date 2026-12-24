import Ml87.Glaze.Game.Statement.InNumbers
import Ml87.Glaze.Game.Streams.Main
-- A copy of `Glaze.Game.Proof.InNumbers` at the constants of ML-DSA-87.
/-! # The bound in numbers -/
noncomputable section
namespace Glaze.Game
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest OnEngine
set_option exponentiation.threshold 600

/-- The table is monotone in the bound on the centres. -/
theorem meetsMono {ρ : Row} {R : Rotation} {P : RowRoutine ρ R} {e e' : ℝ} (h0 : 0 ≤ e) (h : e ≤ e') (m : P.Meets e) : P.Meets e' := by
  refine ⟨m.direction, m.radius, m.base, fun x κ p => ?_⟩
  obtain ⟨M, f, g⟩ := m.keyed x κ p
  refine ⟨M, f, fun z ω s hs u l => ⟨fun n hn reg => ⟨((g z ω s hs u l).1 n hn reg).1, ((g z ω s hs u l).1 n hn reg).2.trans ?_⟩, (g z ω s hs u l).2⟩⟩
  exact pow_le_pow_left₀ h0 h 2
theorem finer : (2 : ℝ) ^ (-44.4 : ℝ) ≤ 2⁻¹ ^ 44 := by
  rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg zero_le_two]
  exact Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
theorem codeMeets {ρ : Row} (h : ρ ∈ rows) (L) {reciprocal root} (start : Starts reciprocal root) :
    ((ρ.written L).Δ.code reciprocal root).Meets (2⁻¹ ^ 44) :=
  fun t u => meetsMono (by positivity) finer (Streams.code_meets (familySizes.2.1 ρ h L) start t u)
theorem total_split {Γ : Setting} {P : Above Γ} {M : Model P.scheme} {C R} {Φ : MoulinUnaided.EngineWire.Suite (setup Γ C R)} (r : ℕ)
    (A : OnWire.Attacker M Φ) (m q : ℕ) (x : ℝ) : OnWire.total r A m q x = engineAdvantages r A m q +
      (128 * (MoulinUnaided.EngineWire.naming OnWire.limits (setup Γ C R)).cover.card / 2 ^ 294 + Moulin.Engine.soundnessError r +
        MoulinUnaided.EngineWire.guesses Φ m q + Moulin.Engine.factor r * (r * 2 ^ (-135 : ℝ) + x)) := by
  unfold OnWire.total engineAdvantages; dsimp only; ring
attribute [local irreducible] OnWire.reduce OnWire.total OnWire.forgery Law.Calls All.unseeded Draws.recast hardness engineAdvantages solver in
theorem numbers_for : AtCounts fun Γ n => ∀ (P : Routine Γ.Δ Γ.R) oneKey C R Qr (Φ : MoulinUnaided.EngineWire.Suite (setup Γ C R)) r
    (U : PieceSet Γ.ρ) j (A : OnWire.Attacker (All.model P.draws oneKey 256 n Qr) Φ) m q, P.Meets (2⁻¹ ^ 44) → C ⊆ U.1 →
    MoulinUnaided.EngineWire.Bounded A m q → OnWire.Counted A n.q n.qM →
    n.total ≤ 2 ^ 128 → Qr ≤ 2 ^ 64 → r ≤ 2 ^ 64 → m ≤ 2 ^ 72 → q ≤ 2 ^ 180 → Fintype.card Φ.Tag = 2 ^ 256 →
    OnWire.forgery r A ≤ 2⁻¹ ^ 63 + engineAdvantages r A m q +
      1.0003 * (2 ^ (0.53 : ℝ) * 1.1 * max (2⁻¹ ^ 192) (hardness U (solver C n Qr U j (P.draws.recast (All.unseeded C (OnWire.reduce r A)))) + 2⁻¹ ^ 199)) := by
  intro ρ h L Qa Qs q qM a s cap P oneKey C R Qr Φ r U j A m q' meets sub hB hA tot hQr hr hm hq tag
  have main := (Closed.Main.allPrinted ρ h L Qa Qs q qM a s cap P oneKey C R Qr Φ r U j A m q' meets sub hB hA).1
  have fig := All.Main.smallTerms _ Φ (.proved Qa Qs q qM) Qr r m q' ρ.N ((by decide +kernel : ∀ ρ ∈ rows, ρ.N ≤ 25) _ h) tot a hQr hr hm hq tag
    (by simp only [Numbers.proved]; norm_num) (by simp only [Numbers.proved]; norm_num)
  have f := (OnEngine.small r hr 0 (by norm_num)).1
  have f0 : 0 ≤ Moulin.Engine.factor r := (Real.exp_pos _).le
  rw [total_split] at main
  generalize hardness U _ = H at main ⊢
  have tot' : ((Numbers.proved Qa Qs q qM).total : ℝ) ≤ 2 ^ 128 := by exact_mod_cast tot
  have a' : ((Numbers.proved Qa Qs q qM).Qa : ℝ) ≤ 2 ^ 72 := by exact_mod_cast a
  have inner : H + (Numbers.proved Qa Qs q qM).Qa / 2 ^ 272 + ((Numbers.proved Qa Qs q qM).total + 2 ^ 102) ^ 2 / 2 ^ 513 ≤ H + 2⁻¹ ^ 199 := by
    have u : ((Numbers.proved Qa Qs q qM).Qa / 2 ^ 272 : ℝ) ≤ 2 ^ 72 / 2 ^ 272 := div_le_div_of_nonneg_right a' (pow_pos two_pos _).le
    have v : (((Numbers.proved Qa Qs q qM).total + 2 ^ 102) ^ 2 / 2 ^ 513 : ℝ) ≤ (2 ^ 128 + 2 ^ 102) ^ 2 / 2 ^ 513 :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (add_nonneg (Nat.cast_nonneg _) (pow_pos two_pos _).le) (add_le_add tot' le_rfl) 2) (pow_pos two_pos _).le
    have w : (2 ^ 72 / 2 ^ 272 + (2 ^ 128 + 2 ^ 102) ^ 2 / 2 ^ 513 : ℝ) ≤ 2⁻¹ ^ 199 := by norm_num
    linarith
  have m1 := mul_le_mul_of_nonneg_left (max_le_max_left ((2 : ℝ)⁻¹ ^ 192) inner) (show (0 : ℝ) ≤ 2 ^ (0.53 : ℝ) * 1.1 by positivity)
  have m0 : (0 : ℝ) ≤ 2 ^ (0.53 : ℝ) * 1.1 * max (2⁻¹ ^ 192) (H + 2⁻¹ ^ 199) := mul_nonneg (by positivity) (le_max_of_le_left (by positivity))
  have m2 := (mul_le_mul_of_nonneg_left m1 f0).trans (mul_le_mul_of_nonneg_right f m0)
  have e : (ρ.written L).ρ.N = ρ.N := rfl
  rw [e] at main
  simp only [mul_add] at main fig m2 ⊢
  linarith
attribute [local irreducible] OnWire.reduce OnWire.total OnWire.forgery Law.Calls All.unseeded Draws.recast hardness engineAdvantages solver in
theorem inNumbers : InNumbers := by
  intro reciprocal root start ρ h L Qa Qs q qM a s Γ n D oneKey C R Qr Φ r U j A m q' sub hB hA tot hQr hr hm hq tag B
  have cap : n.total ≤ 2 ^ 180 := tot.trans (by norm_num)
  have more : 2 ^ 22 * Qa ≤ 2 ^ 94 := (Nat.mul_le_mul_left _ a).trans (by norm_num)
  have meets := codeMeets h L start
  exact ⟨numbers_for ρ h L Qa Qs q qM a s cap _ oneKey C R Qr Φ r U j A m q' meets sub hB hA tot hQr hr hm hq tag, fun o k => Law.calls_mono
    ((Closed.Main.allPrinted ρ h L Qa Qs q qM a s cap _ oneKey C R Qr Φ r U j A m q' meets sub hB hA).2 o k)
    (Nat.add_le_add tot more)⟩
attribute [local irreducible] OnWire.reduce OnWire.total OnWire.forgery Law.Calls Streams.unseeded Streams.unstreamed Draws.recast hardness
  engineAdvantages in
theorem streams_for : AtCounts fun Γ n => ∀ (P : Routine Γ.Δ Γ.R) (N : Tapes P.draws) oneKey C R Qr
    (Φ : MoulinUnaided.EngineWire.Suite (setup Γ C R)) r (U : PieceSet Γ.ρ) j (A : OnWire.Attacker (Streams.seededModel N oneKey 256 n Qr) Φ) m q,
    P.Meets (2⁻¹ ^ 44) → N.Fair → C ⊆ U.1 → MoulinUnaided.EngineWire.Bounded A m q → OnWire.Counted A n.q n.qM →
    n.total ≤ 2 ^ 128 → Qr ≤ 2 ^ 64 → r ≤ 2 ^ 64 → m ≤ 2 ^ 72 → q ≤ 2 ^ 180 → Fintype.card Φ.Tag = 2 ^ 256 →
    OnWire.forgery r A ≤ 2⁻¹ ^ 63 + 2⁻¹ ^ 127 + engineAdvantages r A m q + 1.0003 * (2 ^ (0.53 : ℝ) * 1.1 * max (2⁻¹ ^ 192) (hardness U
      (solver C n Qr U j (P.draws.recast (Streams.unstreamed (Streams.unseeded C (OnWire.reduce r A))))) + 2⁻¹ ^ 199)) := by
  intro ρ h L Qa Qs q qM a s cap P N oneKey C R Qr Φ r U j A m q' meets fair sub hB hA tot hQr hr hm hq tag
  obtain ⟨x, one, le, sp⟩ := written_specified h L a s cap
  have few := Hybrid.few_of h sub
  have t := OnEngine.Main.wireToIdealCoins _ _ _ C R Φ r A m q' h sp.sized few hB
  have s₁ := Streams.seeds { Numbers.proved Qa Qs q qM with R := x } Qr (OnWire.reduce r A) h sp.dealer few (t.2 _ _ hA)
  have s₂ := Streams.Main.fresh _ P N C { Numbers.proved Qa Qs q qM with R := x } Qr _ fair s₁.2
  have s₃ := (Fixed.Main.sampledPrinted _ P C).1 meets _ Qr U j _ sp sub s₂.2 cap
  have main : OnWire.forgery r A ≤ OnWire.total r A m q' (seedLoss (.proved Qa Qs q qM) 256 (ρ.written L).ρ.N + ((q + qM : ℝ) / 2 ^ 256 +
      (2⁻¹ ^ 290 + (Numbers.proved Qa Qs q qM).Qa / 2 ^ 204 + 1.072 * ((Numbers.proved Qa Qs q qM).total / 2 ^ (191.8 : ℝ) + Qr / 2 ^ (130.7 : ℝ) +
        (Numbers.proved Qa Qs q qM).Qa / 2 ^ 165) ^ (1 - 1 / 16384 : ℝ) + 2 ^ (0.53 : ℝ) * 1.1 * max (2⁻¹ ^ 192) (hardness U (solver C
          (.proved Qa Qs q qM) Qr U j (P.draws.recast (Streams.unstreamed (Streams.unseeded C (OnWire.reduce r A))))) +
          (Numbers.proved Qa Qs q qM).Qa / 2 ^ 272 + ((Numbers.proved Qa Qs q qM).total + 2 ^ 102) ^ 2 / 2 ^ 513)))) := by
    refine t.1.trans (OnWire.total_mono (s₁.1.trans ((add_comm ..).trans_le (add_le_add (seedLoss_rate (.proved Qa Qs q qM) one le _ _)
      (s₂.1.trans ((add_comm ..).trans_le (add_le_add_right (s₃.trans (add_le_add_right ?_ _)) _)))))))
    rw [div_eq_mul_inv (Numbers.proved Qa Qs q qM).Qa.cast (2 ^ 272), ← inv_pow]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left le (by positivity)) (le_max_of_le_left (by positivity))
  clear t s₁ s₂ s₃
  have guess : Moulin.Engine.factor r * ((q + qM : ℝ) / 2 ^ 256) ≤ 2⁻¹ ^ 127 := by
    have : q + qM ≤ 2 ^ 128 := le_trans (by simp only [Numbers.proved, Numbers.total]; omega) tot
    have : (q + qM : ℝ) ≤ 2 ^ 128 := by exact_mod_cast this
    exact (mul_le_mul (OnEngine.small r hr 0 (by norm_num)).1 (div_le_div_of_nonneg_right this (by positivity)) (by positivity)
      (by norm_num)).trans (by norm_num)
  have fig := All.Main.smallTerms _ Φ (.proved Qa Qs q qM) Qr r m q' ρ.N ((by decide +kernel : ∀ ρ ∈ rows, ρ.N ≤ 25) _ h) tot a hQr hr hm hq tag
    (by simp only [Numbers.proved]; norm_num) (by simp only [Numbers.proved]; norm_num)
  have f := (OnEngine.small r hr 0 (by norm_num)).1
  have f0 : 0 ≤ Moulin.Engine.factor r := (Real.exp_pos _).le
  rw [total_split] at main
  generalize hardness U _ = H at main ⊢
  have tot' : ((Numbers.proved Qa Qs q qM).total : ℝ) ≤ 2 ^ 128 := by exact_mod_cast tot
  have a' : ((Numbers.proved Qa Qs q qM).Qa : ℝ) ≤ 2 ^ 72 := by exact_mod_cast a
  have inner : H + (Numbers.proved Qa Qs q qM).Qa / 2 ^ 272 + ((Numbers.proved Qa Qs q qM).total + 2 ^ 102) ^ 2 / 2 ^ 513 ≤ H + 2⁻¹ ^ 199 := by
    have u : ((Numbers.proved Qa Qs q qM).Qa / 2 ^ 272 : ℝ) ≤ 2 ^ 72 / 2 ^ 272 := div_le_div_of_nonneg_right a' (pow_pos two_pos _).le
    have v : (((Numbers.proved Qa Qs q qM).total + 2 ^ 102) ^ 2 / 2 ^ 513 : ℝ) ≤ (2 ^ 128 + 2 ^ 102) ^ 2 / 2 ^ 513 :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (add_nonneg (Nat.cast_nonneg _) (pow_pos two_pos _).le) (add_le_add tot' le_rfl) 2) (pow_pos two_pos _).le
    have w : (2 ^ 72 / 2 ^ 272 + (2 ^ 128 + 2 ^ 102) ^ 2 / 2 ^ 513 : ℝ) ≤ 2⁻¹ ^ 199 := by norm_num
    linarith
  have m1 := mul_le_mul_of_nonneg_left (max_le_max_left ((2 : ℝ)⁻¹ ^ 192) inner) (show (0 : ℝ) ≤ 2 ^ (0.53 : ℝ) * 1.1 by positivity)
  have m0 : (0 : ℝ) ≤ 2 ^ (0.53 : ℝ) * 1.1 * max (2⁻¹ ^ 192) (H + 2⁻¹ ^ 199) := mul_nonneg (by positivity) (le_max_of_le_left (by positivity))
  have m2 := (mul_le_mul_of_nonneg_left m1 f0).trans (mul_le_mul_of_nonneg_right f m0)
  have e : (ρ.written L).ρ.N = ρ.N := rfl
  rw [e] at main
  simp only [mul_add] at main fig m2 ⊢
  linarith
attribute [local irreducible] OnWire.reduce OnWire.total OnWire.forgery Law.Calls Streams.unseeded Streams.unstreamed Draws.recast hardness
  engineAdvantages solver in
theorem onStreams : OnStreams := by
  intro reciprocal root start ρ h L Qa Qs q qM a s Γ n P oneKey C R Qr Φ r U j A m q' sub hB hA tot hQr hr hm hq tag B
  have cap : n.total ≤ 2 ^ 180 := tot.trans (by norm_num)
  have more : 2 ^ 22 * Qa ≤ 2 ^ 94 := (Nat.mul_le_mul_left _ a).trans (by norm_num)
  have meets := codeMeets h L start
  have fair : (Streams.tries P).Fair := Streams.Main.triesFair Γ P fun _ _ _ _ _ _ _ => ⟨_, rfl⟩
  exact ⟨streams_for ρ h L Qa Qs q qM a s cap _ _ oneKey C R Qr Φ r U j A m q' meets fair sub hB hA tot hQr hr hm hq tag, fun o k =>
    Law.calls_mono ((Streams.Main.closed reciprocal root start ρ h L Qa Qs q qM a s cap _ oneKey 256 C R Qr Φ r U j A m q' fair sub hB hA).2 o k)
    (Nat.add_le_add tot more)⟩

end Glaze.Game
