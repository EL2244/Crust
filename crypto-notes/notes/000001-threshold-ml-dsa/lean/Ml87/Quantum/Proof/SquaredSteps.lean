import Ml87.Quantum.Proof.SquaredCore
import Ml87.Common.Dist
import Common.Prog
import Ml87.Common.Tools.Mean
import Common.Oracle
-- A copy of `Quantum.Proof.SquaredSteps` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Squared from its steps -/
noncomputable section
namespace Quantum.Telling
open Classical Common Matrix Finset
open scoped ENNReal

theorem mean_unif {Ω : Type} [Fintype Ω] [Nonempty Ω] (f : Ω → ℝ≥0∞) (hf : ∀ ω, f ω ≠ ⊤) :
    (Common.mean (unif Ω) f).toReal = (∑ ω, (f ω).toReal) / Fintype.card Ω := by
  unfold Common.mean
  simp only [PMF.uniformOfFintype_apply, tsum_fintype, ← Finset.mul_sum, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, ENNReal.toReal_sum fun ω _ => hf ω]
  ring
/-- Complements turn the claim on weights of no win into a claim on chances. -/
theorem complement {W : Type} [Fintype W] [Nonempty W] {P N : ℝ≥0∞} {P' N' : W → ℝ≥0∞} {e : ℝ} (he : 0 ≤ e) (h : P + N = 1)
    (h' : ∀ w, P' w + N' w = 1) (le : N ≤ (∑ w, N' w) / Fintype.card W + .ofReal e) :
    (∑ w, (P' w).toReal) / Fintype.card W ≤ P.toReal + e := by
  have fin {a b : ℝ≥0∞} (x : a + b = 1) : a ≠ ⊤ ∧ b ≠ ⊤ := ENNReal.add_ne_top.1 (x ▸ ENNReal.one_ne_top)
  have re {a b : ℝ≥0∞} (x : a + b = 1) : a.toReal = 1 - b.toReal := by
    have := congrArg ENNReal.toReal x
    rw [ENNReal.toReal_add (fin x).1 (fin x).2, ENNReal.toReal_one] at this; linarith
  have c : (0 : ℝ) < Fintype.card W := by exact_mod_cast Fintype.card_pos
  have s : (∑ w, N' w) / Fintype.card W ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.sum_ne_top.2 fun w _ => (fin (h' w)).2) (by exact_mod_cast Fintype.card_ne_zero)
  have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨s, ENNReal.ofReal_ne_top⟩) le
  rw [ENNReal.toReal_add s ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal he, ENNReal.toReal_div,
    ENNReal.toReal_sum fun w _ => (fin (h' w)).2, ENNReal.toReal_natCast] at this
  simp only [re (h' _), re h, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, sub_div, div_self c.ne']
  linarith

theorem slack_start {W : Type} [Fintype W] {S : Regs} {ψ : S.Basis → ℂ} (unit : mass ψ = 1) (u : ℝ) :
    slack u ψ (fun _ : W => ψ) = u ^ 2 := by
  have a : drift ψ (fun _ : W => ψ) = 0 := by simp [drift, mass]
  have b : spread ψ (fun _ : W => ψ) = 0 := by simp [spread, mass]
  simp [slack, a, b, unit]
/-- The claim at one value of the public draw, for any two handlers that keep their state at marked calls. -/
theorem atOne (hF : Formed) (hT : TellCore) (hS : StemShare) (hV : Valued) {Q W α σ : Type} {R : Q → Type} [Fintype W]
    [Nonempty W] {S : Regs} {t : Tree S Q R α} {ψ : S.Basis → ℂ} {o : Q → Bool} {stem : Q → Q} {j q d n : ℕ} (unit : mass ψ = 1)
    (caps : t.Caps o (Stems o stem · [] j) q d n) (H : (x : Q) → σ → R x × σ) (H' : W → (x : Q) → σ → R x × σ)
    (T : W → σ → Q → Prop) (win : α → σ → Prop) (hit : W → σ → Prop) (s : σ) {μ γ : ℝ} (hμ : 0 ≤ μ)
    (kH : ∀ x s, o x → (H x s).2 = s) (kH' : ∀ w x s, o x → (H' w x s).2 = s) (off : ∀ w x s, ¬ o x → H' w x s = H x s)
    (on : ∀ w x s, ¬ T w s x → H' w x s = H x s) (whole : ∀ w s x, T w s (stem x) ↔ T w s x)
    (few : ∀ s x, share (T · s x) ≤ μ) (rare : ∀ s, share (hit · s) ≤ γ) :
    (∑ w, (Quantum.mean (fun x s => .pure (H' w x s)) (t.shadow ψ) s fun a => ind (win a.1 a.2 ∨ hit w a.2)).toReal) /
      Fintype.card W ≤ (Quantum.mean (fun x s => .pure (H x s)) (t.shadow ψ) s fun y => ind (win y.1 y.2)).toReal +
      (√(n * μ + γ) + 2 * √(d * q * (j * μ))) ^ 2 := by
  have hγ : 0 ≤ γ := (share_nonneg _).trans (rare s)
  have form (G : (c : Q) → σ → R c × σ) (keep : ∀ x s, o x → (G x s).2 = s) (φ) :
      Quantum.mean (fun x s => .pure (G x s)) (t.shadow ψ) s φ =
        t.form (fun x s => .pure (G x s)) (fun s => readOff fun x => (G x s).1) φ ψ s := by
    rw [← hF Q α σ R S t o _ q d n _ _ φ ψ s caps fun f s hf => hV.2.1 Q σ R S o stem [] j G f s keep hf, unit]
    simp
  have m1 (x s) : share (fun w => H' w x s ≠ H x s) ≤ μ :=
    (share_mono fun w hw => by_contra fun ht => hw (on w x s ht)).trans (few s x)
  have m2 (s f) (hf : Stems o stem f [] j) :
      share (fun w => readOff (fun x => (H' w x s).1) f ≠ readOff (fun x => (H x s).1) f) ≤ j * μ :=
    hS Q W R S o stem j _ _ (fun w x => T w s x) μ f hf hμ (fun w x _ ht => congrArg Prod.fst (on w x s ht))
      (fun w x => whole w s x) (few s)
  have m3 : share (fun _ : W => False) + n * μ + γ ≤ √(n * μ + γ) ^ 2 := by
    rw [share_none fun _ => id, zero_add, Real.sq_sqrt (by positivity)]
  have key := hT Q W α σ R S t o _ q d n H H' (fun s => readOff fun x => (H x s).1)
    (fun w s => readOff fun x => (H' w x s).1) win hit (fun _ => False) μ (j * μ) γ √(n * μ + γ)
    (√(n * μ + γ) + 2 * √(d * q * (j * μ))) ψ (fun _ => ψ) s caps hμ (by positivity) (Real.sqrt_nonneg _) off m1 m2 rare m3 le_rfl
  rw [slack_start unit, ← form H kH] at key
  simp only [if_false, ← form _ (kH' _)] at key
  exact complement (sq_nonneg _) (hV.2.2 Q α σ R _ _ s fun y => win y.1 y.2)
    (fun w => hV.2.2 Q α σ R _ _ s fun a => win a.1 a.2 ∨ hit w a.2) key

theorem squared_of (hF : Formed) (hT : TellCore) (hS : StemShare) (hV : Valued) : SquaredRule := by
  intro Q α R A o stem j q d n ⟨unit, caps⟩ Z W σ _ _ _ _ h O T hit s win μ γ hμ same whole few rare
  have c : (0 : ℝ) < Fintype.card W := by exact_mod_cast Fintype.card_pos
  have cz : (0 : ℝ) < Fintype.card Z := by exact_mod_cast Fintype.card_pos
  have fin {G : (c : Bool × Q) → σ → PMF (R c.2 × σ)} {E : α × σ → Prop} :
      Quantum.mean G (A.shadow ()) s (fun y => ind (E y)) ≠ ⊤ :=
    (ENNReal.add_ne_top.1 (hV.2.2 _ _ _ _ G (A.shadow ()) s E ▸ ENNReal.one_ne_top)).1
  have e : (√(n * μ + γ) + 2 * √(d * q * (j * μ))) ^ 2 = Tell.sq (2 * √(j * d * q)) n μ γ := by
    have e : √(d * q * (j * μ)) = √(j * d * q) * √μ := by
      rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
    rw [e, Tell.sq]; ring
  have each (z : Z) := atOne hF hT hS hV unit (caps ()) (Tell.quiet o (h z))
    (fun w c s => if Tell.asks o c then (O (z, w) s c.2, s) else h z c.2 s) (fun w s x => T (z, w) s x.2)
    (fun a s => win a z s) (fun w s => hit (z, w) s) s (γ := γ) hμ (fun x s hx => by simp [Tell.quiet, hx])
    (fun w x s hx => by simp [hx]) (fun w x s hx => by simp [Tell.quiet, hx])
    (fun w x s ht => by by_cases hx : Tell.asks o x <;> simp [Tell.quiet, hx, same _ _ _ ht]) (fun w s x => whole _ _ _)
    (fun s x => (div_le_iff₀ c).2 (by convert few z s x.2)) fun s => (div_le_iff₀ c).2 (by convert rare z s)
  unfold Tell.chanceOn Tell.chance
  simp only [hV.1]
  rw [mean_unif _ fun _ => fin, mean_unif _ fun _ => fin, Fintype.sum_prod_type, Fintype.card_prod]
  have := sum_le_sum fun z (_ : z ∈ univ) => each z
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← sum_div, e] at this
  push_cast
  rw [mul_comm, ← div_div, div_le_iff₀ cz, add_mul, div_mul_cancel₀ _ cz.ne', mul_comm]
  exact this
theorem steps : Steps := ⟨tellCore, squared_of⟩
end Quantum.Telling
