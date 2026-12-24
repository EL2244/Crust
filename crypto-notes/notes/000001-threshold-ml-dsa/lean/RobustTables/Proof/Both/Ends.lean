import RobustTables.Proof.Both.Plan
import RobustTables.Proof.Sworn.Join
import RobustTables.Proof.Run.Numbers

/-! # Accounts beside the run: the claims from the step beside logged signatures -/
noncomputable section
namespace RobustTables.Both
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Joint
open MoulinCores (Chal)
open RobustTools (Checks Accounting Wording Tallying Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn (Laws PairKeys IsPad Keys logged unsign Told Holding)
open Adaptive.Records (Scheme)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {J : X.Joint} [Fintype X.R.Slot] [Fintype X.R.R₁] {C : Finset p.Party}
open MoulinCores (bits)
open RobustTools (Committing)
namespace Ending
variable {U : Sets p.Party p.f} {ε : ℝ}

omit [Fintype X.R.Slot] [Fintype X.R.R₁] in
theorem slack_le (fine : X.Fine C U.1 ε) (h' m : ℕ) {a b : ℝ≥0∞} (hb : b ≠ ⊤) (h : a ≤ b + slack J h' m) :
    a.toReal ≤ b.toReal + (h' * ε + (h' + m) ^ 2 / Fintype.card J.Y.Dg + (h' + m) ^ 2 / Fintype.card J.Y.Sm) :=
  Sworn.slack_le (Y := J.Y) fine h' m hb h
/-- A bound for each pair of draws bounds the game that draws them. -/
theorem draws_le {Z Z' α β : Type} {V : Z → Type} {V' : Z' → Type} (E : Env Z V) (E' : Env Z' V') {l : PMF α} {l' : α → PMF β} (x : α → β → Prog Z V Prop)
    (y : α → β → Prog Z' V' Prop) (e : ℝ≥0∞) (v : Prop) (h : ∀ a b, E.law (x a b) v ≤ E'.law (y a b) v + e) :
    E.law (do let a ← sample l; let b ← sample (l' a); x a b) v ≤ E'.law (do let a ← sample l; let b ← sample (l' a); y a b) v + e := by
  simp only [Env.law_sample_seq, ← mean_ind_eq, mean_bind, ← mean_add_const]
  refine mean_mono _ fun a _ => mean_mono _ fun b _ => ?_
  rw [mean_add_const, mean_ind_eq, mean_ind_eq]
  exact h a b
theorem runGame_eq {Y : X.Course} (Q : ℕ) (ν : Shares → PMF Pair) (B : KeyShown → Y.Player C (Bytes × Sig)) :
    Course.runGame U Q ν B = (do
      let key ← sample (ideal Stock.key); let v ← sample (maskedKey key.2)
      let r ← closed ν (Course.ran U Q key (B v)); pure ((← forged key r.2.1.2.1.toCore.desk.book r.1) ∨ r.2.2.2)) := rfl
theorem whole_eq (Q : ℕ) (A : KeyShown → J.Player C (Bytes × Sig)) : Joint.whole U Q A = (do
    let key ← sample (ideal Stock.key); let v ← sample (maskedKey key.2); tested U Q key (A v) fun y W _ => forged key W.desk.book y) := rfl
/-- The whole game beside logged signatures. -/
theorem whole_le (logs : Logs) (Q : ℕ) (ν : Shares → PMF Pair) (A : KeyShown → J.Player C (Bytes × Sig)) {h h' m : ℕ} (fine : X.Fine C U.1 ε) (ok : J.Ok C)
    (calls : ∀ v, (A v).Calls h h' m) : (J.Y.Γ.beside p.N True (J.oracles C (fun _ => unif Out) ν)).law (Joint.whole U Q A) True ≤
      (Env.random fun _ : Bytes => unif Out).law (Course.runGame U Q ν fun v => unsworn U (A v)) True + slack J h' m := by
  have one (key : Key) (v : KeyShown) := logs p X J C U Q ε (fun _ => unif Out) ν key _ (A v) (fun y W _ => forged key W.desk.book y) h h' m fine ok (calls v)
  simp only [← Env.law_random] at one
  have two := draws_le (l := ideal Stock.key) (l' := fun key => maskedKey key.2) _ _ _ _ _ _ one
  rw [runGame_eq, whole_eq]
  refine le_of_eq_of_le ?_ (le_of_le_of_eq two ?_) <;> with_reducible rfl

set_option exponentiation.threshold 600 in
theorem price_le (Y : X.Course) (C : Finset p.Party) (hN : p.N ≤ 25) (hl : 2 ^ 256 ≤ Y.least) (hd : 2 ^ 512 ≤ Fintype.card Y.Dg) :
    Y.price C (2 ^ 128 + 2 ^ 120) (3 * 2 ^ 120) + bits 125 + bits 254 ≤ bits 123 := by
  have l : (2 : ℝ) ^ 256 ≤ Y.least := by exact_mod_cast hl
  have d : (2 : ℝ) ^ 512 ≤ Fintype.card Y.Dg := by exact_mod_cast hd
  have n : Fintype.card p.Party ≤ 25 := by simpa using hN
  have s : Fintype.card Salt = 2 ^ 256 := by simp only [Fintype.card_fun, Fintype.card_fin]; norm_num
  have b : (Y.tallying C).commits.bound ⟨2 ^ 128 + 2 ^ 120, 2 ^ 128 + 2 ^ 120, 3 * 2 ^ 120, 3 * 2 ^ 120, 3 * 2 ^ 120⟩ ≤ .ofReal (2 / 2 ^ 128) := by
    have t : (Y.tallying C).commits.tries ⟨2 ^ 128 + 2 ^ 120, 2 ^ 128 + 2 ^ 120, 3 * 2 ^ 120, 3 * 2 ^ 120, 3 * 2 ^ 120⟩ ≤
        2 ^ 128 + 2 ^ 120 + 25 * (3 * 2 ^ 120) := by
      unfold Committing.tries; dsimp only; gcongr
    have a : (Y.tallying C).commits.all ⟨2 ^ 128 + 2 ^ 120, 2 ^ 128 + 2 ^ 120, 3 * 2 ^ 120, 3 * 2 ^ 120, 3 * 2 ^ 120⟩ ≤ 2 ^ 133 := by
      unfold Committing.all; dsimp only
      calc _ ≤ (2 ^ 128 + 2 ^ 120 + 25 * (3 * 2 ^ 120)) + 3 * 2 ^ 120 + (25 + 1) * (2 ^ 128 + 2 ^ 120 + 3 * 2 ^ 120) + 3 * 2 ^ 120 := by gcongr
        _ ≤ _ := by norm_num
    unfold Committing.bound
    calc _ ≤ ((3 * 2 ^ 120 : ℕ) : ℝ≥0∞) / (2 ^ 256 : ℕ) + (2 ^ 128 + 2 ^ 120 + 25 * (3 * 2 ^ 120) : ℕ) / (2 ^ 256 : ℕ) +
          ((2 ^ 133 : ℕ) : ℝ≥0∞) ^ 2 / (2 ^ 512 : ℕ) := by
          refine add_le_add (add_le_add (ENNReal.div_le_div le_rfl (Nat.cast_le.2 hl)) (ENNReal.div_le_div (Nat.cast_le.2 t) (Nat.cast_le.2 s.ge)))
            (ENNReal.div_le_div (pow_le_pow_left' (Nat.cast_le.2 a) 2) (Nat.cast_le.2 hd))
      _ ≤ _ := by
          rw [← Nat.cast_pow, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast (2 ^ 256), ← ENNReal.ofReal_natCast (_ + _),
            ← ENNReal.ofReal_natCast (_ ^ 2), ← ENNReal.ofReal_natCast (2 ^ 512), ← ENNReal.ofReal_div_of_pos (by positivity),
            ← ENNReal.ofReal_div_of_pos (by positivity), ← ENNReal.ofReal_div_of_pos (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
          exact ENNReal.ofReal_le_ofReal (by norm_num)
  have e : bits 123 = 1 / 2 ^ 123 ∧ bits 125 = 1 / 2 ^ 125 ∧ bits 254 = 1 / 2 ^ 254 := by
    refine ⟨?_, ?_, ?_⟩ <;> (rw [bits, Real.rpow_neg (by norm_num), one_div]; norm_num)
  rw [e.1, e.2.1, e.2.2, Course.price]
  calc _ ≤ ((2 ^ 128 + 2 ^ 120 : ℕ) + (3 * 2 ^ 120 : ℕ) : ℝ) * (14 / 2 ^ 256) + 3 * ((2 ^ 128 + 2 ^ 120 : ℕ) + (3 * 2 ^ 120 : ℕ)) ^ 2 / 2 ^ 512 + 2 / 2 ^ 128 +
          1 / 2 ^ 125 + 1 / 2 ^ 254 := by
        gcongr
        exact ENNReal.toReal_le_of_le_ofReal (by positivity) b
    _ ≤ _ := by norm_num
end Ending
open Ending

theorem bothSim_of (logs : Logs) (counts : Counts) : BothSim := by
  intro p X J _ _ C U Q ε η ν key α A test h h' m fine ok calls
  obtain ⟨c₁, c₂⟩ := counts p X J C U Q h h' m α A calls
  refine ⟨?_, c₁, c₂ key test⟩
  have a := slack_le fine h' m (PMF.apply_ne_top _ _) (logs p X J C U Q ε η ν key α A test h h' m fine ok calls)
  have b := (Adaptive.Records.logged _ _ J.Y.Γ p.N (J.oracles C η ν)).1 (tested U Q key A test)
  rw [← Env.law_random] at a
  simp only [Joint.price, Env.Pr] at b ⊢
  linarith

theorem bothStep_of (s : BothSim) (r : RunStep) : BothStep := by
  intro p X J _ _ C U Q ε η ν key α A test h h' m fine ok calls
  obtain ⟨a, c, -⟩ := s p X J C U Q ε η ν key α A test h h' m fine ok calls
  obtain ⟨b, d⟩ := r p X J.R C U Q ε ν key α (unsworn U A) test (Env.random η) h (h' + m) ((J.Y.most + 2) * m) fine ok.course ok.least c
  exact ⟨by linarith, d⟩

theorem bothNumbers_of (logs : Logs) (counts : Counts) (r : RunStep) (n : InNumbers) : BothNumbers := by
  refine ⟨fun p X J _ _ d C U Q ε a A h h' m fine ok fit dev hQ calls => ?_, fun p X R _ _ C => price_le R C⟩
  have c (v) := (counts p X J C U Q h h' m _ (A v) (calls v)).1
  have a₁ := slack_le fine h' m (PMF.apply_ne_top _ _) (whole_le logs Q (MoulinTables.drawn 17 d) A fine ok calls)
  have a₂ := (Adaptive.Records.logged _ _ J.Y.Γ p.N (J.oracles C (fun _ => unif Out) (MoulinTables.drawn 17 d))).1 (Joint.whole U Q A)
  have a₃ := (runNumbers_of r n).1 p X J.R d C U Q ε a (fun v => unsworn U (A v)) h (h' + m) ((J.Y.most + 2) * m) fine ok.course ok.least fit dev hQ c
  rw [Run.pr_random] at a₃
  simp only [Joint.price, Env.Pr] at a₂ a₃ ⊢
  linarith

end RobustTables.Both
