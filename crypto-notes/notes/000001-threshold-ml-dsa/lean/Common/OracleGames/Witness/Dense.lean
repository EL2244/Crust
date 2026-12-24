import Common.OracleGames.Proof.DenseTop
import Common.Prog
import Common.Oracle
/-! # A control for Dense, and a witness and a control for Shadows -/
noncomputable section
namespace Common
open Classical
open scoped ENNReal

/-- A control: with ε = 0 Dense fails, since a program with uniform coins and no call has rational chances. -/
def NeedsRoom : Prop := ∃ p : Prog Empty (fun _ => Unit) Bool,
  ∀ c : Coin.Prog Empty (fun _ => Unit) Bool,
    ¬ ∀ (σ : Type) (h : (x : Empty) → σ → PMF (Unit × σ)) (s : σ) (E : Set (Bool × σ)),
      |((lawWith h p s).toOuterMeasure E).toReal - ((lawWith h (ofCoins c) s).toOuterMeasure E).toReal| ≤ 0
/-- A machine whose call false reads an oracle with one point and whose call true is a message. It reads, sends the
message, reads again and gives both values. -/
def twice : Machine Bool (fun _ => Bool) (Bool × Bool) where
  σ := Option Bool
  start := none
  points := [false]
  steps := 2
  last := (false, false)
  step s g := .pure (s.elim (g false, .inl true) fun y => (none, .inr (y, (g false).getD false)))
  recv s _ _ := s
/-- A host whose state is the oracle's value, which a message turns over. If moves holds, a call of the oracle does too. -/
def turning (moves : Bool) (x y : Bool) : PMF (Bool × Bool) := .pure (y, if x || moves then !y else y)
/-- A witness: the premise of Shadows holds, and each step reads the oracle that is present at that step. -/
def ReadsPresent : Prop := (∀ x ∈ twice.points, ∀ t, ∃ r, some t = some r ∧ turning false x t = .pure (r, t)) ∧
  ∀ y, lawWith (turning false) twice.shadow y = .pure ((y, !y), !y)
/-- A control: beside a host that changes its state at a call of the oracle, the shadow has another law. -/
def NeedsStill : Prop := lawWith (turning true) twice.shadow false ≠ twice.law (turning true) (fun t _ => some t) 2 none false

theorem rational (E : Set (Bool × Unit)) (c : Coin.Prog Empty (fun _ => Unit) Bool) :
    ∃ r : ℚ, ((lawWith (σ := Unit) (fun x => x.elim) (ofCoins c) ()).toOuterMeasure E).toReal = r := by
  induction c with
  | ret a =>
    by_cases h : (a, ()) ∈ E
    · exact ⟨1, by rw [ofCoins, lawWith, PMF.toOuterMeasure_pure_apply, if_pos h]; simp⟩
    · exact ⟨0, by rw [ofCoins, lawWith, PMF.toOuterMeasure_pure_apply, if_neg h]; simp⟩
  | coin n k ih =>
    choose r hr using ih
    refine ⟨∑ i, ((n + 1 : ℕ) : ℚ)⁻¹ * r i, ?_⟩
    rw [ofCoins, lawWith, PMF.toOuterMeasure_bind_apply, tsum_fintype,
      ENNReal.toReal_sum fun i _ => ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (Approx.event_ne_top _ E), Rat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ENNReal.toReal_mul, hr, PMF.uniformOfFintype_apply, Fintype.card_fin, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    simp
  | ask x => exact x.elim
theorem needsRoom : NeedsRoom := by
  have lt : √2 / 2 ≤ (1 : ℝ) := by
    rw [div_le_one (by norm_num), Real.sqrt_le_left (by norm_num)]; norm_num
  let t : ℝ≥0∞ := .ofReal (√2 / 2)
  have t1 : t ≤ 1 := ENNReal.ofReal_le_one.2 lt
  let p : PMF Bool := .ofFintype (fun b => cond b t (1 - t)) (by simp [t1])
  refine ⟨.draw p .ret, fun c hc => ?_⟩
  obtain ⟨r, hr⟩ := rational {(true, ())} c
  have h := hc Unit (fun x => x.elim) () {(true, ())}
  rw [hr, abs_nonpos_iff, sub_eq_zero] at h
  have e : ((lawWith (σ := Unit) (fun x => x.elim)
      (.draw p .ret : Prog Empty (fun _ => Unit) Bool) ()).toOuterMeasure {(true, ())}).toReal = √2 / 2 := by
    rw [lawWith, PMF.toOuterMeasure_bind_apply, tsum_fintype, Fintype.sum_bool, lawWith, lawWith,
      PMF.toOuterMeasure_pure_apply, PMF.toOuterMeasure_pure_apply, if_pos (by simp), if_neg (by simp), mul_one, mul_zero,
      add_zero]
    exact ENNReal.toReal_ofReal (by positivity)
  exact (irrational_sqrt_two.div_ratCast (q := 2) (by norm_num)) ⟨r, by rw [← h, e]; norm_num⟩
theorem readsPresent : ReadsPresent := ⟨fun x hx t => by simp_all [twice, turning], fun y => by
  simp [Machine.shadow, Machine.run, twice, readAll, lawWith, turning, bind, Prog.bind, Functor.map]⟩
theorem needsStill : NeedsStill := fun h => by
  have e : lawWith (turning true) twice.shadow false = .pure ((false, false), true) := by
    simp [Machine.shadow, Machine.run, twice, readAll, lawWith, turning, bind, Prog.bind, Functor.map]
  have e' : twice.law (turning true) (fun t _ => some t) 2 none false = .pure ((false, true), true) := by
    simp [Machine.law, twice, turning]
  rw [e, e'] at h
  have := congrArg (fun p : PMF ((Bool × Bool) × Bool) => p ((false, false), true)) h
  simp at this
end Common
