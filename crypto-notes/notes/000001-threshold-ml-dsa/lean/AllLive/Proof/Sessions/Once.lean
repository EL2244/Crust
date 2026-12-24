import AllLive.Proof.Plan.Stored
import Common.Hops.Main
import Common.Tools.Mean
import AllLive.Proof.Tools.Leaves
/-! # The hidden pieces are drawn once, and the matrix must be good

The session games read their start only through its first draw, and they lose from a start that is lost. A dealt piece
has at most `1/π` times the chance of one draw that passes, and a bad matrix costs `2^-219`. -/
noncomputable section
namespace AllLive.Proof
open Classical Common Common.Hop Function
open Finset hiding image
open scoped ENNReal
variable {G : Setting}

/-- The chance of passing, as an extended real. -/
def passChance (r : Row) (i : r.Party) : ℝ≥0∞ := (r.pieceLaw i).toOuterMeasure {x | r.Passes x}
theorem passChance_le (r : Row) (i : r.Party) : passChance r i ≤ 1 := by
  rw [passChance, PMF.toOuterMeasure_apply]
  exact (ENNReal.tsum_le_tsum fun x => Set.indicator_le_self _ _ x).trans_eq (PMF.tsum_coe _)
theorem dealtLaw_apply (r : Row) (i : r.Party) (n : ℕ) (y : Pair) :
    r.dealtLaw i (n + 1) (some y) = (if r.Passes y then r.pieceLaw i y else 0) +
      (1 - passChance r i) * r.dealtLaw i n (some y) := by
  show ((r.pieceLaw i).bind fun x => if r.Passes x then PMF.pure (some x) else r.dealtLaw i n) (some y) = _
  rw [PMF.bind_apply]
  have split : ∀ x, r.pieceLaw i x * (if r.Passes x then PMF.pure (some x) else r.dealtLaw i n) (some y) =
      (if x = y ∧ r.Passes y then r.pieceLaw i y else 0) + (if r.Passes x then 0 else r.pieceLaw i x) * r.dealtLaw i n (some y) := by
    intro x
    by_cases hx : r.Passes x
    · by_cases e : x = y
      · subst e; simp [hx, PMF.pure_apply]
      · simp [hx, PMF.pure_apply, e, Ne.symm e]
    · by_cases e : x = y
      · subst e; simp [hx]
      · simp [hx, e]
  rw [tsum_congr split, ENNReal.tsum_add, ENNReal.tsum_mul_right]
  congr 1
  · rw [tsum_eq_single y fun x hx => by simp [hx]]; simp
  · congr 1
    have e : passChance r i + ∑' x, (if r.Passes x then 0 else r.pieceLaw i x) = 1 := by
      rw [passChance, PMF.toOuterMeasure_apply, ← ENNReal.tsum_add, ← PMF.tsum_coe (r.pieceLaw i)]
      exact tsum_congr fun x => by by_cases hx : r.Passes x <;> simp [Set.indicator, hx]
    rw [← e, ENNReal.add_sub_cancel_left (ne_top_of_le_ne_top ENNReal.one_ne_top (passChance_le r i))]
theorem dealtLaw_le (r : Row) (i : r.Party) (n : ℕ) (y : Pair) :
    r.dealtLaw i n (some y) ≤ r.pieceLaw i y / passChance r i := by
  induction n with
  | zero => show (PMF.pure none : PMF (Option Pair)) (some y) ≤ _; simp [PMF.pure_apply]
  | succ n ih =>
    rw [dealtLaw_apply]
    have p1 := passChance_le r i
    calc _ ≤ r.pieceLaw i y + (1 - passChance r i) * (r.pieceLaw i y / passChance r i) := by
          gcongr; split_ifs <;> simp
      _ = r.pieceLaw i y / passChance r i := by
          by_cases h0 : passChance r i = 0
          · by_cases hy : r.pieceLaw i y = 0
            · simp [hy]
            · simp [h0, ENNReal.div_zero hy]
          rw [div_eq_mul_inv, ← mul_assoc, mul_comm (1 - _), mul_assoc]
          nth_rw 1 [← mul_one (r.pieceLaw i y)]
          rw [← mul_add]; congr 1
          rw [ENNReal.sub_mul (fun _ _ => ENNReal.inv_ne_top.2 h0), one_mul, ENNReal.mul_inv_cancel h0
            (ne_top_of_le_ne_top ENNReal.one_ne_top p1)]
          rw [add_tsub_cancel_of_le]
          exact ENNReal.one_le_inv.2 p1 |>.trans le_rfl
theorem dealtLaw_passes (r : Row) (i : r.Party) (n : ℕ) (y : Pair) (h : r.dealtLaw i n (some y) ≠ 0) : r.Passes y := by
  induction n with
  | zero => exact absurd (show (PMF.pure none : PMF (Option Pair)) (some y) = 0 by simp [PMF.pure_apply]) h
  | succ n ih =>
    rw [dealtLaw_apply] at h
    by_contra hp
    simp only [hp, if_false, zero_add] at h
    exact hp (ih (right_ne_zero_of_mul h))
theorem pi_le_pass (r : Row) (i : r.Party) : ENNReal.ofReal r.π ≤ passChance r i := by
  rw [Row.π, ← ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (passChance_le r i))]
  exact ENNReal.ofReal_le_ofReal (ciInf_le (Set.finite_range _).bddBelow i)

/-! ## The start -/
theorem lazy_after_sample {Z α β : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (p : PMF β) (f : β → Prog Z V α) (T : Tab V) :
    lazy ν (sample p >>= f) T = p.bind fun b => lazy ν (f b) T := rfl
/-- The run of a session game from its first draw. -/
def runFrom (k : Start G.r) (even : Bool) (m : Sim G (Low.Ans (G := G))) (sharp : Bool) (A : Adversary G) : ℝ≥0∞ :=
  lazy (Low.law even) (do
    let seeds ← sample (unif (G.Party → Dig)); let table ← sample (unif (G.Party → G.Party → Rime.Key))
    let r ← (A (shown (eks seeds))).serve (reply m) (⟨k, eks seeds, table⟩, ⟨false, none, fun _ => none, [], []⟩, .empty)
    final m sharp r.1 r.2) (fun _ => none) true
theorem stored_mean (σ : PMF (Start G.r)) (even : Bool) (m : Sim G (Low.Ans (G := G))) (sharp : Bool) (A : Adversary G) :
    ENNReal.ofReal ((stored σ even m sharp).chance A) = avg σ fun k => runFrom k even m sharp A := by
  rw [stored, chance_on, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
  simp only [play, begin, bind_eq, Law.bind_assoc]
  rw [show ∀ (f : Start G.r → Prog (Low G) Low.Ans Bool), (sample σ).bind f = Prog.draw σ f from fun _ => rfl, lazy_draw,
    PMF.bind_apply]
  rfl
/-- From a lost start the game is not won. -/
theorem runFrom_lost (k : Start G.r) (h : k.lost) (even : Bool) (m : Sim G (Low.Ans (G := G))) (sharp : Bool) (A : Adversary G) :
    runFrom k even m sharp A = 0 := by
  unfold runFrom
  rw [lazy_after_sample, PMF.bind_apply]
  refine ENNReal.tsum_eq_zero.2 fun seeds => mul_eq_zero.2 (.inr ?_)
  rw [lazy_after_sample, PMF.bind_apply]
  refine ENNReal.tsum_eq_zero.2 fun table => mul_eq_zero.2 (.inr ?_)
  rw [lazy_bind, PMF.bind_apply]
  refine ENNReal.tsum_eq_zero.2 fun r => ?_
  by_cases hr : r ∈ (lazyT (Low.law even) ((A (shown (eks seeds))).serve (reply m) (⟨k, eks seeds, table⟩,
    ⟨false, none, fun _ => none, [], []⟩, .empty)) fun _ => none).support
  · refine mul_eq_zero.2 (.inr ?_)
    have keep : r.1.2.1.k = k := by
      refine leaves_lazyT (P := fun r : Output × All G => r.2.1.k = k) _ ?_ _ r hr
      refine leaves_serve' (B := fun s : All G => s.1.k = k) _ (fun x s hs => ?_) _ _ rfl
      rcases x with (y | x) | x
      · exact leaves_map' _ fun _ => hs
      · exact leaves_map' _ fun _ => hs
      · exact leaves_map' _ fun _ => hs
    rw [final, lazy_eq_map, lazyT_map, PMF.map_comp]
    simp [keep, h]
  · exact mul_eq_zero.2 (.inl ((PMF.apply_eq_zero_iff _ _).2 hr))

/-! ## Masses of starts -/
theorem pair_apply_le {α β γ : Type} (p : PMF α) (q : PMF β) (f : α → β → γ) (c : γ) (a₀ : α) (b₀ : β)
    (h : ∀ a b, f a b = c → a = a₀ ∧ b = b₀) : (p.bind fun a => q.bind fun b => PMF.pure (f a b)) c ≤ p a₀ * q b₀ := by
  rw [PMF.bind_apply, tsum_eq_single a₀]
  · gcongr
    rw [PMF.bind_apply, tsum_eq_single b₀]
    · rw [PMF.pure_apply]; split_ifs <;> simp
    · intro b hb; rw [PMF.pure_apply, if_neg fun e => hb (h a₀ b e.symm).2, mul_zero]
  · intro a ha
    rw [PMF.bind_apply, ENNReal.tsum_eq_zero.2 fun b => by rw [PMF.pure_apply, if_neg fun e => ha (h a b e.symm).1, mul_zero],
      mul_zero]
theorem pair_apply_ge {α β γ : Type} (p : PMF α) (q : PMF β) (f : α → β → γ) (a₀ : α) (b₀ : β) :
    p a₀ * q b₀ ≤ (p.bind fun a => q.bind fun b => PMF.pure (f a b)) (f a₀ b₀) := by
  rw [PMF.bind_apply]
  refine le_trans ?_ (ENNReal.le_tsum a₀)
  gcongr
  rw [PMF.bind_apply]
  refine le_trans ?_ (ENNReal.le_tsum b₀)
  simp
theorem dealt_apply_le (r : Row) (a : Rho × Mat) (x : r.Party → Pair) :
    startDealt r ⟨a, x, false⟩ ≤ unif (Rho × Mat) a * ∏ i, r.dealtLaw i 32 (some (x i)) := by
  rw [← each_apply]
  refine pair_apply_le _ _ _ _ a (fun i => some (x i)) fun a' x' e => ?_
  simp only [Start.mk.injEq, decide_eq_false_iff_not, not_exists] at e
  obtain ⟨rfl, ex, hn⟩ := e
  refine ⟨rfl, funext fun i => ?_⟩
  have := congrFun ex i
  cases h : x' i with
  | none => exact absurd h (hn i)
  | some y => rw [h] at this; simp at this; rw [this]
theorem once_apply_ge (r : Row) (S : Finset r.Party) (a : Rho × Mat) (x : r.Party → Pair) (good : Good a.2)
    (pass : ∀ i, r.Passes (x i)) :
    unif (Rho × Mat) a * ∏ i, (if i ∈ S then r.pieceLaw i (x i) else r.dealtLaw i 32 (some (x i))) ≤ startOnce S true ⟨a, x, false⟩ := by
  have e : (⟨a, x, false⟩ : Start r) = (fun (a : Rho × Mat) (x' : r.Party → Option Pair) =>
      (⟨a, fun i => (x' i).getD 0, decide ((∃ i, ∀ y ∈ x' i, ¬ r.Passes y) ∨ true ∧ ¬ Good a.2)⟩ : Start r)) a (fun i => some (x i)) := by
    simp only [Option.getD_some, Start.mk.injEq, true_and]
    simp [pass, good]
  rw [e]
  refine le_trans ?_ (pair_apply_ge _ _ _ a _)
  refine le_of_eq (congrArg _ ?_)
  rw [each_apply]
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs
  · show _ = ((r.pieceLaw i).map some) (some (x i))
    rw [PMF.map_apply, tsum_eq_single (x i) fun y hy => by simp [Ne.symm hy]]; simp
  · rfl
theorem dealt_le_once (r : Row) (S : Finset r.Party) (k : Start r) (hk : ¬ k.lost) (good : Good k.a.2) :
    startDealt r k ≤ (ENNReal.ofReal r.π ^ #S)⁻¹ * startOnce S true k := by
  obtain ⟨a, x, l⟩ := k
  simp only [Bool.not_eq_true] at hk; subst hk
  by_cases z : startDealt r ⟨a, x, false⟩ = 0
  · rw [z]; exact bot_le
  have d := dealt_apply_le r a x
  have pass : ∀ i, r.Passes (x i) := fun i => by
    by_contra hp
    have e : r.dealtLaw i 32 (some (x i)) = 0 := by
      by_contra h; exact hp (dealtLaw_passes r i 32 (x i) h)
    exact z (le_zero_iff.1 (d.trans (by rw [Finset.prod_eq_zero (mem_univ i) e, mul_zero])))
  refine d.trans (le_trans ?_ (mul_le_mul_right (once_apply_ge r S a x good pass) _))
  rw [mul_left_comm]
  refine mul_le_mul_right ?_ _
  rw [← prod_mul_prod_compl S, ← prod_mul_prod_compl S (fun i => if i ∈ S then _ else _)]
  have e2 : ∏ i ∈ Sᶜ, (if i ∈ S then r.pieceLaw i (x i) else r.dealtLaw i 32 (some (x i))) =
      ∏ i ∈ Sᶜ, r.dealtLaw i 32 (some (x i)) := prod_congr rfl fun i hi => by rw [if_neg (mem_compl.1 hi)]
  have e1 : ∏ i ∈ S, (if i ∈ S then r.pieceLaw i (x i) else r.dealtLaw i 32 (some (x i))) = ∏ i ∈ S, r.pieceLaw i (x i) :=
    prod_congr rfl fun i hi => by rw [if_pos hi]
  rw [e1, e2, ← mul_assoc]
  refine mul_le_mul_left ?_ _
  calc ∏ i ∈ S, r.dealtLaw i 32 (some (x i)) ≤ ∏ i ∈ S, (r.pieceLaw i (x i) * (ENNReal.ofReal r.π)⁻¹) :=
        prod_le_prod' fun i _ => (dealtLaw_le r i 32 (x i)).trans (by
          rw [div_eq_mul_inv]; exact mul_le_mul_right (ENNReal.inv_le_inv.2 (pi_le_pass r i)) _)
    _ = _ := by rw [prod_mul_distrib, prod_const, ENNReal.inv_pow, mul_comm]
theorem dealt_bad (r : Row) :
    (startDealt r).toOuterMeasure {k | ¬ Good k.a.2} = (unif Mat).toOuterMeasure {A | ¬ Good A} := by
  have e : ∀ a : Rho × Mat, ((each r.N fun i => r.dealtLaw i 32).bind fun x =>
      PMF.pure (⟨a, fun i => (x i).getD 0, decide (∃ i, x i = none)⟩ : Start r)).toOuterMeasure {k | ¬ Good k.a.2} =
      {A : Mat | ¬ Good A}.indicator 1 a.2 := fun a => by
    rw [PMF.toOuterMeasure_bind_apply]
    simp only [PMF.toOuterMeasure_pure_apply, Set.mem_setOf_eq]
    by_cases g : Good a.2 <;> simp [g, ENNReal.tsum_mul_right, PMF.tsum_coe]
  show ((unif (Rho × Mat)).bind fun a => (each r.N fun i => r.dealtLaw i 32).bind fun x =>
    PMF.pure (⟨a, fun i => (x i).getD 0, decide (∃ i, x i = none)⟩ : Start r)).toOuterMeasure _ = _
  rw [PMF.toOuterMeasure_bind_apply]
  simp only [e]
  rw [unif_prod]
  have e2 : ∀ a : Rho × Mat, ((unif Rho).bind fun a => PMF.map (fun x => (a, x)) (unif Mat)) a * {A : Mat | ¬ Good A}.indicator 1 a.2 =
      {a : Rho × Mat | ¬ Good a.2}.indicator (⇑((unif Rho).bind fun a => PMF.map (fun x => (a, x)) (unif Mat))) a := fun a => by
    by_cases g : Good a.2 <;> simp [Set.indicator, g]
  rw [tsum_congr e2, ← PMF.toOuterMeasure_apply, PMF.toOuterMeasure_bind_apply]
  simp only [PMF.toOuterMeasure_map_apply]
  simp only [Set.preimage_setOf_eq]
  rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
theorem pi_le_one' (r : Row) (ok : r.Ok) : r.π ≤ 1 := by
  have : Nonempty r.Party := ⟨⟨0, by have := ok.size; omega⟩⟩
  exact (ciInf_le (Set.finite_range _).bddBelow ⟨0, by have := ok.size; omega⟩).trans
    (ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact passChance_le _ _))
theorem onces : Onces := by
  intro few G A ok _ S even m sharp π0
  set W := fun k => runFrom k even m sharp A
  have W1 : ∀ k, W k ≤ 1 := fun k => PMF.coe_le_one _ _
  have key : avg (startDealt G.r) W ≤ 1 / 2 ^ 219 + (ENNReal.ofReal G.r.π ^ #S)⁻¹ * avg (startOnce S true) W := by
    unfold avg
    calc ∑' k, startDealt G.r k * W k ≤ ∑' k, ((if Good k.a.2 then 0 else startDealt G.r k) +
          (ENNReal.ofReal G.r.π ^ #S)⁻¹ * (startOnce S true k * W k)) := ENNReal.tsum_le_tsum fun k => by
          by_cases g : Good k.a.2
          · rw [if_pos g, zero_add]
            by_cases l : k.lost
            · rw [show W k = 0 from runFrom_lost k l ..]; simp
            · rw [← mul_assoc]; exact mul_le_mul_left (dealt_le_once G.r S k l g) _
          · rw [if_neg g]; exact le_add_right (mul_le_of_le_one_right bot_le (W1 k))
      _ = (startDealt G.r).toOuterMeasure {k | ¬ Good k.a.2} + (ENNReal.ofReal G.r.π ^ #S)⁻¹ * ∑' k, startOnce S true k * W k := by
          rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, PMF.toOuterMeasure_apply]
          congr 1; exact tsum_congr fun k => by by_cases g : Good k.a.2 <;> simp [Set.indicator, g]
      _ ≤ _ := by
          gcongr
          rw [dealt_bad]; exact few
  have hd := stored_mean (startDealt G.r) even m sharp A
  have ho := stored_mean (startOnce S true) even m sharp A
  rw [← hd, ← ho] at key
  have P0 : 0 < G.r.π ^ #S := pow_pos π0 _
  have P1 : G.r.π ^ #S ≤ 1 := pow_le_one₀ π0.le (pi_le_one' G.r ok)
  have n1 := chance_nonneg (stored (startDealt G.r) even m sharp) A
  have n2 := chance_nonneg (stored (startOnce S true) even m sharp) A
  have k2 := ENNReal.toReal_mono (by finiteness) key
  rw [ENNReal.toReal_ofReal n1, ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
    ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofReal π0.le, ENNReal.toReal_ofReal n2] at k2
  have c : (1 : ℝ) / 2 ^ 219 ≤ 1 / 2 ^ 219 / G.r.π ^ #S := le_div_self (by positivity) P0 P1
  rw [add_div]
  simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_pow, ENNReal.toReal_ofNat] at k2
  rw [inv_mul_eq_div] at k2
  linarith
end AllLive.Proof
