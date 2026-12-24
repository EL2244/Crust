import RimeCapped.Proof.Rejection.Claims
/-! # The coin of an attempt may be tossed late -/
noncomputable section
namespace RimeCapped.Reject
open Classical Finset Function Common Row
open scoped ENNReal
variable {ρ : Row}

/-- The law of the coin given the record: untouched up to Reveal, then a bare bit, and 1 once the flag is set. -/
def coinGiven : View ρ → PMF (Option Out)
  | .fresh _ | .refined .. => tossed ρ
  | .aimed .. => (coin (1 / ρ.M)).map fun b => if b then some 0 else none
  | .flagged .. => .pure (some 0)
private abbrev Held (ρ : Row) := ρ.Index × Vec 6 ℤ
private theorem refine_comm (K : ρ.Index → PMF (Option (Vec 6 ℤ))) (h : Held ρ) :
    (((tossed ρ).map (h, ·)).bind fun h : Held ρ × Option Out => (K h.1.1).map fun r => (r.isSome, ((h.1.1, r.getD 0) : Held ρ), h.2)) =
      ((K h.1).map fun r => (r.isSome, ((h.1, r.getD 0) : Held ρ))).bind fun r : Bool × Held ρ => ((tossed ρ).map (r.2, ·)).map (r.1, ·) :=
  ext_mean fun φ => by simp only [mean_bind, mean_map]; exact mean_comm ..
theorem coins : Coins := fun ρ _ _ A x => by
  refine ⟨fun v (h : Held ρ) => (coinGiven v).map (h, ·), fun _ _ => True, ?_, fun _ _ => trivial, fun l I (h : Held ρ) _ => ?_,
    fun _ _ _ _ _ _ => trivial, fun l (h : Held ρ) _ => ?_, fun l I (h : Held ρ) _ => ?_, fun l I (h : Held ρ) _ => ?_,
    fun _ _ _ _ _ _ => trivial, fun I w c (h : Held ρ) _ => ?_, fun _ _ _ _ _ _ _ => trivial, fun I w c (h : Held ρ) _ => ?_⟩
  · show ((unif ρ.Index).bind fun k => (tossed ρ).map fun b => (Row.low k, ((k, 0), b))) =
      ((unif ρ.Index).map fun k => (Row.low k, ((k, 0) : Held ρ))).bind fun r => ((tossed ρ).map (r.2, ·)).map (r.1, ·)
    exact ext_mean fun φ => by simp only [mean_bind, mean_map]
  · simp only [early, Reads.engine, idealReads, coinGiven]
    exact refine_comm (fun k => idealFiner k I) h
  · show (((tossed ρ).map (h, ·)).bind fun h : Held ρ × Option Out => PMF.pure h.1.1) = .pure h.1
    exact ext_mean fun φ => by simp only [mean_bind, mean_map, mean_const]
  · show (((tossed ρ).map (h, ·)).bind fun h : Held ρ × Option Out => PMF.pure h.1.1) = .pure h.1
    exact ext_mean fun φ => by simp only [mean_bind, mean_map, mean_const]
  · show (((tossed ρ).map (h, ·)).bind fun h : Held ρ × Option Out => (h.2.elim (unif Out) .pure).map fun o =>
        (h.1.1, h.1.2, o, ((0, 0) : Held ρ), h.2.map fun _ => (0 : Out))) =
      ((unif Out).map fun o => (h.1, h.2, o, ((0, 0) : Held ρ))).bind fun r =>
        (((coin (1 / ρ.M)).map fun b => if b then some 0 else none).map (r.2.2.2, ·)).map (r.1, r.2.1, r.2.2.1, ·)
    refine ext_mean fun φ => ?_
    simp only [tossed, mean_bind, mean_map]
    rw [mean_comm (unif Out)]
    refine congrArg _ (funext fun b => ?_)
    cases b <;> simp
  · show ((((coin (1 / ρ.M)).map fun b => if b then some (0 : Out) else none).map (h, ·)).bind fun h : Held ρ × Option Out =>
        PMF.pure (if h.2.isSome then some h else none)) =
      ((coin (1 / ρ.M)).map fun b => if b then some h else none).bind fun r =>
        r.elim (.pure none) fun h' => ((PMF.pure (some (0 : Out))).map (h', ·)).map some
    refine ext_mean fun φ => ?_
    simp only [mean_bind, mean_map]
    refine congrArg _ (funext fun b => ?_)
    cases b <;> simp
  · show (((PMF.pure (some (0 : Out))).map (h, ·)).bind fun _ => (idealReads A x).release I w c) = (idealReads A x).release I w c
    exact PMF.bind_const ..
end RimeCapped.Reject
