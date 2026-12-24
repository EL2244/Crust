import RimeCapped.Levers.Proof.Rejection.Arming
import RimeCapped.Levers.Proof.Rejection.Levels
/-! # The arm of an attempt gives a coin that may be tossed late -/
noncomputable section
namespace RimeCapped.Levers.Reject
open Classical Finset Function Common Levers.Row RimeCapped.Reject
open scoped ENNReal
variable {ρ : Row}

/-- The law of the arm given the record: untouched up to Reveal, then a bare bit, and 1 once the flag is set. -/
def coinGiven (T : PMF (Option Out)) : View ρ → PMF (Option Out)
  | .fresh _ | .refined .. => T
  | .aimed .. => (coin (1 / ρ.M)).map fun b => if b then some 0 else none
  | .flagged .. => .pure (some 0)
private abbrev Held (ρ : Row) := ρ.Index × Vec 6 ℤ
private theorem refine_comm (T : PMF (Option Out)) (K : ρ.Index → PMF (Option (Vec 6 ℤ))) (h : Held ρ) :
    ((T.map (h, ·)).bind fun h : Held ρ × Option Out => (K h.1.1).map fun r => (r.isSome, ((h.1.1, r.getD 0) : Held ρ), h.2)) =
      ((K h.1).map fun r => (r.isSome, ((h.1, r.getD 0) : Held ρ))).bind fun r : Bool × Held ρ => (T.map (r.2, ·)).map (r.1, ·) :=
  ext_mean fun φ => by simp only [mean_bind, mean_map]; exact mean_comm ..
theorem coins_of (h' : ∀ ρ κ g, Fit ρ κ → Even ρ g → ∃ o, ρ.Fits (chal g o)) : Coins := fun ρ κ F A g x hg => by
  set T := arming ρ ((fitLaw ρ (chal g)).map some) with hT
  refine ⟨fun v (h : Held ρ) => (coinGiven T v).map (h, ·), fun _ _ => True, ?_, fun _ _ => trivial, fun l I (h : Held ρ) _ => ?_,
    fun _ _ _ _ _ _ => trivial, fun l (h : Held ρ) _ => ?_, fun l I (h : Held ρ) _ => ?_, fun l I s (h : Held ρ) _ => ?_,
    fun _ _ _ _ _ _ _ => trivial, fun I w c (h : Held ρ) _ => ?_, fun _ _ _ _ _ _ _ => trivial, fun I w c (h : Held ρ) _ => ?_⟩
  · show ((unif ρ.Index).bind fun k => T.map fun b => (Row.low k, ((k, 0), b))) =
      ((unif ρ.Index).map fun k => (Row.low k, ((k, 0) : Held ρ))).bind fun r => (T.map (r.2, ·)).map (r.1, ·)
    exact ext_mean fun φ => by simp only [mean_bind, mean_map]
  · simp only [early, Reads.engine, idealReads, coinGiven]
    exact refine_comm T (fun k => idealFiner k I) h
  · show ((T.map (h, ·)).bind fun h : Held ρ × Option Out => PMF.pure h.1.1) = .pure h.1
    exact ext_mean fun φ => by simp only [mean_bind, mean_map, mean_const]
  · show ((T.map (h, ·)).bind fun h : Held ρ × Option Out => PMF.pure h.1.1) = .pure h.1
    exact ext_mean fun φ => by simp only [mean_bind, mean_map, mean_const]
  · show ((T.map (h, ·)).bind fun h : Held ρ × Option Out => (planting g (s.map fun s => s h.1.1 h.1.2) h.2).map fun z =>
        (h.1.1, h.1.2, z.1, ((0, 0) : Held ρ), if z.2 then some (0 : Out) else none)) =
      ((unif (Deal ρ)).map fun o => (h.1, h.2, o, ((0, 0) : Held ρ))).bind fun r =>
        (((coin (1 / ρ.M)).map fun b => if b then some 0 else none).map (r.2.2.2, ·)).map (r.1, r.2.1, r.2.2.1, ·)
    refine ext_mean fun φ => ?_
    simp only [mean_bind, mean_map]
    exact planting_exact F (h' ρ κ g F hg) _ fun z => φ (h.1, h.2, z.1, (0, 0), if z.2 then some 0 else none)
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
theorem coins : Coins := coins_of fun _ _ _ => exists_fit
end RimeCapped.Levers.Reject
