import Honest.EndPhase
import Honest.Signs
/-! The third test of Assemble follows from a bound on the true values. -/
namespace Threshold.Moulin.Hon
open E2E hiding Head
open E2E.RO E2E.Hon Fields MM Spec Lang Classical Sig.Assemble

theorem tests_of {A : Mat} {k : Key} {w z : Nat → Fq} {y : Y} {κ : Nat} {c : Sig.NP Int} {u : Nat → Rq}
    (e : ∀ i, i < 6 → matVec A (polyQ z 0) i - toq c * polyQ (k.t.getD · 0) 0 i + u i = polyQ w 0 i + matVec A (polysQ (offs y)) i)
    (b1 : ShortZ (zOf (polyQ z 0) (fun _ => 0) κ))
    (b2 : Sig.Encode.weight (hOf A (high1 k) (toq c) (zOf (polyQ z 0) (fun _ => 0) κ) (w1Of A (wShift A w y) κ)) ≤ 55)
    (b3 : ∀ i, i < 6 → ∀ j, j < 256 → (Sig.cmod (coef (toq c * low0 k i - u i) j) 8380417).natAbs ≤ 261120) :
    Tests A k (wShift A w y) κ c z := by
  refine ⟨b1, b2, fun i hi j hj => (hint_exact _ _ (Sig.Pack.high_range _)).2 ?_⟩
  have a : approx A (fun i => ofInts fun j => k.t1 i j) (toq c) (zOf (polyQ z 0) (fun _ => 0) κ) i =
      (polyQ w 0 i + matVec A (polysQ (offs y)) i) + Sig.NP.X ^ (κ % 512) * A i 0 + Sig.NP.X ^ (κ / 512) * A i 1 + (toq c * low0 k i - u i) := by
    have s := approx_identity A (fun l => ofInts (zOf (polyQ z 0) (fun _ => 0) κ l)) (polyQ z 0) (offset κ) (fun _ => 0) (toq c) 0 0
      (high1 k i) (-(high1 k i * 8192)) i (fun l _ => by
        show ofInts (fun j => Sig.cmod (coef (polyQ z 0 l + offset κ l + 0) j) 8380417) = _
        rw [ofInts_cmod]; grind) (by
        have : matVec A (fun _ => (0 : Rq)) i = 0 := by simp only [matVec, Sig.sumTo_succ, Sig.sumTo_zero]; grind
        rw [this]; grind)
    have := e i hi
    rw [matVec_offset] at s
    unfold approx low0 high1 at *
    grind
  have hw : wShift A w y i j = Sig.Pack.rd (coef (polyQ w 0 i + matVec A (polysQ (offs y)) i) j) := by
    have z : (polyQ w 0 i).coeff j = w (256 * i + j) := by unfold polyQ; rw [Sig.NP.coeff_ofCoeffs _ hj, Nat.zero_add]
    unfold wShift coef
    rw [← z]; rfl
  rw [a]
  generalize polyQ w 0 i + matVec A (polysQ (offs y)) i = W at hw
  have b := b3 i hi j hj
  generalize toq c * low0 k i - u i = D at b ⊢
  refine window_of_pick 3 (fun p => if p = 0 then coef W j else if p = 1 then coef (Sig.NP.X ^ (κ % 512) * A i 0) j
    else coef (Sig.NP.X ^ (κ / 512) * A i 1) j) (pk A (wShift A w y) κ i j)
    (coef W j + coef (Sig.NP.X ^ (κ % 512) * A i 0) j + coef (Sig.NP.X ^ (κ / 512) * A i 1) j) _ (Sig.cmod (coef D j) 8380417) 261120
    ?_ ?_ ?_ (by omega) (by decide)
  · simp only [Sig.sumTo_succ, Sig.sumTo_zero, pk, hw]; simp <;> omega
  · simp only [Sig.sumTo_succ, Sig.sumTo_zero]; simp
  · rw [coef_add, coef_add, coef_add]
    have := Sig.cmod_q (coef D j)
    omega

attribute [local irreducible] session Job.run phase phaseC Job.after Crew.after
theorem signsC (H : PhaseC) : SignsC := by
  intro O W h o J k x d a wh un used l I M L g S
  dsimp only
  intro h1 h2 h3 h4 h5 h6 h7 e1 e2 hs hA b1 b2 b3
  have Q := (H O W h o J k x d a wh un used l I M S h1 h2 h3 h4 h5 h6 h7).2.2
  dsimp only at Q
  rw [e1] at Q
  dsimp only at Q
  rw [e2] at Q
  obtain ⟨q1, -, -, -, -, q2, σ, q3, q4, -, q5⟩ := Q hs
  exact ⟨q1, σ, q3, q5 hA (q4 (tests_of q2 b1 b2 b3))⟩
theorem honest_signs : SignsC := signsC honest_phase
end Threshold.Moulin.Hon
