import GyreHelped.Engine.Witness.Sealed
import GyreHelped.Engine.Proof.Luck.EarlySeen
import GyreHelped.Engine.Proof.Luck.FactsEcho
/-! # Control: the echo after the last fold's coin

A helper accepts a list on its own entry and the fit of each column (`Opens`); it does not see the other honest helpers'
entries. The list is the coin's input, and the next echo is where the honest helpers find that they hold one list. In the last
opening that echo comes first, right after the last fold's coin, before the degree test's coin and the last list.

* **The control** (`two_accepted`). For `D₀ ≥ 1`, the coordinator shows helper `a` the honest polynomial shifted by `X` less
  `a`'s point, and helper `b` the one shifted by `X` less `b`'s point. Each list passes its helper's `Opens`, and the two
  differ, so the two helpers hash two inputs for the last fold's coin and read two coins. Without the echo after that coin, each
  then opens its last list, `f`, `g` and `H` at its own coin: two openings of one polynomial of degree `K` whose one random
  chunk masks one coefficient, so together they fix a functional of the data, in batch 2 a functional of `Σ`.
* **The twin** (`Luck.echoBound_sign`, `Luck.echoBound_key`). With the echo, a helper goes on only when every honest helper made
  the echo on its own view, and the views then extend one echoed view, which holds one list. -/
noncomputable section
namespace GyreHelped.Engine.Witness
open Classical Finset Function Common Polynomial Luck

variable {p : Setup}

/-- **Control for the echo after the last fold's coin.** Two honest helpers can each accept a list that is true at its own point,
and the two lists open two different polynomials. -/
theorem two_accepted (hp : p.Ok) (hD : 1 ≤ p.D₀) {a b : Fin p.M} (hab : a ≠ b) (P : Fq[X]) (hP : P.natDegree ≤ p.D₀) :
    Opens a [(P.eval (helperPt a), p.D₀)] (fun c => [(P + X - C (helperPt a)).eval (helperPt c)]) ∧
      Opens b [(P.eval (helperPt b), p.D₀)] (fun c => [(P + X - C (helperPt b)).eval (helperPt c)]) ∧
      polysOf p.M 1 (fun c => [(P + X - C (helperPt a)).eval (helperPt c)]) ≠
        polysOf p.M 1 (fun c => [(P + X - C (helperPt b)).eval (helperPt c)]) := by
  have hM : p.M ≤ 1024 := hp.1.2.2.2
  have hinj := helperPt_injective hM (M := p.M)
  have hdeg : ∀ c : Fin p.M, (P + X - C (helperPt c)).natDegree ≤ p.D₀ := fun c => by
    refine (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le hP ?_)) ?_)
    · rw [natDegree_X]; exact hD
    · rw [natDegree_C]; exact Nat.zero_le _
  have hopens : ∀ c : Fin p.M, Opens c [(P.eval (helperPt c), p.D₀)]
      (fun c' => [(P + X - C (helperPt c)).eval (helperPt c')]) := fun c =>
    ⟨fun _ => rfl, by simp, fun i hi => by
      simp only [List.length_singleton, Nat.lt_one_iff] at hi
      subst hi
      exact ⟨P + X - C (helperPt c), hdeg c, fun _ _ => rfl⟩⟩
  refine ⟨hopens a, hopens b, fun e => ?_⟩
  have h1 := congrArg (fun ps : List Fq[X] => (ps.getD 0 0).eval (helperPt a)) e
  simp only [polysOf, List.range_one, List.map_cons, List.map_nil, List.getD_cons_zero] at h1
  rw [throughPts_eval' hinj, throughPts_eval' hinj] at h1
  simp only [List.getD_cons_zero, eval_sub, eval_add, eval_X, eval_C, sub_self, add_zero] at h1
  have : helperPt a = helperPt b := by linear_combination -h1
  exact hab (hinj this)
end GyreHelped.Engine.Witness
