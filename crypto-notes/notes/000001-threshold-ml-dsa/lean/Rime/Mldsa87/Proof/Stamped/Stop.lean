import Rime.Mldsa87.Proof.Stamped.StopMet
noncomputable section
namespace Rime.Mldsa87.Share
open Classical Function Shared.Games Shared.GamesRime Common Rime.Mldsa87.Share.Cnt
theorem stops_le (T : Tools) : Stops := fun ρ W C' B _ v N hv hN => by
  have e (b) : (stored C' false salted b).chance B = (judged C' fun r => r.1 && (!b || decide r.2.Good)).chance B :=
    on_last _ _ _ B fun o s _ => by rw [final_eq]
  have cut (E E₁ E₂ : Bool × Kept ρ W → Bool) (h : ∀ r, E r → E₁ r ∨ E₂ r) :
      (judged C' E).chance B ≤ (judged C' E₁).chance B + (judged C' E₂).chance B := on_split _ _ _ _ B E E₁ E₂ h
  have h₁ := cut (fun r => r.1 && (!false || decide r.2.Good)) (fun r => r.1 && (!true || decide r.2.Good))
    (fun r => decide ¬ r.2.Good) fun r h => by by_cases a : r.2.Good <;> simp_all
  have h₂ := cut (fun r => decide ¬ r.2.Good) (fun r => decide ¬ r.2.Apart) (fun r => decide (r.2.Apart ∧ ¬ r.2.Good)) fun r h => by
    by_cases a : r.2.Apart <;> simp_all
  have h₃ := cut (fun r => decide (r.2.Apart ∧ ¬ r.2.Good)) (fun r => decide ¬ ∀ y d, (Low.f y, d) ∈ r.2.log → y.take 64 ≠ d.bytes)
    (fun r => r.2.met) fun r h => by
      have h := of_decide_eq_true h
      cases m : r.2.met
      · exact .inl (decide_eq_true fun q => h.2 ⟨h.1, q, m⟩)
      · exact .inr rfl
  have a := apart_le C' T B hv hN
  have b := head_le C' T B hv hN
  have c := met_le C' T B
  beta_reduce
  rw [e, e, Share.stops]
  generalize (1 / 2 ^ 512 : ℝ) = γ at *
  generalize (2 ^ 513 : ℝ) = M at *
  linarith
end Rime.Mldsa87.Share
