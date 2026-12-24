import Nilas.Witness.Late
import Nilas.Proof.CountSplits
/-! # Witnesses for approvals counted at Answer -/
noncomputable section
namespace Nilas.Count.Witness
open Common ShortLived Nilas.Witness Classical Function

/-- The win can be met: with an identity scheme that binds nothing, the forger of `vouchesAreNeeded` wins for sure. -/
theorem canBeWon (P : Params) (h2 : 2 ≤ P.T) (h : P.T ≤ 128) : chance P lax 1 (Leak.quiet P lax (forger P)) = 1 :=
  le_antisymm (ENNReal.toReal_le_of_le_ofReal one_pos.le (by simpa using PMF.coe_le_one _ _))
    ((Late.Witness.canBeWon P h2 h).ge.trans (((LateSteps.coversL P lax 1).1 _).trans (covers_all P lax 1 _).2))
/-- A Reveal leaves the count as it is. An Answer that passes its first two tests adds one at its digest, whether it then answers or
refuses. -/
def StepsCount : Prop := ∀ (IK : Type) (P : Params) (a : Rho × Mat) (r : Run IK P.b) n,
  (∀ salt ds sum ctx M mu, Leaves (fun x => tried x.2 mu = tried r mu) (reveal P a n salt ds sum ctx M r)) ∧
  ∀ ops o y op cm β, r.opened = some o → r.nonces n = some ⟨y, op, cm, some β⟩ → ops.length = P.T → r.answered < r.count →
    Leaves (fun x => tried x.2 β.mu = tried r β.mu + 1) (answer P a n ops r)
theorem stepsCount : StepsCount := fun IK P a r n => by
  refine ⟨fun salt ds sum ctx M mu => ?_, fun ops o y op cm β ho hn hl lt => ?_⟩
  · unfold reveal
    split
    · exact leaves_ite (fun _ => rfl) fun _ => leaves_ite (fun _ => rfl) fun _ => leaves_ite (fun _ => rfl) fun _ =>
        leaves_ite (fun _ => rfl) fun _ => leaves_seq _ fun _ => leaves_seq _ fun _ => rfl
    · exact rfl
  · have e : ∀ {q : Run IK P.b}, q.spent = ⟨y, op, cm, some β⟩ :: r.spent → tried q β.mu = tried r β.mu + 1 := fun h => by
      unfold tried; rw [h, List.countP_cons_of_pos (by simp)]
    unfold answer
    split
    next o' y' op' cm' β' _ h' =>
      cases hn.symm.trans h'
      rw [if_neg (not_not.2 hl), if_neg (not_not.2 lt)]
      exact leaves_seq _ fun _ => leaves_ite (fun _ => e rfl) fun _ => leaves_seq _ fun _ => leaves_ite (fun _ => e rfl) fun _ => e rfl
    next h => exact (h _ _ _ _ _ ho hn).elim
/-- **Control:** a run that leaked does not keep the win open. If each run of the party on the vouch leaked or used up `m` nonces,
and there is one, the test fails. -/
theorem leakedIsNoHelp {P : Params} {I : SigScheme Bytes fun _ => Out} (a : Rho × Mat) (g : Leak.Seen P I) (p v mu m ℓ)
    (h : Late.FinishedOn a g.1 p v ℓ) (all : ∀ k r, g.1.runs k = some r → r.p = p → r.vouch a = some v → k ∈ g.2 ∨ m ≤ tried r mu) :
    ¬ Few a g p v mu m := fun f => by
  obtain ⟨k, nl, r, hr, rp, rv, lt⟩ := f ⟨ℓ, h⟩
  exact (all k r hr rp rv).elim nl (not_le.2 lt)
end Nilas.Count.Witness
