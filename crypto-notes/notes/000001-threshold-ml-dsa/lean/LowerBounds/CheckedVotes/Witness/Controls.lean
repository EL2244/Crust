import LowerBounds.CheckedVotes.Proof.Theorem
import LowerBounds.CheckedVotes.Proof.Linear
/-! # Witnesses and controls

Two parties hold the summands of a seed, and the public data list their votes, so each vote is pinned exactly and can be
read off. A predictor then wins with chance 1, and the reduction wins the hiding game with advantage at least 2/3: the
game can be played and won. A predictor that asks for the view that it names does not count. A last control shows that
Lemma 2 needs weights that are units, not merely nonzero. -/
noncomputable section
namespace LowerBounds.CheckedVotes.Witness
open Classical Finset Common LowerBounds.CheckedVotes

/-- Two parties, two views, and a seed that is the sum of the votes. The public data are the table of votes. -/
def listed : Scheme 2 (Fin 2 × Bool → ZMod 3) (Fin 2 × Bool → ZMod 3) Bool (ZMod 3) (ZMod 3) where
  μ := PMF.uniformOfFintype _
  pub := id
  vote ω j x := ω (j, x)
  check pb j x v := v = pb (j, x)
  opening _ _ _ w := ∑ j, w j

/-- Its contributions are the votes themselves. -/
def listedPins : Pins listed (ZMod 3) where
  cont _ _ _ v := v
  comb _ _ _ c := ∑ j, c j

/-- **Witness.** At T = 2 honest votes pass, certificates factor, and no vote has two contributions. -/
theorem listed_premises : listed.Passes ∧ listedPins.Factors 2 ∧ ∀ i e, ¬ listedPins.Break i e :=
  ⟨fun _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ ⟨_, _, _, _⟩ ⟨h1, h2, h3⟩ => h3 (h1.trans h2.symm)⟩

/-- A predictor that reads the vote of party 0 from the public data. -/
def reader : Predictor (Fin 2 × Bool → ZMod 3) Bool (ZMod 3) (ZMod 3) := fun pb => .ret (false, pb (0, false))

/-- **Control.** The reduction wins the hiding game with advantage at least 2/3. -/
theorem listed_wins : (2 : ℝ) / 3 ≤ listed.advantage (insert 0 {1}) (listedPins.reduction 0 {1} reader) := by
  have h := predict 2 2 _ _ _ _ _ _ listed listedPins 0 (insert 0 {1}) {1} reader (by norm_num) listed_premises.1
    listed_premises.2.1 (by simp) (by simp)
  have e : listedPins.predicts 0 reader = 1 := by
    simp [Pins.predicts, prob, runLog, reader, listed, listedPins, Pins.eval, PMF.pure_map, PMF.bind_const]
  rw [e, quorum, ZMod.card] at h
  linarith [show ((3 : ℕ) : ℝ)⁻¹ = 1 / 3 by norm_num]

/-- **Control.** A predictor that asks for the view that it names is always right, and never counts. -/
theorem asked_counts_not :
    listedPins.predicts 0 (fun _ => .ask false fun r => .ret (false, r.1)) = 0 := by
  simp [Pins.predicts, prob, runLog, PMF.pure_map, PMF.bind_const]

/-- The opening of the last control: contributions in ℤ/4, weight 2, no offset, and the identity as hash. -/
def evenWeight : Linear 1 Unit Unit (ZMod 4) (ZMod 4) (ZMod 4) (ZMod 4) where
  check := fun _ _ _ _ => True
  cont := fun _ _ _ v => v
  weight := fun _ _ _ _ => 2
  offset := fun _ _ _ => 0
  hash := fun _ _ => id

/-- Control: Lemma 2 fails for a weight that is nonzero but not a unit. In ℤ/4 with weight 2, the votes 0 and 2 have
different contributions, yet give one opening, and the hash does not collide. -/
theorem needs_unit : ¬ ∀ (pb : Unit) (x : Unit) (Q : Finset (Fin 1)) (i : Fin 1) (v v' : Fin 1 → ZMod 4),
    i ∈ Q → (∀ j, j ≠ i → v j = v' j) → evenWeight.weight pb x Q i ≠ 0 →
    evenWeight.cont pb i x (v i) ≠ evenWeight.cont pb i x (v' i) →
    evenWeight.opening pb x Q v ≠ evenWeight.opening pb x Q v' ∨
      (evenWeight.input pb x Q v ≠ evenWeight.input pb x Q v' ∧
        evenWeight.hash pb x (evenWeight.input pb x Q v) = evenWeight.hash pb x (evenWeight.input pb x Q v')) := by
  intro h
  have := h () () {0} 0 (fun _ => 0) (fun _ => 2) (by simp) (fun j hj => absurd (Subsingleton.elim j 0) hj)
    (by decide) (by decide)
  simp only [Linear.opening, Linear.input, evenWeight, sum_singleton, id] at this
  revert this
  decide

end LowerBounds.CheckedVotes.Witness
