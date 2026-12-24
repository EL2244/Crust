import GyreHelped.Links.Proof.All
import GyreHelped.Links.Proof.Stored
import GyreHelped.Links.Proof.Lazy.Counts
import GyreHelped.Links.Proof.Lazy.Seeds
import GyreHelped.Links.Proof.Lazy.Rule
/-! # The bounds on real links, for the solvers that draw by the names in use -/
noncomputable section
namespace GyreHelped.Links.Lazy
open Classical Finset Function Common Common.Channels GyreHelped.Engine

theorem terms_eq {p : Setup} {L : Layer.LockField} {κ : Capsule Key} (S : ℕ) (G : (net p L).Client κ) (Q Nn : ℕ) :
    terms (onKem S G) Q Nn = terms (Net.onKem S G) Q Nn := by
  unfold terms
  simp only [cca_eq (net p L).host (sameSeeds (net p L) κ G S)]
theorem unforgeable_of (e : Engine.Lazy.Unforgeable) : Unforgeable :=
  fun p L sl κ cap H E 𝒜 count n Q Nn Qc QG Qb Rk passes ok hl hc hp => by
  have h₁ := heldLinked p L sl κ cap H E 𝒜 count n Q Nn Qc QG Qb Rk ok hc
  have h₂ := keeps' p L sl κ cap H E 𝒜 Q Nn Qc QG Qb Rk ok hc
  dsimp only
  rw [terms_eq, simulator_eq, wins_eq]
  exact h₁.trans (add_le_add (e p L sl H E _ count n Qc QG Qb Rk passes ok hl h₂ hp) le_rfl)
theorem unforgeable65_of (e : Engine.Lazy.Unforgeable65) : Unforgeable65 :=
  fun p L sl κ cap H E 𝒜 count n Q Nn Qc QG Qb Rk passes ok hl hc hp => by
  have h₁ := heldLinked p L sl κ cap H E 𝒜 count n Q Nn Qc QG Qb Rk ok hc
  have h₂ := keeps' p L sl κ cap H E 𝒜 Q Nn Qc QG Qb Rk ok hc
  dsimp only
  rw [terms_eq, simulator_eq, wins_eq]
  exact h₁.trans (add_le_add (e p L sl H E _ count n Qc QG Qb Rk passes ok hl h₂ hp) le_rfl)
theorem asks_of (e : Engine.Lazy.Asks) : Asks := by
  intro p L sl κ cap H E 𝒜 g n Q Nn Qc QG Qb Rk passes ok hl hc
  have b := keeps' p L sl κ cap H E 𝒜 Q Nn Qc QG Qb Rk ok hc
  rw [simulator_eq]
  generalize Links.simulator cap H E sl 𝒜 = S at b ⊢
  exact e p L sl H E S n Qc QG Qb Rk passes g ok hl b
/-- The game on links makes a step 2 or 3 of the links only for such a move of the adversary. -/
theorem ends_opens {p : Setup} {L : Layer.LockField} {κ : Capsule Key} (sl : Key.Slots L) (cap : Cap p) (H E) (𝒜 : Adversary p L κ)
    (φ : Run p × Bytes × Sig → State p L → Prop) (a : ℕ) (hA : ∀ keys, (𝒜 keys).Calls (fun | .second .. | .third .. => true | _ => false) a) (keys) :
    (ends H E sl cap.n φ 𝒜 keys).Calls Net.Ask.opens a := by
  refine ends_calls (oc := Sum.elim Net.Ask.opens fun _ => false) _ _ _ _ _ _ (fun _ h => h) ?_
  have := Prog.Calls.serve (o' := Sum.elim Net.Ask.opens fun _ => false) (k := 1)
    (h := answerWith (fun _ => True) cap.n H E sl) (fun mv s => ?_) (hA keys) .empty
  · rwa [one_mul] at this
  cases mv
  case first => exact .map (.call_zero rfl _)
  case second => exact .map (.call_one _)
  case third => exact .ite (calls_after (.call_one _) fun _ => .ite (calls_before (.call_zero rfl _) fun _ =>
    calls_before (.call_zero rfl _) fun _ => trivial) trivial) trivial
  all_goals
    refine Prog.Calls.mono (Still.calls (still_plain H E sl _ _ _ ?_ ?_ s) fun x h => ?_) (Nat.zero_le _)
    · trivial
    · intro _ _ _ _ e; cases e
    rcases x with x | x
    · cases x <;> first | rfl | exact h.elim
    · rfl
theorem decapsulates : Decapsulates := fun p L sl κ cap H E 𝒜 φ a hA => by
  have o := ends_opens sl cap H E 𝒜 φ a hA
  refine ⟨fun m w => ?_, seeds _ κ _ cap.runs a o⟩
  simpa only [show Fintype.card (net p L).P = p.M + p.N from Fintype.card_fin _] using decaps _ cap.runs a o m w
end GyreHelped.Links.Lazy
