import Pingo.Seeds.Proof.Responses

/-! # Responses: the game can be played, and the lock and single use are needed -/
noncomputable section
namespace Pingo.Seeds.Witness
open Finset Function Classical Common Pingo Pingo.Seeds Pingo.Seeds.Responses

variable {Γ : Type} {T : ℕ} [AddCommGroup Γ]

/-- Three active signers: place 0 cheats, places 0 and 1 are keepers, and the known masks are zero. -/
def trio (Γ : Type) [Zero Γ] : Crew 3 Γ := ⟨univ, {0}, {0, 1}, subset_univ _, ⟨1, by decide⟩, 0⟩

/-- Names the view, asks for the lock, has both honest signers respond, and asks for the lock again. -/
def signs (y y' : Γ) : Prog (Call Unit 3 Γ) (fun _ => Option Γ) (Option Γ × Option Γ × Option Γ × Option Γ) :=
  .ask (.name () (trio Γ)) fun _ => .ask (.lock () 1) fun z => .ask (.respond () 1 y) fun a =>
    .ask (.respond () 2 y') fun a' => .ask (.lock () 1) fun l => .ret (z, a, a', l)

/-- **The game can be played.** The lock is refused at first, both responses are uniform and independent, and the lock then
shows the sum of the values. -/
theorem responses_played [Fintype Γ] (y y' : Γ) : (real Unit 3 Γ).law (signs y y') =
    (unif Γ).bind fun a => (unif Γ).map fun a' => (none, some a, some a', some (a + a' - (y + y'))) := by
  have h : (trio Γ).honest = {1, 2} := by
    change (univ : Finset (Fin 3)) \ {0} = _
    decide
  have l : (trio Γ).locked = {1} := by
    change ({0, 1} : Finset (Fin 3)) \ {0} = _
    decide
  have t : (trio Γ).term = 0 := by simp [Crew.term, trio, Proof.pads_zero]
  have s : ({1, 2} : Finset (Fin 3)) ⊆ {2, 1} := by decide
  rw [Proof.Responses.exact]
  refine (PMF.pure_bind _ _).trans ?_
  simp [signs, simulated, lawWith, simulate, h, l, t, s, Book.last, PMF.map_bind, PMF.pure_map, PMF.bind_map,
    Function.comp_def, PMF.map]

/-- **Control: the lock is needed.** If no honest active signer is a keeper, the responses alone give the sum of the values. -/
theorem lock_needed (H keepers : Finset (Fin T)) (h : Disjoint H keepers) (mask : Fin T → Fin T → Γ) (lock y : Fin T → Γ) :
    ∑ i ∈ H, response H keepers mask (lock i) (y i) i = ∑ i ∈ H, y i := by
  simp only [response, sum_add_distrib, Proof.sum_pads, add_zero]
  rw [sum_congr rfl fun i hi => if_neg (disjoint_left.1 h hi), sum_const_zero, add_zero]

/-- **Control: single use is needed.** Two responses of one signer under one view show the difference of its values. -/
theorem single_use_needed (A keepers : Finset (Fin T)) (mask : Fin T → Fin T → Γ) (lock y y' : Γ) (i : Fin T) :
    response A keepers mask lock y i - response A keepers mask lock y' i = y - y' := by
  simp only [response]
  abel

end Pingo.Seeds.Witness
