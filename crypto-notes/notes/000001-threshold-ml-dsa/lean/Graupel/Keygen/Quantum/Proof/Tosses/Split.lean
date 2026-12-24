import Graupel.Keygen.Quantum.Proof.Tosses.Look
import Graupel.Keygen.Quantum.Proof.Factors
/-! # The pad becomes a function of the first part -/
noncomputable section
namespace MoulinUnaided.EngineWire.Tosses.Lifted.Halves
open Common Common.Hop Classical Function
variable {P : Plan} (Φ : Strings P)

abbrev Boxed (P : Plan) : Pt P → Type := fun x => P.Fp × (fun _ : Lab P => P.W) x.1
/-- The value under the written points comes from the box. -/
def boxed : Ops Φ (Two (Boxed P) (Strs Φ)) where
  base p := .ask (.inl p) .ret
  cell x := .ask (.inr x) .ret
  first _ := sample (unif _)
  opens _ _ _ _ _ := .draw (unif P.Rnd) fun r => .draw (unif P.W) fun y => .ret (r, y)
abbrev halves (P : Plan) (b : Bool) := factoring P.Fp (fun _ : Lab P => P.W) (Prod.fst : Pt P → Lab P) b
instance countable_factored : (z : Spot P ⊕ Fac P) → Countable (Two (Strs Φ) (Fac.Ans P) z) | .inl _ | .inr (.inl _) | .inr (.inr _) => inferInstance
variable (A : Player P)
theorem drawn_le : plain (basicLaw Φ) (drawn Φ) True A ≤ (halves P false).chance ((layer (fun _ => unif _) (boxed Φ) True).run fun _ => A) := by
  refine (plain_served ..).trans_le (le_of_le_of_eq ?_ (box_served ..).symm)
  refine served_le (basicLaw Φ) (fun _ _ _ _ => True) (fun g => ?_) fun _ => trivial
  refine follows_drawn (B := fun p => g (.inr p)) (C := fun x => g (.inl x)) ?_ ?_ ?_ ?_ (fun _ => rfl) (fun _ => rfl)
    (fun _ _ _ _ _ => rfl) fun _ _ _ _ _ => rfl
  all_goals exact fun _ => PMF.pure_bind ..
theorem le_factored : (halves P true).chance ((layer (fun _ => unif _) (boxed Φ) True).run fun _ => A) ≤
    plain (factoredLaw Φ) (factored Φ) True A := by
  refine (box_served ..).trans_le (le_of_le_of_eq ?_ (plain_served ..).symm)
  refine le_of_eq_of_le (congrArg (served · _ () (boxed Φ) True A) (?_ : _ = factoredLaw Φ)) ?_
  · exact funext fun | .inl _ | .inr (.inl _) | .inr (.inr _) => rfl
  refine served_le (factoredLaw Φ) (fun _ _ _ _ => True) (fun g => ?_) fun _ => trivial
  refine follows_drawn (B := fun p => (g (.inr (.inl p)), g (.inr (.inr (p.1, g (.inr (.inl p))))))) (C := fun x => g (.inl x))
    ?_ ?_ ?_ ?_ (fun _ => rfl) (fun _ => rfl) (fun _ _ _ _ _ => rfl) fun _ _ _ _ _ => rfl
  · exact fun _ => PMF.pure_bind ..
  · exact fun _ => PMF.pure_bind ..
  · exact fun _ => (PMF.pure_bind ..).trans (PMF.pure_bind ..)
  · exact fun _ => PMF.pure_bind ..
theorem _root_.MoulinUnaided.EngineWire.Tosses.Lifted.splits : Splits := fun P Φ A q d h n u few => by
  have := Graupel.Keygen.Quantum.factors (Pt P) (Lab P) P.Fp (fun _ => P.W) Prod.fst _ _ _ _ (Fintype.card P.Fp) false Fintype.card_pos le_rfl
    (acts_run (strict := True) (o' := fun _ => true) (fun _ => unif _) (boxed Φ) u few (fun _ => ⟨rfl, fun r => ⟨r, rfl⟩⟩)
      (fun _ => ⟨two_pos, fun _ => trivial⟩) (fun _ _ _ => trivial) fun _ _ _ _ _ _ _ _ _ => trivial)
  exact (Real.sqrt_le_sqrt (drawn_le Φ A)).trans (chains.2.2.1 _ _ _ _ _ _ _ (add_le_add_left (le_factored Φ A) _) le_rfl this)
end MoulinUnaided.EngineWire.Tosses.Lifted.Halves
