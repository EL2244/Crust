import Aggregate.Proof.Quantum
/-! # The premises on quantum provers can be met, and can fail -/
noncomputable section
namespace Aggregate.Quantum.Witness
open Classical Common _root_.Quantum
variable {Stmt Wit : Type}

/-- A proof system with a one-bit hash that the verifier never calls. The proof is taken as the witness. -/
abbrev bare (rel : Stmt → Wit → Prop) (accept : Stmt → Wit → Prop) : ProofSystem Stmt :=
  { In := Unit, Out := ZMod 2, Wit := Wit, Pf := Wit, rel := rel, verify := fun x π => .ret (accept x π)
    extract := fun _ _ π => π }

/-- The prover that makes one query in superposition and then submits `y`. -/
def once (y : Stmt × Wit) : Program Unit (ZMod 2) Unit 1 Empty (fun _ => Unit) (Stmt × Wit) :=
  .layer Finset.univ query (.ret y)

/-- A proof that carries its witness has no extraction error. A prover with one query meets the counts. A verifier
that accepts all proofs of a false statement has error 1. -/
def Premises : Prop :=
  (∀ (Stmt Wit : Type) (rel : Stmt → Wit → Prop), QExtracts (bare rel rel) (fun _ _ _ π => π) fun _ _ _ => 0) ∧
  (∀ (Stmt Wit : Type) (y : Stmt × Wit), Counts (once y) 1 1 0) ∧
  ∀ ext ε, QExtracts (bare (fun (_ _ : Unit) => False) fun _ _ => True) ext ε → 1 ≤ ε 1 1 0

theorem leaves_ret {C V W α β : Type} {K : ℕ} [Fintype C] [Fintype V] [Nonempty V] [AddCommGroup V] [Fintype W]
    (g : α → β) (t : Program C V W K Empty (fun _ => Unit) α) : ∀ Ψ R,
    Leaves (fun x => x.1.2 = g x.1.1) (recorded (andThen (fun a => .ret (g a)) t) Ψ R) := by
  induction t with
  | ret a => exact fun _ _ _ => rfl
  | draw μ k ih => exact fun Ψ R b => ih b Ψ R
  | ask x k ih =>
    intro Ψ R
    rcases x with x | c
    · exact x.elim
    simp only [andThen, recorded]
    cases R c with
    | some v => exact ih v Ψ R
    | none => exact fun v => ih v _ _
  | act m op k ih => exact fun Ψ R o => ih o _ R
  | layer l f k ih => exact fun Ψ R => ih _ R

theorem premises : Premises := by
  have h2 (Stmt Wit : Type) (y : Stmt × Wit) : Counts (once y) 1 1 0 :=
    ⟨⟨fun _ => rfl, trivial⟩, fun _ => trivial, by simp, le_rfl, trivial⟩
  refine ⟨fun Stmt Wit rel W _ K P ψ q d n _ _ => ?_, h2, fun ext ε h => ?_⟩
  · rw [chance_eq]
    refine ENNReal.toReal_le_of_le_ofReal le_rfl ?_
    simp only [bind_eq, wp_bind, pure_eq, wp_ret, ENNReal.ofReal_zero]
    exact (wp_leaves (leaves_ret (fun y : Stmt × Wit => rel y.1 y.2) P _ _) fun x hx =>
      (ind_false fun h => h.2 (hx ▸ h.1)).le).trans (wp_const _ 0).le
  · refine le_trans ?_ (h Unit 1 (once ((), ())) (Pi.single 0 1) 1 1 0 (h2 _ _ _) ?_)
    · rw [chance_eq, ← ENNReal.toReal_one]
      refine ENNReal.toReal_mono (wp_ind_ne_top _) ?_
      simp only [bind_eq, wp_bind, pure_eq, wp_ret]
      exact (wp_const _ 1).ge.trans (wp_leaves (leaves_ret (fun _ => True) (once ((), ())) _ _) fun x hx =>
        (ind_true ⟨of_eq_true hx, id⟩).ge)
    · rw [mass, Finset.sum_eq_single 0 (fun z _ hz => by simp [hz]) (by simp)]
      simp

end Aggregate.Quantum.Witness
