import SeedEngine.Setup.Proof.Calls
import SeedEngine.Setup.Statement.Stored
/-! The calls of the solvers for dealt keys. -/
noncomputable section
namespace SeedEngine.Setup.Proof
open Finset Function Classical Common Setting

theorem dealt_calls {P : Setting} {B α D : Type} {RB : B → Type} (opens) (S : P.Simulator B RB) (seen : P.Dg × Sym2 P.H → D)
    (A : Prog (B ⊕ P.Look) (Two RB Look.Ans) α) (q : ℕ)
    (h : A.Calls (fun | .inr (.read ..) => true | _ => false) q) : (dealt opens S seen A).Calls (fun _ => true) q := by
  refine Prog.Calls.sample_bind fun s => Prog.Calls.map ?_
  have a := Prog.Calls.serve (o' := fun | .inl (.look (.read ..)) => true | _ => false) (h := front opens S) (k := 1)
    (fun x s => by
      rcases x with c | _ | _
      · have v := Prog.Calls.via (o' := fun c : P.Both => match c with | .inl (.look (.read ..)) => true | _ => false)
          (g := fun a : P.Adv => (.ask (.inr a) .ret : Prog P.Both Both.Ans Unit)) (k := 0)
          (fun x => Proof.calls_ask _ le_rfl) (Prog.Calls.none (S.act c s) 0)
        simp only [front]
        split
        · exact ⟨le_rfl, fun _ => v⟩
        · exact v
      · exact Proof.calls_ask _ le_rfl
      · exact Proof.calls_ask _ le_rfl) h s
  have b := Prog.Calls.serve (o' := Sum.isRight) (h := step) (k := 1)
    (fun x s => by
      rcases x with (_ | _ | _) | _ | _
      · trivial
      · simp only [step]; split
        · exact Proof.calls_ask _ le_rfl
        · trivial
      · simp only [step]; split
        · split_ifs
          · trivial
          · exact Proof.calls_ask _ le_rfl
          · trivial
        · trivial
      · trivial
      · trivial) a ⟨fun _ => none, fun _ => none, fun _ => False, fun _ => none⟩
  have c := Prog.Calls.serve (o' := fun _ => true) (h := dealing seen) (k := 1)
    (fun x t => by
      rcases x with n | z
      · exact Proof.calls_fetch (fun _ : P.Dg => unif (P.S → P.K)) n t _
      · exact Proof.calls_ask _ le_rfl) b fun _ => none
  simpa using c

theorem dealerCalls : DealerCalls := fun P D seen F B RB opens S A n q h => by
  have b := Prog.Calls.serve (o' := Sum.isRight) (h := around F n) (k := 1) (fun y s => ?_) (dealt_calls opens S seen A q h)
    ([], fun _ => none, fun _ => none)
  · simpa [solver] using b.map (f := Prod.fst)
  · exact .ite (calls_fetch ..).map (.ite (calls_ask _ le_rfl) (calls_fetch ..).map)

end SeedEngine.Setup.Proof
