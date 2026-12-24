import Signer.JoinKey
/-! The chain, for binaries that carry out a program that refines the specification. -/
namespace MlDsa.Signer
open Skel Skel.Q Classical Join

namespace Join
theorem through_budget {X α : Type} (f : Unit → Cmd × X → Ans → Ans × Unit) {c : Cmd → Nat} {n : Nat} {A : Prog (Cmd × X) Ans α}
    (h : A.Budget (fun x => c x.1) n) : (Processor.through f () A).Budget c n :=
  Orc.budget_map (Prog.Budget.via (c' := c) (impl := fun w (q : Cmd × X) => .ask q.1 fun a => .ret (f w q a))
    (fun _ _ => ⟨Nat.le_refl _, fun _ => trivial⟩) h _) _
theorem sup_le {X α : Type} {G : Reg XQ Problems.Y} {A : QP G (Cmd × X) Ans α} {q : Nat} (h : A.Budget (·.1.isXof) 1 q) :
    A.Budget (fun _ => 0) 1 q := Quant.budget_le (fun _ => Nat.zero_le _) (Nat.le_refl 1) h
end Join

variable {code : Entry → Lang.Proc} (F : Fine code)
include F
variable {ι : Type} {B : ι → Processor.Binary Entry} {tr : ι → Processor.Trs Entry} (hB : ∀ i, Processor.Ends.Implements (B i) code (tr i))
  {X : Processor.Callee ι Entry} (hX : Processor.Plays B code X)
include hB hX
theorem machine_of : Secure X (unfit B code) (reduceM code tr) := fun s A q k n h0 hq hk hn =>
  have p := prog_le (fine_opened F) s _ (through_budget (toMachine tr) hq) (through_budget _ hk) (through_budget _ hn)
  ⟨Rat.le_trans (to_program F hB hX _ A h0) p.1, p.2⟩
theorem machineQ_of : SecureQ X (unfit B code) (reduceMQ code tr) := fun s G A x q k n e he hP h0 hq hk hn => by
  have p := prog_leQ (fine_opened F) s (through_bud (toMachine tr) hP hq (sup_le hq) hk hn) he
  refine ⟨Rat.le_trans (to_program F hB hX _ _ (den_budget _ (fun P => ?_) h0)) ?_, p.2⟩
  · exact Cover.budget_mapQ (c := fun c => unfit B code x c) (e := (·, x)) (c' := fun c => unfit B code c.2 c.1) (fun _ => Nat.le_refl _)
      (Join.lift_free (fun _ => rfl) P)
  · rw [through_den _ x fun _ _ => rfl]; exact p.1
end MlDsa.Signer
