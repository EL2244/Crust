import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Signer.U.Plan
open Common Common.Hop Shared.Gauss
noncomputable section
namespace Moulin.Proof.Firm
namespace EndKeys
open Classical Finset Function Shared.Games Common Moulin.Proof.Box Moulin.Proof.Chain
open Common (Game)
variable {β : Type} (C : Caps)

def host : (x : Chain.Ask) → State × Picks → Common.P (x.Reply × State × Picks) := listing (reply (early C)) noted
def run (last : Claim → State × Picks → Common.P β) (p : Prog Chain.Ask Chain.Ask.Reply Claim) (s : State × Picks) : Common.P β :=
  p.serve (host C) s >>= fun r => last r.1 r.2
theorem plain_eq (k last B) : (plain C k last).chance B = (((unif Mat).bind fun A => (k A).bind fun t =>
    lazy (fun _ => unif Out) (run C last (B A) (.start A t, [])) fun _ => none) true).toReal := by
  rw [plain, chance_on]; rfl
theorem toKey_law (B : Inner) (i : Mat × Vec 6 Fq) : fixed (fun _ => ()) ((toKey C).run B i) =
    lazy (fun _ => unif Out) (run C judged (B i.1) (.start i.1 i.2, [])) fun _ => none := by
  rw [Layer.run, fixed_aside]
  refine congrArg (lazy _ · _) ?_
  change raise ((B i.1).serve (toKey C).host (.start i.1 i.2, []) >>= fun r => (toKey C).last r.1 r.2) = _
  refine (raise_bind ..).trans (congrArg₂ _ ((raise_serve ..).trans ?_) (funext fun r => raise_lower _))
  exact congrArg (Prog.serve · _ _) (funext fun x => funext fun s => raise_lower _)
end EndKeys
open Moulin.Proof.Firm.EndKeys in
theorem keys : Keys := fun C B => by
  rw [Chain.mlwe, Core.odds_real, Core.odds_unif, EndKeys.plain_eq, EndKeys.plain_eq]
  simp only [toKey_law]
  exact Core.le_add_abs _ _
end Moulin.Proof.Firm
