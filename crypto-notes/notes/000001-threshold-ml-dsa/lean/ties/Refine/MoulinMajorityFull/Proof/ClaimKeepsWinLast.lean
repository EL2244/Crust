import Refine.MoulinMajorityFull.Proof.ClaimKeepsLast
open Moulin.Proof.Box MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {G : Setup} {α β : Type}

abbrev gOn (k : Kit G) (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (X : Tables) : (z : (onBytes k last).Z) → (onBytes k last).V z :=
  both (both (fun e => Empty.elim e) (both (fun e => Empty.elim e) fun z => X.ora z)) (both (fun f => X.fn f) fun e => Empty.elim e)

theorem onBytes_last (k : Kit G) (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (X : Tables) (told : LayerOutput G β)
    (os : (onBytes k last).σ) :
    fixed (ans1 (gOn k last X)) ((onBytes k last).last told os) = fixed (fun z => X.ora z) (last told os.1.2.2.2) := by
  rw [show (onBytes k last).last told os = (onBytes k last).last told (os.1, os.2) from rfl]
  erw [fixed_comp_last (above k last) ((safe k true).comp (kemGame k))]
  erw [distWith_above]
  rw [PMF.map, PMF.bind_bind]
  simp only [Function.comp, PMF.pure_bind]
  exact PMF.bind_pure _

theorem won_gate (k : Kit G) (N : ℕ) (fin : α → St G → Dn G β) (out : β → D G (Bool × Win))
    (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (X : Tables) (a : α) (t : Beside k N fin out last)
    (v : β) (hfin : fin a t.1 = pure v) :
    (fedQ k N fin out last).won X a t ↔
      ((lawWith (innerDist (onBytes k last) (fun e => Empty.elim e) (gOn k last X)) ((approvalLayer k out).last v t.2.1) t.2.2).bind
        fun r => fixed (fun z => X.ora z) (last r.1 r.2.1.2.2.2)) true = 1 := by
  rw [won_eq, hfin]
  show ((PMF.pure (v, t.2)).bind _) true = 1 ↔ _
  rw [PMF.pure_bind]
  rw [show ((approvalLayer k out).comp (onBytes k last)).last (v, t.2).1 (v, t.2).2 =
    ((approvalLayer k out).comp (onBytes k last)).last v (t.2.1, t.2.2) from rfl]
  erw [fixed_comp_last (approvalLayer k out) (onBytes k last) (fun e => e.elim)]
  refine Iff.of_eq (congrArg (fun p : PMF Bool => p true = 1) (congrArg _ (funext fun r => ?_)))
  exact onBytes_last k last X r.1 r.2
end Refine.MoulinMajorityFull
