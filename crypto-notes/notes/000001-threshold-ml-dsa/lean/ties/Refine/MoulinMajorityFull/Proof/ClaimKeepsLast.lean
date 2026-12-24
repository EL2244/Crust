import Refine.MoulinMajorityFull.Proof.ClaimKeeps
open Moulin.Proof.Box MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
variable {I Q α I' Q' α' β γ : Type} {R : Q → Type} {R' : Q' → Type}

theorem fixed_comp_last (U : Layer I R α I' R' α') (M : Game I' R' α') (gU : (z : U.Z) → U.V z)
    (g : (z : M.Z) → M.V z) (a : α) (sU : U.σ) (sM : M.σ) :
    fixed (ans1 (both gU g)) ((U.comp M).last a (sU, sM)) =
      (lawWith (innerDist M gU g) (U.last a sU) sM).bind fun r => fixed (ans1 g) (M.last r.1 r.2) := by
  show fixed _ ((Prog.serve (M.inner U.V) (U.last a sU) sM).bind fun r => right (M.last r.1 r.2)) = _
  rw [fixed_bind', fixed_serve]
  congr 1
  · congr 1
    funext y t
    rcases y with y | z
    · exact fixed_right gU g (M.host y t)
    · rfl
  · funext r; exact fixed_right gU g (M.last r.1 r.2)

variable {G : Setup} {α β : Type}
theorem won_eq (k : Kit G) (N : ℕ) (fin : α → St G → Dn G β) (out : β → D G (Bool × Win))
    (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (X : Tables) (a : α) (t : Beside k N fin out last) :
    (fedQ k N fin out last).won X a t ↔
      ((lawWith (innerDist ((approvalLayer k out).comp (onBytes k last)) (fun e => e.elim)
          (both (fun e => e.elim) (both (both (fun e => e.elim) (both (fun e => e.elim) fun z => X.ora z))
            (both (fun f => X.fn f) (fun e => e.elim))))) (fin a t.1) t.2).bind fun r =>
        fixed (ans1 (both (fun e => e.elim) (both (both (fun e => e.elim) (both (fun e => e.elim) fun z => X.ora z))
            (both (fun f => X.fn f) (fun e => e.elim)))))
          (((approvalLayer k out).comp (onBytes k last)).last r.1 r.2)) true = 1 := by
  show fixed (tabOf k (relayPlain k N fin) out last X) (Hop.raise ((beside k (relayPlain k N fin) out last).last a t)) true = 1 ↔ _
  rw [fixed_raise, tabOf_gB]
  exact Iff.of_eq (congrArg (fun p : PMF Bool => p true = 1)
    (fixed_comp_last (relayPlain k N fin).layer ((approvalLayer k out).comp (onBytes k last)) _ _ a t.1 t.2))

section
variable {G : Setup} {α β : Type}
theorem distWith_above (k : Kit G) (last : LayerOutput G β → State G → Moulin.Proof.Box.X Bool) (X : Tables) (told : LayerOutput G β)
    (sa : (above k last).σ) (sb : ((safe k true).comp (kemGame k)).σ) :
    lawWith (innerDist ((safe k true).comp (kemGame k)) (both (fun e => Empty.elim e) (both (fun e => Empty.elim e) fun z => X.ora z))
        (both (fun f => X.fn f) fun e => Empty.elim e)) ((above k last).last told sa) sb =
      (fixed (fun y => X.ora y) (last told sa.2.2.2)).map (·, sb) := by
  show lawWith _ (right (right ((last told sa.2.2.2).via fun y => .ask (.inr y) .ret))) sb = _
  generalize last told sa.2.2.2 = q
  induction q with
  | ret a => simp [Prog.via, right, lawWith, fixed, PMF.pure_map]
  | draw p k ih => simp only [Prog.via, right, lawWith, fixed, ih, PMF.map_bind]
  | ask z k ih =>
    show (PMF.pure (X.ora z, sb)).bind (fun r => lawWith _ (right (right ((k r.1).via _))) r.2) = _
    rw [PMF.pure_bind]; exact ih (X.ora z)

end
end Refine.MoulinMajorityFull
