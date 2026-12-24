import Refine.MoulinMajorityFull.Proof.ClaimKeepsOraCall
open MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common Moulin.Proof
variable {G : Setup} {α β : Type}

theorem plain_ptCall (f : Fun) : Law.Plain (fun _ => true) (ptCall f) 2 := by
  cases f with
  | hash y => exact ⟨rfl, by omega, fun _ => trivial⟩
  | prf key l y => exact ⟨rfl, by omega, fun _ => trivial⟩
  | g s y =>
    refine ⟨rfl, by omega, fun z => ?_⟩
    show Law.Plain _ (dite _ _ _) 1
    split
    · exact ⟨rfl, by omega, fun _ => trivial⟩
    · trivial
theorem counted_ora (k : Kit G) (N : ℕ) (fin : α → St G → Dn G β) (out : β → D G (Bool × Win))
    (last : LayerOutput G β → State G → Box.X Bool) (x : Move G) (t : (besideProg k (relayPlain k N fin) out last).σ)
    (hx : x.isOra = true) : ∃ f : Prog Point Point.Ans x.Reply, Law.Plain (fun _ => true) f 2 ∧
      ∀ u, (besideProg k (relayPlain k N fin) out last).step x u t = (·, t) <$> f := by
  cases x with
  | ora z => exact ⟨Prog.ask (Sum.inl z) Prog.ret, ⟨rfl, by omega, fun _ => trivial⟩, fun u => besideProg_ora k N fin out last z u t⟩
  | fn f => exact ⟨ptCall f, plain_ptCall f, fun u => besideProg_fn k N fin out last f u t⟩
  | _ => simp [Move.isOra] at hx
end Refine.MoulinMajorityFull
