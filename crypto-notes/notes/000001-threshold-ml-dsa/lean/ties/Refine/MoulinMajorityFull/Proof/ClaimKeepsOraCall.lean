import Refine.MoulinMajorityFull.Proof.ClaimKeepsOraStep
import Moulin.Proof.Chain.GateInst
open Moulin.Engine MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common Moulin.Proof
variable {G : Setup} {α β : Type}

def ptCall : (f : Fun) → Prog Point Point.Ans f.Ans
  | .g s y => Prog.ask (Sum.inr (.g s y)) fun z =>
    if h : s = label "tie" ∧ ∃ x : Dig × Omega × Fin 21, y = encode [List.ofFn x.1, MoulinMajority.pack [(false, 12)] (ofP (nth x.2.1)), le 2 x.2.2] then
      let x := h.2.choose; Prog.ask (Sum.inl (.tie x.1 x.2.1)) fun g => Prog.ret fun n => if n.val < 1280 then nth (g x.2.2) n else z n
    else Prog.ret z
  | f => Prog.ask (Sum.inr f) Prog.ret
def cleanH (fb : (y : Vault G) → Prog Point Point.Ans (Vault.Reply y)) : (y : Vault G) → Prog Point Point.Ans (Vault.Reply y)
  | .ora z => Prog.ask (Sum.inl z) Prog.ret
  | .sec (.ask f) _ => Prog.ask (Sum.inr f) Prog.ret
  | y => fb y
theorem via_clean (fb : (y : Vault G) → Prog Point Point.Ans (Vault.Reply y)) (f : Fun) :
    (callFun (G := G) f).via (cleanH fb) = ptCall f := by
  cases f with
  | hash y => rfl
  | prf key l y => rfl
  | g s y =>
    refine congrArg (Prog.ask (Sum.inr (Fun.g s y))) (funext fun z => ?_)
    dsimp only
    split <;> rfl
theorem via_clean' (H : (y : Vault G) → Prog Point Point.Ans (Vault.Reply y))
    (hora : ∀ z, H (.ora z) = Prog.ask (Sum.inl z) Prog.ret) (hsec : ∀ f hf, H (.sec (.ask f) hf) = Prog.ask (Sum.inr f) Prog.ret)
    (f : Fun) : (callFun (G := G) f).via H = ptCall f := by
  refine (via_congr H (cleanH H) _ (callFun_asks0 f) fun y hy => ?_).trans (via_clean H f)
  rcases hy with ⟨z, rfl⟩ | ⟨f', hf, rfl⟩
  · exact hora z
  · exact hsec f' hf
theorem besideProg_fn (k : Kit G) (N : ℕ) (fin : α → St G → Dn G β) (out : β → D G (Bool × Win))
    (last : LayerOutput G β → State G → Box.X Bool) (f : Fun) (u : Fin 3 → Sixty)
    (t : (beside k (relayPlain k N fin) out last).σ) :
    (besideProg k (relayPlain k N fin) out last).step (.fn f) u t = (fun v => (v, t)) <$> ptCall f := by
  rw [besideProg_fn_raw]
  congr 1
  simp only [fnProg, right_eq_via, Hop.raise, via_via]
  repeat erw [via_via]
  refine via_clean' _ ?_ ?_ f
  · intro z; rfl
  · intro f hf; rfl
end Refine.MoulinMajorityFull
