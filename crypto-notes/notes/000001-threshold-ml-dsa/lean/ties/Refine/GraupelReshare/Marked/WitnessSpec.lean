import Refine.GraupelReshare.Marked.Statement
/-! # The game with the last call extends the game without it, and the call is live

No claim runs a machine from its first state up to the mark or to the signature of a key file. -/
noncomputable section
namespace Refine.GraupelReshare
open Classical Aeneas Aeneas.Std Common Common.Threshold Rust _root_.Graupel Graupel.Reshare Refine.Graupel Finset Function

/-- An adversary that never sends bytes for the last call forges as often as in Statement/Game. So the witnesses of that game carry over. -/
def ExtendsMarked : Prop := ∀ (D : Deployment) C (A : D.Attacker) W,
  D.forgeMarked C (fun v => (A v).via fun x => call (Sum.inl x)) W = D.forgeAt .opened C A W
/-- At a machine whose record fits its share, the expected tags mark the share unless they end in 16 zero bytes, and all other
bytes change nothing. -/
def TakesLast : Prop := ∀ (D : Deployment) W (g : D.Marking W) s x k, g.2 s = some x → (g.1.state s).sign.share = some k → Sizes k.group →
  k.group.handle = x.handle → k.party = x.party → x.expected.val.length = 32 * (k.group.parties.val - 1) →
  ∀ y, D.respond W (.inr (s, y)) g = pure (if y = bytes x.expected.val.val ∧ ¬ AllZero (x.expected.val.val.drop (x.expected.val.length - 16)) then
    (true, { g.1 with state := update g.1.state s { g.1.state s with sign := { (g.1.state s).sign with share := some { k with mark := true } } } }, g.2)
    else (false, g))
end Refine.GraupelReshare
