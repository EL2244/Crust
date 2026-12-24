import Refine.MoulinMajorityFull.Proof.ClaimFed
import Refine.MoulinMajorityFull.Proof.ClaimFedRun
/-! # The game beside the code, with the source fed at the safe

A call of the code gets three values of 64 fresh bytes, and the game beside it must take the same values where its
safe draws them. A test on types cannot tell such a draw from the coins of ML-KEM in the whole game, since a pair of
coins has as many values as 64 bytes. So the values are fed inside the safe alone, whose draws are all uniform values
of 64 bytes. -/
open Moulin.Proof.Box MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common
open Common (Layer Nothing Game)
variable {G : Setup} {Q T α β : Type} {R : Q → Type}

/-- The program in which each uniform draw of type T takes the next value of the list, and is drawn as before once the
list is empty. The result comes with the values that are left. -/
def popFeed (T : Type) [Fintype T] [Nonempty T] : Prog Q R α → List T → Prog Q R (α × List T)
  | .ret a, l => .ret (a, l)
  | .ask x k, l => .ask x fun r => popFeed T (k r) l
  | .draw (β := γ) p k, l => if h : ∃ _ : γ = T, HEq p (PMF.uniformOfFintype T) then (match l with
      | x :: l' => popFeed T (k (cast h.choose.symm x)) l'
      | [] => .draw p fun b => popFeed T (k b) [])
    else .draw p fun b => popFeed T (k b) l

/-- The safe of the protocol, whose draws of 64 bytes take the values of a list in its state. -/
def safeFed (k : Kit G) : Layer (Party G → Bytes) (SecretCall.Reply (G := G)) Bool (Party G → Bytes) (KemCall.Reply (G := G)) Bool where
  σ := Safe G × List Sixty
  Z := Fun
  V := Fun.Ans
  ν := Fun.law
  first pk := pure (pk, ({ pk := pk }, []))
  host x s := (fun r => (r.1.1, r.1.2, r.2)) <$> popFeed Sixty (s.1.answer k true x) s.2
  last b _ := pure b
/-- The game on bytes with that safe. -/
def onBytesFed (k : Kit G) (last : LayerOutput G β → State G → X Bool) :
    Game (Party G → Bytes) (ByteMove.Reply (G := G)) (LayerOutput G β) :=
  (above k last).comp ((safeFed k).comp (kemGame k))
/-- The game beside the code with that safe. -/
def besideOn (k : Kit G) (L : PlainRelay G α β) (out : β → D G (Bool × Win)) (last : LayerOutput G β → State G → X Bool) :
    Game (Party G → Bytes) (Move.Reply (G := G)) α :=
  L.layer.comp ((approvalLayer k out).comp (onBytesFed k last))

variable (k : Kit G) (L : PlainRelay G α β) (out : β → D G (Bool × Win)) (last : LayerOutput G β → State G → X Bool)
/-- A state of the game beside the code, with the list l put into its safe. -/
def feedIn (t : (beside k L out last).σ) (l : List Sixty) : (besideOn k L out last).σ :=
  (t.1, t.2.1, t.2.2.1, (t.2.2.2.1, l), t.2.2.2.2)
/-- The state with that list taken out. -/
def feedOut (t : (besideOn k L out last).σ) : (beside k L out last).σ :=
  (t.1, t.2.1, t.2.2.1, t.2.2.2.1.1, t.2.2.2.2)

theorem fedDist_nil_draw {Z : Type} {V : Z → Type} (ans : (z : Z) → V z) {γ : Type} (p : PMF γ) (f : γ → Prog Z V α) :
    fedDist T ans (.draw p f) [] = p.bind fun b => fedDist T ans (f b) [] := by
  conv_lhs => unfold fedDist
  split_ifs <;> rfl
end Refine.MoulinMajorityFull
