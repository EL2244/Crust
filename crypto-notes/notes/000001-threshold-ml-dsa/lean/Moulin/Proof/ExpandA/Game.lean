import Common.Hops.Statement.ExpandA
import Shared.Gauss.Lemmas.WhiteoutGDefs
import Shared.Gauss.Hints.HintRing
import Moulin.Proof.Gauss.Byte.Game
import Moulin.Proof.Gauss.Key.EndSpec
open Common.ExpandA
noncomputable section
namespace Shared.Gauss.Wide
open Classical Finset Function Common Shared.Gauss.Keygen
variable {I Q α Z : Type} {V : Z → Type} {G : Setting} {T : Signer G}

def _root_.Moulin.Proof.ExpandA.Plain : Call T → Prop := fun c => ∀ rho, c ≠ .ora (.a rho)

abbrev _root_.Moulin.Proof.ExpandA.Side (T : Signer G) : Spot ⊕ Empty ⊕ Ora T ⊕ Cell G → Type := Two (fun _ => Full) (Two Nothing (Below T))
def _root_.Moulin.Proof.ExpandA.streamed (rho₀ : Key) : (z : Dealt.Call T ⊕ Empty ⊕ Ora T ⊕ Cell G) → Prog (Dealt.Call T ⊕ Spot ⊕ Empty ⊕ Ora T ⊕ Cell G)
    (Two Dealt.Call.Reply (Moulin.Proof.ExpandA.Side T)) (Two Dealt.Call.Reply (Two Nothing (Below T)) z)
  | .inl y => .ask (.inl y) .ret
  | .inr (.inr (.inl (.a rho))) => if rho = rho₀ then .ask (.inr (.inr (.inr (.inl (.a rho))))) .ret
      else expandA (fun p => .ask (.inr (.inl p)) fun u => .ret u.1) rho
  | .inr z => .ask (.inr (.inr z)) .ret
abbrev _root_.Moulin.Proof.ExpandA.Patch := Fin 6 → Fin 5 → ExpandA.Stream
def _root_.Moulin.Proof.ExpandA.patch (rho : Key) (A : Mat) : Prog (Spot ⊕ Empty ⊕ Ora T ⊕ Cell G) (Moulin.Proof.ExpandA.Side T) Moulin.Proof.ExpandA.Patch :=
  each 6 fun r => each 5 fun s => .ask (.inl (rho, r, s)) fun u => .ret (ExpandA.fill (ntt (A r s)) u.1)
def _root_.Moulin.Proof.ExpandA.planted (T : Signer G) (C' : Part G) (ld : Seat G) (r : ℕ) : Layer (Seat G → Option G.W.L.VK)
    (ExpandA.Ask.Reply (Call.Reply (T := T)) (ok := Moulin.Proof.ExpandA.Plain)) (Forgery G) (Dealt.Input G) (Dealt.Call.Reply (T := T)) Dealt.Output where
  σ := (toDealt T C' ld r).σ × Moulin.Proof.ExpandA.Patch
  Z := Spot ⊕ Empty ⊕ Ora T ⊕ Cell G
  V := Moulin.Proof.ExpandA.Side T
  ν := laws (fun _ => unif Full) (toDealt T C' ld r).ν
  first i := ((Moulin.Proof.ExpandA.patch i.1 i.2.1).via fun z => .ask (.inr z) .ret) >>= fun P =>
    (fun y => (y.1, y.2, P)) <$> ((toDealt T C' ld r).first i).via (Moulin.Proof.ExpandA.streamed i.1)
  host
    | .x p, s => if p.1 = s.1.2.1.rho₀ then .ret (s.2 p.2.1 p.2.2, s) else .ask (.inr (.inl p)) fun u => .ret (u.1, s)
    | .send c _, s => (fun y => (y.1, y.2, s.2)) <$> ((toDealt T C' ld r).host c s.1).via (Moulin.Proof.ExpandA.streamed s.1.2.1.rho₀)
  last a s := ((toDealt T C' ld r).last a s.1).via (Moulin.Proof.ExpandA.streamed s.1.2.1.rho₀)

section
variable (C : Whole.Coding T)
def _root_.Moulin.Proof.ExpandA.Bare : Whole.Ask C → Prop := fun c => ∀ rho, c ≠ .hash (.a rho)
def _root_.Moulin.Proof.ExpandA.toWide : Layer (Seat G → Option G.W.L.VK) (ExpandA.Ask.Reply Whole.Ask.Reply (ok := Moulin.Proof.ExpandA.Bare C)) (Forgery G) (Seat G → Option G.W.L.VK)
    (ExpandA.Ask.Reply (Call.Reply (T := T)) (ok := Moulin.Proof.ExpandA.Plain)) (Forgery G) where
  σ := Unit
  Z := Empty
  V := Nothing
  ν e := e.elim
  first vk := pure (vk, ())
  host
    | .x p, s => .ask (.inl (.x p)) fun a => .ret (a, s)
    | .send (.hash (.o y)) _, s => .ask (.inl (.send (.ora (C.sort y)) fun _ e => by
        unfold Whole.Coding.sort at e; split_ifs at e with h _
        · have := h.choose_spec.1; injection e with e; rw [e] at this; exact this
        all_goals cases e)) fun a => .ret (C.fill _ a 0, s)
    | .send (.hash (.a rho)) h, _ => (h rho rfl).elim
    | .send (.send x h) _, s => .ask (.inl (.send x fun _ e => by subst e; exact h)) fun a => .ret (a, s)
  last f _ := pure f
end
end Shared.Gauss.Wide
