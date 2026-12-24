import Rime.BoundSessions.Proof.HashBytes.Spec
import Rime.Model.ExpandA
/-! # Bound sessions: SHAKE128 under ExpandA

The definitions of Rime.Model.ExpandA, for key generation with locks. -/
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (Data Last calls)
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Whole
export Rime.Whole (Hash Hash.Ans stream)
end Rime.BoundSessions.Whole
namespace Rime.BoundSessions.Wide
export Rime.Wide (Ask Ask.Reply Full Patch Spot With byte expandA fill narrow ntt of read shake taken widen)
end Rime.BoundSessions.Wide
noncomputable section
namespace Rime.BoundSessions.Wide
open Classical Finset Function Shared.Games Common Rime.BoundSessions.Keygen
variable {I Q α Z : Type} {V : Z → Type} {G : Setting} {T : Signer G}

/-- The calls of the inner game other than a call for a whole matrix. -/
def Plain : Call T → Prop := fun c => ∀ rho, c ≠ .ora (.a rho)
def typed : (z : Ora T) → Prog (Spot ⊕ Ora T) (With Ora.Ans) z.Ans | .a rho => expandA shake rho | z => call (Sum.inr z)
abbrev Attacker (T : Signer G) := (Party G → Option G.W.identity.VK) → Prog (Ask (Plain (T := T))) (Ask.Reply Call.Reply) (Forgery G)
/-- The inner game with the last step l, in which honest code computes A from SHAKE128. -/
def game (l : Whole.Last T) := widen { BoundSessions.game T .weak with last := l } Plain typed
/-- The layer to the inner game with A as one random function of ρ. It answers a call of SHAKE128 by a random stream that
yields the matrix entry. -/
abbrev toMat (T : Signer G) := narrow (Party G → Option G.W.identity.VK) (Call.Reply (T := T)) (Forgery G) Plain (.ora <| .a ·) fun _ A => A

abbrev Side (T : Signer G) : Spot ⊕ Empty ⊕ Ora T ⊕ Cell G → Type := Two (fun _ => Full) (Two Nothing (Below T))
def streamed (rho₀ : Key) : (z : Dealt.Call T ⊕ Empty ⊕ Ora T ⊕ Cell G) → Prog (Dealt.Call T ⊕ Spot ⊕ Empty ⊕ Ora T ⊕ Cell G)
    (Two Dealt.Call.Reply (Side T)) (Two Dealt.Call.Reply (Two Nothing (Below T)) z)
  | .inl y => .ask (.inl y) .ret
  | .inr (.inr (.inl (.a rho))) => if rho = rho₀ then .ask (.inr (.inr (.inr (.inl (.a rho))))) .ret
      else expandA (fun p => .ask (.inr (.inl p)) fun u => .ret u.1) rho
  | .inr z => .ask (.inr (.inr z)) .ret
/-- Streams at ρ that ExpandA reads as the matrix A. -/
def patch (rho : Key) (A : Mat) : Prog (Spot ⊕ Empty ⊕ Ora T ⊕ Cell G) (Side T) Patch :=
  each 6 fun r => each 5 fun s => .ask (.inl (rho, r, s)) fun u => .ret (fill (ntt (A r s)) u.1)
/-- The layer that plays key generation around run r. It plants the given ρ and A, and answers SHAKE128 from the patch at
that ρ and from private streams elsewhere. -/
def planted (T : Signer G) (C' : PieceSet G) (ld : Party G) (r : ℕ) : Layer (Party G → Option G.W.identity.VK)
    (Ask.Reply (Call.Reply (T := T)) (ok := Plain)) (Forgery G) (Dealt.Input G) (Dealt.Call.Reply (T := T)) Dealt.Output where
  σ := (toDealt T C' ld r).σ × Patch
  Z := Spot ⊕ Empty ⊕ Ora T ⊕ Cell G
  V := Side T
  ν := laws (fun _ => unif Full) (toDealt T C' ld r).ν
  first i := ((patch i.1 i.2.1).via fun z => .ask (.inr z) .ret) >>= fun P =>
    (fun y => (y.1, y.2, P)) <$> ((toDealt T C' ld r).first i).via (streamed i.1)
  host
    | .x p, s => if p.1 = s.1.2.1.rho₀ then .ret (s.2 p.2.1 p.2.2, s) else .ask (.inr (.inl p)) fun u => .ret (u.1, s)
    | .send c _, s => (fun y => (y.1, y.2, s.2)) <$> ((toDealt T C' ld r).host c s.1).via (streamed s.1.2.1.rho₀)
  last a s := ((toDealt T C' ld r).last a s.1).via (streamed s.1.2.1.rho₀)
def stored {C' : PieceSet G} {ld : Party G} {r : ℕ} (s : (planted T C' ld r).σ) : Data G × Patch := (s.1.2.1.data, s.2)

section
variable (C : Whole.Coding T)
def Bare : Whole.Ask C → Prop := fun c => ∀ rho, c ≠ .hash (.a rho)
def bytes : (z : Whole.Hash) → Prog (Spot ⊕ Whole.Hash) (With (Whole.Hash.Ans C.L)) (z.Ans C.L)
  | .a rho => expandA shake rho | .o y => .ask (.inr (.o y)) .ret
abbrev Both := (Party G → Option G.W.identity.VK) → Prog (Ask (Bare C)) (Ask.Reply Whole.Ask.Reply) (Forgery G)
/-- The inner game on both functions. A call of SHAKE256 shows the bytes of the model's answer at that input, then
zeros. -/
def both (l : Whole.Last T) := widen (Whole.game C false l) (Bare C) (bytes C)
/-- The layer that sorts byte strings into uses of the hash and passes calls of SHAKE128 on. -/
def toWide : Layer (Party G → Option G.W.identity.VK) (Ask.Reply Whole.Ask.Reply (ok := Bare C)) (Forgery G) (Party G → Option G.W.identity.VK)
    (Ask.Reply (Call.Reply (T := T)) (ok := Plain)) (Forgery G) where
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
end Rime.BoundSessions.Wide
