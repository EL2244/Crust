import Rime.Estimates.Proof.ExpandA.Game
import Rime.Estimates.Repair.Proof.HashBytes.Game
import Rime.Estimates.Repair.Proof.Statement.Terms
/-! # Suites 7 and 11: the inner game with SHAKE128 under ExpandA -/
open Rime.Estimates.Repair.Bound
noncomputable section
namespace Rime.Estimates.Repair.Wide
open Rime.Estimates.Wide
variable [Caps]
open Classical Finset Function Shared.Games Common Rime.Estimates.Repair.Keygen
variable {I Q α Z : Type} {V : Z → Type} {G : Setting} {T : Signer G}

export Rime.Estimates.Wide (Stream Poly Spot byte triple taken rej brv zeta ntt intt expandA Full)
instance : Nonempty Full := ⟨⟨0, by decide +kernel⟩⟩
export Rime.Estimates.Wide (fill rej_form brv_form ntt_form intt_form rej_fun brv_fun ntt_fun intt_fun)

export Rime.Estimates.Wide (Ask Ask.Reply Ask.isOra With shake widen)
/-- The calls of the inner game other than a call of ExpandA as one function. -/
def Plain : Call T → Prop := fun c => ∀ rho, c ≠ .ora (.a rho)
/-- How that game reads its oracles: ExpandA is computed from SHAKE128. -/
def typed : (z : Ora T) → Prog (Spot ⊕ Ora T) (With Ora.Ans) z.Ans | .a rho => expandA shake rho | z => call (Sum.inr z)
/-- An adversary that calls SHAKE128 and the typed inputs of the inner game. -/
abbrev Attacker (T : Signer G) := (Party G → Option G.W.identity.VK) → Prog (Ask (Plain (T := T))) (Ask.Reply Call.Reply) (Forgery G)
/-- The inner game with SHAKE128 beside typed oracles, with the last step l. -/
def game (l : Whole.Last T) := widen { Repair.game T .weak with last := l } Plain typed
export Rime.Estimates.Wide (narrow)
/-- The layer narrow into the inner game on typed inputs. -/
abbrev toMat (T : Signer G) := narrow (Party G → Option G.W.identity.VK) (Call.Reply (T := T)) (Forgery G) Plain (.ora <| .a ·) fun _ A => A

export Rime.Estimates.Wide (Homes)
/-- A route, with the cells of its last layer that hold a matrix. -/
structure Route extends Bound.Route where
  homes : ∀ {G} (T : Signer G) C' ld r, Homes (S.toDealt T C' ld r).V
/-- The route tested. -/
def tested : Route := ⟨Bound.tested, fun _ _ _ _ => fun | .inr (.inr (.inl (.a rho))) => some (rho, id) | _ => none⟩
export Rime.Estimates.Wide (Side streamed Patch patch)
variable (p : Route)
/-- The layer toDealt for run r, for an adversary that calls SHAKE128. Its first step makes the streams for the given ρ₀
and A₀ and keeps them. It answers a call of SHAKE128 from these streams at ρ₀, and by one private stream elsewhere. -/
def planted (T : Signer G) (C' : PieceSet G) (ld : Party G) (r : ℕ) : Layer (Party G → Option G.W.identity.VK)
    (Ask.Reply (Call.Reply (T := T)) (ok := Plain)) (Forgery G) (Dealt.Input G) (Dealt.Call.Reply (T := T)) Dealt.Output :=
  let D := p.S.toDealt T C' ld r; let c := p.homes T C' ld r
  { σ := D.σ × Key × Patch
    Z := Spot ⊕ D.Z
    V := Side D.V
    ν := laws (fun _ => unif Full) D.ν
    first i := patch i.1 i.2.1 >>= fun P => (fun y => (y.1, y.2, i.1, P)) <$> (D.first i).via (streamed c i.1)
    host
      | .x a, s => if a.1 = s.2.1 then .ret (s.2.2 a.2.1 a.2.2, s) else .ask (.inr (.inl a)) fun u => .ret (u.1, s)
      | .send x _, s => (fun y => (y.1, y.2, s.2)) <$> (D.host x s.1).via (streamed c s.2.1)
    last a s := (D.last a s.1).via (streamed c s.2.1) }
/-- What an oracle call reads of the state of planted: the data of toDealt and the 30 streams. -/
def stored {C' : PieceSet G} {ld : Party G} {r : ℕ} (s : (planted p T C' ld r).σ) : p.Data G × Key × Patch :=
  (p.data T C' ld s.1.2.2, s.2)

section
variable (C : Whole.Coding T)
/-- The calls of the game on bytes other than a call of ExpandA as one function. -/
def Bare : Whole.Ask C → Prop := fun c => ∀ rho, c ≠ .hash (.a rho)
/-- How the game on bytes reads its oracles here: ExpandA is computed from SHAKE128, and SHAKE256 is called as it is. -/
def bytes : (z : Whole.Hash) → Prog (Spot ⊕ Whole.Hash) (With (Whole.Hash.Ans C.L)) (z.Ans C.L)
  | .a rho => expandA shake rho | .o y => .ask (.inr (.o y)) .ret
/-- An adversary that calls SHAKE256 and SHAKE128 on bytes and makes moves of the inner game. -/
abbrev Both := (Party G → Option G.W.identity.VK) → Prog (Ask (Bare C)) (Ask.Reply Whole.Ask.Reply) (Forgery G)
/-- The inner game on both hashes, with the last step l. -/
def both (l : Whole.Last T) := widen (Whole.game C false l) (Bare C) (bytes C)
/-- The layer from strings to typed inputs. It asks the typed input that a string stands for and writes the answer as
bytes, then zeros. It forwards moves and calls of SHAKE128. -/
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
end Rime.Estimates.Repair.Wide
