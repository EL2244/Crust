import Common.Hops.Statement.Solver
import Rime.Estimates.Proof.MsisSpec
import Rime.Estimates.Repair.Proof.Dealt
noncomputable section
namespace Rime.Estimates.Repair.Sess
open Rime.Estimates.Sess
open Classical Finset Function Shared.Games Common
variable {Q Z : Type} {R : Q → Type}
/-- The solver of MSIS, for any signing form. It plays the game after key generation on the problem's matrix, with the
hidden piece drawn as in that game. It passes calls of FIPS 204's hash on, keeps the other oracles as its own, and
returns the difference x of the two values of z with u = -A x. -/
def toMsis {G : Setting} (T : Signer G) (C' : PieceSet G) :
    Layer (Dealt.Input G) (Dealt.Call.Reply (T := T)) Dealt.Output Mat (fun _ : Bytes => Out) (Vec 5 Fq × Vec 6 Fq) where
  σ := Dealt.State T
  Z := Dealt.Ora T
  V := Dealt.Ora.Ans
  ν := Dealt.Ora.law
  first A := do
    let rho ← sample (unif Key); let ks ← sample (unif (Party G → Key))
    pure ((rho, A, fun i => (G.W.identity.gen (ks i)).1), ⟨rho, A, ks, none, none, fun _ => none, false, none, fun _ => T.empty, []⟩)
  host x s := (Dealt.answer C' x s).via fun | .f y => call (Sum.inl y) | z => call (Sum.inr z)
  last o s := let z (y : Bytes) : Vec 5 Fq := (Strong.sigDecode y).elim 0 (·.z)
    pure (z o.2.2.1 - z o.2.2.2, -s.A.app (z o.2.2.1 - z o.2.2.2))
def Two : Prop := ∀ (G : Setting) (T : Signer G) C' B,
  (dealtGame T .strong C').chance B ≤ (dealtGame T .released C').chance B + Strong.msis ((toMsis T C').run B)
def reads {G : Setting} {T : Signer G} (s : (x : T.P) → Prog Q R (T.A x)) (f : Bytes → Prog Q R Out) :
    (x : Dealt.Call T) → Prog Q R x.Reply
  | .s x => s x | .f y => f y | .tries => pure none | .deal _ => pure none | .load .. => pure false | .name .. => pure ()
  | .request .. => pure (none, [])
export Rime.Estimates.Sess (every)
def MsisShape : Prop := ∀ (G : Setting) (T : Signer G) C' w, (∀ g a room x s, Law.Calls (fun _ => true) (T.step g a room x s) w) →
  (toMsis T C').Reads Dealt.Call.isOra (fun _ => true) (fun _ => ()) (fun _ => reads
    (fun x => call (Sum.inr (Dealt.Ora.s x))) fun y => call (Sum.inl y)) (max · 1) ∧
  (toMsis T C').Steps Dealt.Call.isOra (every fun _ => true) (fun _ => True) (max w (G.n * (G.n + 1)))
def MsisCodes : Prop := ∀ j, 2 ≤ j → ∀ (G : Setting) (T : Signer G),
  Hop.Coded (R' := fun _ : Bytes => Out) (V := Dealt.Ora.Ans (T := T)) Dealt.Call.isOra (fun _ => true)
    (fun _ : Unit => reads (fun x => call (Sum.inr (Dealt.Ora.s x))) fun y => call (Sum.inl y)) j
end Rime.Estimates.Repair.Sess
