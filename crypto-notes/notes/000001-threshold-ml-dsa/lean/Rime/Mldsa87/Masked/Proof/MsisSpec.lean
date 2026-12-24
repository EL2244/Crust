import Rime.Mldsa87.Proof.Dealt
/-! # The masked form at ML-DSA-87: MSIS and the strong win

The strong win is the released win, or two different signatures with one challenge input μ ‖ w₁. Two such signatures
give a short solution of MSIS, which splits off in the game after key generation. -/
noncomputable section
namespace Rime.Mldsa87.MaskedForm
open Classical Finset Function Shared.Games Common
namespace Strong
/-- The success of B against MSIS, with the hash of FIPS 204 as a random oracle. For a uniform A it must find (x, u), not
zero, with A x + u = 0, no coefficient of x above 2 (γ₁ - β - 1) = 1,048,334 in size and none of u above 4 γ₂ + 2 =
1,047,554. -/
def msis (B : Mat → P (Vec 7 Fq × Vec 8 Fq)) : ℝ := Pr do
  let A ← sample (unif Mat); let (x, u) ← B A
  pure ((x, u) ≠ 0 ∧ A.app x + u = 0 ∧ size (centred x) ≤ 1048334 ∧ size (centred u) ≤ 1047554)
end Strong
namespace Sess
/-- The solver of MSIS, for any signing form. It plays the game after key generation on the problem's matrix, with the
hidden piece drawn as in that game. It passes calls of FIPS 204's hash on, keeps the other oracles as its own, and
returns the difference x of the two values of z with u = -A x. -/
def toMsis {G : Setting} (T : Signer G) (C' : PieceSet G) :
    Layer (Dealt.Input G) (Dealt.Call.Reply (T := T)) Dealt.Output Mat (fun _ : Bytes => Out) (Vec 7 Fq × Vec 8 Fq) where
  σ := Dealt.State T
  Z := Dealt.Ora T
  V := Dealt.Ora.Ans
  ν := Dealt.Ora.law
  first A := do
    let rho ← sample (unif Key); let ks ← sample (unif (Party G → Key))
    pure ((rho, A, fun i => (G.W.identity.gen (ks i)).1), ⟨rho, A, ks, none, none, fun _ => none, false, none, fun _ => T.empty, []⟩)
  host x s := (Dealt.answer C' x s).via fun | .f y => call (Sum.inl y) | z => call (Sum.inr z)
  last o s := let z (y : Bytes) : Vec 7 Fq := (Strong.sigDecode y).elim 0 (·.z)
    pure (z o.2.2.1 - z o.2.2.2, -s.A.app (z o.2.2.1 - z o.2.2.2))
/-- After key generation, the chance of a strong win is at most that of a released win plus the success of toMsis. -/
def Twice : Prop := ∀ (G : Setting) (T : Signer G) C' B,
  (dealtGame T .strong C').chance B ≤ (dealtGame T .released C').chance B + Strong.msis ((toMsis T C').run B)
end Sess
end Rime.Mldsa87.MaskedForm
