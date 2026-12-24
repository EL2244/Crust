import RimeCapped.Statement.Keygen.Signer
/-! # From the game after key generation to the game with an ideal key

The layer plays the game after key generation for the hidden piece of the party i, and is an adversary of Statement/Game at i. It keeps the state of that
game with 0 in place of the hidden piece. Requests to i go down, and the other honest parties run inside the layer, with F under their keys as private random
functions. -/
noncomputable section
namespace RimeCapped.Keygen
open Classical Finset Function Common Shared.Games
variable {ρ : Row} (S : Samplers ρ) (W : World ρ.T) (D : Draws ρ) (i : Fin ρ.T) {α : Type}

namespace Ideal
/-- Code on the moves of Statement/Game and on private oracles. -/
abbrev Code := Prog (Move ρ ⊕ Dealt.Ora (signer S W D)) (Two (Move.Reply D) Dealt.Ora.Ans)
def down (m : Move ρ) : Code S W D (m.Reply D) := call (Sum.inl m)
/-- The two public hashes are those below, and F is private. -/
def route : (z : Dealt.Ora (signer S W D)) → Code S W D z.Ans
  | .s c => down S W D (.ask c) | .f y => down S W D (.hash y) | z => call (Sum.inr z)
/-- The state of the game after key generation, and what the search showed. -/
abbrev State := Dealt.State (signer S W D) × Tried (setting S W)
/-- The answer of the game after key generation on the layer's state. -/
def inside (x : Dealt.Call (signer S W D)) (s : State S W D) : Code S W D (x.Reply × State S W D) :=
  (fun r => (r.1, r.2, s.2)) <$> (Dealt.answer (rest S W i) x s.1).via (route S W D)
def host : (x : Dealt.Call (signer S W D)) → State S W D → Code S W D (x.Reply × State S W D)
  | .tries, s => pure (if s.1.star = none then (some s.2, { s.1 with star := some (some (s.2, 0)) }, s.2) else (none, s))
  | .deal img, s => if s.1.star.isSome ∧ s.1.img = none then
      (fun t => (t, { s.1 with img := some (update img (rest S W i) (t.getD 0)) }, s.2)) <$> down S W D (.deal (∑ C with C ≠ rest S W i, img C))
    else pure (none, s)
  | .load j E k, s => if j = i then pure (if s.1.img.isSome ∧ s.1.shares i = none then
      (true, { s.1 with shares := update s.1.shares i (some (E, k)) }, s.2) else (false, s)) else inside S W D i (.load j E k) s
  | .name gid vs, s => do
    let r ← inside S W D i (.name gid vs) s
    if r.2.1.group.isSome then down S W D (.name gid)
    pure r
  | .request j m, s => if j = i then (if s.1.group.isSome then (fun r => (some r, s)) <$> down S W D m else pure (none, s))
    else inside S W D i (.request j m) s
  | x, s => inside S W D i x s
end Ideal

/-- The layer takes ρ, A and the samples of the key checks from its input. At the end it formats the message and decodes the signature. -/
def toIdeal : Layer (Dealt.Input (setting S W)) (Dealt.Call.Reply (T := signer S W D)) Dealt.Output
    ((Rho × Mat) × List ρ.Samples) (Move.Reply D) RimeCapped.Forgery where
  σ := Ideal.State S W D
  Z := Dealt.Ora (signer S W D)
  V := Dealt.Ora.Ans
  ν := Dealt.Ora.law
  first x := (fun ks => ((x.1.1, x.1.2, fun j => (W.identity.gen (ks j)).1),
    ⟨x.1.1, x.1.2, ks, none, none, fun _ => none, false, none, fun _ => (signer S W D).empty⟩, .ofNat _ (x.2.length - 1), x.2)) <$>
    sample (unif (Fin ρ.T → Key))
  host := Ideal.host S W D i
  last o _ := pure (format o.1 o.2.1, (Strong.sigDecode o.2.2).getD ⟨[], 0, fun _ => false⟩)
end RimeCapped.Keygen
