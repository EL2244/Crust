import NilasRoot.Statement.Families
import Common.Threshold.Refused.Statement.Bearing
/-! # Roots whose key counts from its birth

A command to move the root's key names no string, so it needs no approver, and the common game logs it as consent also if the
party refuses it. Under `Root.scheme` such commands can end the protection of the key, and from then on a join counts nothing
(`Lost`). `Root.born` is the same root in the model that bears all corrupt parties (`Common.Threshold.Model.bearing`), where a key
counts from its birth on (`Kept`). The claims on joins hold for each root, so they hold for these. What bounds the corrupt parties is then
the premise or the resource of each root's own bound, which `Statement/Named` and `Statement/Graupel` name. The count of approvals
still reads the key's line, where refused commands count as consent, and above level 0 a holding of the line with `T` corrupt
parties excuses each string. Under Graupel the line is the first holding alone (`GraupelLine`). That it stays below `T` under the other
three roots is by reading, and no claim states it. -/
noncomputable section
namespace NilasRoot
open Classical Finset Function Common Common.Threshold
variable {O : Oracles} {τ : Types} {X : Scheme τ O.Z O.V}

/-- The root of `Root.scheme`, with each key counted from its birth on. -/
abbrev Root.born (ι : sharedH.Among O) (M : Model X) (C : Finset τ.Id) (enc : τ.Msg → Bytes) (level : Fin 5) :=
  Root.scheme ι M.bearing C enc level
/-- An adversary of the scheme's own game, as an adversary against the root. -/
def outOfScheme (ι : sharedH.Among O) (M : Model X) (C enc level) (A : Adversary X (Forgery τ)) :
    (Root.scheme ι M C enc level).logged.Adversary (τ.Key × Bytes × Forgery τ) := fun i =>
  let R := Two (sharedH.sum ι.rest).V (Root.threshold M C enc level).R
  (fun f => (f.origin.key, enc f.msg, f)) <$> (A i).via fun
    | .oracle z => (ι.place z).via fun y => call (R := R) (.inl y)
    | .step j run x => call (R := R) (.inr ⟨.step j run x, nofun⟩)
    | .corrupt j => call (R := R) (.inr ⟨.corrupt j, nofun⟩)
    | .ideal c x => call (R := R) (.inr ⟨.ideal c x, nofun⟩)

namespace Refused
/-- **The limit of `Root.scheme`.** A command to move a key goes to the root with no approver. If the model bears fewer than `T`
corrupt parties in each committee and the log shows consent to move the key to an empty committee of threshold 0, by one member at
level 0 and above it by members that reach `T` with the corrupt ones, the verifier's test counts no event, whatever the certified
scheme and the format are. -/
def Lost : Prop := ∀ (O : Oracles) (τ : Types) (X : Scheme τ O.Z O.V) (ι : sharedH.Among O) (M : Model X) C enc level
  Z₁ leaf holds forms View view read verify free,
  let Y : Join := ⟨sharedH, ι.rest, Z₁, Root.scheme ι M C enc level, leaf, holds, forms, View, view, read, verify, free⟩
  (∀ i run h new aux u, let x : Y.root.Q := ⟨.step i run (.inl (.reshare h new aux)), nofun⟩
    desk (.root x) u = (some ·, u) <$> call (R := Below Y) (.inr (.inl x))) ∧
  ((∀ c B, M.tolerates c B → #B < c.T) → ∀ E (o : Output Y) (s : Y.game.σ) label,
    M.Agreed s.2.1.log (strictAt level) o.w.origin ⟨0, ∅, label⟩ → Leaves Not (accepted E o s))
/-- **What changes under `Root.born`.** The play, the names of requests and the count of approvals stay, so each count of the root's
calls stays. A signature is valid if the scheme's verifier takes it and the key was born. -/
def Kept : Prop := ∀ (O : Oracles) (τ : Types) (X : Scheme τ O.Z O.V) (ι : sharedH.Among O) (M : Model X) C enc level,
  let T := Root.scheme ι M C enc level; let T' := Root.born ι M C enc level
  T'.toChallenger = T.toChallenger ∧ T'.names = T.names ∧ T'.took = T.took ∧ (∀ f g l, T'.enough f g l ↔ T.enough f g l) ∧
  ∀ k m f g, T'.valid k m f g = ((fun v => (v ∧ g.log.Born f.origin) ∧ f.origin.key = k ∧ enc f.msg = m) <$>
    X.verify g.log.pub f.origin.key f.msg f.sig).via ι.place
/-- **The root's term reaches the scheme's advantage**, in each model, so `InScheme` loses nothing. -/
def Attained : Prop := ∀ (O : Oracles) (τ : Types) (X : Scheme τ O.Z O.V) (ι : sharedH.Among O) (M : Model X) C enc level A,
  inScheme (outOfScheme ι M C enc level A) = A ∧
  (Root.scheme ι M C enc level).forge (outOfScheme ι M C enc level A) = M.adv (.random O.ν) C (M.unapproved level) A
end Refused
end NilasRoot
