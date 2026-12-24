import MoulinUnaided.Refused.Keyed.Statement
/-! # The figure of `KeysFirst` behind the screen

The form nearest to the specification: hashes, names and contexts read the public keys that were drawn, the PRF under encapsulated secrets reads inputs of the
specification's shape, and keys are priced by slot or by use. Here neither a command to reshare nor a missing key voids the win, and the caps on calls are those of `Refused/Level`.
At `2^190` calls a search for a key puts the price by use above 1 from `t = 2^64` on.
All other limits are those of `KeysFirst` and of `Refused/Keyed`. -/
set_option exponentiation.threshold 600
noncomputable section
namespace MoulinUnaided.KeysFirst.Keyed
open Classical Common Common.Channels Function Common.Threshold Moulin MoulinUnaided.Joined MoulinUnaided.Active OneKey
open KeyChain (Context)
open Crossed (Reader stream Spread)
open InUse (Uses Laid ccaMany toCcaMany)
open Written (onInput toTasks)
open Active.Keyed (screened)
open EngineWire (Limits)
open IdealSigner (Oracle)
variable {O K₀ K X Y Z Z' : Type} {RO : O → Type} {κ : Capsule K₀} {σ : Slots}
/-- `KeysFirst.real`, where the win does not ask whether the run is lost. -/
def unvoided {P : Plans (Publics κ σ)} (tag : Publics κ σ → Z → Z') [Inhabited Y] [AddCommGroup K] (party : Fin σ.U → P.Id)
    (F₀ : K₀ → Half κ σ (Context P.all κ σ Z') → K) (F : K → X ⊕ P.Lab → Y × K) (hashed : ∀ e, P.H e → X) (D : ∀ e, Reader (P.at e) κ σ O RO Z K Y) :
    Prog O RO Prop := do
  let w : Drawn κ σ ← sample drawAll
  let e := w.keys; let f (k : K₀) (x : Context (P.at e) κ σ Z) := F₀ k (carry tag e (.inr x))
  (Prod.fst <$> (D e).serve (Crossed.gate (π := P.at e) party) (fun _ => none, False)).via fun
    | .inl (.inl y) => call y
    | .inl (.inr .keys) => pure e
    | .inl (.inr (.send a)) => pure (w.2 a).1
    | .inl (.inr (.half j c z)) => pure (f (κ.decaps (w.1 j).2 c) (.inl (z, j, c)))
    | .inr ((s, b), p, stored, x) => pure (stream (π := P.at e) F (hashed e) (f (w.2 p.slot).2 (.inr (P.origin s, b, p.both)) +
        f (κ.decaps (w.1 p.host).2 (p.from !b)) (.inr (P.origin s, !b, p.both))) s stored x)
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R : ℕ} {L : Limits} {n : ℕ} {X' : Type} [AddCommGroup (Octets 32)] (party : Fin σ.U → Fin Z.n)
  {T : Publics κ σ → Tools (Z.setup C R)} (tag : Publics κ σ → X → X') (F₀ : K₀ → Half κ σ (Context (plans T).all κ σ X') → Octets 32) (Ψ : Storing T)
/-- **The chance of a forgery behind the screen.** -/
def forgery (A : ∀ e, Player Q (T e) L n κ σ X (Forgery τ)) : ℝ := (Env.random Oracle.law).Pr
  (unvoided (P := plans T) tag party F₀ Ψ.prf (fun e => flat (T e)) (Refused.games fun e => screened party (A e)))
/-- **In numbers.** The solvers run the screen around the adversary. -/
def Figure : Prop := ∀ Q (Z : Members) C R L n (K₀ Dg : Type) (κ : Capsule K₀) (σ : Slots) [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀]
  (T : Publics κ σ → Tools (Z.setup C R)) (hash : Publics κ σ → Job Z C R → Dg) number t₀ (party : Fin σ.U → Fin Z.n) G (Ψ : Storing T)
  (A : ∀ e, Player Q (T e) L n κ σ _ (Forgery τ)) k s m w p x₀ y₀ ε ε', let B e := screened party (A e)
  let φ := format (plans T) hash Prod.fst number (fun i => Z.card i ∈ C) t₀; let tag := sender (plans T) hash Prod.fst number (fun i => Z.card i ∈ C) t₀
  let F₀ := onInput φ party G; let E := Env.random Oracle.law; let V := joint tag (Refused.games B); let h (x : (plans T).all.H) := flat (T x.1) x.2
  let N := Crossed.network (π := (plans T).all) party Ψ.prf h V
  (∀ e, Level.Wide (A e) k s m w p) → Z.Ok C → Injective party → (∀ u, Z.card (party u) ∉ C) → (∀ t, Injective (number t)) →
  AtCaps Q Z L n 0 m w 0 → k ≤ 2 ^ 190 → p ≤ 2 ^ 200 → κ.failure ≤ 1 / 2 ^ 174 → Spread κ (1 / 2 ^ 240) → 0 ≤ ε → 0 ≤ ε' → Written.Random φ party G Ψ.prf h V E ε' →
  let D := reduction Q C (reduce party tag F₀ B)
  let tasks := collision E (fun t => pure (t.1, hash t.1 t.2)) (toTasks φ party G Ψ.prf h V y₀)
  let Holds (keys : ℝ) := let rest := keys + tasks + Refused.lattices party tag F₀ B + Refused.collisions party tag F₀ B x₀ + 1 / 2 ^ 68
    forgery party tag F₀ Ψ A ≤ rest + 1.03 * (IdealSigner.toLattices Q.signer D + 1 / 2 ^ 4000) ^ (0.9978 : ℝ) ∧
    forgery party tag F₀ Ψ A ≤ rest + 1.03 * (IdealSigner.toForgery Q.signer D + 1 / 2 ^ 300) ^ (0.9978 : ℝ)
  (σ.n ≤ 2 ^ 38 → (∀ a, κ.kem.cca E (toCca F₀ N a) ≤ ε) → Holds (2 ^ 38 * (ε + 3 * ε'))) ∧
  ∀ t, Laid σ (2 ^ 62 + 2 ^ 55) → t ≤ 2 ^ 71 → (∀ e, Uses (Refused.games B e) t) → ccaMany E (toCcaMany F₀ N) ≤ ε → Holds (ε + 4 * t * ε')
end MoulinUnaided.KeysFirst.Keyed
