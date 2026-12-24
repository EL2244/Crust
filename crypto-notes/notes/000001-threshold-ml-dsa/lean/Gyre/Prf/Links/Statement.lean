import Gyre.Prf.Statement
import Gyre.Band.Keyed.Quantum.Statement
/-! # The typed party against quantum queries, with a PRF in place of the solvers' private oracles

The solvers of `Gyre.Keyed.Quantum` hold private random oracles. Here two keyed families compute them: `F` for the forgers of the online game,
and `F'` for the parties over the service, whose oracle the solvers for signatures and the KEM must play. No solver holds an oracle. The
exchange is made before the sums over attempts, parties and links. It costs `NG` advantages against `F`, under the root, and two against `F'`.

The scope and the other limits are those of `Gyre.Keyed.Quantum.Statement.Claims` and `Stays`, and `Quantum/Lift/Statement/Prf` says how to read the
terms: at a named family with a short key, and with time uncounted. A value of a family may be a column of `2^25` field elements, and one call counts
once. The families are free in the claims, and `Gyre.Prf.Words` names one, with the form for `t₁` alone.
A search for a key gains about `T^2 / keys` for each term, where `T` is the distinguisher's time (not proved). At 17 of 25 with `a = 2^64` and
`q = h = 2^96` the distinguisher for `F` makes `2^103.6` calls, so a key of 256 bits gives `2^-49`, above the terms of the hash, and the key must have 512 bits.
A keyed solver evaluates `F` up to `n` times classically and `10 q` times in superposition, which `Free` does not count. `Free` holds also for a family whose
key is a whole table. Both claims show `t` whole. The limits of wide masks are those of `Gyre.Band.Keyed.Quantum.Statement`. -/
noncomputable section
namespace Gyre.Prf.Links
open Common Classical Finset Quantum Gyre.Keyed Gyre.Keyed.Typed Gyre.Keyed.Typed.Lifted
open Gyre.Engine (Setup Party gyre AtMost privately stockLayer mlweLayer)
open Gyre.Band.Engine (band)
open scoped BigOperators

/-- The real or the ideal service, as the code of a game. -/
def serviceCode (p : Setup) (π : Primitives) (ideal : Prop) :
    Code (Public p.N π) (Service.Reply (n := p.N) (π := π)) Prop Unit Nil Prop :=
  ⟨Seeds p.N π × Book p.N π, fun _ => (fun z => (z.public, z, .empty)) <$> seeds π,
    fun x s => (fun r => (r.1, s.1, r.2)) <$> service p.C ideal ideal s.1 x s.2, fun a _ => pure a⟩
def Serves : Prop := ∀ p π ideal B, Env.closed.Pr ((serviceCode p π ideal).run B ()) = chance p.C ideal B
/-- The circuit holds no oracle, its routines call none, and it has the adversary's queries and layers. -/
def Free {I Q α I' Q' α' J G β : Type} {R : Q → Type} {R' : Q' → Type} {RG : G → Type} [Nonempty β] (A : Attacker I Q R α)
    (L : Layer I R α I' R' α') (L' : Layer I' R' α' J RG β) (q d : ℕ) : Prop :=
  IsEmpty (L.comp L').Z ∧ (circuit A L L' 0).Caps (privately _ _) 0 q d 0
/-- The terms of the identity signatures and the KEM, and the two advantages against `F'`. -/
def outer {p : Setup} {π : Primitives} [Inhabited π.sig.Sig] {I Q α : Type} {R : Q → Type} (A : Attacker I Q R α)
    (cl : Layer I R α (Public p.N π) (Service.Reply (n := p.N) (π := π)) Prop) (F' : Family cl.V) (m : ℕ) : ℝ :=
  ∑ i ∈ p.Cᶜ, π.sig.euf Env.closed (played A (keyed cl F') (forgerLayer i) 0) +
    ∑ y ∈ p.Cᶜ ×ˢ p.Cᶜ, π.kem.cca Env.closed (played A (keyed cl F') (distinguisherLayer y.1 y.2) 0) + #(p.Cᶜ ×ˢ p.Cᶜ) * π.failure +
    (told Env.closed A cl F' (serviceCode p π False) m - told Env.closed A cl F' (serviceCode p π True) m)
/-- The solvers for signatures and the KEM hold no oracle, and ask for at most `(n + 1) a` signatures or `n a` decapsulations among `n` parties. -/
def Outside {p : Setup} {π : Primitives} [Inhabited π.sig.Sig] {I Q α : Type} {R : Q → Type} (A : Attacker I Q R α)
    (cl : Layer I R α (Public p.N π) (Service.Reply (n := p.N) (π := π)) Prop) (F' : Family cl.V) (q d a : ℕ) : Prop :=
  (∀ i, Free A (keyed cl F') (forgerLayer i) q d ∧ ∀ k, AtMost Sum.isRight (played A (keyed cl F') (forgerLayer i) 0 k) ((p.N + 1) * a)) ∧
  ∀ i l, Free A (keyed cl F') (distinguisherLayer i l) q d ∧
    ∀ x, AtMost Sum.isRight (played A (keyed cl F') (distinguisherLayer i l) 0 x) (p.N * a)

/-- Short masks. -/
def Short : Prop := ∀ (p : Setup) (π : Primitives) [Inhabited π.sig.Sig] enc mat H E
  (A : Attacker (Public p.N π) (Typed.In p π ⊕ Typed.Move p π) (RT p π) (Digest × Bytes × Sig)) (F : Family (Wide.Out (p := p) (π := π)))
  (F' : Family (Typed.In.Out (p := p) (π := π))) (NG N L a q d h : ℕ), p.Ok → 2 ≤ p.T → p.rows ≤ 2 ^ 24 → Function.Injective enc → 6 ≤ L →
  A.Caps Sum.isLeft 1 q d h → (∀ k, Law.Calls Sum.isRight (A.shadow k) a) →
  let W := World.plain H E; let n := 2 ^ 27 * busy p * (a + 2) + 5 * h; let m := busy p * (a + 2) + h
  let on g := onlineLayer (p := p) (π := π) enc mat H E g N; let cl := clientLayer (p := p) (π := π) enc mat H E NG N
  let S := stockLayer H E L pure
  chance p.C False (Typed.client enc mat gyre H E NG N A.shadow) ≤ outer A cl F' m +
    rooted p a (collisions p q d h a) (2 * √(d * q / 2 ^ 256)) (h / 2 ^ 256) (chains p π q d h a)
      (∑ g ∈ range NG, (W.euf65 true L (played (β' := Bytes × Sig) A (keyed (on g) F) S 0) +
          ∑ τ ∈ range N, W.mlwe65 (Function.curry (played A (keyed (on g) F) (mlweLayer H E L false τ) 0))) +
        NG * (N * (𝔼 rho, min 1 (7 / 4 * Regularity.fine (E rho))) + N / 2 ^ 299) + gains H E A on (fun _ => F) (onlineCode H E) NG n) ∧
  Tellers A on (onlineCode H E) 5 q d n ∧ (∀ ideal, (teller A cl (serviceCode p π ideal) m).Caps (ownCalls _ _) 1 q d m) ∧
  (∀ g, Free (β := Bytes × Sig) A (keyed (on g) F) S q d ∧ (∀ τ, Free A (keyed (on g) F) (mlweLayer H E L false τ) q d) ∧
    ∀ k, AtMost Sum.isRight (played (β' := Bytes × Sig) A (keyed (on g) F) S 0 k) N) ∧
  Outside A cl F' q d a
/-- Wide masks, with no term of MLWE. -/
def Wide : Prop := ∀ (p : Setup) (π : Primitives) [Inhabited π.sig.Sig] enc mat H E
  (A : Attacker (Public p.N π) (Typed.In p π ⊕ Typed.Move p π) (RT p π) (Digest × Bytes × Sig)) (F : Family (Wide.Out (p := p) (π := π)))
  (F' : Family (Typed.In.Out (p := p) (π := π))) (NG N L a q d h : ℕ), p.Ok → 2 ≤ p.T → p.rows ≤ 2 ^ 24 → Function.Injective enc → 6 ≤ L →
  A.Caps Sum.isLeft 1 q d h → (∀ k, Law.Calls Sum.isRight (A.shadow k) a) →
  let W := World.plain H E; let n := 2 ^ 27 * busy p * (a + 2) + 5 * h; let m := busy p * (a + 2) + h
  let on g := Band.Keyed.Lifted.bandLayer (p := p) (π := π) enc mat H E g N; let cl := Band.Keyed.Lifted.clientLayer (p := p) (π := π) enc mat H E NG N
  let S := Band.Engine.stockLayer H E L pure
  chance p.C False (Typed.client enc mat band H E NG N A.shadow) ≤ outer A cl F' m +
    rooted p a (collisions p q d h a) (2 * √(d * q / 2 ^ 256)) (h / 2 ^ 256) (chains p π q d h a)
      (∑ g ∈ range NG, W.euf65 true L (played (β' := Bytes × Sig) A (keyed (on g) F) S 0) +
        NG * ((𝔼 rho, min 1 (N * (Band.irregular (E rho) + 7 / 4 * Regularity.fine (E rho)))) + N / 2 ^ 299) + gains H E A on (fun _ => F) (bandCode H E) NG n) ∧
  Tellers A on (bandCode H E) 5 q d n ∧ (∀ ideal, (teller A cl (serviceCode p π ideal) m).Caps (ownCalls _ _) 1 q d m) ∧
  (∀ g, Free (β := Bytes × Sig) A (keyed (on g) F) S q d ∧ 
    ∀ k, AtMost Sum.isRight (played (β' := Bytes × Sig) A (keyed (on g) F) S 0 k) N) ∧
  Outside A cl F' q d a
end Gyre.Prf.Links
