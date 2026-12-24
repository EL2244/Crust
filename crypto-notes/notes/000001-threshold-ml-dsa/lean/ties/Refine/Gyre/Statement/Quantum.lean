import Gyre.Party.Quantum.Statement.Claim
import Gyre.Prf.Bytes.Statement
import Refine.Gyre.Statement.Game
/-! # The bound against quantum queries, on the game played with the code

The adversary queries the random functions that stand for cSHAKE256 in superposition, and drives the translated members
classically. Scope, terms and limits are those of `Gyre.Party.Quantum.Statement.Claim`. The bound is that of `Bound`, not of `Standard`:
the win is on decoded signatures, and the signer on ideal draws is not joined to FIPS 204 here. Link seeds are drawn, so no claim
covers their derivation against quantum queries. Four labels give values of the field and not bytes. An adversary on the raw
bytes of these labels is not modelled. In the first claim the solvers hold whole tables. In the second they are named circuits with
PRFs, whose scope and counts stand in `Gyre.Prf.Bytes`, `Gyre.Prf.Links` and `Gyre.Prf.Words`. It has content at families with short
keys, and time is not counted. `NG` bounds key generations, `N` attempts, `L` the signer's passes and `a` moves, and `q`, `d` and `h` count
the queries, their layers and the classical calls of the hash. `F` (`b` in the second claim) bounds the bytes: a delivery counts one, and
one more for each 9 bytes. `G` bounds the frames. At 17 of 25, `Gyre.Party.Lifted.Sized` and `Gyre.Prf.Bytes.Sized` bound the terms of
the hash by `2^-58`, for `q, d ≤ 2^96` and `2^55` moves. They leave the terms of links and of the key free, which hold a mean over the
code's ExpandA and the failures of the KEM, so no claim puts the right side under 1. -/
noncomputable section
namespace Refine.Gyre
open Common gyre Quantum Classical Finset
open scoped BigOperators
open _root_.Gyre _root_.Gyre.Party _root_.Gyre.Party.Bridge _root_.Gyre.Party.Lifted
/-- **Unforgeability of the code against quantum queries**, with short or wide masks, with the terms of `Lifted.AgainstQuantum`. -/
def AgainstQuantum : Prop := Words64 → ∀ wide (p : Engine.Setup) κ (X : Table → Ext)
  (A : Quantum.Attacker (List Bytes) Party.Move Party.Move.Reply (Bytes × Bytes × Sig)) (NG N L a F G q d h : ℕ),
  p.N ≤ 128 → Stock κ → (∀ g, Answers (X := X g) (oracles κ g)) →
  Lifted.Premises wide p κ L a → A.Caps isHash 1 q d h → (∀ k, Sends (A.shadow k) a F G) →
  Quantumly κ H E (Party.game p κ (fun g => @code (X g) (oracles κ g) wide) H E NG N A.shadow) wide p Ends A.shadow NG N L a F G q d h
open Gyre.Prf Gyre.Prf.Links in
/-- **The same with named circuits**, which hold keys of PRF families, as in `Gyre.Prf.Bytes.Unforgeable`. -/
def WithPrfs : Prop := Words64 → ∀ wide (p : Engine.Setup) κ (X : Table → Ext) (A : Quantum.Attacker (List Bytes) Party.Move Party.Move.Reply (Bytes × Bytes × Sig))
  (K : Type) [Fintype K] [Nonempty K] (f : K → Table) F F' (NG N L a b G q d h : ℕ), Stock κ → (∀ g, Answers (X := X g) (oracles κ g)) →
  Lifted.Premises wide p κ L a → A.Caps isHash 1 q d h → (∀ k, Lifted.Sends (A.shadow k) a b G) →
  let a' := movesOf p a G; let h' := own p a b + h; let B k := Prf.Bytes.typed (p := p) κ H E wide Ends A (f k) h'
  let J := (Prf.Bytes.translating (p := p) κ H E wide Ends).comp (Prf.Bytes.parties κ H E wide NG N); let n := 2 * own p a b + 2 * h
  Prf.Bytes.Within p κ (Party.game p κ (fun g => @code (X g) (oracles κ g) wide) H E NG N A.shadow)
    ((𝔼 k, Prf.Bytes.linkPart κ H E wide (B k) F' NG N a' h') + told Env.closed A J (Prf.Bytes.both f F') (serviceCode p _ False) n)
    (𝔼 k, Prf.Bytes.keyPart κ H E wide (B k) F NG N L a' h') a b G q d h ∧
  (teller A J (serviceCode p _ False) n).Caps (ownCalls _ _) 2 q d n ∧
  ∀ k, (B k).Caps Sum.isLeft 1 q d h' ∧ (∀ x, Law.Calls Sum.isRight ((B k).shadow x) a') ∧ Prf.Bytes.Plain κ H E wide (B k) F F' NG N L a' h' q d
/-- On each machine, the game answers a call of the hash from its table, with no draw and no change of state. -/
def Tables : Prop := ∀ p κ g (M : Machine) ids links, Law.Pointwise isHash (fun _ => true) 0 (answer p κ g M ids links)
end Refine.Gyre
