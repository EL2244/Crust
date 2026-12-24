import NilasRoot.Statement.Families
import Rime.Model.Game
/-! # Rime as a root

Rime's forgery game, with static corruption and the oracles by use, as a root. A Reveal request that a process answers is an
approval under the key of that process's group. One such approval on the string excuses a certificate, however few parties
are corrupt: this is the weakest notion, the weak win of Rime's game.

What this join leaves out, beside what Rime's game leaves out:
- Only Rime's oracle `f` (`Ora.f`), which serves as `H` of FIPS 204, is shared with the certified scheme. Rime's keyed
  function `F`, a fixed function of its model, its other hashes, its ML-DSA-87 and ML-KEM-1024 keys and its matrix stay
  apart, though a deployment computes them from the same SHAKE.
- Rime's game keeps no counts; its win asks that the run kept them (`Model.Within`). Here that condition is part of the
  root's validity, so once any count is passed, under any group, no event of the join is counted, a forgery under a
  certified short-lived key included. The claims speak only of runs within Rime's counts.
- A request names a process by its number, and the network decides which party and group stand at that number. So an
  approver's policy can read neither, and is in effect the union of all parties' policies.
- `UnderRime` ends at Rime's game with the weak win on the typed face of its oracles, at any value of `least`, the switch of
  `Model.Within` that says whose runs are capped. `Rime.allFaces` bounds that face at `least = False`, and
  no claim puts the two together.
- No honest run of a join under Rime is shown in Lean. `NilasRoot.Witness.RimeWon` shows that the root can be won. -/
noncomputable section
namespace NilasRoot
open Classical Function Common Rime Rime.Model
variable {ρ : Row} {W : Rime.World ρ.n}

abbrev rimeOracles (ρ : Row) (W : Rime.World ρ.n) : Oracles := ⟨Ora (signer ρ W), Ora.Ans, Ora.law⟩
def rimeHash : sharedH.Among (rimeOracles ρ W) := ⟨.f, fun _ _ h => by cases h; rfl, fun _ => rfl, fun _ => PMF.map_id _⟩
/-- A witness is Rime's output (recovery data, context, message and signature) with the identifier of the group. It is
valid if Check accepts the data for that group, the signature verifies under the group's key and the run kept the counts.
One request to a process of the group is enough. -/
abbrev Root.rime (x : Tests) (k : Model.Counts) (least : Prop) : Root (rimeOracles ρ W) where
  I := Keys ρ W
  Q := Model.Move ρ W
  σ := Model.State ρ W
  R := Model.Move.Reply
  first := setup
  host := Model.answer x
  Key := Unit
  Witness := Model.Output ρ W × Rime.Dig
  names | .request _ (.reveal _ _ _ _ ctx msg) => some ((), format ctx msg) | _ => none
  took | .request .., r => r.isSome | _, _ => false
  valid _ m f s := s.description.elim (pure False) fun p => do
    (← (check p f.1.recoveryData).run).elim (pure False) fun g => do
      let a ← pointOf (fun y => call (Ora.f y)) g.pk (format f.1.ctx f.1.msg) f.1.sig
      pure (g.gid = f.2 ∧ m = format f.1.ctx f.1.msg ∧ f.1.ctx.length < 256 ∧ a.isSome ∧ Model.Within k least s)
  enough f s l := ∃ n y, .request n y ∈ l ∧ ∃ p ∈ s.processes[n]?, p.1.gid = f.2
/-- The same adversary, which hands in Rime's output alone. -/
def asRime {x k least} (B : (Root.rime (W := W) x k least).logged.Adversary (Unit × Bytes × Model.Output ρ W × Rime.Dig)) :
    (Root.rime (W := W) x k least).Adversary (Model.Output ρ W) := fun vk => (·.2.2.1) <$> B vk
/-- A call of the adversary against the root on split oracles, as a call in Rime's game. -/
def rimeCall : (sharedH.sum (rimeHash (ρ := ρ) (W := W)).rest).Z ⊕ Model.Move ρ W → Ora (signer ρ W) ⊕ Model.Move ρ W
  | .inl (.inl y) => .inl (.f y) | .inl (.inr z) => .inl z.1 | .inr y => .inr y
/-- A forgery against this root, on the oracles split into `H` and the rest, is a weak win in Rime's game. Each call of the adversary
is one call there, so its caps on calls and moves carry over, and so do its gains and the rules that its oracle calls meet. -/
def UnderRime : Prop := ∀ (ρ : Row) (W : Rime.World ρ.n) x k least B,
  let B' := asRime (Root.joined rimeHash (Root.rime (W := W) x k least) B)
  ((Root.rime (W := W) x k least).over rimeHash).forge B ≤ chance x (typed _) k least true B' ∧
  (∀ all (c : Ora (signer ρ W) ⊕ Model.Move ρ W → Bool) n, (∀ i, NilasRoot.Within all (c ∘ rimeCall) (B i) n) →
    ∀ i, NilasRoot.Within all c (B' i) n) ∧
  (∀ v : Gains, v.Bounds Sum.isLeft B → v.Bounds Sum.isLeft B') ∧
  ∀ v : Rules, v.Bounds Sum.isLeft B → v.Bounds Sum.isLeft B'
/-- A step of Rime's game calls `H` at most `16 K + 2` times, for `K` attempts in a session. -/
def RimeWorks : Prop := ∀ (ρ : Row) (W : Rime.World ρ.n) x k least,
  ((Root.rime (W := W) x k least).over rimeHash).toChallenger.Works true Sum.isLeft (ρ.K * 16 + 2)
end NilasRoot
