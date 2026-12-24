import Ml87.Glaze.MoulinUnaided.Statement.EngineWire
import Ml87.Glaze.Moulin.Statement.Field
import Ml87.Common.Dist
import Ml87.Glaze.Moulin.Statement.Sampler
import Ml87.Glaze.Common.Hardness
import Ml87.Common.MLDSA
import Common.Hops.Game
import Common.Threshold
import Common.Channels.Statement.Board
import Ml87.Glaze.MoulinUnaided.Statement.Engine
import Ml87.Glaze.Moulin.Engine.Program
import Ml87.Glaze.Common.Tools.Norm
import Shared.Gauss.Lemmas.SampDefs
import Moulin.Model.Nonce
import Ml87.Glaze.Moulin.Engine.Reductions
import Common.Hops.Statement.Boxes
import Common.Laws
import Shared.Gauss.Lemmas.RimeDefs
import Ml87.Glaze.Common.Smoothing.Proof.Defs
import Shared.Gauss.Lemmas.GadgetFresh
import Moulin.Model.Renyi.Conclusion
import Moulin.Model.Window.Gate
import Quantum.Statement.Model
import Common.Hops.Statement.Reduction
import Ml87.Glaze.MoulinUnaided.Statement.EngineDrawn
import Ml87.Glaze.MoulinUnaided.Witness.EngineRun
-- A copy of `MoulinUnaided.Witness.EngineWireRelay`, cut to what is used here, with no constant changed.
/-! # A relay on real messages

The relay starts each party, lists the nonces, and then hands each party the sums of the messages with the listed entries,
its tags and the sum of its ciphertexts. At the end it hands the last echo to the first party. `Game/Witness/WireSigns` runs it on the
session of a pool, where the chance is shown to be positive and no more. -/
noncomputable section
namespace MoulinUnaided.EngineWire.Witness
open Common Moulin.Engine Classical Finset
export Moulin.Engine (Party Task Layout Dealt Kept Run Tag World Coins Digest Setup Face Rules Crs Body Common Echo Got Sent Steps Mid Scene)
open MoulinUnaided.Engine (Rest)
variable {G : Setup} {F : Face G} {Γ : Suite G} {β : Type}

abbrev Player (F : Face G) (Γ : Suite G) := Prog (Move F Γ) Move.Reply
/-- One move for each party of the list, with the number of its run. -/
def turn (l : List (Party G)) (d : β) (f : ℕ → Party G → Player F Γ β) : Player F Γ (Party G → β) :=
  (fun r j => r.getD (l.idxOf j) d) <$> l.zipIdx.mapM fun x => f x.2 x.1
/-- The entry for party `i` in a list that party `j` sent to all others in `S`. -/
def entryFor (S : Finset (Party G)) (j i : Party G) (l : List β) (d : β) : β := l.getD (((S.erase j).sort (· ≤ ·)).idxOf i) d
variable (t : Task G) (y : Party G → Option (Message Γ))
def bodies (j : Party G) : Body G := (y j).elim {} (·.body)
def nonces (i : Party G) : ℕ ⊕ ℕ := if i ∈ t.old then .inl ((t.old.sort (· ≤ ·)).idxOf i) else .inr 0
def tagsFor (i j : Party G) : Γ.Tag := (y j).elim default fun m => entryFor (t.old ∪ t.new) j i m.tags default
def sumFor (i : Party G) : Dealt := ∑ j ∈ t.old.erase i, (y j).elim 0 fun m => entryFor t.new j i m.sealed 0
def answerTo (L : Layout G) : Common G := ⟨Engine.Witness.common t L (bodies y), nonces t, fun j => (y j).elim [] (·.listed), 0⟩
/-- One round of replies. -/
def round (F : Face G) (L : Layout G) (_ : ℕ) : Player F Γ (Party G → Option (Message Γ)) := turn (t.old.sort (· ≤ ·)) none fun c i =>
  call (Move.reply c (answerTo t y L) (Engine.Witness.held t L (bodies y) i) (sumFor t y i) (tagsFor t y i))
/-- The relay of a session with `n` rounds of replies. It wins if the session passes. -/
def relay (L : Layout G) (n : ℕ) (v : F.W) : Attacker F Γ Bool := fun _ => do
  let l := t.old.sort (· ≤ ·)
  let _ ← turn l false fun _ j => call (Move.start j t)
  let first ← turn l none fun c _ => call (Move.begin c (nonces t))
  let last ← (List.range n).foldlM (fun y => round t y F L) first
  l.head?.elim (pure false) fun h => Option.isSome <$> call (Move.pass 0 v (tagsFor t last h))
end MoulinUnaided.EngineWire.Witness
