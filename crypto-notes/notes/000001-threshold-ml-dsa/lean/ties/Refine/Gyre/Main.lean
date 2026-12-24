import Gyre.Party.Bridge.Proof.Delivers
import Gyre.Party.Proof.Linked
import Refine.Gyre.Statement
import Refine.Gyre.Proof.Circuit
import Refine.Gyre.Proof.Hash
import Refine.Gyre.Proof.LeadIncoming
import Refine.Gyre.Proof.LinkSeed
import Refine.Gyre.Proof.ManyPlayed
import Gyre.Party.Many.Main
import Refine.Gyre.Proof.Members
import Refine.Gyre.Proof.Naming
import Refine.Gyre.Proof.PlayedBytes
import Refine.Gyre.Proof.Quantum
import Refine.Gyre.Proof.Records
import Refine.Gyre.Proof.Run
import Refine.Gyre.Proof.Standard
/-! # The top theorems on the crate gyre -/
namespace Refine.Gyre.Main
theorem sizes : Sizes := circuit_layer.1
theorem prepares : Prepares := circuit_layer.2.1
theorem generates : Generates := circuit_layer.2.2.1
theorem expands : Expands := circuit_layer.2.2.2.1
theorem finishes : Finishes := circuit_layer.2.2.2.2.1
theorem finishesWide : FinishesWide := circuit_layer.2.2.2.2.2.1
theorem signs : Signs := circuit_layer.2.2.2.2.2.2
theorem members : Always Members := fun O w a => Refine.Gyre.members O w a
theorem newcomers : Always Newcomers := fun _ w a => Refine.Gyre.newcomers w a
theorem records : Always Records := fun _ w a => Refine.Gyre.records w a
theorem coordinates : Always Coordinates := fun O w a => Refine.Gyre.coordinates w a (Refine.Gyre.members O w a)
theorem books : Always fun _ => Books := fun _ _ _ => Refine.Gyre.books
theorem played : Played := Refine.Gyre.played
theorem unforgeable : Unforgeable := fun w p κ X enc₀ 𝒜 NG N Q a F G L n k x pre =>
  (played w p κ X false NG N 𝒜 n k x).trans_le (_root_.Gyre.Party.Bridge.unforgeable p κ _ _ _ enc₀ 𝒜 NG N Q a F G L pre)
theorem wideUnforgeable : WideUnforgeable := fun w p κ X enc₀ 𝒜 NG N Q a F G L n k x pre =>
  (played w p κ X true NG N 𝒜 n k x).trans_le (_root_.Gyre.Party.Bridge.wideUnforgeable p κ _ _ _ enc₀ 𝒜 NG N Q a F G L pre)
theorem linked : LinkedUnforgeable := fun w p κ X enc₀ 𝒜 NG N Q Q' a F G L n k x h =>
  ⟨fun pre => (_root_.Gyre.Party.Linked.derives _ _ _ _ _ _ _ 𝒜 Q' h).trans (add_le_add (unforgeable w p κ X enc₀ _ NG N Q a F G L n k x pre) le_rfl),
    fun pre => (_root_.Gyre.Party.Linked.derives _ _ _ _ _ _ _ 𝒜 Q' h).trans (add_le_add (wideUnforgeable w p κ X enc₀ _ NG N Q a F G L n k x pre) le_rfl)⟩
theorem linkSeedIs : LinkSeedIs := Refine.Gyre.linkSeedIs
theorem manyDecodes : Many.Decodes := Many.decodes
theorem manyReceives : Always Many.Receives := fun _ w a => Many.receives w a
theorem manyPlayed : Many.Played := Many.played
theorem manyUnforgeable : Many.Unforgeable := Many.unforgeable_of _root_.Gyre.Party.Many.Main.unforgeable
theorem manyHighBits : Many.HighBits := Many.highBits_of _root_.Gyre.Party.Many.Main.highBits
theorem manyStandard : Many.ToStandard := Many.toStandard_of expands _root_.Gyre.Party.Many.Main.unforgeable
theorem runs : Always Run.Runs := fun O w a => Run.runs (members O w a) (coordinates O w a) Refine.Gyre.books (records O w a)
theorem runGenerates : Always Run.Generates := fun O w a => Run.generates (runs O w a)
theorem runSigns : Always Run.Signs := fun O w a => Run.signs (runs O w a)
theorem naming : Always Naming.Names := fun O w a => Naming.names (members O w a) (coordinates O w a) Refine.Gyre.books
theorem runReshares : Always Run.Reshares := fun O w a => Run.reshares (runs O w a) (newcomers O w a)
theorem playedOnBytes : PlayedOnBytes := playedOnBytes_of Refine.Gyre.members
theorem standard : ToStandard := toStandard_of expands unforgeable
theorem wideStandard : WideToStandard := wideToStandard_of expands wideUnforgeable
theorem againstQuantum : AgainstQuantum := Refine.Gyre.againstQuantum
theorem withPrfs : WithPrfs := Refine.Gyre.withPrfs
theorem tables : Tables := Refine.Gyre.tables
theorem values : Hash.Values := Hash.values
theorem hashes : Hash.Hashes := Hash.hashes
theorem within : Hash.Within := Hash.within
theorem linkSeed : Hash.LinkSeed := Hash.link_seed
theorem claim : Claim := ⟨circuit_layer, fun O w a => ⟨members O w a, newcomers O w a, records O w a, coordinates O w a, books O w a,
  runs O w a, runGenerates O w a, runSigns O w a, runReshares O w a, naming O w a⟩,
  ⟨values, hashes, within, linkSeed⟩, played, playedOnBytes, unforgeable, standard, wideUnforgeable, wideStandard, linked, linkSeedIs, againstQuantum, withPrfs, tables,
  manyDecodes, manyReceives, manyPlayed, manyUnforgeable, manyHighBits, manyStandard⟩
end Refine.Gyre.Main
