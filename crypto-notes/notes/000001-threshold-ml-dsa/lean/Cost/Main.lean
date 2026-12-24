import Cost.Proof.KeptBlocks
import Cost.Proof.KeyOnly
import Cost.Proof.Nilas.QuantumPlayer
import Cost.Proof.Quantum.Usual
import Cost.Proof.Quantum.Below
import Common.Ladder.Proof.Verify
import Cost.Proof.Programmed
import Cost.Proof.Control.All
import Cost.Proof.Noise.Centres
import Cost.Proof.Stock.Top
import Cost.Proof.Recipe.Lifts
import Common.KeyOnly.Main
import Common.Ladder.Proof.Forgery
import Common.Ladder.Proof.RulesTop
import Cost.Proof.Gyre.Top
import Gyre.Online.Main
import Cost.Proof.Short.Rows
import Cost.Proof.Short.Lifts
import Cost.Proof.Short.Near
import Cost.Proof.Short.SamplerCode
import Cost.Proof.Nilas.Top
import Cost.Proof.Range.Top
import Cost.Proof.Flurry.All
import Cost.Proof.Range.SeedTop
import Cost.Proof.Range.ListAll
import Cost.Proof.Nilas.Hosted
import Cost.Proof.Nilas.Core
import Cost.Proof.Nilas.Players
import Cost.Proof.Leak.All
/-! # Top theorems on reductions with counted work -/
namespace Cost
theorem keyOnlyForgery : Ladder.KeyOnlyForgery := Ladder.keyOnly_of Common.Ladder.keyOnlyForgery
theorem instancesFit : Ladder.InstancesFit := Ladder.size_instance
theorem stockFromLattices : Ladder.StockFromLattices := Ladder.stock_of Common.Ladder.stockFromLatticesRules
theorem stockSteps : Ladder.StockSteps := Ladder.stockSteps
theorem recipe : Ladder.Recipe := Ladder.recipe_of Common.KeyOnly.forgery_to_key_only
theorem recipeLifts : Ladder.RecipeLifts := Ladder.lifts_of Superposed.row
theorem gyre : Gyre.Unforgeable := Gyre.unforgeable_of _root_.Gyre.Online.unforgeable
theorem gyreSteps : Gyre.Steps := Gyre.steps_le
theorem oneSigner : Short.OneSigner := Short.oneSigner_of Short.hintsNear Short.keyNear Short.hintCode Short.keyCode
theorem oneSignerRows : Short.AtRows := Short.atRows_of oneSigner
theorem oneSignerSteps : Short.Steps := Short.steps_claim
theorem oneSignerLifts : Short.Lifts := Short.lifts_of Superposed.row
theorem nilas : Nilas.Unforgeable := Nilas.unforgeable_of (fun P _ => Nilas.hostCode P Nilas.reservedCode) fun P _ =>
  Nilas.coreCode Nilas.signCode P (Nilas.stepCodes P) (Nilas.hostCode P Nilas.reservedCode)
theorem nilasSteps : Nilas.Steps := Nilas.steps_claim
theorem nilasFactor : Nilas.Factor := Nilas.factor_claim
theorem nilasShapes : Nilas.Shapes := Nilas.shapes_claim
theorem nilasCodes : Nilas.Codes := Nilas.codes_claim
theorem nilasForgers : Nilas.Forgers := Nilas.forgers_claim
theorem nilasPlayers : Nilas.Players := Nilas.players_claim
theorem nilasQuantumPlayers : Nilas.QuantumPlayers := Nilas.Through.claim
theorem nilasLifts : Nilas.Lifts := Nilas.lifts_claim
theorem rangeKeys : Range.Unforgeable := Range.unforgeable
theorem rangeKeysSteps : Range.Steps := Range.steps_claim
theorem rangeKeysFactor : Range.Factor := Range.factor_claim
theorem rangeKeysShapes : Range.Shapes := Range.shapes_claim
theorem rangeKeysCodes : Range.Codes := Range.codes_claim
theorem rangeKeysForgers : Range.Forgers := Range.forgers_claim
theorem rangeKeysLifts : Range.Lifts := Range.lifts_claim
theorem rangeSeeds : Range.Seeds.Unforgeable := Range.Seeds.unforgeable
theorem rangeSeedsSteps : Range.Seeds.Steps := Range.Seeds.steps_claim
theorem rangeSeedsFactor : Range.Seeds.Factor := Range.Seeds.factor_claim
theorem rangeSeedsShapes : Range.Seeds.Shapes := Range.Seeds.shapes_claim
theorem rangeSeedsCodes : Range.Seeds.Codes := Range.Seeds.codes_claim
theorem rangeSeedsForgers : Range.Seeds.Forgers := Range.Seeds.forgers_claim
theorem rangeSeedsLifts : Range.Seeds.Lifts := Range.Seeds.lifts_claim
theorem rangeLists : Range.Lists.Unforgeable := Range.Lists.unforgeable
theorem rangeListsSteps : Range.Lists.Steps := Range.Lists.steps_claim
theorem rangeListsFactor : Range.Lists.Factor := Range.Lists.factor_claim
theorem rangeListsShapes : Range.Lists.Shapes := Range.Lists.shapes_claim
theorem rangeListsCodes : Range.Lists.Codes := Range.Lists.codes_claim
theorem rangeListsForgers : Range.Lists.Forgers := Range.Lists.forgers_claim
theorem rangeListsLifts : Range.Lists.Lifts := Range.Lists.lifts_claim
theorem flurryLeak : Leak.Bridged := Leak.bridged
theorem flurryLeakTerm : Leak.TermSmall := Leak.small_claim
theorem flurryLeakKept : Leak.SimulatorKeeps := Leak.kept_claim
theorem flurryLeakLifts : Leak.Lifts := Leak.lifts_of Superposed.row
theorem flurry : Flurry.Unforgeable := Flurry.unforgeable
theorem flurrySteps : Flurry.StepCounts := Flurry.steps_claim
theorem flurryFactor : Flurry.Factor := Flurry.factor_claim
theorem flurryShapes : Flurry.Shapes := Flurry.shapes_claim
theorem flurryCodes : Flurry.Coding := Flurry.coding_claim
theorem flurryWorlds : Flurry.Worlds := Flurry.worlds_claim
theorem flurrySmallCalls : Flurry.SmallCalls := Flurry.small_calls fun _ _ => Flurry.simLaws
theorem flurryLifts : Flurry.Lifts := Flurry.lifts_claim
theorem boxes : Ladder.Boxes := Ladder.boxes
theorem noise : Ladder.Noise := Ladder.noise_claim
theorem gaussians : Ladder.Gaussians := Ladder.gaussians_claim
theorem noiseAt : Ladder.NoiseAt := Ladder.noiseAt_claim
theorem gaussiansAt : Ladder.GaussiansAt := Ladder.gaussiansAt_claim
namespace Top
theorem unbounded : Controls.Unbounded := Controls.unbounded
theorem advice : Controls.Advice := Controls.advice
theorem calls : Controls.Calls := Controls.calls
theorem oracleSearch : Controls.OracleSearch := Controls.oracleSearch
theorem heldSearch : Controls.HeldSearch := Controls.heldSearch
theorem loops : Controls.Loops := Controls.loops
theorem growth : Controls.Growth := Controls.growth
theorem sharing : Controls.Sharing := Controls.sharing
theorem codes : Controls.Codes := Controls.codes
theorem sound : Controls.Sound := Controls.sound
theorem refused : Controls.Refused := Controls.refused
theorem paid : Controls.Paid := Controls.paid
theorem duties : Controls.Duties := Controls.duties
theorem factor : Ladder.Factor := Ladder.factor
theorem factorKept : Ladder.FactorKept := Ladder.factorKept
theorem noLookAhead : Ladder.NoLookAhead := Ladder.noLookAhead
theorem carryPaid : Ladder.CarryPaid := Ladder.carryPaid
theorem throughCarry : Ladder.ThroughCarry := Ladder.throughCarry
theorem rehashing : Ladder.Rehashing := Ladder.rehashing
theorem shapes : Ladder.Shapes := Ladder.shapes
theorem valued : Kept.Valued := Kept.valued
theorem tables : Kept.Tables := Kept.tables
theorem drawing : Kept.Drawing := Kept.drawing
theorem strings : Circuit.Strings := Circuit.strings
theorem tags : Circuit.Tags := Circuit.tags
theorem row : Superposed.Row := Superposed.row
theorem ladders : Superposed.Ladders := Superposed.ladders
theorem usual : Superposed.Usual := Superposed.usual
theorem laddersUnroll : Superposed.LaddersUnroll := Superposed.laddersUnroll
theorem coded : Superposed.Coded := Superposed.coded
theorem wide : Superposed.Wide := Superposed.wide
end Top
end Cost
