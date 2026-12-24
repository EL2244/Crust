import Faest.Spec.Components
import Faest.Spec.IdealCipher
import Faest.Spec.IdealForgery
import Faest.Spec.IdealGuessing
import Faest.Spec.IdealSanity
import Faest.Spec.KeyLoop
import Faest.Spec.Levels
import Faest.Spec.NoCounter
import Faest.Spec.QGuess
import Faest.Spec.QIdealCipher
import Faest.Spec.QIdealForgery
import Faest.Spec.QIdealSanity
import Faest.Spec.QNoCounter
import Faest.Spec.QSUF
import Faest.Spec.QStatement
import Faest.Spec.Separation
import Faest.Spec.Statement
import Potluck.Spec.Binding
import Potluck.Spec.BlackBox
import Potluck.Spec.BlackBoxPred
import Potluck.Spec.BlackBoxThreshold
import Potluck.Spec.BlackBoxV3
import Potluck.Spec.Counters
import Potluck.Spec.Deployment
import Potluck.Spec.Levels
import Potluck.Spec.NoCounter
import Potluck.Spec.QuantumSign
import Potluck.Spec.QuantumSignSanity
import Potluck.Spec.QuantumStatement
import Potluck.Spec.QuantumStatic
import Potluck.Spec.QuantumThreshold
import Potluck.Spec.Sanity
import Potluck.Spec.SingleClosed
import Potluck.Spec.SingleStatement
import Potluck.Spec.SingleUse
import Potluck.Spec.Statement
import Potluck.Spec.StaticSanity
import Potluck.Spec.StaticSketch
import Potluck.Spec.StaticStatement
import Potluck.Spec.ThresholdStatement
import Potluck.Spec.TightIdeal
import Potluck.Spec.TightStatement
import Potluck.Spec.UnmodifiedClosed
import Potluck.Spec.UnmodifiedDirect
import Potluck.Spec.UnmodifiedROM
import Potluck.Spec.WideCounters
import Rep3.Spec.AdaptiveGame
import Rep3.Spec.AdaptiveQuantum
import Rep3.Spec.Callers
import Rep3.Spec.Completeness
import Rep3.Spec.Composition
import Rep3.Spec.Counters
import Rep3.Spec.EndToEnd
import Rep3.Spec.Example
import Rep3.Spec.Forest
import Rep3.Spec.FromOrdinary
import Rep3.Spec.IdealStreams
import Rep3.Spec.KeccakCircuit
import Rep3.Spec.KeyGenLaw
import Rep3.Spec.KeyGenListing
import Rep3.Spec.Layouts
import Rep3.Spec.ListingChecks
import Rep3.Spec.ListingStatement
import Rep3.Spec.Plans
import Rep3.Spec.QuantumComposition
import Rep3.Spec.SboxStatement
import Rep3.Spec.Sboxes
import Rep3.Spec.Statement
import Rep3.Spec.StreamBudget
import Rep3.Spec.StreamLengths
import Rep3.Spec.Streams
import Rep3.Spec.TwoLayers
import Shamir.Spec.AdaptiveGame
import Shamir.Spec.AdaptiveQuantum
import Shamir.Spec.Completeness
import Shamir.Spec.Composition
import Shamir.Spec.Concrete
import Shamir.Spec.Counters
import Shamir.Spec.DeploymentPins
import Shamir.Spec.HonestRun
import Shamir.Spec.KeyGenLaw
import Shamir.Spec.KeyGenListing
import Shamir.Spec.Menus
import Shamir.Spec.Polynomials
import Shamir.Spec.PresignListing
import Shamir.Spec.QuantumComposition
import Shamir.Spec.Statement
import Shamir.Spec.StreamBudget
import Shamir.Spec.Witnesses
/-! # The claims

Each claim joins closed propositions of the `Spec` folders, and `Solution.lean` has a theorem of the same name.
A claim of security bounds a forger by the advantages of explicit reductions, and SOUNDNESS.md gives the assumptions
and values on which each claim rests. This file imports `Spec` files alone. -/
namespace Challenge
open Faest

/-! ## FAEST v3 -/

/-- FAEST v3 is unforgeable, for all twelve parameter sets. -/
def v3_unforgeable : Prop :=
  EufCma ∧ EufCmaMU ∧ EufCmaPRP ∧ EufCmaAES ∧ ChosenRho ∧ Unmodified.SameBound ∧ Unmodified.SameBoundChosenRho

/-- It is strongly unforgeable. -/
def v3_strongly_unforgeable : Prop :=
  SufCma ∧ SufCmaMU

/-- Both hold for quantum forgers. -/
def v3_quantum : Prop :=
  QEufCma ∧ QEufCmaDet ∧ QEufCmaSecret ∧ QSufCma ∧ QSufCmaDet ∧ QSufCmaSecret ∧ QCmaG ∧ QCmaDetG ∧ QCmaSecretG

/-- The oracle calls of the reductions are bounded. -/
def v3_resources : Prop :=
  Resources ∧ QResources ∧ QSufResources ∧ QGuessResources ∧ ReductionsIdeal ∧ QTreeReductions

/-- Honest signatures verify, and the search for a counter rarely fails. -/
def v3_correct : Prop :=
  Correctness ∧ SignFails ∧ SomeSignFails ∧ SomeSignFailsUnbounded ∧ QSomeSignFails ∧ NoSignFails

/-- The constraints hold exactly for valid keys, the regenerated tables meet the hypotheses, and the key loop gives `keyGen`. -/
def v3_components : Prop :=
  ConstraintsExact ∧ ConstraintsDegree ∧ RegenTablesOK ∧ KeyLoop

/-- Values for the assumptions with an ideal cipher. -/
def ideal_values : Prop :=
  IdealOW ∧ IdealPRG ∧ IdealMU ∧ IdealTree ∧ IdealTreeOpened ∧ IdealInj ∧ IdealSPR ∧ IdealPRP ∧ IdealUnguessable

/-- Values for A1 to A4 for calls in superposition, and two lemmas behind them. -/
def ideal_values_quantum : Prop :=
  AvgO2H ∧ Resample ∧ QIdealMUPerm ∧ QIdealMU ∧ QIdealTree ∧ QIdealTreeZero ∧ QIdealMUFirst ∧ QIdealPRP ∧
  QIdealMUKeys ∧ QIdealPRG ∧ QIdealInj ∧ QIdealInjCube ∧ QIdealSPR ∧ QIdealSPRFixed ∧ QIdealSPRInj

/-- Classical security levels. -/
def v3_levels : Prop :=
  Concrete ∧ StatNumbers ∧ ForgeryIdeal ∧ LevelsIdeal

/-- Quantum security levels. -/
def v3_quantum_levels : Prop :=
  QConcrete ∧ QSufConcrete ∧ QConcreteG ∧ QSufConcreteG ∧ QLevelsIdeal ∧ QIdealNumbers ∧ QIdealValuesRows

/-- Relative to an oracle, single-key security holds and A2* fails. -/
def separation : Prop :=
  SeparationOracle ∧ SeparationTree ∧ SeparationNumbers ∧ BrkPRP ∧ BrkBreaksHiding

/-- The same loss for unforgeability, unless the other terms are large. -/
def separation_forgery : Prop :=
  Separation ∧ SeparationAny ∧ BrkAttack ∧ BrkRecovers ∧ BrkSimulated ∧ BrkHarmless ∧ BrkOneWay

/-! ## FAEST′ -/

/-- FAEST′ with presignatures is strongly unforgeable. -/
def prime_unforgeable : Prop :=
  PreUnforgeable ∧ PreUnforgeableMU ∧ PreUnforgeablePRP ∧ PreUnforgeableAES ∧ PreUnforgeableClosed

/-- Its classical security levels. -/
def prime_levels : Prop :=
  PreConcrete ∧ PreLinear ∧ PreStatNumbers

/-- Its signatures verify, and the search for a counter rarely fails. -/
def prime_correct : Prop :=
  Checks.SignaturesVerify ∧ Checks.SigningSucceeds ∧ PreSomeSignFails ∧ QPreSomeSignFails ∧ FewHashesLackCounters ∧
  FewMixedHashesLackCounters

/-- Unforgeability for quantum forgers, for a key used only through presignatures. -/
def prime_quantum : Prop :=
  QPreUnforgeable ∧ QPreUnforgeablePRP ∧ QPrePaperForm ∧ Tight.Unforgeable

/-- The same with ordinary signatures too. -/
def prime_quantum_signing : Prop :=
  QSignRandomised ∧ QSignChosen ∧ Tight.WithSigning ∧ QLeafClash ∧ Quantum.Sanity.IdealLeaf

/-- Quantum security levels. -/
def prime_quantum_levels : Prop :=
  QPreNumbers ∧ QSignNumbers ∧ QSignNumbersPRP ∧ QSignNumbersIdeal ∧ Tight.Numbers ∧ Tight.NumbersIdeal ∧
  Tight.SignNumbers ∧ Tight.SignNumbersIdeal ∧ Tight.ThresholdNumbers ∧ Tight.ThresholdNumbersIdeal

/-- Forging with presignatures reduces to ordinary forging. -/
def prime_from_ordinary : Prop :=
  PreToOrdinary ∧ Unpredictable

/-- Attacks made without presignatures transfer to randomised v3. -/
def prime_to_v3 : Prop :=
  BlackBox.V3.KeyRecoveryTransfers ∧ BlackBox.V3.ForgeryTransfers ∧ BlackBox.V3.WidthZeroIsV3 ∧
  BlackBox.V3.WideSignFails

/-- A signature is bound to one message. -/
def prime_binding : Prop :=
  Binding.MessageBound

/-- The oracle calls of the reductions are bounded. -/
def prime_resources : Prop :=
  PreResources ∧ QPreResources ∧ QSignResources ∧ Tight.Resources ∧ Tight.SignResources ∧ PreToOrdinaryResources ∧
  UnpredictableResources ∧ BlackBox.V3.Resources

/-! ## Potluck with an ideal MPC -/

/-- Potluck reduces to the single signer, under static corruptions. -/
def potluck_static : Prop :=
  Static.Unforgeable ∧ Static.QToPre ∧ Static.QToPreROM ∧ Static.SketchFits ∧ Static.CodesAreSafe ∧
  Static.NormalFormIsPublic

/-- The same under adaptive corruptions. -/
def potluck_adaptive : Prop :=
  ThresholdToPre ∧ QThresholdToPre ∧ QThresholdToPreROM

/-- Compositions with the bounds for the single signer. -/
def potluck_composed : Prop :=
  ThresholdUnforgeable ∧ Static.QUnforgeable ∧ QThresholdUnforgeable ∧ Tight.Threshold ∧ ThresholdFromOrdinary ∧
  StaticFromOrdinary ∧ Static.QNumbers

/-- The protocol signs, with the single signer's distribution, and rarely lacks a counter. -/
def potluck_correct : Prop :=
  Round2Fails ∧ Static.Round2Fails ∧ Checks.ProtocolWorks ∧ Checks.SameDistribution ∧ Static.Sanity.SameDistribution

/-- Some kinds of oracle call of the reductions are bounded. -/
def potluck_resources : Prop :=
  Static.Resources ∧ Static.QCosts ∧ ThresholdResources ∧ QThresholdResources

/-- Each of three rules gives single use. -/
def single_use : Prop :=
  SingleUseDigests ∧ SingleUseMessages ∧ SingleUseExact ∧ QSingleUseDigests ∧ RulesSuffice ∧
  Static.RulesGiveSingleUse ∧ Static.QRulesGiveSingleUse ∧ Static.RulesSuffice ∧ Static.QRulesSuffice ∧
  Rep3.E2E.RulesGiveSingleUse ∧ Shamir.E2E.Pins.RulesGiveSingleUse

/-- With records, callers under rule (b) or (c) enforce single use against classical forgers. -/
def callers : Prop :=
  CallersSuffice ∧ Static.CallersSuffice

/-- Direct signing for unmodified v3 reduces to the unforgeability of v3. -/
def direct_signing : Prop :=
  Unmodified.DirectUnforgeable ∧ Unmodified.DirectClosed ∧ Unmodified.DirectStuck ∧ Unmodified.DirectFails ∧
  Unmodified.DirectNotStuck ∧ Unmodified.DirectNumbers ∧ Unmodified.DirectResources ∧ Unmodified.DirectWorks

/-! ## The three-party MPC -/

/-- The three-party MPC realises the ideal one. -/
def rep3_secure : Prop :=
  Rep3.Three.Secure

/-- Honest parties finish or rarely all stop, and they rarely lack a key or a counter. -/
def rep3_finishes : Prop :=
  Rep3.Three.Finishes ∧ Rep3.Three.RarelyStops ∧ Rep3.Three.PresignRarelyStops ∧ Rep3.Three.KeyGenRarelyStops ∧
  Rep3.E2E.KeyGenLaw ∧ Rep3.E2E.NoCallFails ∧ Rep3.E2E.OracleCallFails

/-- Potluck with this MPC reduces to the single signer. -/
def rep3_unforgeable : Prop :=
  Rep3.E2E.Unforgeable ∧ Rep3.E2E.QuantumUnforgeable ∧ Rep3.E2E.AdaptiveUnforgeable ∧
  Rep3.E2E.QuantumAdaptiveUnforgeable

/-- The same behind callers with records under rule (b) or (c). -/
def rep3_callers : Prop :=
  Rep3.E2E.CallersSuffice ∧ Rep3.E2E.QuantumCallersSuffice ∧ Rep3.E2E.OracleCallersSuffice ∧
  Rep3.E2E.Adaptive.CallersSuffice ∧ Rep3.E2E.Adaptive.QuantumCallersSuffice ∧ Rep3.E2E.UnforgeableBehindCallers

/-- The steps of the reduction, for any protocol that realises the ideal MPC. -/
def rep3_composition : Prop :=
  Rep3.E2E.Composes ∧ Rep3.E2E.QuantumComposes ∧ Rep3.E2E.Resources ∧ Rep3.E2E.QuantumResources ∧
  Rep3.E2E.Adaptive.Guessing ∧ Rep3.E2E.Adaptive.QuantumGuessing ∧ Rep3.E2E.Adaptive.AdaptiveComposes ∧
  Rep3.E2E.Adaptive.QuantumAdaptiveComposes

/-- Explicit listings and plans meet the hypotheses. -/
def rep3_listings : Prop :=
  Rep3.PresignListingValid ∧ Rep3.KeyGenListingValid ∧ Rep3.E2E.OurListingsQualify ∧ Rep3.E2E.TuningsExist ∧
  Rep3.Three.ImplementedPlanValid ∧ Rep3.Three.ImplementedFormKeeps ∧ Rep3.Sbox.CircuitsValid ∧
  Rep3.TwoLayersIdentity ∧ Rep3.E2E.LayoutsRealise ∧ Rep3.E2E.LayoutsQualify ∧ Rep3.E2E.PrintedOrder ∧
  Rep3.E2E.WeightedShares

/-- Their rounds and products. -/
def rep3_costs : Prop :=
  Rep3.PresignRounds ∧ Rep3.PrintedRounds ∧ Rep3.ForestDepths ∧ Rep3.KeccakCosts ∧ Rep3.Sbox.DirectCost ∧
  Rep3.Sbox.OneRoundCost ∧ Rep3.TwoLayersCost

/-- The streams are short enough for counter mode, whose value is proved for an ideal cipher. -/
def rep3_streams : Prop :=
  Rep3.E2E.IdealStreams ∧ Rep3.E2E.StreamsAreShort ∧ Rep3.E2E.StreamBudget ∧ Rep3.E2E.SlackSuffices ∧
  Rep3.E2E.OurStreamsArePriced ∧ Rep3.E2E.DistinctBlocks ∧ Rep3.E2E.SlackAbsorbs

/-- Three parties, down to ordinary unforgeability of FAEST′. -/
def rep3_from_ordinary : Prop :=
  Rep3.E2E.FromOrdinary ∧ Rep3.E2E.FromOrdinaryNumbers ∧ Rep3.E2E.FromOrdinaryResources

/-- The end-to-end example for EM-128, with this MPC and with an ideal one. -/
def rep3_example : Prop :=
  Rep3.E2E.Example ∧ ThresholdLinear

/-! ## The MPC for larger committees -/

/-- The MPC for 3 to 63 parties realises the ideal one. -/
def shamir_secure : Prop :=
  Shamir.Secure ∧ Shamir.SecureShamir ∧ Shamir.PolynomialLaws ∧ Shamir.ShamirLaws

/-- Honest parties finish or rarely all stop. They rarely lack a key, and never a counter under a hash that has counters. -/
def shamir_finishes : Prop :=
  Shamir.Finishes ∧ Shamir.RarelyStops ∧ Shamir.E2E.Honest.HonestRunSigns ∧ Shamir.E2E.KeyGenLaw ∧
  Shamir.E2E.NoCallFails

/-- Potluck with this MPC reduces to the single signer. -/
def shamir_unforgeable : Prop :=
  Shamir.E2E.Unforgeable ∧ Shamir.E2E.QuantumUnforgeable ∧ Shamir.E2E.Adaptive.AdaptiveUnforgeable ∧
  Shamir.E2E.Adaptive.QuantumAdaptiveUnforgeable

/-- The steps of that reduction. -/
def shamir_composition : Prop :=
  Shamir.E2E.Composes ∧ Shamir.E2E.QuantumComposes ∧ Shamir.E2E.Resources ∧ Shamir.E2E.QuantumResources ∧
  Shamir.E2E.Adaptive.GuessCount ∧ Shamir.E2E.Adaptive.Guessing ∧ Shamir.E2E.Adaptive.QuantumGuessing ∧
  Shamir.E2E.Adaptive.AdaptiveComposes ∧ Shamir.E2E.Adaptive.QuantumAdaptiveComposes

/-- Explicit listings meet the hypotheses. -/
def shamir_listings : Prop :=
  Shamir.PresignListingValid ∧ Shamir.KeyGenListingValid ∧ Shamir.E2E.MenuExists ∧ Shamir.E2E.DeploymentExists ∧
  Shamir.E2E.ClosedDeployments

/-- The streams are short enough for counter mode. -/
def shamir_streams : Prop :=
  Shamir.E2E.StreamBudget ∧ Shamir.E2E.StreamCount ∧ Shamir.E2E.SlackSuffices ∧ Shamir.E2E.OurStreamsArePriced

end Challenge
