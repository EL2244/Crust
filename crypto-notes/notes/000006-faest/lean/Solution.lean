import Challenge
import Faest.Main
import Faest.QAll
import Faest.Proof.KeyLoop
import Faest.Proof.Levels
import Faest.Proof.LevelsIdle
import Faest.Proof.IdealAll
import Faest.QProof.IcmAll
import Faest.Proof.Sanity
import Faest.Proof.SepAll
import Potluck.All
import Rep3.All
import Shamir.All
/-! # The claims of Challenge.lean, proved under the same names -/
namespace Solution
open Faest

theorem v3_unforgeable : Challenge.v3_unforgeable :=
  ⟨eufCma, eufCmaMU, eufCmaPRP, eufCmaAES, chosenRho, Unmodified.sameBound, Unmodified.sameBoundChosenRho⟩

theorem v3_strongly_unforgeable : Challenge.v3_strongly_unforgeable :=
  ⟨sufCma, sufCmaMU⟩

theorem v3_quantum : Challenge.v3_quantum :=
  ⟨qEufCma, qEufCmaDet, qEufCmaSecret, qSufCma, qSufCmaDet, qSufCmaSecret, qCmaG, qCmaDetG, qCmaSecretG⟩

theorem v3_resources : Challenge.v3_resources :=
  ⟨resources, qResources, qSufResources, qGuessResources, reductionsIdeal, QI.Pins.qTreeReductions⟩

theorem v3_correct : Challenge.v3_correct :=
  ⟨correctness', signFails, someSignFails, someSignFailsUnbounded, qSomeSignFails, noSignFails⟩

theorem v3_components : Challenge.v3_components :=
  ⟨constraintsExact, constraintsDegree, regenTablesOK, keyLoop⟩

theorem ideal_values : Challenge.ideal_values :=
  ⟨idealOW, idealPRG, idealMU, idealTree, idealTreeOpened, idealInj, idealSPR, idealPRP, idealUnguessable⟩

theorem ideal_values_quantum : Challenge.ideal_values_quantum :=
  ⟨QI.avgO2H, QI.resample, qIdealMUPerm, qIdealMU, qIdealTree, qIdealTreeZero, qIdealMUFirst, QI.qIdealPRP,
  qIdealMUKeys, qIdealPRG, qIdealInj, qIdealInjCube, qIdealSPR, qIdealSPRFixed, qIdealSPRInj⟩

theorem v3_levels : Challenge.v3_levels :=
  ⟨concrete, statNumbers, forgeryIdeal, levelsIdeal⟩

theorem v3_quantum_levels : Challenge.v3_quantum_levels :=
  ⟨qConcrete, qSufConcrete, qConcreteG, qSufConcreteG, qLevelsIdeal, QI.qIdealNumbers, QI.Pins.qIdealValuesRows⟩

theorem separation : Challenge.separation :=
  ⟨Sep.separationOracle, Sep.separationTree, separationNumbers, Sep.brkPRP, Sep.brkBreaksHiding⟩

theorem separation_forgery : Challenge.separation_forgery :=
  ⟨Sep.separation, Sep.separationAny, Sep.brkAttack, Sep.brkRecovers, Sep.brkSimulated, Sep.brkHarmless,
  Sep.brkOneWay⟩

theorem prime_unforgeable : Challenge.prime_unforgeable :=
  ⟨preUnforgeable, preUnforgeableMU, preUnforgeablePRP, preUnforgeableAES, preUnforgeableClosed⟩

theorem prime_levels : Challenge.prime_levels :=
  ⟨preConcrete, preLinear, preStatNumbers⟩

theorem prime_correct : Challenge.prime_correct :=
  ⟨Checks.signaturesVerify, Checks.signingSucceeds, preSomeSignFails, qPreSomeSignFails, fewHashesLackCounters,
  fewMixedHashesLackCounters⟩

theorem prime_quantum : Challenge.prime_quantum :=
  ⟨qPreUnforgeable, qPreUnforgeablePRP, qPrePaperForm, Tight.unforgeable⟩

theorem prime_quantum_signing : Challenge.prime_quantum_signing :=
  ⟨qSignRandomised, qSignChosen, Tight.withSigning, qLeafClash, Quantum.Sanity.idealLeaf⟩

theorem prime_quantum_levels : Challenge.prime_quantum_levels :=
  ⟨qPreNumbers, qSignNumbers, qSignNumbersPRP, qSignNumbersIdeal, Tight.numbers, Tight.numbersIdeal,
  Tight.signNumbers, Tight.signNumbersIdeal, Tight.thresholdNumbers, Tight.thresholdNumbersIdeal⟩

theorem prime_from_ordinary : Challenge.prime_from_ordinary :=
  ⟨preToOrdinary, unpredictable⟩

theorem prime_to_v3 : Challenge.prime_to_v3 :=
  ⟨BlackBox.V3.keyRecoveryTransfers, BlackBox.V3.forgeryTransfers, BlackBox.V3.widthZeroIsV3,
  BlackBox.V3.wideSignFails⟩

theorem prime_binding : Challenge.prime_binding :=
  Binding.messageBound

theorem prime_resources : Challenge.prime_resources :=
  ⟨preResources, qPreResources, qSignResources, Tight.resources, Tight.signResources, preToOrdinaryResources,
  unpredictableResources, BlackBox.V3.resources⟩

theorem potluck_static : Challenge.potluck_static :=
  ⟨Static.unforgeable, Static.qToPre, Static.qToPreROM, Static.sketchFits, Static.codesAreSafe,
  Static.normalFormIsPublic⟩

theorem potluck_adaptive : Challenge.potluck_adaptive :=
  ⟨thresholdToPre, qThresholdToPre, qThresholdToPreROM⟩

theorem potluck_composed : Challenge.potluck_composed :=
  ⟨thresholdUnforgeable, Static.qUnforgeable, qThresholdUnforgeable, Tight.threshold, thresholdFromOrdinary,
  staticFromOrdinary, Static.qNumbers⟩

theorem potluck_correct : Challenge.potluck_correct :=
  ⟨round2Fails, Static.round2Fails, Checks.protocolWorks, Checks.sameDistribution, Static.Sanity.sameDistribution⟩

theorem potluck_resources : Challenge.potluck_resources :=
  ⟨Static.resources, Static.qCosts, thresholdResources, qThresholdResources⟩

theorem single_use : Challenge.single_use :=
  ⟨singleUseDigests, singleUseMessages, singleUseExact, qSingleUseDigests, rulesSuffice, Static.rulesGiveSingleUse,
  Static.qRulesGiveSingleUse, Static.rulesSuffice, Static.qRulesSuffice, Rep3.E2E.rulesGiveSingleUse,
  Shamir.E2E.Pins.rulesGiveSingleUse⟩

theorem callers : Challenge.callers :=
  ⟨callersSuffice, Static.callersSuffice⟩

theorem direct_signing : Challenge.direct_signing :=
  ⟨Unmodified.directUnforgeable, Unmodified.directClosed, Unmodified.directStuck, Unmodified.directFails,
  Unmodified.directNotStuck, Unmodified.directNumbers, Unmodified.directResources, Unmodified.directWorks⟩

theorem rep3_secure : Challenge.rep3_secure :=
  Rep3.Three.secure

theorem rep3_finishes : Challenge.rep3_finishes :=
  ⟨Rep3.Three.finishes, Rep3.Three.rarelyStops, Rep3.Three.presignRarelyStops, Rep3.Three.keyGenRarelyStops,
  Rep3.E2E.keyGenLaw, Rep3.E2E.noCallFails, Rep3.E2E.oracleCallFails⟩

theorem rep3_unforgeable : Challenge.rep3_unforgeable :=
  ⟨Rep3.E2E.unforgeable, Rep3.E2E.quantumUnforgeable, Rep3.E2E.adaptiveUnforgeable,
  Rep3.E2E.quantumAdaptiveUnforgeable⟩

theorem rep3_callers : Challenge.rep3_callers :=
  ⟨Rep3.E2E.callersSuffice, Rep3.E2E.quantumCallersSuffice, Rep3.E2E.oracleCallersSuffice,
  Rep3.E2E.Adaptive.callersSuffice, Rep3.E2E.Adaptive.quantumCallersSuffice, Rep3.E2E.unforgeableBehindCallers⟩

theorem rep3_composition : Challenge.rep3_composition :=
  ⟨Rep3.E2E.composes, Rep3.E2E.quantumComposes, Rep3.E2E.resources, Rep3.E2E.quantumResources,
  Rep3.E2E.Adaptive.guessingWorks, Rep3.E2E.Adaptive.quantumGuessingWorks, Rep3.E2E.Adaptive.adaptiveComposes,
  Rep3.E2E.Adaptive.quantumAdaptiveComposes⟩

theorem rep3_listings : Challenge.rep3_listings :=
  ⟨Rep3.presignListingValid, Rep3.keyGenListingValid, Rep3.E2E.ourListingsQualify, Rep3.E2E.tuningsExist,
  Rep3.Three.implementedPlanValid, Rep3.Three.implementedFormKeeps, Rep3.Sbox.circuitsValid, Rep3.twoLayersIdentity,
  Rep3.E2E.layoutsRealise, Rep3.E2E.layoutsQualify, Rep3.E2E.printedOrder, Rep3.E2E.weightedShares⟩

theorem rep3_costs : Challenge.rep3_costs :=
  ⟨Rep3.presignRounds, Rep3.printedRounds, Rep3.forestDepths, Rep3.keccakCosts, Rep3.Sbox.directCost,
  Rep3.Sbox.oneRoundCost, Rep3.twoLayersCost⟩

theorem rep3_streams : Challenge.rep3_streams :=
  ⟨Rep3.E2E.idealStreams, Rep3.E2E.streamsAreShort, Rep3.E2E.streamBudget, Rep3.E2E.slackSuffices,
  Rep3.E2E.ourStreamsArePriced, Rep3.E2E.distinctBlocks, Rep3.E2E.slackAbsorbs⟩

theorem rep3_from_ordinary : Challenge.rep3_from_ordinary :=
  ⟨Rep3.E2E.fromOrdinary, Rep3.E2E.fromOrdinaryNumbers, Rep3.E2E.fromOrdinaryResources⟩

theorem rep3_example : Challenge.rep3_example :=
  ⟨Rep3.E2E.e2eExample, thresholdLinear⟩

theorem shamir_secure : Challenge.shamir_secure :=
  ⟨Shamir.secure, Shamir.secureShamir, Shamir.polynomialLaws, Shamir.shamirLaws⟩

theorem shamir_finishes : Challenge.shamir_finishes :=
  ⟨Shamir.finishes, Shamir.rarelyStops, Shamir.E2E.Honest.honestRunSigns, Shamir.E2E.keyGenLaw,
  Shamir.E2E.noCallFails⟩

theorem shamir_unforgeable : Challenge.shamir_unforgeable :=
  ⟨Shamir.E2E.unforgeable, Shamir.E2E.quantumUnforgeable, Shamir.E2E.Adaptive.adaptiveUnforgeable,
  Shamir.E2E.Adaptive.quantumAdaptiveUnforgeable⟩

theorem shamir_composition : Challenge.shamir_composition :=
  ⟨Shamir.E2E.composes, Shamir.E2E.quantumComposes, Shamir.E2E.resources, Shamir.E2E.quantumResources,
  Shamir.E2E.Adaptive.guessCount, Shamir.E2E.Adaptive.guessingWorks, Shamir.E2E.Adaptive.quantumGuessingWorks,
  Shamir.E2E.Adaptive.adaptiveComposes, Shamir.E2E.Adaptive.quantumAdaptiveComposes⟩

theorem shamir_listings : Challenge.shamir_listings :=
  ⟨Shamir.presignListingValid, Shamir.keyGenListingValid, Shamir.E2E.menuExists, Shamir.E2E.deploymentExists,
  Shamir.E2E.closedDeployments⟩

theorem shamir_streams : Challenge.shamir_streams :=
  ⟨Shamir.E2E.streamBudget, Shamir.E2E.streamCount, Shamir.E2E.slackSuffices, Shamir.E2E.ourStreamsArePriced⟩

end Solution
