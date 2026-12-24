import Selection.Challenge
import Selection.All
/-! # The claims of Challenge.lean, proved under the same names -/
namespace Solution
open Selection

theorem protocol_to_signer : Challenge.protocol_to_signer :=
  ⟨Protocol.unforgeable, Protocol.reductionCalls, Protocol.reductionHashCalls, Protocol.singleUseInOnePass⟩

theorem signer_to_key_only : Challenge.signer_to_key_only :=
  ⟨Single.preFromKeyOnly, Single.hashCalls, Single.otherCalls, Single.guessTermLevel⟩

theorem two_algorithms : Challenge.two_algorithms :=
  ⟨Single.preFromKeyOnlyKinds, Single.askerOnList⟩

theorem protocol_correct : Challenge.protocol_correct :=
  Protocol.Sanity.sameDistribution

theorem single_use : Challenge.single_use :=
  ⟨Protocol.rulesGiveSingleUse, Protocol.wrapperCalls⟩

theorem key_check : Challenge.key_check :=
  ⟨Protocol.keyCheckSound, Protocol.Sanity.degreesFit⟩

theorem digests : Challenge.digests :=
  ⟨Single.stringsFromMessages, Single.digestCalls, MqomOne.stringIgnored⟩

theorem birthday : Challenge.birthday :=
  Single.toyPublic

theorem compositions : Challenge.compositions :=
  ⟨Protocol.unforgeableOnBox, Protocol.deployedUnforgeable, Protocol.unforgeableROM, Protocol.deployedROM⟩

theorem hidden_calls : Challenge.hidden_calls :=
  ⟨Ratio.hiddenCalls, Ratio.freshCalls, Ratio.hiddenCallsKinds, Ratio.inAdvanceCalls⟩

theorem trees_from_prf : Challenge.trees_from_prf :=
  ⟨Seeds.zkFromPrf, Seeds.zkFromOneKey, Seeds.zkIsTree, Seeds.treeHybrids, Seeds.prfFromOneKey, Seeds.reductionCalls⟩

theorem trees_ideal : Challenge.trees_ideal :=
  ⟨Seeds.zkIdeal, Seeds.treeIdealBound, Seeds.prfIdeal⟩

theorem trees_hashed : Challenge.trees_hashed :=
  ⟨Seeds.zkHashed, Seeds.treeHashed, Seeds.prfHashed, Seeds.boundGrows, Seeds.hashedFastLevel⟩

theorem sampling : Challenge.sampling :=
  ⟨Ratio.sharedLabels, Ratio.repeatedBlocks, Ratio.chooseBound, Ratio.lazySampling, Ratio.uniformStreams⟩

theorem schemes_correct : Challenge.schemes_correct :=
  ⟨Mqom.correct, MqomOne.correct, Sdith.correct, Mqom.correctSeeded, Mqom.simulatedVerifies,
  MqomOne.simulatedVerifies, Sdith.simulatedVerifies⟩

theorem schemes_sign : Challenge.schemes_sign :=
  ⟨Mqom.signs, MqomOne.signs, Sdith.signs⟩

theorem recomputation : Challenge.recomputation :=
  ⟨Mqom.preIsPreWith, Mqom.recOfSigner, Mqom.recCopies, Mqom.streamsBijective, Mqom.uniformIsSimulated,
  MqomOne.preIsPreWith, MqomOne.recOfSigner, MqomOne.recCopies, MqomOne.streamsBijective, MqomOne.uniformIsSimulated,
  Sdith.preIsPreWith, Sdith.recOfSigner, Sdith.recCopies, Sdith.streamsBijective, Sdith.treeFits, Sdith.compactFits⟩

theorem min_entropy : Challenge.min_entropy :=
  ⟨Mqom.minEntropy, Mqom.minEntropyTight, MqomOne.minEntropy, MqomOne.minEntropyTight, MqomOne.compactMinEntropy,
  Sdith.minEntropy, Sdith.minEntropyTight, Sdith.compactMinEntropy⟩

theorem tables_correlated : Challenge.tables_correlated :=
  ⟨Mqom.releasedIgnoresHidden, Mqom.releasedOfSigner, Mqom.releasedBijective, Mqom.twoOpenings⟩

theorem tables_one_tree : Challenge.tables_one_tree :=
  ⟨MqomOne.sameSignatures, MqomOne.tableReleases, MqomOne.pathLength, MqomOne.compactSize, MqomOne.compactDetermines,
  MqomOne.compactRecovers, Sdith.sameSignatures, Sdith.compactLength, Sdith.releasedIgnoresHidden,
  Sdith.releasedDetermines⟩

theorem verifiers : Challenge.verifiers :=
  ⟨Mqom.refusals, MqomOne.refusals, Sdith.acceptedMeans⟩

theorem mqom_correlated : Challenge.mqom_correlated :=
  ⟨Mqom.idealBound, Mqom.reductionCalls, Mqom.idealBoundFast, Mqom.idealBoundKinds, Mqom.ownerSigner⟩

theorem mqom_one_tree : Challenge.mqom_one_tree :=
  ⟨MqomOne.idealBound, MqomOne.compactIdealBound, MqomOne.compactIdealBoundFast, MqomOne.levels⟩

theorem mqom_instances : Challenge.mqom_instances :=
  ⟨Mqom.Uniform.uniformInstances, Mqom.Uniform.uniformCalls, Mqom.Uniform.uniformLevels⟩

theorem mqom_signer : Challenge.mqom_signer :=
  ⟨Mqom.preBoundFast, Mqom.forgerCalls, MqomOne.compactPreBoundFast, MqomOne.forgerCalls⟩

theorem mqom_deployed : Challenge.mqom_deployed :=
  ⟨Mqom.deployedIdeal, MqomOne.deployedIdeal⟩

theorem mqom_search : Challenge.mqom_search :=
  ⟨Mqom.grindingShare, Mqom.selWork, MqomOne.shareBound, MqomOne.selWork⟩

theorem sdith_form : Challenge.sdith_form :=
  ⟨Sdith.genGivesKeyPairs, Sdith.enoughWords, Sdith.wordsBelow, Sdith.constraintsVanish, Sdith.constraintsDegree,
  Sdith.deltaInvertible⟩

theorem sdith_from_prf : Challenge.sdith_from_prf :=
  ⟨Sdith.prfBound, Sdith.compactPrfBound, Sdith.prfReductions, Sdith.oneKeyReductions⟩

theorem sdith_ideal : Challenge.sdith_ideal :=
  ⟨Sdith.labelsFit, Sdith.idealBound, Sdith.compactIdealBound, Sdith.prfOfIdeal, Sdith.prfGamesIdeal,
  Sdith.oneKeyOfIdeal, Sdith.oneKeyLevel⟩

theorem sdith_search : Challenge.sdith_search :=
  ⟨Sdith.shareBound, Sdith.selCallsFromShare, Sdith.selCallsRandom, Sdith.selWork⟩

theorem sdith_signer : Challenge.sdith_signer :=
  ⟨Sdith.preIdeal, Sdith.compactPreIdeal⟩

theorem sdith_deployed : Challenge.sdith_deployed :=
  ⟨Sdith.deployedIdeal, Sdith.deployedLevel⟩

end Solution
