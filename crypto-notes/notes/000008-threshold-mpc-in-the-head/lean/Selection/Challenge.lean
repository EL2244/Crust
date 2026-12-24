import Selection.Spec.Cipher
import Selection.Spec.Composition
import Selection.Spec.Counting
import Selection.Spec.Digest
import Selection.Spec.Hidden
import Selection.Spec.HiddenKinds
import Selection.Spec.Lazy
import Selection.Spec.Mqom.Deployed
import Selection.Spec.Mqom.Ideal
import Selection.Spec.Mqom.Meaning
import Selection.Spec.Mqom.Seeded
import Selection.Spec.Mqom.Statements
import Selection.Spec.Mqom.Uniform
import Selection.Spec.Mqom.Whole
import Selection.Spec.MqomOne.Compact
import Selection.Spec.MqomOne.Deployed
import Selection.Spec.MqomOne.Ideal
import Selection.Spec.MqomOne.Levels
import Selection.Spec.MqomOne.Meaning
import Selection.Spec.MqomOne.Share
import Selection.Spec.MqomOne.Statements
import Selection.Spec.Owner
import Selection.Spec.Sdith.Compact
import Selection.Spec.Sdith.Deployed
import Selection.Spec.Sdith.Meaning
import Selection.Spec.Sdith.Share
import Selection.Spec.Sdith.Statements
import Selection.Spec.Seeds.Hashed
import Selection.Spec.Seeds.Ideal
import Selection.Spec.Seeds.Prf
import Selection.Spec.Single
import Selection.Spec.ThresholdSanity
import Selection.Spec.ThresholdStatement
import Selection.Spec.Toy
/-! # The claims

Each claim joins closed propositions of `Selection/Spec`, and `Solution.lean` has a theorem of the same name.
This file imports `Spec` files alone. -/
namespace Challenge
open Selection

/-! ## The class and the protocol -/

/-- Theorem 2(a): from the protocol to a single signer with public presignatures. -/
def protocol_to_signer : Prop :=
  Protocol.Unforgeable ∧ Protocol.ReductionCalls ∧ Protocol.ReductionHashCalls ∧ Protocol.SingleUseInOnePass

/-- Theorem 2(b): from that game to key-only forgery. -/
def signer_to_key_only : Prop :=
  PreFromKeyOnly ∧ HashCalls ∧ OtherCalls ∧ GuessTermLevel

/-- Part (b) if the owner presigns by another algorithm. -/
def two_algorithms : Prop :=
  PreFromKeyOnlyKinds ∧ AskerOnList

/-- The protocol gives the signatures of the single signer. -/
def protocol_correct : Prop :=
  Protocol.Sanity.SameDistribution

/-- Corollary 3: three rules give single use. -/
def single_use : Prop :=
  Protocol.RulesGiveSingleUse ∧ Protocol.WrapperCalls

/-- Proposition 4: the key check. -/
def key_check : Prop :=
  Protocol.KeyCheckSound ∧ Protocol.Sanity.DegreesFit

/-- Lemma 13: from strings to messages. -/
def digests : Prop :=
  StringsFromMessages ∧ DigestCalls ∧ MqomOne.StringIgnored

/-- Without a hidden input to the last hash, a birthday search forges in a small scheme. -/
def birthday : Prop :=
  ToyPublic

/-- The steps together, with the box and the callers. -/
def compositions : Prop :=
  Protocol.UnforgeableOnBox ∧ Protocol.DeployedUnforgeable ∧ Protocol.UnforgeableROM ∧ Protocol.DeployedROM

/-! ## Trees and the ideal cipher -/

/-- Lemma 9: calls of the cipher on unopened nodes. -/
def hidden_calls : Prop :=
  HiddenCalls ∧ FreshCalls ∧ HiddenCallsKinds ∧ InAdvanceCalls

/-- Theorem 8: bounds from pseudorandomness. -/
def trees_from_prf : Prop :=
  Seeds.ZkFromPrf ∧ Seeds.ZkFromOneKey ∧ Seeds.ZkIsTree ∧ Seeds.TreeHybrids ∧ Seeds.PrfFromOneKey ∧ Seeds.ReductionCalls

/-- Theorem 10(a): seeds as keys of an ideal cipher. -/
def trees_ideal : Prop :=
  Seeds.ZkIdeal ∧ Seeds.TreeIdeal ∧ Seeds.PrfIdeal

/-- Theorem 10(b): the same with hashed commitments. -/
def trees_hashed : Prop :=
  Seeds.ZkHashed ∧ Seeds.TreeHashed ∧ Seeds.PrfHashed ∧ Seeds.BoundGrows ∧ Seeds.HashedFastLevel

/-- Recurring values among independent samples, and lazy sampling of the cipher. -/
def sampling : Prop :=
  SharedLabels ∧ RepeatedBlocks ∧ ChooseBound ∧ LazySampling ∧ UniformStreams

/-! ## The schemes -/

/-- Definition 1: signatures verify if the search for a counter succeeds. -/
def schemes_correct : Prop :=
  Mqom.Correct ∧ MqomOne.Correct ∧ Sdith.Correct ∧ Mqom.CorrectSeeded ∧ Mqom.SimulatedVerifies ∧ MqomOne.SimulatedVerifies ∧
  Sdith.SimulatedVerifies

/-- With an ideal cipher, and random indices for one tree, a signature is made and verifies except with probability 2⁻¹⁰⁰⁰. -/
def schemes_sign : Prop :=
  Mqom.Signs ∧ MqomOne.Signs ∧ Sdith.Signs

/-- Lemma 6: recomputation from an opening, and the law of the simulator. -/
def recomputation : Prop :=
  Mqom.PreIsPreWith ∧ Mqom.RecOfSigner ∧ Mqom.RecCopies ∧ Mqom.StreamsBijective ∧ Mqom.UniformIsSimulated ∧
  MqomOne.PreIsPreWith ∧ MqomOne.RecOfSigner ∧ MqomOne.RecCopies ∧ MqomOne.StreamsBijective ∧ MqomOne.UniformIsSimulated ∧
  Sdith.PreIsPreWith ∧ Sdith.RecOfSigner ∧ Sdith.RecCopies ∧ Sdith.StreamsBijective ∧ Sdith.TreeFits ∧ Sdith.CompactFits

/-- Proposition 7: the min-entropy of the hidden value. -/
def min_entropy : Prop :=
  Mqom.MinEntropy ∧ Mqom.MinEntropyTight ∧ MqomOne.MinEntropy ∧ MqomOne.MinEntropyTight ∧ MqomOne.CompactMinEntropy ∧
  Sdith.MinEntropy ∧ Sdith.MinEntropyTight ∧ Sdith.CompactMinEntropy

/-- The compact table for correlated trees, and what two openings give away. -/
def tables_correlated : Prop :=
  Mqom.ReleasedIgnoresHidden ∧ Mqom.ReleasedOfSigner ∧ Mqom.ReleasedBijective ∧ Mqom.TwoOpenings

/-- The compact tables for one tree. -/
def tables_one_tree : Prop :=
  MqomOne.SameSignatures ∧ MqomOne.TableReleases ∧ MqomOne.PathLength ∧ MqomOne.CompactSize ∧ MqomOne.CompactDetermines ∧
  MqomOne.CompactRecovers ∧ Sdith.SameSignatures ∧ Sdith.CompactLength ∧ Sdith.ReleasedIgnoresHidden ∧
  Sdith.ReleasedDetermines

/-- What the verifiers refuse and what they have tested. -/
def verifiers : Prop :=
  Mqom.Refusals ∧ MqomOne.Refusals ∧ Sdith.AcceptedMeans

/-! ## Bounds for MQOM -/

/-- Theorem 12(a) and (c): correlated trees. -/
def mqom_correlated : Prop :=
  Mqom.IdealBound ∧ Mqom.ReductionCalls ∧ Mqom.IdealBoundFast ∧ Mqom.IdealBoundKinds ∧ Mqom.OwnerSigner

/-- Theorem 12(b): one tree, and the values for the six sets. -/
def mqom_one_tree : Prop :=
  MqomOne.IdealBound ∧ MqomOne.CompactIdealBound ∧ MqomOne.CompactIdealBoundFast ∧ MqomOne.Levels

/-- Lemma 11: from generated keys to uniform instances. -/
def mqom_instances : Prop :=
  Mqom.UniformInstances ∧ Mqom.UniformCalls ∧ Mqom.UniformLevels

/-- Theorem 2(b) for the fast sets with compact tables. -/
def mqom_signer : Prop :=
  Mqom.PreBoundFast ∧ Mqom.ForgerCalls ∧ MqomOne.CompactPreBoundFast ∧ MqomOne.ForgerCalls

/-- The whole protocol for these sets. -/
def mqom_deployed : Prop :=
  Mqom.DeployedIdeal ∧ MqomOne.DeployedIdeal

/-- The work of the search for a counter. -/
def mqom_search : Prop :=
  Mqom.GrindingShare ∧ Mqom.SelWork ∧ MqomOne.ShareBound ∧ MqomOne.SelWork

/-! ## Bounds for SDitH -/

/-- Keys, rejection sampling and the constraints. -/
def sdith_form : Prop :=
  Sdith.GenGivesKeyPairs ∧ Sdith.EnoughWords ∧ Sdith.WordsBelow ∧ Sdith.ConstraintsVanish ∧ Sdith.ConstraintsDegree ∧
  Sdith.DeltaInvertible

/-- Theorem 8 for SDitH. -/
def sdith_from_prf : Prop :=
  Sdith.PrfBound ∧ Sdith.CompactPrfBound ∧ Sdith.PrfReductions ∧ Sdith.OneKeyReductions

/-- Theorem 10(a) for SDitH. -/
def sdith_ideal : Prop :=
  Sdith.LabelsFit ∧ Sdith.IdealBound ∧ Sdith.CompactIdealBound ∧ Sdith.PrfOfIdeal ∧ Sdith.PrfGamesIdeal ∧
  Sdith.OneKeyOfIdeal ∧ Sdith.OneKeyLevel

/-- The work of the search for a counter. -/
def sdith_search : Prop :=
  Sdith.ShareBound ∧ Sdith.SelCallsFromShare ∧ Sdith.SelCallsRandom ∧ Sdith.SelWork

/-- Theorem 2(b) with these bounds. -/
def sdith_signer : Prop :=
  Sdith.PreIdeal ∧ Sdith.CompactPreIdeal

/-- The whole protocol for the four sets and both tables. -/
def sdith_deployed : Prop :=
  Sdith.DeployedIdeal ∧ Sdith.DeployedLevel

end Challenge
