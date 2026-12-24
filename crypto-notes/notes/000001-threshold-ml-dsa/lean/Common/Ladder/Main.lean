import Common.Ladder.Proof.Verify
import Common.Ladder.Proof.Forgery
import Common.Ladder.Proof.LowPart
import Common.Ladder.Proof.Shifts
import Common.Ladder.Proof.PlantGap
import Common.Ladder.Proof.PlantKeys
import Common.Ladder.Proof.Convolve
import Common.Ladder.Proof.Samples
import Common.Ladder.Proof.Shapes
import Common.Ladder.Proof.Deconvolve
import Common.Ladder.Proof.Nearest
import Common.Ladder.Proof.Gaussians
import Common.Ladder.Proof.Wide
import Common.Ladder.Proof.RoundedTop
import Common.Ladder.Proof.OneOracle
import Common.Ladder.Proof.OracleLaw
import Common.Ladder.Proof.Loss
import Common.Ladder.Proof.ManyKeys
import Common.Ladder.Proof.Interleave
import Common.Ladder.Proof.Stock
import Common.Ladder.Proof.Recovery
import Common.Ladder.Proof.HintDirect
import Common.Ladder.Proof.Embed
import Common.Ladder.Proof.Bounds
import Common.Ladder.Proof.Older
import Common.Ladder.Proof.Counts
import Common.Ladder.Proof.OpenKeys
import Common.Ladder.Proof.EmbedMany
import Common.Ladder.Proof.MoreCounts
import Common.Ladder.Proof.Published
import Common.Ladder.Proof.RulesTop
/-! # The steps of the ladder of assumptions

Each theorem proves the claim of that name in `Common/Ladder/Statement`. The claims move a proof between rungs.

* To rung 1, forgery against ML-DSA-65 itself: the second clauses of `keyOnlyForgery` and `planting`, `lowPart`, `manyKeys`,
  `manyKeysOpen`.
* To rung 2, the problems under ML-DSA-65: `keyOnlyForgery`, `planting`, `secondSignature`, `shifts`, `plantedAll`, `plantedKeys`, `keyRecovery`, and
  `oneOracle`, `uniformBall`, `bounds`, `embedMatrix`, `embedMany` for the published forms.
* From rung 2 to rung 1: `chosenMessage`, `stockFromLattices`, `anyMatrix`, `stockFromPublished`, and for quantum
  forgers `chosenMessageRules`, `stockFromLatticesRules`.
* From rung 3 to rung 2, other distributions of the secret: `convolution`, `coefficients`, `deconvolution`, `gaussians`,
  `wideGaussian`, `gaussianKey`, `anyWidth`, `roundedSecret`, `hintDirect`, `samples`, `shapes`. `nearest` shows where this method ends.
* The price of a hop: `events`, `swap`, `chain`, `products`, `conditioned`, `interleaved`. -/
namespace Common.Ladder.Main

/-- The random oracle worlds and the world of fixed functions have a consistent hash and draw the matrix with no call. -/
theorem worlds : Worlds := Ladder.worlds
/-- Key-only forgery under a secret of any distribution, drawn apart from the matrix, is at most MLWE at that distribution plus ML-DSA-65's SelfTargetMSIS, and
equals key-only forgery under a stock key up to two MLWE terms. -/
theorem keyOnlyForgery : KeyOnlyForgery := Ladder.keyOnlyForgery
/-- One honest piece in a sum of pieces hides the key, when the other pieces are fixed first. -/
theorem planting : Planting := Ladder.planting
/-- In the key-only game, showing t0 helps by at most two MLWE terms. -/
theorem lowPart : LowPart := Ladder.lowPart
/-- Two valid signatures with one commitment hash solve ML-DSA-65's MSIS or collide the hash. -/
theorem secondSignature : SecondSignature := Ladder.secondSignature
/-- One SelfTargetMSIS target serves many keys by short shifts, and shifts drawn as stock keys keep ML-DSA-65's own instances. -/
theorem shifts : Shifts := Ladder.shifts
/-- Key-only forgery under one of N uniform keys on one matrix solves one SelfTargetMSIS instance at ML-DSA-65's own bound, with a statistical term for each key; real keys add N terms of MLWE. -/
theorem plantedAll : Planted := Ladder.plantedAll
/-- That term is under 2^-190 per key for a uniform matrix, and is an assumption on a fixed ExpandA. -/
theorem plantedSize : PlantedSize := Ladder.plantedSize
/-- The reduction makes three calls of the hash beyond the forger's calls. -/
theorem plantedCount : PlantedCount := Ladder.plantedCount
/-- Key-only forgery under one of N real keys on one matrix costs N terms of MLWE, one of SelfTargetMSIS and the statistical term. -/
theorem plantedKeys : PlantedKeys := Ladder.plantedKeys
/-- Adding an independent value to the secret of any LWE problem keeps the advantage of an explicit distinguisher. -/
theorem convolution : Convolution := Ladder.convolution
/-- MLWE whose coefficients are uniform on [-4, 4] plus an independent value, or uniform on 9m consecutive values, is no easier than ML-DSA-65's MLWE. -/
theorem coefficients : Coefficients := Ladder.coefficients
/-- N samples with independent secrets under one matrix cost N terms of MLWE. -/
theorem samples : Samples := Ladder.samples
/-- On a uniform matrix, with independent coefficients of one distribution, fewer rows and more columns make MLWE no easier. -/
theorem shapes : Shapes := Ladder.shapes
/-- A log-concave distribution is the uniform distribution on 2 eta + 1 values plus an explicit distribution, up to a factor that depends on the residue class alone. -/
theorem deconvolution : Deconvolution := Ladder.deconvolution
/-- Every sum with a uniform value on 2 eta + 1 integers is uniform modulo 2 eta + 1, so none is nearer in Renyi divergence. -/
theorem nearest : Nearest := Ladder.nearest
/-- A discrete Gaussian at any centre is near such a sum, in ratio, statistical distance and Renyi divergence. -/
theorem gaussians : Gaussians := Ladder.gaussians
/-- MLWE with wide Gaussian coefficients is ML-DSA-65's MLWE up to an explicit distance, factor or Renyi factor. -/
theorem wideGaussian : WideGaussian := Ladder.wideGaussian
/-- MLWE with any log-concave coefficients is ML-DSA-65's MLWE up to a factor read off the classes modulo 9. -/
theorem anyWidth : AnyWidth := Ladder.anyWidth
/-- The error terms at widths 6, 10, 13, 17 and 21. -/
theorem sizes : Sizes := Ladder.sizes
/-- MLWE with a rounded continuous secret is bounded by ML-DSA-65's MLWE, through a reduction that is a function and takes the fraction as advice. -/
theorem roundedSecret : RoundedSecret := Ladder.roundedSecret
/-- SelfTargetMSIS with the standard's two hash calls reduces to the published form with one oracle, up to a collision on 48 bytes. -/
theorem oneOracle : OneOracle := Ladder.oneOracle
/-- SampleInBall on 256 uniform bytes is within 2^-400 of uniform on the challenges of weight 49. -/
theorem uniformBall : UniformBall := Ladder.uniform_ball
/-- Statistical distance, a ratio bound and Renyi divergence each bound the change in the probability of an event. -/
theorem events : Events := Ladder.events
/-- The same for one swap of a distribution anywhere in a game. -/
theorem swap : Swap := Ladder.swap
/-- Over N adaptive swaps, distances add and factors multiply. -/
theorem chain : Chain := Ladder.chain
/-- The three measures over independent coordinates and under randomized maps. -/
theorem products : Products := Ladder.products
/-- A test on the key that passes with probability p costs the factor 1/p. -/
theorem conditioned : Conditioned := Ladder.conditioned
/-- G independent keys cost a sum of G terms, for key-only and chosen-message forgery. -/
theorem manyKeys : ManyKeys := Ladder.manyKeys
/-- Renyi divergences of sessions multiply over all interleavings, with one power for all sessions. -/
theorem interleaved : Interleaved := Ladder.interleaved
/-- In the random oracle model, chosen-message forgery against the stock signer is at most key-only forgery plus a statistical term, and the strong form adds ML-DSA-65's MSIS. -/
theorem chosenMessage : ChosenMessage := Ladder.chosenMessage
/-- EUF-CMA and SUF-CMA of ML-DSA-65 on ideal draws follow from its own instances of MLWE, SelfTargetMSIS and MSIS. -/
theorem stockFromLattices : StockFromLattices := Ladder.stockFromLattices
/-- The same holds for any distribution of the seed and the matrix, with the probability of an irregular matrix as a term. -/
theorem anyMatrix : AnyMatrix := Ladder.anyMatrix
/-- The statistical term is under 2^-255 at 2^64 signatures and 2^128 calls of the hash. -/
theorem stockSize : StockSize := Ladder.stockSize
/-- Recovering a short key solves MLWE, up to the share of vectors that have a short preimage. -/
theorem keyRecovery : KeyRecovery := Ladder.keyRecovery
/-- A uniform matrix can be written into the random oracle ExpandA at the seed with no loss. -/
theorem embedMatrix : EmbedMatrix := Ladder.embedMatrix
/-- MSIS, SelfTargetMSIS and key-only forgery get no harder at looser bounds. -/
theorem bounds : Bounds := Ladder.bounds
/-- The forms with the hash as the only oracle are cases of the problems in the random oracle world. -/
theorem olderForms : OlderForms := Ladder.olderForms
/-- Key-only forgery under a Gaussian key is at most a factor times ML-DSA-65's MLWE plus its SelfTargetMSIS. -/
theorem gaussianKey : GaussianKey := Ladder.gaussianKey
/-- The factor is under 2 at width 6.2, and the distance passes under 2^-128 between widths 19 and 20. -/
theorem keySizes : KeySizes := Ladder.keySizes
/-- The reductions make at most eight calls of the hash beyond the adversary's calls. -/
theorem counts : Counts := Ladder.counts
/-- Further random oracles can be kept as private tables, so the problems beside them are the problems with the hash alone. -/
theorem sideOracles : SideOracles := Ladder.sideOracles
/-- A chosen-message forger that sees t1 alone is a case of one that sees t. -/
theorem hiddenLow : HiddenLow := Ladder.hiddenLow
/-- EUF-CMA and SUF-CMA of ML-DSA-65 on ideal draws follow from MLWE, MSIS and SelfTargetMSIS in their published forms, with a collision term on 48 bytes. -/
theorem stockFromPublished : StockFromPublished := Ladder.stockFromPublished
/-- Hint-MLWE with Gaussian secret and noise reduces to ML-DSA-65's MLWE in every world, by a program that runs the distinguisher once, up to a distance, a factor or a Renyi factor that does not grow with the number of hints. -/
theorem hintDirect : HintDirect := Ladder.hintDirect
/-- Chosen-message forgery against the stock signer is bounded by key-only forgery, and the strong form adds MSIS, with rules on oracles as the only premise on the forger's calls and the probability of an irregular matrix as a term. -/
theorem chosenMessageRules : ChosenMessageRules := Ladder.chosenMessageRules
/-- EUF-CMA and SUF-CMA of ML-DSA-65 on ideal draws follow from MLWE, SelfTargetMSIS and MSIS for classical and quantum forgers alike. -/
theorem stockFromLatticesRules : StockFromLatticesRules := Ladder.stockFromLatticesRules
/-- With 2^64 signatures and 1,000 passes the loss for a regular matrix is under 2^-255 at 2^128 classical calls of all oracles, and a factor 1 + 2^-100 with 2^-208 at 2^100 quantum calls. -/
theorem stockRulesSize : StockRulesSize := Ladder.stockRulesSize
/-- G independent keys, of which the forger may open any, cost a sum of G terms, in the ordinary and the strong form, where key generation calls no oracle. -/
theorem manyKeysOpen : ManyKeysOpen := Ladder.manyKeysOpen
/-- G uniform matrices can be written into the random oracle ExpandA at their seeds, up to G^2/2^257 for equal seeds. -/
theorem embedMany : EmbedMany := Ladder.embedMany
/-- The reductions for many keys make at most G c + n + d qs calls, and the solver for MSIS in the strong form at most qh + (L + 2) qs + 3. -/
theorem moreCounts : MoreCounts := Ladder.moreCounts
/-- A program with n classical calls of a random oracle finds a collision on 48 bytes with probability at most (n + 2)^2/2^384. -/
theorem birthday : Birthday := Ladder.birthday
end Common.Ladder.Main
