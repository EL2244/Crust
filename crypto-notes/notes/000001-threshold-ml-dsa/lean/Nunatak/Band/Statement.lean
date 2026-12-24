import Nunatak.Band.Statement.Attempt
import Nunatak.Band.Statement.Windows
import Nunatak.Band.Statement.Online
import Nunatak.Band.Statement.Protocol
import Nunatak.Band.Statement.Completes
import Nunatak.Band.Statement.Rate
import Nunatak.Band.Statement.Runs
import Nunatak.Band.Statement.StockKey
import Nunatak.Band.Statement.Loss
import Nunatak.Band.Statement.Total
/-! # Nunatak with no lattice term: the statements

A form of Nunatak, the two-of-three signer, in which the signers send only the top bits of their parts of the response, and
the unsent bits are the mask (ideas/test-opened/nunatak-unsent-bits.md). Two parties approve a message, and all three act for each signature, so one silent party
stops signing. A forger that corrupts one party before key generation gives a forger of the stock ML-DSA-65 signer, with
`t₀` shown and `L ≥ 6` passes a call (the standard asks for `L ≥ 814`), at a statistical loss and with no lattice term.

The loss reads the true distance between an attempt's view and its simulation. Its size comes from `SmallSigner`,
`SmallDealer` and `Common.Regularity.MeanFine`, as a mean over a uniform matrix, so for the standard's ExpandA it is a premise,
for a seed that no party chooses. The preprocessing, key generation, links, seals and the dealer's word are ideal, and no
claim here ties a protocol to them. The dealer tests the role of the party that asks it and the other signer's string `ω`, and
both tests are premises. The offsets come from a random oracle apart from `H`, which the forger queries
classically and the reduction programs at a hidden point. The marks on attempts are perfect state, and a restored signer gives away the key. The script
code/calc/variants/unsent_bits_costs.py computes the distance of the signatures from a single signer's as about 0.74.

`Statement.Attempt` holds one attempt, `Statement.Windows` the Fourier bounds behind its views, `Statement.Online` the views and
the online game, `Statement.Protocol` the protocol with the dealer online, `Statement.Completes` the claims that an attempt that
passes signs, `Statement.Rate` how often an attempt passes, `Statement.Runs` whole runs and how they end, what `E₁` outputs and where the dealer's words open,
`Statement.StockKey` a rate in the mean over keys, `Statement.Loss` the
size of the loss, the standard's public key and the cost of the reduction, and `Statement.Total` the whole loss as one number. -/
