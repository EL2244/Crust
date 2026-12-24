import LowerBounds.Certificates.Statement.Shares
import LowerBounds.Certificates.Statement.Batch
import LowerBounds.Certificates.Statement.Images
import LowerBounds.Certificates.Statement.Noise
/-! # What a judge must read to prove a lie

A judge is a program that names a party, or nobody, from what it is shown. It is sound if it seldom names an honest
party. The bounds on shares, strings and images compare two worlds that show the judge the same thing and have different
cheaters. The judges are unbounded, and no assumption is used. The error `ε` is the chance to name any honest party, but
in `Noise`, where it is the chance to name a given one.

* `Statement.Shares`: signed Shamir shares of degree `f` and of an unknown value convict exactly from `N = 3f + 1` on.
* `Statement.Batch`: among the signers alone, the signed string must be hard to redraw with another sum of shares, and
  have about `λ` bits if `2^λ` simulated batches are out of reach.
* `Statement.Images`: the public image `A s₁ + s₂` of a uniform share does not bind it.
* `Statement.Noise`: cheaters who share one sample of private noise look honest. -/
