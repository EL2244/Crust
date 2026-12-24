import Graupel.Statement.Plain
/-! # Graupel: how often a challenge passes the filters

The bound 0.035 is loose. Sampling gives a rate near 0.69, and no claim proves that. The figure is chosen so that, for a
table of the hash in which a share 0.0349 of the values c~ gives a good challenge, 1 - (1 - 0.0349) ^ 16 exceeds
1 - 0.5675, where 0.5675 bounds the rate at which the rejection test accepts. The proofs of one-more and of strong
unforgeability use the bound. From it they show that almost all tables have that share, and that 16
independent values c~ then give a pick with chance 0.4324 or more. The claims on delivery take it for their rates in
numbers. The bound is for one uniform answer, and it has no upper side. -/
noncomputable section
namespace Graupel.Filter
open Common

/-- The chance that a uniform answer of the hash gives a good challenge. -/
def filterRate : ℝ := (chance (unif Out) fun o => GoodChallenge (sampleInBall o)).toReal
/-- The rate is 0.035 or more. -/
def Rate : Prop := 0.035 ≤ filterRate
end Graupel.Filter
