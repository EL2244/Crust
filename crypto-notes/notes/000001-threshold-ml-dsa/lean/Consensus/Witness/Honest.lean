import Consensus.Witness.Script
/-! # An honest run across a turn

Four members, epochs of two heights. View 1 of epoch 0 is skipped, block 1 is notarized in view 2, repeated in view 3 and
finalized. Epoch 1 ends in a turn at block 3. Three members attest the turn, two erase their keys, and the other two
keys of the old term leak. The turn is then accepted on attestations, and the new committee finalizes block 4. One of
its members votes twice and is accused. -/
noncomputable section
namespace Consensus.Witness.Honest
open Common

def K0 := committee [(1, 0), (2, 1), (3, 2), (4, 3)]
def K1 := committee [(1, 4), (2, 5), (3, 6), (5, 7)]
def b0 : Header := ⟨0, nothing, nothing, names 4 3, dig 1 0⟩
def b1 := header 1 0 0 nothing 1
def b2 := header 2 1 0 nothing 2
def b3 := header 3 2 0 (names 5 7) 3
def b4 := header 4 3 3 nothing 4
def b4' := header 4 3 3 nothing 5
def T0 : Term := ⟨b0, K0⟩
def T1 : Term := ⟨b3, K1⟩
/-- The post of a next key by member 0: kind 5, then the key. -/
def post : Bytes := 0 :: 0 :: (ascii "simplex-lists" ++ b0.body.1 ++ be 4 0 ++ [5, 4])
/-- The run, the oldest call first. -/
def steps : Log :=
  draws 8 ++ [(.launch b0, none)] ++ leaks [3] ++
  votes T0 0 [0, 1, 2] (.nullify 0 1) ⟨b0, b0, []⟩ ++
  round T0 0 [0, 1, 2] [] 0 2 0 b0 b1 [(.nullify 0 1, cert T0 [0, 1, 2])] ++
  round T0 0 [0, 1, 2] [0, 1, 2] 0 3 2 b1 b1 [(.notarize (proposal 0 2 0 b1), cert T0 [0, 1, 3])] ++
  accepts T0 b1 (.finalized 0 3 2 (cert T0 [0, 1, 2])) ++ [(.other 0 post, some [0])] ++
  round T0 0 [0, 1, 2] [] 1 1 0 b1 b2 ++
  round T0 0 [0, 1, 2] [0, 1, 2] 1 2 1 b2 b3 [(.notarize (proposal 1 1 0 b2), cert T0 [0, 1, 2])] ++
  accepts T0 b3 (.finalized 1 2 1 (cert T0 [0, 1, 2])) ++ accepts T0 b2 (.below b3) ++
  attests T0 0 [0, 1, 2] b3 ++ erasures [0, 1] ++ leaks [2] ++
  accepts T0 b3 (.attested (cert T0 [0, 1, 2])) ++
  round T1 4 [0, 1, 2, 3] [0, 1, 2] 2 1 0 b3 b4 ++ round T1 4 [3] [] 2 1 0 b3 b4' ++
  accepts T1 b4 (.finalized 2 1 0 (cert T1 [0, 1, 2])) ++
  [(.accuse T1 3 (.notarize (proposal 2 1 0 b4)) [7] (.notarize (proposal 2 1 0 b4')) [7], none),
    (.fetch b4 b3, none), (.fetch b3 b2, none)]
def log : Log := steps.reverse
def G := chain 2 b0
def inputs := [hd b0, hd b1, hd b2, hd b3, hd b4, hd b4', cd K0, cd K1]

theorem good : goodB real log 2 b0 inputs = true := by decide +kernel
theorem settled0 : Settled log T0 := settled (v := real) 14 (by decide +kernel)
theorem notFew0 : ¬ Few log T0 := many (by decide +kernel)
theorem few1 : Few log T1 := few (v := real) (by decide +kernel)
theorem trusted3 : Trusted log b3 :=
  .settled (T := T0) (c := cert T0 [0, 1, 2]) (.genesis (by decide +kernel)) (by decide +kernel) (by decide) settled0
theorem trusted4 : Trusted log b4 := .few (T := T1) trusted3 (by decide +kernel) few1

/-- The run is an outcome of the game. It has no forgery and no collision, the first term is settled though more than
f of its keys have leaked, and a header of the second term is trusted. -/
theorem run : ∃ (G : Setting) (n : ℕ) (A : Adversary) (log : Log) (T T' : Term) (h : Header),
    2 ≤ G.length ∧ log ∈ (Env.closed.law (play G n A)).support ∧
    Sound G log ∧ Clean G log ∧ Apart G log ∧ Did log (.launch T.turn) ∧ Settled log T ∧ ¬ Few log T ∧
    Accepted log T T'.turn ∧ Few log T' ∧ Accepted log T' h ∧ Strict log T'.turn ∧ Trusted log h := by
  have g := good
  simp only [goodB, Bool.and_eq_true] at g
  have s : Sound G log := sound_real G log ▸ sound g.1.1
  exact ⟨G, 8, _, log, T0, T1, b4, le_rfl, in_support steps s (by decide +kernel), s,
    clean_real G log ▸ clean g.1.2, apart _ g.2, by decide +kernel, settled0, notFew0, by decide +kernel, few1,
    by decide +kernel, .turn (T := T0) (c := cert T0 [0, 1, 2]) (.genesis (by decide +kernel)) (by decide +kernel)
    (by decide), trusted4⟩

end Consensus.Witness.Honest
