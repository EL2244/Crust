import Consensus.Witness.Check
/-! # Controls

Each theorem switches one test or premise off, and gives a run with no forgery and no collision in which two trusted
headers stand at one height or, with no index in the message, evidence passes against an innocent member. The committee has four members, so f = 1 and the
quorum is 3. An epoch holds two heights. -/
noncomputable section
namespace Consensus.Witness.Control
open Common

instance (v : Switch) (T : Term) (p : Pass) (why : Reason) : Decidable (Passable v T p why) := by
  cases p <;> cases why <;> unfold Passable <;> infer_instance
def K0 := committee [(1, 0), (2, 1), (3, 2), (4, 3)]
def K1 := committee [(1, 4), (2, 5), (3, 6), (5, 7)]
def b0 : Header := ⟨0, nothing, nothing, names 4 3, dig 1 0⟩
/-- The genesis of another chain with the same committee. -/
def c0 : Header := ⟨0, nothing, nothing, names 4 3, dig 1 9⟩
def b1 := header 1 0 0 nothing 1
def b1' := header 1 0 0 nothing 2
def b2' := header 2 2 0 nothing 3
/-- Two rival turns at height 1, and two blocks on the first. -/
def z1 := header 1 0 0 (names 5 7) 4
def z1' := header 1 0 0 (names 5 7) 5
def old2 := header 2 4 4 nothing 6
def new2 := header 2 4 4 nothing 7
/-- A header whose toy digest is zero. -/
def under : Header := ⟨0, nothing, nothing, nothing, nothing⟩
def T0 : Term := ⟨b0, K0⟩
def T1 : Term := ⟨z1, K1⟩
def U0 : Term := ⟨c0, K0⟩
def inputs := [hd b0, hd c0, hd b1, hd b1', hd b2', hd z1, hd z1', hd old2, hd new2, hd under, cd K0, cd K1]
/-- An honest first term: the turn is finalized in view 1, accepted, and attested by three members. -/
def handover : Log := draws 4 ++ [(.launch b0, none)] ++ round T0 0 [0, 1, 2] [0, 1, 2] 0 1 0 b0 z1 ++
  accepts T0 z1 (.finalized 0 1 0 (cert T0 [0, 1, 2])) ++ attests T0 0 [0, 1, 2] z1 ++
  accepts T0 z1 (.attested (cert T0 [0, 1, 2]))

/-- With a quorum of 2, two halves of an honest committee finalize two blocks. -/
def quorumLessRun : Log := List.reverse (draws 4 ++ [(.launch b0, none)] ++ round T0 0 [0, 1] [0, 1] 0 1 0 b0 b1 ++ round T0 0 [2, 3] [2, 3] 0 1 0 b0 b1' ++
  accepts T0 b1 (.finalized 0 1 0 (cert T0 [0, 1])) ++ accepts T0 b1' (.finalized 0 1 0 (cert T0 [2, 3])))
theorem quorumLess : ¬ CoreV { short := 1 } :=
  broken (log := quorumLessRun) (L := 2) (z := b0) inputs (by decide) rfl (by decide +kernel) (.inl (forked (x := b1) (y := b1')
    (.few (T := T0) (.genesis (by decide +kernel)) (by decide +kernel) (few (by decide +kernel)))
    (.few (T := T0) (.genesis (by decide +kernel)) (by decide +kernel) (few (by decide +kernel))) (by decide +kernel)))

/-- If a member may count three times in a list, one leaked key finalizes anything. -/
def countedTwiceRun : Log := List.reverse (draws 4 ++ [(.launch b0, none)] ++ leaks [3] ++
  accepts T0 b1 (.finalized 0 1 0 (cert T0 [3, 3, 3])) ++ accepts T0 b1' (.finalized 0 1 0 (cert T0 [3, 3, 3])))
theorem countedTwice : ¬ CoreV { distinct := false } :=
  broken (log := countedTwiceRun) (L := 2) (z := b0) inputs (by decide) rfl (by decide +kernel) (.inl (forked (x := b1) (y := b1')
    (.few (T := T0) (.genesis (by decide +kernel)) (by decide +kernel) (few (by decide +kernel)))
    (.few (T := T0) (.genesis (by decide +kernel)) (by decide +kernel) (few (by decide +kernel))) (by decide +kernel)))

/-- If f attestations suffice, the faulty member attests anything. -/
def attestLessRun : Log := List.reverse (draws 4 ++ [(.launch b0, none)] ++ leaks [3] ++
  accepts T0 b1 (.attested (cert T0 [3])) ++ accepts T0 b1' (.attested (cert T0 [3])))
theorem attestLess : ¬ CoreV { shortAttest := 1 } :=
  broken (log := attestLessRun) (L := 2) (z := b0) inputs (by decide) rfl (by decide +kernel) (.inl (forked (x := b1) (y := b1')
    (.few (T := T0) (.genesis (by decide +kernel)) (by decide +kernel) (few (by decide +kernel)))
    (.few (T := T0) (.genesis (by decide +kernel)) (by decide +kernel) (few (by decide +kernel))) (by decide +kernel)))

/-- With f + 1 leaked keys, each of the two honest members helps to finalize another block. -/
def oneMoreFaultyRun : Log := List.reverse (draws 4 ++ [(.launch b0, none)] ++ leaks [2, 3] ++ round T0 0 [0, 2, 3] [0] 0 1 0 b0 b1 ++
  votes T0 0 [1] (.notarize (proposal 0 1 0 b1')) ⟨b1', b0, []⟩ ++
  votes T0 0 [1] (.finalize (proposal 0 1 0 b1')) ⟨b1', b0, [(.notarize (proposal 0 1 0 b1'), cert T0 [1, 2, 3])]⟩ ++
  accepts T0 b1 (.finalized 0 1 0 (cert T0 [0, 2, 3])) ++ accepts T0 b1' (.finalized 0 1 0 (cert T0 [1, 2, 3])))
theorem oneMoreFaulty : ¬ CoreV { extra := 1 } :=
  broken (log := oneMoreFaultyRun) (L := 2) (z := b0) inputs (by decide) rfl (by decide +kernel) (.inl (forked (x := b1) (y := b1')
    (.few (T := T0) (.genesis (by decide +kernel)) (by decide +kernel) (few (by decide +kernel)))
    (.few (T := T0) (.genesis (by decide +kernel)) (by decide +kernel) (few (by decide +kernel))) (by decide +kernel)))

/-- If a proposal may pass over a view that is not nullified, it passes over a final block. -/
def noSkipsRun : Log := List.reverse (draws 4 ++ [(.launch b0, none)] ++ round T0 0 [0, 1, 2] [0, 1, 2] 0 1 0 b0 b1 ++ round T0 0 [0, 1, 2] [0, 1, 2] 0 2 0 b0 b1' ++
  accepts T0 b1 (.finalized 0 1 0 (cert T0 [0, 1, 2])) ++ accepts T0 b1' (.finalized 0 2 0 (cert T0 [0, 1, 2])))
theorem noSkips : ¬ CoreV { skips := false } :=
  broken (log := noSkipsRun) (L := 2) (z := b0) inputs (by decide) rfl (by decide +kernel) (.inl (forked (x := b1) (y := b1')
    (.few (T := T0) (.genesis (by decide +kernel)) (by decide +kernel) (few (by decide +kernel)))
    (.few (T := T0) (.genesis (by decide +kernel)) (by decide +kernel) (few (by decide +kernel))) (by decide +kernel)))

/-- If a finalize vote needs no notarization, two views finalize two blocks of one height. -/
def noNotarizationRun : Log := List.reverse (draws 4 ++ [(.launch b0, none)] ++ votes T0 0 [0, 1, 2] (.finalize (proposal 0 1 0 b1)) ⟨b1, b0, []⟩ ++
  votes T0 0 [0, 1, 2] (.finalize (proposal 0 2 0 b1')) ⟨b1', b0, []⟩ ++
  accepts T0 b1 (.finalized 0 1 0 (cert T0 [0, 1, 2])) ++ accepts T0 b1' (.finalized 0 2 0 (cert T0 [0, 1, 2])))
theorem noNotarization : ¬ CoreV { notarized := false } :=
  broken (log := noNotarizationRun) (L := 2) (z := b0) inputs (by decide) rfl (by decide +kernel) (.inl (forked (x := b1) (y := b1')
    (.few (T := T0) (.genesis (by decide +kernel)) (by decide +kernel) (few (by decide +kernel)))
    (.few (T := T0) (.genesis (by decide +kernel)) (by decide +kernel) (few (by decide +kernel))) (by decide +kernel)))

/-- If an epoch may start on a header that was not accepted, it starts on a rival of the final one. -/
def noOriginRun : Log := List.reverse (draws 4 ++ [(.launch b0, none)] ++ round T0 0 [0, 1, 2] [0, 1, 2] 0 1 0 b0 b1 ++ accepts T0 b1 (.finalized 0 1 0 (cert T0 [0, 1, 2])) ++
  round T0 0 [0, 1, 2] [0, 1, 2] 1 1 0 b1' b2' ++ accepts T0 b2' (.finalized 1 1 0 (cert T0 [0, 1, 2])) ++
  [(.fetch b2' b1', none)])
theorem noOrigin : ¬ CoreV { origin := false } :=
  broken (log := noOriginRun) (L := 2) (z := b0) inputs (by decide) rfl (by decide +kernel) (.inl (forked (x := b1) (y := b1')
    (.few (T := T0) (.genesis (by decide +kernel)) (by decide +kernel) (few (by decide +kernel)))
    (.parent (x := b2') (.few (T := T0) (.genesis (by decide +kernel)) (by decide +kernel) (few (by decide +kernel))) (by decide +kernel)) (by decide +kernel)))

/-- If a committee may go on past its turn, the old and the new committee both extend the turn. Since the game accepts a
finalized block with no test of its domain, the stop at a turn alone refuses this run. -/
def noStopRun : Log := List.reverse (draws 8 ++ [(.launch b0, none)] ++ round T0 0 [0, 1, 2] [0, 1, 2] 0 1 0 b0 z1 ++
  accepts T0 z1 (.finalized 0 1 0 (cert T0 [0, 1, 2])) ++
  round T0 0 [0, 1, 2] [0, 1, 2] 1 1 0 z1 old2 ++ accepts T0 old2 (.finalized 1 1 0 (cert T0 [0, 1, 2])) ++
  round T1 4 [0, 1, 2] [0, 1, 2] 1 1 0 z1 new2 ++ accepts T1 new2 (.finalized 1 1 0 (cert T1 [0, 1, 2])))
theorem noStop : ¬ CoreV { stops := false } :=
  broken (log := noStopRun) (L := 2) (z := b0) inputs (by decide) rfl (by decide +kernel) (.inl (forked (x := old2) (y := new2)
    (.few (T := T0) (.genesis (by decide +kernel)) (by decide +kernel) (few (by decide +kernel)))
    (.few (T := T1) (.few (T := T0) (.genesis (by decide +kernel)) (by decide +kernel) (few (by decide +kernel))) (by decide +kernel) (few (by decide +kernel))) (by decide +kernel)))

/-- If the parent of a proposal need not be notarized, a block stands on a rival of the final one. Epochs hold three
heights here. -/
def noParentRun : Log := List.reverse (draws 4 ++ [(.launch b0, none)] ++ round T0 0 [0, 1, 2] [0, 1, 2] 0 1 0 b0 b1 ++
  accepts T0 b1 (.finalized 0 1 0 (cert T0 [0, 1, 2])) ++ round T0 0 [0, 1, 2] [0, 1, 2] 0 2 1 b1' b2' ++
  accepts T0 b2' (.finalized 0 2 1 (cert T0 [0, 1, 2])) ++ [(.fetch b2' b1', none)])
theorem noParent : ¬ CoreV { parent := false } :=
  broken (log := noParentRun) (L := 3) (z := b0) inputs (by decide) rfl (by decide +kernel) (.inl (forked (x := b1) (y := b1')
    (.few (T := T0) (.genesis (by decide +kernel)) (by decide +kernel) (few (by decide +kernel)))
    (.parent (x := b2') (.few (T := T0) (.genesis (by decide +kernel)) (by decide +kernel) (few (by decide +kernel))) (by decide +kernel)) (by decide +kernel)))

/-- If a block need not link to the block of its parent view, the next view finalizes a rival. -/
def noLinkRun : Log := List.reverse (draws 4 ++ [(.launch b0, none)] ++ round T0 0 [0, 1, 2] [0, 1, 2] 0 1 0 b0 b1 ++
  round T0 0 [0, 1, 2] [0, 1, 2] 0 2 1 b1 b1' [(.notarize (proposal 0 1 0 b1), cert T0 [0, 1, 2])] ++
  accepts T0 b1 (.finalized 0 1 0 (cert T0 [0, 1, 2])) ++ accepts T0 b1' (.finalized 0 2 1 (cert T0 [0, 1, 2])))
theorem noLink : ¬ CoreV { link := false } :=
  broken (log := noLinkRun) (L := 2) (z := b0) inputs (by decide) rfl (by decide +kernel) (.inl (forked (x := b1) (y := b1')
    (.few (T := T0) (.genesis (by decide +kernel)) (by decide +kernel) (few (by decide +kernel)))
    (.few (T := T0) (.genesis (by decide +kernel)) (by decide +kernel) (few (by decide +kernel))) (by decide +kernel)))

/-- If genesis may have a parent, a preimage of its empty parent field is trusted. -/
def noTopRun : Log := List.reverse ([(.launch b0, none), (.fetch b0 under, none)])
theorem noTop : ¬ CoreV { top := false } :=
  broken (log := noTopRun) (L := 2) (z := b0) inputs (by decide) rfl (by decide +kernel) (.inl (forked (x := b0) (y := under)
    (.genesis (by decide +kernel))
    (.parent (x := b0) (.genesis (by decide +kernel)) (by decide +kernel)) (by decide +kernel)))

/-- With no domain in the message, nullify votes from another chain with the same keys skip a final block. -/
def noDomainRun : Log := List.reverse (draws 4 ++ [(.launch b0, none)] ++ round T0 0 [0, 1, 2] [0, 1, 2] 0 1 0 b0 b1 ++ votes U0 0 [0, 1, 2] (.nullify 0 1) ⟨c0, c0, []⟩ ++
  round T0 0 [0, 1, 2] [0, 1, 2] 0 2 0 b0 b1' [(.nullify 0 1, cert T0 [0, 1, 2])] ++
  accepts T0 b1 (.finalized 0 1 0 (cert T0 [0, 1, 2])) ++ accepts T0 b1' (.finalized 0 2 0 (cert T0 [0, 1, 2])))
theorem noDomain : ¬ CoreV { domain := false } :=
  broken (log := noDomainRun) (L := 2) (z := b0) inputs (by decide) rfl (by decide +kernel) (.inl (forked (x := b1) (y := b1')
    (.few (T := T0) (.genesis (by decide +kernel)) (by decide +kernel) (few (by decide +kernel)))
    (.few (T := T0) (.genesis (by decide +kernel)) (by decide +kernel) (few (by decide +kernel))) (by decide +kernel)))

/-- The long-range attack: with no erasure, keys that leak after their term attest a rival turn. -/
def noErasureRun : Log := List.reverse (handover ++ leaks [0, 1, 2] ++ accepts T0 z1' (.attested (cert T0 [0, 1, 2])))
theorem noErasure : ¬ CoreV { erasure := false } :=
  broken (log := noErasureRun) (L := 2) (z := b0) inputs (by decide) rfl (by decide +kernel) (.inl (forked (x := z1) (y := z1')
    (.settled (T := T0) (why := .attested (cert T0 [0, 1, 2])) (.genesis (by decide +kernel)) (by decide +kernel) (by decide +kernel)
      (settled 4 (by decide +kernel)))
    (.settled (T := T0) (why := .attested (cert T0 [0, 1, 2])) (.genesis (by decide +kernel)) (by decide +kernel) (by decide +kernel)
      (settled 4 (by decide +kernel))) (by decide +kernel)))

/-- With f erasures alone, the other keys still form a quorum. -/
def erasedLessRun : Log := List.reverse (handover ++ erasures [0] ++ leaks [1, 2, 3] ++ accepts T0 z1' (.attested (cert T0 [1, 2, 3])))
theorem erasedLess : ¬ CoreV { shortErased := 1 } :=
  broken (log := erasedLessRun) (L := 2) (z := b0) inputs (by decide) rfl (by decide +kernel) (.inl (forked (x := z1) (y := z1')
    (.settled (T := T0) (why := .attested (cert T0 [0, 1, 2])) (.genesis (by decide +kernel)) (by decide +kernel) (by decide +kernel)
      (settled 4 (by decide +kernel)))
    (.settled (T := T0) (why := .attested (cert T0 [1, 2, 3])) (.genesis (by decide +kernel)) (by decide +kernel) (by decide +kernel)
      (settled 4 (by decide +kernel))) (by decide +kernel)))

/-- After f + 1 erasures, f + 1 late leaks give f + 1 attestations on a rival turn. -/
def fewAttestationsRun : Log := List.reverse (handover ++ erasures [0, 1] ++ leaks [2, 3] ++ accepts T0 z1' (.attested (cert T0 [2, 3])))
theorem fewAttestations : ¬ CoreV { pass := .anyAttested } :=
  broken (log := fewAttestationsRun) (L := 2) (z := b0) inputs (by decide) rfl (by decide +kernel) (.inl (forked (x := z1) (y := z1')
    (.settled (T := T0) (why := .attested (cert T0 [0, 1, 2])) (.genesis (by decide +kernel)) (by decide +kernel) (by decide +kernel)
      (settled 3 (by decide +kernel)))
    (.settled (T := T0) (why := .attested (cert T0 [2, 3])) (.genesis (by decide +kernel)) (by decide +kernel) (by decide +kernel)
      (settled 3 (by decide +kernel))) (by decide +kernel)))

/-- A finalization list is not safe after late leaks. Member 0 finalizes a rival turn in view 1, which the others
nullify. After the hand-over its old vote, the faulty key and one late leak complete a list. -/
def lateFinalizationRun : Log := List.reverse (draws 4 ++ [(.launch b0, none)] ++ leaks [3] ++ round T0 0 [0, 1, 2] [0] 0 1 0 b0 z1' ++ votes T0 0 [1, 2] (.nullify 0 1) ⟨b0, b0, []⟩ ++
  round T0 0 [0, 1, 2] [0, 1, 2] 0 2 0 b0 z1 [(.nullify 0 1, cert T0 [1, 2, 3])] ++
  accepts T0 z1 (.finalized 0 2 0 (cert T0 [0, 1, 2])) ++ attests T0 0 [0, 1, 2] z1 ++
  accepts T0 z1 (.attested (cert T0 [0, 1, 2])) ++ erasures [0, 1] ++ leaks [2] ++
  accepts T0 z1' (.finalized 0 1 0 (cert T0 [0, 2, 3])))
theorem lateFinalization : ¬ CoreV { pass := .finalized } :=
  broken (log := lateFinalizationRun) (L := 2) (z := b0) inputs (by decide) rfl (by decide +kernel) (.inl (forked (x := z1) (y := z1')
    (.settled (T := T0) (why := .attested (cert T0 [0, 1, 2])) (.genesis (by decide +kernel)) (by decide +kernel) (by decide +kernel)
      (settled 2 (by decide +kernel)))
    (.settled (T := T0) (why := .finalized 0 1 0 (cert T0 [0, 2, 3])) (.genesis (by decide +kernel)) (by decide +kernel) (by decide +kernel)
      (settled 2 (by decide +kernel))) (by decide +kernel)))

/-- A committee whose last member lists the key of the first. -/
def Kc := committee [(1, 0), (2, 1), (3, 2), (4, 0)]
def d0 : Header := ⟨0, nothing, nothing, names 4 0, dig 1 0⟩
def Tc : Term := ⟨d0, Kc⟩
/-- With no index in the message, two votes of member 0 are evidence against the member that lists the same key, which
has signed nothing at its own place. -/
def noIndexRun : Log := List.reverse (draws 3 ++ [(.launch d0, none)] ++ round Tc 0 [0] [] 0 1 0 d0 b1 ++ round Tc 0 [0] [] 0 1 0 d0 b1' ++
  [(.accuse Tc 3 (.notarize (proposal 0 1 0 b1)) [0] (.notarize (proposal 0 1 0 b1')) [0], none)])
theorem noIndex : ¬ CoreV { index := false } :=
  broken (log := noIndexRun) (L := 2) (z := d0) [hd d0, hd b1, hd b1', cd Kc] (by decide) rfl (by decide +kernel)
    (.inr ⟨Tc, 3, .notarize (proposal 0 1 0 b1), [0], .notarize (proposal 0 1 0 b1'), [0], 0, 0, by decide +kernel,
      ⟨rfl, rfl, rfl, by decide⟩, by decide +kernel, by decide +kernel,
      fun t => absurd ((twiceB_iff ..).2 ⟨0, t⟩) (by decide +kernel)⟩)

/-- Two headers of another domain, which honest keys may attest. -/
def x1 := header 1 0 9 nothing 1
def x2 := header 1 0 9 nothing 2
/-- If attestations count with no test of the header's domain, attestations on headers of another domain give a fork. -/
def noOwnRun : Log := List.reverse (draws 4 ++ [(.launch b0, none)] ++ attests T0 0 [0, 1] x1 ++ attests T0 0 [0, 1] x2 ++
  accepts T0 x1 (.attested (cert T0 [0, 1])) ++ accepts T0 x2 (.attested (cert T0 [0, 1])))
theorem noOwn : ¬ CoreV { own := false } :=
  broken (log := noOwnRun) (L := 2) (z := b0) [hd b0, hd x1, hd x2, cd K0] (by decide) rfl (by decide +kernel)
    (.inl (forked (x := x1) (y := x2)
    (.few (T := T0) (.genesis (by decide +kernel)) (by decide +kernel) (few (by decide +kernel)))
    (.few (T := T0) (.genesis (by decide +kernel)) (by decide +kernel) (few (by decide +kernel))) (by decide +kernel)))

/-- The twins. Under the real rules the runs that need a weaker rule are refused or hold a forgery. The runs that need a
weaker premise are runs of the real game. -/
theorem twins : ([quorumLessRun, countedTwiceRun, attestLessRun, noSkipsRun, noNotarizationRun, noOriginRun, noStopRun,
      noDomainRun, noLinkRun, noTopRun].all fun log => !goodB real log 2 b0 inputs) = true ∧
    goodB real noParentRun 3 b0 inputs = false ∧
    goodB real noIndexRun 2 d0 [hd d0, hd b1, hd b1', cd Kc] = false ∧
    goodB real noOwnRun 2 b0 [hd b0, hd x1, hd x2, cd K0] = false ∧
    ([oneMoreFaultyRun, noErasureRun, erasedLessRun, fewAttestationsRun, lateFinalizationRun].all fun log =>
      goodB real log 2 b0 inputs) = true := by decide +kernel

end Consensus.Witness.Control
