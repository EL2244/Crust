import Gyre.Async.Statement.Model.Parameters
/-! # Box C: attempt sets, and the steps that a step reads

This module groups the live attempts of a signing session into attempt sets. For each step it gives the MSG index that
the step serves and the steps whose taken values the step reads or that fix its shape (rule R8). It also defines the
flags that each switch off one rule of box C.

The functions read a valuation `V`, which gives each step its taken values. Each outcome reads `V` only at the steps
that the plan names for it. This follows rule R13: an outcome follows from the member's own taken values alone.

The specification runs steps 6 and 7 for the attempts of an attempt set together. The model runs them attempt by
attempt, so the points of one attempt may leave before those of another attempt of the same set. This allows more runs
than the specification does.

In the specification a column of step 7 can span two attempts of an attempt set. The model cuts the same points into
columns by attempt, and the adversary can send its points in either cut. -/

namespace Gyre.Async

namespace Flag
/-- By rule C2, the points of an attempt set wait until the member has settled each earlier attempt set, in turn. The flag
drops this wait, so a step of an attempt does not read the values that settle the earlier attempt sets. -/
def attemptsAtOnce : Flag := ⟨2407⟩
/-- Rule C1 says that an attempt set serves MSG j if exactly j - 1 earlier attempt sets gave a signature. No entry and no
signature that the member receives moves this count. The flag lets an attempt set serve the newest MSG that the member
holds, which undoes both parts of the rule. -/
def serveNewest : Flag := ⟨2408⟩
/-- Rule C3 runs step 8 alone, for the first accepted attempt of an attempt set, in order. The flag runs step 8 for each
accepted attempt. -/
def showEachAccepted : Flag := ⟨3670⟩
/-- Step 8 of the specification runs only for an attempt that is accepted and that rule C3 picks. The flag counts as
accepted each attempt that step 6 does not void. -/
def showRejected : Flag := ⟨3671⟩
/-- Box C puts only the attempts that steps 1 to 5 leave live into attempt sets, in order. A void attempt joins no later
step of the plan. The flag runs steps 6 to 8 for an attempt that steps 1 to 5 leave void. The attempt still lies
within the session's count. -/
def runNotLive : Flag := ⟨3875⟩
/-- Rule X3 says that the session makes as many attempts as its values allow. The flag runs steps 6 to 8 for an attempt
past the session's count. The attempt still passes the test that steps 1 to 5 leave it live. -/
def runPastCount : Flag := ⟨3965⟩
/-- Rule C3 runs step 7 for the attempts of the attempt set except those that step 6 voids. The flag runs step 7 for those
attempts too. -/
def openVoided : Flag := ⟨3876⟩
/-- By rule C3, an attempt set is settled once each attempt is void or rejected, or step 8 has given a signature, none or
a void attempt. The flag lets a later attempt set start without the value of an earlier set's step 8. -/
def settleEarly : Flag := ⟨3812⟩
/-- Rule C3 runs step 8 for the first accepted attempt, in order. By rule R8, the tests of the lower attempts of its
attempt set are therefore values that fix its shape. The flag lets step 8 start without them. -/
def pickUntested : Flag := ⟨3960⟩
/-- Box C puts the attempts that steps 1 to 5 leave live into attempt sets, in order. By rule R8, the values of these
steps therefore fix the shape of each step of an attempt. The flag lets steps 6 to 8 start without those values of
steps 1 to 5 that they do not read themselves. -/
def attemptSetsUnfixed : Flag := ⟨3961⟩
end Flag

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A]

/-- This function pairs each step of `sts` with its values under `V`. -/
def valsOn (V : Step → List A) (sts : List Step) : List (Step × List A) := sts.map fun u => (u, V u)

namespace Ctx

variable (c : Ctx K A P) (F : Faults) (s : Sid P A) (η : Shape)

/-- These are the steps that read no MSG and no FIX. In a signing session they are steps 1 to 5 of all attempts. -/
def preSteps : List Step := (List.range (c.circ.npre s η)).map .pre

/-- This is the list of attempts below the session's count `nattempts` that steps 1 to 5 leave live under `V`, in order
(box C). -/
def liveAttempts (V : Step → List A) : List ℕ :=
  (List.range (c.circ.nattempts s η)).filter fun r => c.circ.live s η (valsOn V (c.preSteps s η)) r

/-- Box C puts the live attempts `L` into attempt sets of size `attemptSet`, in order. This function gives the number of
the attempt set of attempt `r`, counted from 0. -/
def attemptSetOf (L : List ℕ) (r : ℕ) : ℕ := L.idxOf r / c.circ.attemptSet

/-- This function lists the attempts of `L` that lie in attempt set `k`, in order. -/
def attemptSetAttempts (L : List ℕ) (k : ℕ) : List ℕ := L.filter fun r => decide (c.attemptSetOf L r = k)

/-- This test holds when step 6's values void attempt `r`. It reads the values of the steps that step 7 (`psi r`) reads. -/
def voided (V : Step → List A) (r : ℕ) : Bool := c.circ.voids s η (valsOn V (c.circ.reads s η (.psi r))) r

/-- This test holds when attempt `r` is accepted at step 7. An attempt that step 6 voids has no step 7 and is never
accepted. The acceptance test reads the steps that step 8 (`lam r`) reads, and the flag `showRejected` skips it. -/
def accepted (V : Step → List A) (r : ℕ) : Bool :=
  !c.voided s η V r && (F .showRejected || c.circ.accepts s η (valsOn V (c.circ.reads s η (.lam r))) r)

/-- Rule C3 runs step 8 alone, for the first accepted attempt, in order. This test holds when attempt `r` is accepted and
no earlier attempt of its attempt set is. With the flag `showEachAccepted`, every accepted attempt is picked. -/
def picked (L : List ℕ) (V : Step → List A) (r : ℕ) : Bool :=
  c.accepted F s η V r && (F .showEachAccepted ||
    (c.attemptSetAttempts L (c.attemptSetOf L r)).all fun r' => decide (r ≤ r') || !c.accepted F s η V r')

/-- This function gives the signature that attempt `r` gives on the message `m` (rule R13). It reads the values of the
attempt's step 8 and of the steps that step 8 reads. It is none when the attempt gives no signature. -/
def attemptResult (m : ℕ) (V : Step → List A) (r : ℕ) : Option A :=
  c.circ.result s η m (valsOn V (.lam r :: c.circ.reads s η (.lam r))) r

/-- These are the steps whose values say whether attempt `r` is void, rejected or accepted. They are the steps that step 7
reads and, if `r` is not void, the steps that step 8 reads. -/
def testReads (V : Step → List A) (r : ℕ) : List Step :=
  c.circ.reads s η (.psi r) ++ if c.voided s η V r then [] else c.circ.reads s η (.lam r)

/-- By rule C3, an attempt set is settled once each attempt is void or rejected, or step 8 has given a signature, none or
a void attempt. This function gives the steps of attempt `r` whose values settle its attempt set. They are the steps
of `testReads`, and step 8 itself if `r` is picked. -/
def settleReads (L : List ℕ) (V : Step → List A) (r : ℕ) : List Step :=
  c.testReads s η V r ++ if c.picked F s η L V r then [.lam r] else []

/-- This test holds when attempt set `k` gave a signature on the message `m`, that is, when some attempt of the set is
picked and gives a signature. -/
def attemptSetSigns (L : List ℕ) (V : Step → List A) (m k : ℕ) : Bool :=
  (c.attemptSetAttempts L k).any fun r => c.picked F s η L V r && (c.attemptResult s η m V r).isSome

/-- Rule C1 says that an attempt set serves MSG j if exactly j - 1 earlier attempt sets gave a signature. The member
judges this by its own taken values on the MSGs that those sets served. This function gives the index that attempt set
`k` serves, from the message `msgOf j` of each index j. Attempt set 0 serves index 1. The result is none if an earlier
attempt set lacks its message. -/
def serves (msgOf : ℕ → Option ℕ) (L : List ℕ) (V : Step → List A) : ℕ → Option ℕ
  | 0 => some 1
  | k + 1 => (serves msgOf L V k).bind fun j => (msgOf j).map fun m =>
      if c.attemptSetSigns F s η L V m k then j + 1 else j

/-- This test holds for an attempt that passes each test of `liveAttempts` except the one that the flag `runNotLive` or
`runPastCount` drops. It is false when both flags are off. -/
def looseAttempt (V : Step → List A) (r : ℕ) : Bool :=
  (F .runNotLive || F .runPastCount) && (F .runPastCount || decide (r < c.circ.nattempts s η)) &&
    (F .runNotLive || c.circ.live s η (valsOn V (c.preSteps s η)) r)

theorem looseAttempt_none (V : Step → List A) (r : ℕ) : c.looseAttempt Faults.none s η V r = false := rfl

/-- By rules C3 and C4, a member runs each step of an attempt set on the attempts that rule C3 gives that step. Step 6
(`w`) runs for each live attempt, and step 7 (`psi`) runs for those that step 6 does not void. Step 8 (`lam`) runs for
the picked attempt. An attempt that `looseAttempt` admits counts as live here, and every step outside the attempts
runs. -/
def runsAttempt (L : List ℕ) (V : Step → List A) : Step → Bool
  | .w r => c.looseAttempt F s η V r || decide (r ∈ L)
  | .psi r => (c.looseAttempt F s η V r || decide (r ∈ L)) && (F .openVoided || !c.voided s η V r)
  | .lam r => (c.looseAttempt F s η V r || decide (r ∈ L)) && c.picked F s η L V r
  | _ => true

/-- For step 8 of attempt `r`, this function gives the test steps (`testReads`) of the attempts up to `r` in its attempt
set. Their values say which attempt step 8 runs for. For every other step the list is empty. -/
def pickReads (L : List ℕ) (V : Step → List A) : Step → List Step
  | .lam r => ((c.attemptSetAttempts L (c.attemptSetOf L r)).filter fun r' => decide (r' ≤ r)).flatMap (c.testReads s η V)
  | _ => []

/-- This function gives the steps whose values settle the attempt sets before set `k` (rule C2). -/
def earlierReads (L : List ℕ) (V : Step → List A) (k : ℕ) : List Step :=
  (L.filter fun r => decide (c.attemptSetOf L r < k)).flatMap (c.settleReads F s η L V)

/-- This function gives the steps whose taken values a step reads or that fix its shape (rule R8). A step outside the
attempts reads only the steps that the circuit names for it. A step of an attempt also reads steps 1 to 5, which fix
the attempt sets, and the steps that pick the attempt for step 8. It further reads the steps that settle each earlier
attempt set (rule C2). The flags `attemptSetsUnfixed`, `pickUntested`, `attemptsAtOnce` and `settleEarly` each drop or
shrink one of these parts. -/
def needList (V : Step → List A) (st : Step) : List Step :=
  match st.attemptNo with
  | none => c.circ.reads s η st
  | some r =>
    let L := c.liveAttempts s η V
    (if F .attemptSetsUnfixed then [] else c.preSteps s η) ++ c.circ.reads s η st ++
      (if F .pickUntested then [] else c.pickReads s η L V st) ++
      if F .attemptsAtOnce then []
      else if F .settleEarly then (L.filter fun r' => decide (c.attemptSetOf L r' < c.attemptSetOf L r)).flatMap (c.testReads s η V)
      else c.earlierReads F s η L V (c.attemptSetOf L r)

/-- This function gives the index of the MSG that a step serves (rule C1), and 0 for a step outside the attempts. It is
none for a step of an attempt that rule C3 does not run. With the flag `serveNewest`, a step serves the newest index
in the run of held MSGs from index 1, up to `maxAttemptSets`. -/
def servedBy (msgOf : ℕ → Option ℕ) (V : Step → List A) (st : Step) : Option ℕ :=
  match st.attemptNo with
  | none => some 0
  | some r =>
    let L := c.liveAttempts s η V
    if c.runsAttempt F s η L V st then
      if F .serveNewest then some ((List.range' 1 (c.maxAttemptSets s)).takeWhile fun i => (msgOf i).isSome).length
      else c.serves F s η msgOf L V (c.attemptSetOf L r)
    else none

/-- This is the valuation that reads the taken values `look`, with the empty list for a step that has none. -/
def valuation (look : Step → Option (List A)) : Step → List A := fun u => (look u).getD []

/-- This function gives the index that the step serves and the steps whose values it reads (rules R8 and C2). It works
from the held messages `msgOf` and the taken values `look`. It is none while a value that the step reads is not taken,
or when the step serves no index. -/
def needs (msgOf : ℕ → Option ℕ) (look : Step → Option (List A)) (st : Step) : Option (ℕ × List Step) :=
  let sts := c.needList F s η (valuation look) st
  if sts.all fun u => (look u).isSome then (c.servedBy F s η msgOf (valuation look) st).map fun j => (j, sts)
  else none

end Ctx

end Gyre.Async
