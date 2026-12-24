import Enrol.Statement.Lost

/-!
# Many runs from one sharing, and an adversary that chooses as it goes

A fork of the board, or a dropped naming, lets old parties deal from one sharing to several
committees. Here any finite family of runs starts from the first sharing and shares one table of
independent ideal pads. The premise is `OneCommittee`: each pad that the adversary does not know
serves one committee. A deal under a fresh order number has fresh pads, so it is a run whose members
are new indices of the table (take pairs of a candidate and an order number as `Q`). An old party is
lost if it is lost in one of the runs. `ForkHides` is for committees, dealers and reads fixed in
advance.

`AdaptiveHides` lets the adversary act in stages. At each stage it sees all earlier views. It may then
read more places, name a committee with its base for a run in which nobody has dealt, let more old
parties deal, and set each pad that it knows to a value of its choice (the pads of a corrupt
candidate, or zero for an open pair). The adversary is a function of its views, and the claim holds
for each such function, so coins of its own change nothing.

Both claims let a dealer deal again to the same committee with another base, and the second also
under other values of known pads. This is more than the protocol allows, and it is harmless on
ideal pads only, since the real commitments bear one statement.

This is Theorem 4 of `proofs/lower-bounds/enrolment.md` for the runs from one sharing. Runs from the
outputs of these runs are left out. The views hold nothing from signing and no outside read of a
share, as in `view`.
-/

namespace Enrol

variable {F P Q ι : Type*} [Field F] [DecidableEq P] [DecidableEq Q]

/-- Two namings of one committee: the members, their points and the threshold agree, and the bases
may differ. -/
def Committee.Same (c c' : Committee F Q) : Prop :=
  c.members = c'.members ∧ (∀ k ∈ c.members, c.y k = c'.y k) ∧ c.T' = c'.T'

/-- Each pad that is not known serves one committee: if `j` deals in two runs whose committees both
hold `k`, and the pad of `k` to `j` is not known, the two runs name one committee. -/
def OneCommittee (com : ι → Committee F Q) (dealers : ι → Finset P) (E : Reads P Q) : Prop :=
  ∀ i i' j k, j ∈ dealers i → j ∈ dealers i' → k ∈ (com i).members → k ∈ (com i').members →
    ¬ E.knows k j → (com i).Same (com i')

/-- The old parties that are lost in some run. -/
def lostAll [Fintype ι] (com : ι → Committee F Q) (dealers : ι → Finset P) (E : Reads P Q) : Finset P :=
  Finset.univ.biUnion fun i => lost (com i) (dealers i) E

/-- **A fork hides the secret.** Over a finite field, take finitely many runs from the first sharing on
one table of pads, with any number of dealers in each. If each pad that is not known serves one
committee and fewer than `T` old parties are lost, the views of all runs together have one
distribution for all secrets. -/
def ForkHides : Prop :=
  ∀ (F P Q ι : Type) [Field F] [Fintype F] [DecidableEq P] [Fintype P] [DecidableEq Q] [Fintype Q]
    [Fintype ι] (A : Old F P) (com : ι → Committee F Q) (dealers : ι → Finset P) (E : Reads P Q),
    OneCommittee com dealers E → (lostAll com dealers E).card < A.T →
      SameLaw (fun s (ω : Coins A Q) (i : ι) => view A (com i) (dealers i) E s ω.1 ω.2)

/-- What the adversary has settled at one stage. -/
structure Stage (F P Q ι : Type*) [Field F] where
  /-- the committee of each run, with its base -/
  com : ι → Committee F Q
  /-- the old parties that have dealt in each run -/
  dealers : ι → Finset P
  /-- the places read so far -/
  reads : Reads P Q
  /-- the values that the adversary sets for pads; they count only for pads that it knows -/
  chosen : Q → P → Option F

namespace Stage

/-- The pads in use at a stage: a known pad has the value that the adversary set, if it set one, and
all other pads are the coins. -/
def pads (st : Stage F P Q ι) (pad : Q → P → F) (k : Q) (j : P) : F :=
  if st.reads.knows k j then (st.chosen k j).getD (pad k j) else pad k j

/-- The views of all runs at a stage. -/
noncomputable def views (A : Old F P) (st : Stage F P Q ι) (s : F) (ω : Coins A Q) (i : ι) : View F P Q :=
  view A (st.com i) (st.dealers i) st.reads s ω.1 (st.pads ω.2)

/-- A later stage keeps the deals and the reads of an earlier one, and the committee of each run in
which some party has dealt. The values set for known pads are free at each stage. -/
def Grows (st st' : Stage F P Q ι) : Prop :=
  (∀ i, st.dealers i ⊆ st'.dealers i) ∧ (∀ i, (st.dealers i).Nonempty → st'.com i = st.com i) ∧
    st.reads.old ⊆ st'.reads.old ∧ ∀ k j, st.reads.knows k j → st'.reads.knows k j

end Stage

/-- All that the adversary `plan` has seen after `m` stages, the newest views first. It picks each
stage from what it has seen before. -/
noncomputable def history (A : Old F P) (plan : List (ι → View F P Q) → Stage F P Q ι) (s : F)
    (ω : Coins A Q) : ℕ → List (ι → View F P Q)
  | 0 => []
  | m + 1 => (plan (history A plan s ω m)).views A s ω :: history A plan s ω m

/-- The stage number `m` that `plan` picks under the secret `s` and the coins `ω`. -/
noncomputable def stageAt (A : Old F P) (plan : List (ι → View F P Q) → Stage F P Q ι) (s : F)
    (ω : Coins A Q) (m : ℕ) : Stage F P Q ι :=
  plan (history A plan s ω m)

/-- **An adaptive adversary learns nothing.** Over a finite field, let an adversary act in the stages
`0, ..., n`. Under each secret and all coins, let each stage keep what the stage before settled, and
at the last stage let each pad that is not known serve one committee and fewer than `T` old parties
be lost. Then all that it sees has one distribution for all secrets. -/
def AdaptiveHides : Prop :=
  ∀ (F P Q ι : Type) [Field F] [Fintype F] [DecidableEq P] [Fintype P] [DecidableEq Q] [Fintype Q]
    [Fintype ι] (A : Old F P) (plan : List (ι → View F P Q) → Stage F P Q ι) (n : ℕ),
    (∀ s ω, ∀ m < n, (stageAt A plan s ω m).Grows (stageAt A plan s ω (m + 1))) →
    (∀ s ω, let last := stageAt A plan s ω n
      OneCommittee last.com last.dealers last.reads ∧
        (lostAll last.com last.dealers last.reads).card < A.T) →
      SameLaw (fun s (ω : Coins A Q) => history A plan s ω (n + 1))

end Enrol
