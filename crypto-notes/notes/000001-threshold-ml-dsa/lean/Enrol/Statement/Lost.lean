import Enrol.Statement.Run

/-!
# Lost places in one run

Theorem 4 of `proofs/lower-bounds/enrolment.md`, for a single run. A pair (dealer `j`, member `k`) is
open when the pad of `k` to `j` is known (`Reads.knows`). An old party is *lost* if it is exposed,
or if it deals and at least `T'` members of the committee have a known pad to it. If fewer than `T`
old parties are lost, a shift of the coins keeps the view and moves the secret by any `w`: add
`w V` to the first sharing, where `V` has value 1 at 0 and zeros at the lost parties, and
`w G_j(y k)` to each pad, where `G_j` has degree below `T'`, value `V(x j)` at 0 and zeros at the
known receivers of `j`. Each output `S` then moves by `w V'` with `V' = Σ_{j ∈ S} L_j G_j`, which
has value 1 at 0 and zeros at the exposed members. If `T` or more are lost, the view fixes the
secret, so the rule is exact for one run. The view holds nothing from signing and no outside read
of a share, and the reads are fixed in advance (`AdaptiveHides` lifts the last limit). Exposed
dealers here deal by the rule; their offsets are then functions of what their exposure already shows.

**Several runs.** Theorem 4 is for a tree of runs over several terms, where a place is also lost
through receivers that are lost in a later run. Its premise is that *each pad serves one source
sharing and one committee*. `LostStep` is one step of its recursion, for one run from any source
sharing: if the source moves by `w U`, where `U` has degree below `T` and zeros at the lost old parties
of the run (with a set `Y` of receivers that are lost in later runs counted as known), a shift of the
pads keeps the view of the run, and each output moves by `w U'`, where `U'(0) = U(0)` and `U'` is zero
at the exposed members and at `Y`. Each step shifts the pads of its own run, so steps need not join
without that premise. Two runs that share an unknown pad can each meet `LostStep` and hide the secret,
and yet fix it together (`OneDealerFixes`, `TwoSourcesFix`). Under the premise, `ChainHides` joins two
runs in a chain, and `ForkHides` joins the runs from one sharing. The induction over a whole tree is
not in Lean.
-/

namespace Enrol

open Polynomial

variable {F P Q : Type*} [Field F] [DecidableEq P] [DecidableEq Q]

/-- The members of the committee whose pad to old party `j` is known as a receiver's: exposed
members and open pairs. -/
def known (com : Committee F Q) (E : Reads P Q) (j : P) : Finset Q :=
  com.members.filter (fun k => k ∈ E.new ∨ k ∈ E.opened j)

/-- The lost old parties: the exposed ones, and each dealer with at least `T'` known receivers. -/
def lost (com : Committee F Q) (dealers : Finset P) (E : Reads P Q) : Finset P :=
  E.old ∪ dealers.filter (fun j => com.T' ≤ (known com E j).card)

/-- `V`: value 1 at 0 and zeros at the lost old parties. -/
noncomputable def lostV (A : Old F P) (com : Committee F Q) (dealers : Finset P) (E : Reads P Q) : F[X] :=
  vanisher (lost com dealers E) A.x

/-- `G_j`: for a dealer that is not lost, value `V(x j)` at 0 and zeros at its known receivers;
zero for other old parties. -/
noncomputable def lostG (A : Old F P) (com : Committee F Q) (dealers : Finset P) (E : Reads P Q) (j : P) :
    F[X] :=
  if j ∈ dealers ∧ j ∉ lost com dealers E then
    C ((lostV A com dealers E).eval (A.x j)) * vanisher (known com E j) com.y
  else 0

/-- The shift by `w`: `w V` on the first sharing, and `w G_j(y k)` on the pad of each member `k` to
`j`. It is a translation of the coins, so a bijection. -/
noncomputable def lostShift (A : Old F P) (com : Committee F Q) (dealers : Finset P) (E : Reads P Q)
    (w : F) : Coins A Q :=
  (higher (A.T - 1) (C w * lostV A com dealers E),
   fun k j => if k ∈ com.members then w * (lostG A com dealers E j).eval (com.y k) else 0)

/-- `V' = Σ_{j ∈ S} L_j G_j`: the move of the output of the deals `S`, per unit of `w`. -/
noncomputable def lostOut (A : Old F P) (com : Committee F Q) (dealers : Finset P) (E : Reads P Q)
    (S : Finset P) : F[X] :=
  ∑ j ∈ S, C (lag A.x S j) * lostG A com dealers E j

/-- **The shift.** If fewer than `T` old parties are lost, the shift by `w` keeps the view and moves
the secret from `s` to `s + w`. Each output of at least `T` deals moves by `w V'`, where `V'` has
degree below `T'`, value 1 at 0 and zeros at the exposed members. -/
def LostShift : Prop :=
  ∀ (F P Q : Type) [Field F] [DecidableEq P] [DecidableEq Q] (A : Old F P) (com : Committee F Q)
    (dealers : Finset P) (E : Reads P Q),
    (lost com dealers E).card < A.T → ∀ (w s : F) (ω : Coins A Q),
      view A com dealers E (s + w) (ω + lostShift A com dealers E w).1
          (ω + lostShift A com dealers E w).2 = view A com dealers E s ω.1 ω.2 ∧
      ∀ S ⊆ dealers, A.T ≤ S.card →
        newPoly com A.x S (A.first (s + w) (ω + lostShift A com dealers E w).1)
            (ω + lostShift A com dealers E w).2
          = newPoly com A.x S (A.first s ω.1) ω.2 + C w * lostOut A com dealers E S ∧
        (lostOut A com dealers E S).degree < com.T' ∧ (lostOut A com dealers E S).eval 0 = 1 ∧
        ∀ k ∈ com.members, k ∈ E.new → (lostOut A com dealers E S).eval (com.y k) = 0

/-- **The exact condition for one run.** The view fixes the secret if and only if at least `T` old
parties are lost. -/
def LostExact : Prop :=
  ∀ (F P Q : Type) [Field F] [DecidableEq P] [DecidableEq Q] (A : Old F P) (com : Committee F Q)
    (dealers : Finset P) (E : Reads P Q),
    Fixes (fun s (ω : Coins A Q) => view A com dealers E s ω.1 ω.2) ↔ A.T ≤ (lost com dealers E).card

/-- **One law for all secrets.** Over a finite field, with finitely many parties, if fewer than `T`
old parties are lost then uniform coins give the view of the run one distribution for all
secrets. -/
def LostHides : Prop :=
  ∀ (F P Q : Type) [Field F] [Fintype F] [DecidableEq P] [Fintype P] [DecidableEq Q] [Fintype Q]
    (A : Old F P) (com : Committee F Q) (dealers : Finset P) (E : Reads P Q),
    (lost com dealers E).card < A.T →
      SameLaw (fun s (ω : Coins A Q) => view A com dealers E s ω.1 ω.2)

/-- The members of the committee whose pad to `j` is known, or who are lost in a later run (`Y`). -/
def knownWith (com : Committee F Q) (E : Reads P Q) (Y : Finset Q) (j : P) : Finset Q :=
  com.members.filter (fun k => k ∈ E.new ∨ k ∈ E.opened j ∨ k ∈ Y)

/-- The lost old parties of a run whose receivers `Y` are lost in later runs. -/
def lostWith (com : Committee F Q) (dealers : Finset P) (E : Reads P Q) (Y : Finset Q) : Finset P :=
  E.old ∪ dealers.filter (fun j => com.T' ≤ (knownWith com E Y j).card)

/-- `G_j` for a source that moves by `U`: for a dealer that is not lost, value `U(x j)` at 0 and
zeros at its known receivers and at `Y`; zero for other old parties. -/
noncomputable def stepG (A : Old F P) (com : Committee F Q) (dealers : Finset P) (E : Reads P Q)
    (Y : Finset Q) (U : F[X]) (j : P) : F[X] :=
  if j ∈ dealers ∧ j ∉ lostWith com dealers E Y then
    C (U.eval (A.x j)) * vanisher (knownWith com E Y j) com.y
  else 0

/-- The shift of the pads: `w G_j(y k)` on the pad of each member `k` to `j`. -/
noncomputable def stepShift (A : Old F P) (com : Committee F Q) (dealers : Finset P)
    (E : Reads P Q) (Y : Finset Q) (U : F[X]) (w : F) (k : Q) (j : P) : F :=
  if k ∈ com.members then w * (stepG A com dealers E Y U j).eval (com.y k) else 0

/-- `U' = Σ_{j ∈ S} L_j G_j`: the move of the output of the deals `S`, per unit of `w`. -/
noncomputable def stepOut (A : Old F P) (com : Committee F Q) (dealers : Finset P) (E : Reads P Q)
    (Y : Finset Q) (U : F[X]) (S : Finset P) : F[X] :=
  ∑ j ∈ S, C (lag A.x S j) * stepG A com dealers E Y U j

/-- **One step of the recursion.** Let a run deal from any source sharing `f`, and let the source
move by `w U`, where `U` has degree below `T` and zeros at the run's lost old parties, counting the
receivers `Y` as known. Then the shift of the pads keeps the view of the run, and each output of at
least `T` deals moves by `w U'`, where `U'` has degree below `T'`, value `U(0)` at 0, and zeros at
the exposed members and at `Y`. -/
def LostStep : Prop :=
  ∀ (F P Q : Type) [Field F] [DecidableEq P] [DecidableEq Q] (A : Old F P) (com : Committee F Q)
    (dealers : Finset P) (E : Reads P Q) (Y : Finset Q) (U : F[X]),
    U.degree < A.T → (∀ j ∈ lostWith com dealers E Y, U.eval (A.x j) = 0) →
    ∀ (w : F) (f : F[X]) (pad : Q → P → F),
      runView A com dealers E (f + C w * U) (pad + stepShift A com dealers E Y U w)
          = runView A com dealers E f pad ∧
      ∀ S ⊆ dealers, A.T ≤ S.card →
        newPoly com A.x S (f + C w * U) (pad + stepShift A com dealers E Y U w)
          = newPoly com A.x S f pad + C w * stepOut A com dealers E Y U S ∧
        (stepOut A com dealers E Y U S).degree < com.T' ∧
        (stepOut A com dealers E Y U S).eval 0 = U.eval 0 ∧
        ∀ k ∈ com.members, (k ∈ E.new ∨ k ∈ Y) → (stepOut A com dealers E Y U S).eval (com.y k) = 0

/-- The members of a committee as the old parties of the next run. -/
def Committee.asOld (com : Committee F Q) : Old F {k // k ∈ com.members} where
  x := fun k => com.y k
  x_inj := fun a b h => Subtype.ext (com.y_inj a.2 b.2 h)
  x_ne := fun k => com.y_ne k k.2
  T := com.T'
  one_le := com.B_card ▸ Nat.le_add_left 1 _

/-- **Two runs in a chain.** Run 1 deals from the first sharing to `c1`. Run 2 deals from the output of
at least `T` deals `S` of run 1 to `c2`, on a table of pads of its own. Count the members of `c1` that
are lost in run 2 as known receivers in run 1. Over a finite field, if fewer than `T` old parties are
then lost in run 1, the views of both runs together have one distribution for all secrets. The claim is
static: both committees, the dealers, the one output `S` and the reads are fixed in advance, and all pads
are uniform, also those of exposed candidates. No claim joins adaptive reads with a second run in a
chain. `Witness.Real.chainNeedsY` shows that the count of members lost in run 2 is needed. -/
def ChainHides : Prop :=
  ∀ (F P Q R : Type) [Field F] [Fintype F] [DecidableEq P] [Fintype P] [DecidableEq Q] [Fintype Q]
    [DecidableEq R] [Fintype R] (A : Old F P) (c1 : Committee F Q) (D1 S : Finset P) (E1 : Reads P Q)
    (c2 : Committee F R) (D2 : Finset {k // k ∈ c1.members}) (E2 : Reads {k // k ∈ c1.members} R),
    S ⊆ D1 → A.T ≤ S.card →
    (lostWith c1 D1 E1 ((lost c2 D2 E2).map (Function.Embedding.subtype _))).card < A.T →
      SameLaw (fun s (ω : Coins A Q × (R → {k // k ∈ c1.members} → F)) =>
        (view A c1 D1 E1 s ω.1.1 ω.1.2,
         runView c1.asOld c2 D2 E2 (newPoly c1 A.x S (A.first s ω.1.1) ω.1.2) ω.2))

end Enrol
