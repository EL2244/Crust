import Refine.SeedEngine.Statement.LinkBuilt
import Refine.SeedEngine.Statement.PlaceRows
/-! # The link in an honest run

These claims read no code, and they cover the plans on fields (OnFields). In a run that goes through, the dealers deal truly, so the rows of the link need no premise, and the gap
is zero if the ties hold. -/
noncomputable section
namespace Refine.SeedEngine.Batch
open Aeneas Aeneas.Std Rust seed_engine Classical
open seed_engine.program hiding Ring Unit

/-- Rules on dealers that the other files do not list. -/
structure Dealing (P : Plan) : Prop where
  once : ((dealers P).map (·.owner.val)).Nodup
  apart : RowsApart P
  wires : ∀ d ∈ dealers P, Build.Lined P d ∧ (node P (listWire P d)).slot.val = 0 ∧
    (∀ u ∈ d.sums.val, u.quotients.val ∉ numberWires P d) ∧ ∀ w ∈ leafWires P d, ¬ Spread P w
/-- All wires are shared, as in Table.Sound, and the values have the rings and counts of the plan. -/
structure Table.Wired (T : Table) (P : Plan) : Prop where
  shared : ∀ w < P.nodes.val.length, ¬ Spread P w → T.Shares P w
  spread : ∀ w, Spread P w → ∀ s < P.terms.slots.val,
    OnCurve (pointE (deg P)) (slotE P.terms s) (preparers P) P.terms.f.val (fun j => (T.points j w).ks.getD s 0) ((T.values w).ks.getD s 0) ∧
    OnCurve Check.pointF (Check.slotF s) (preparers P) P.terms.f.val (fun j => (T.points j w).fs.getD s 0) ((T.values w).fs.getD s 0)
  typed : Typed P T.mem
/-- A run has gone through up to message r, which all targets have prepared as z and send. -/
structure Before (aes : Cipher) (P : Plan) (k : ℕ → keys.Keys) (T : Table) (r : ℕ) (c : Coordinator) (z x' : ℕ → Party)
    (m : ℕ → Common.Bytes) : Prop where
  going : ∃ x, Going aes P k T x c ∧ ∀ j ∈ allTargets P, (x j).prepare = .ok (.ok (), z j) ∧ T.Covers j (z j).mem
  sending : Sending aes P k r c.g z x' m
/-- All preparers hold the weights and the factors of y. -/
def HoldAll (P : Plan) (z : ℕ → Party) (y : Linked) : Prop :=
  Shaped P y ∧ ∀ j ∈ members (preparers P), ∀ l ∈ (z j).link, l.weights = y.weights ∧ l.factors = y.factors
/-- The two lines of dealer d hold on the values v. -/
def DealerRows (P : Plan) (v : ℕ → Vec) (d : Dealer) : Prop :=
  (∀ i < d.depth.val, (v d.left.val).ks.getD i 0 * (v d.right.val).ks.getD i 0 = (v d.claims.val).ks.getD i 0) ∧
  ∑ s ∈ Finset.range P.terms.slots.val, (v d.last.val).ks.getD s 0 = 0

/-- **Dealers deal truly in a run,** for some digest g and exponents χ, which the claim does not tie to the digest and the second coin of the run. After the
steps of the link, their lines hold, and the gap is zero if the ties hold. Plans on
fields have no tie modulo p, so the last clause speaks of no tie. -/
def LinkRuns : Prop := ∀ aes P k (T : Table) r c z x' m y, RunOk P → OnFields P → FlowOk P → Placed P → Dealing P → T.Wired P →
  Before aes P k T r c z x' m → HoldAll P z y → ∀ l ∈ P.link, l.after.val + 4 < r →
  (∃ g χ, ∀ d ∈ dealers P, DealsTruly P y g χ T.mem d ∧ DealerRows P T.values d) ∧
  (TiesHold P y T.mem 0 → ∑ s ∈ Finset.range P.terms.slots.val, gapOf P y T.mem s = 0) ∧
  (TiesHold P y T.mem 1 → ∑ s ∈ Finset.range P.terms.slots.val, gapOfP P y T.mem s = 0)

/-- L is one of the two lines of dealer d. -/
def OfDealer (d : Dealer) (L : Line) : Prop := L.ring = .K ∧ L.public = none ∧ L.form.star = none ∧
  (L.count = d.depth ∧ L.form.products.val = [(d.left, d.right)] ∧ L.form.linear = none ∧ L.wire = some d.claims ∧ L.slot.isSome ∨
    L.form.products.val = [] ∧ L.form.linear = some d.last ∧ L.wire = none ∧ L.slot = none)
/-- All rows of the line hold on v. -/
def LineHolds {R : Type} [CommRing R] (C : Check.Checks R) (P : Plan) (v : Mem) (L : Line) : Prop := match L.slot with
  | some _ => ∀ r < L.count.val, Check.row C v L r = 0
  | none => ∑ s ∈ Finset.range P.terms.slots.val, Check.row C v L s = 0
/-- The lines that repeat no place and belong to no dealer hold on v. These are the claims of the caller. -/
def ClaimsHold (P : Plan) (v : Mem) : Prop := ∀ f ∈ P.folds.val, ∀ i ∈ Check.order f, let L := line P i
  (∀ s ∈ P.steps.val, ¬ Repeats L s) → (∀ d ∈ dealers P, ¬ OfDealer d L) →
    if f.ring = .K then LineHolds Check.checkK P v L else LineHolds Check.checkF P v L
/-- **An honest batch passes if the claims and ties of its callers hold.** Let a run go through all rounds on a table that shares all
wires, with blinds that hold one value in all slots and with one list of weights and factors, and let all targets send the message of
Verdict. Then the coordinator answers, and each target ends with its digest. On fields the premise on ties asks nothing for m = 1,
since no tie lies modulo p. -/
def HonestBatch : Prop := ∀ aes P k (T : Table) c z x' m, RunOk P → OnFields P → FlowOk P → Placed P → Panels P → Dealing P → T.Wired P →
  (∀ f ∈ P.folds.val, ∀ w ∈ f.further.val, T.values w.val = T.values f.blinds.val) → Before aes P k T (rounds P + 1) c z x' m →
  (∀ j ∈ allTargets P, T.Covers j ((z j).withBlinds aes (k j)).mem) → ClaimsHold P T.mem →
  (P.link.isSome → ∃ y, HoldAll P z y ∧ (∀ j ∈ allTargets P, ∀ l ∈ (z j).link, l.weights = y.weights) ∧ ∀ m ≤ 1, TiesHold P y T.mem m) →
  ∃ reply : ℕ → Common.Bytes, (coordinate P c ((allTargets P).map m)).1 = .ok ((allTargets P).map reply) ∧
    ∀ j ∈ allTargets P, ((x' j).finish (reply j)).1 = .ok c.g

end Refine.SeedEngine.Batch
