import Enrol.Statement.Run

/-!
# One pad polynomial serves one committee

A shorter form of enrolment would put all pads of candidate `k` on one polynomial `r_k` of degree
below `T`, so that one commitment binds its new share. Theorem 3 of
`proofs/lower-bounds/enrolment.md` says that this fails. Let `T - 1` old parties `cOld` be corrupt, and
let two honest old parties deal from one sharing to two committees, each with `T' - 1` corrupt
members. If an honest `k` sits in both, at points where `V_0` and `V_1` differ (`V_i` has degree below
`T'`, value 1 at 0 and zeros at the corrupt members of committee `i`), then the view fixes the secret;
the two dealers may be one party. A single run in this form hides the secret (`PolyOneRunHides`), so
the fault lies in the second committee.

With independent pads and two distinct dealers, the same two runs hide the secret: a fixed shift of
the coins keeps the view and moves the secret. These two claims show one honest deal to each
committee. `ForkHides` takes any number of committees and deals from one sharing, on the premise that
each pad which is not known serves one committee. A second deal by one dealer on the same pads, to
another committee or from another sharing, is unsafe: `OneDealerFixes` and `TwoSourcesFix` show that it
can give the secret.

Corruption is static and counted per candidate: a corrupt candidate shows all of its pads, in
both committees. The deals of corrupt dealers are left out of the view, since the adversary
computes them itself. The statements allow any base of `T' - 1` members, the protocol's
first `T' - 1` points among them. Pads are indexed by candidate and old party, as under one order
number.
-/

namespace Enrol

open Polynomial

variable {F P Q : Type*} [Field F] [DecidableEq P] [DecidableEq Q]

/-- Pads on one polynomial per candidate: the pad of `k` to `j` is `r_k(x j)`, where `r_k` has the
coefficients `r k 0, ..., r k (T - 1)`. -/
noncomputable def onPoly (A : Old F P) (r : Q → Fin A.T → F) (k : Q) (j : P) : F :=
  ∑ m, r k m * A.x j ^ (m : ℕ)

/-- Two runs from the first sharing. Old parties `cOld` and candidates `cNew` are corrupt. Run `i`
names committee `com i`, and its honest dealer `dealer i` posts offsets. -/
noncomputable def twoViews (A : Old F P) (com : Fin 2 → Committee F Q) (dealer : Fin 2 → P)
    (cOld : Finset P) (cNew : Finset Q) (s : F) (a : Fin (A.T - 1) → F) (pad : Q → P → F) :
    Fin 2 → View F P Q :=
  fun i => view A (com i) {dealer i} ⟨cOld, cNew, fun _ => ∅⟩ s a pad

/-- `V` for a committee: value 1 at 0 and zeros at its corrupt members. -/
noncomputable def corruptVanisher (com : Committee F Q) (cNew : Finset Q) : F[X] :=
  vanisher (cNew ∩ com.members) com.y

/-- **One pad polynomial serves one committee.** With pads on one polynomial per candidate, exactly
`T - 1` corrupt old parties and `T' - 1` corrupt members in each committee, two values of the
secret that give the same view of the two runs are equal, if an honest `k` in both committees
has `V_0(y_0 k) ≠ V_1(y_1 k)`. The two dealers may be one party. -/
def PolyPadsFix : Prop :=
  ∀ (F P Q : Type) [Field F] [DecidableEq P] [DecidableEq Q] (A : Old F P) (com : Fin 2 → Committee F Q)
    (dealer : Fin 2 → P) (cOld : Finset P) (cNew : Finset Q) (k : Q),
    cOld.card = A.T - 1 → (∀ i, dealer i ∉ cOld) → (∀ i, (cNew ∩ (com i).members).card = (com i).T' - 1) →
    (∀ i, k ∈ (com i).members) → k ∉ cNew →
    (corruptVanisher (com 0) cNew).eval ((com 0).y k) ≠ (corruptVanisher (com 1) cNew).eval ((com 1).y k) →
    Fixes (fun s (ω : (Fin (A.T - 1) → F) × (Q → Fin A.T → F)) =>
      twoViews A com dealer cOld cNew s ω.1 (onPoly A ω.2))

/-- **One run on pad polynomials hides the secret.** Over a finite field, with pads on one polynomial
per candidate, at most `T - 1` corrupt old parties and at most `T' - 1` corrupt members, uniform coins
give the view of one run, with any set of dealers, one distribution for all secrets. -/
def PolyOneRunHides : Prop :=
  ∀ (F P Q : Type) [Field F] [Fintype F] [DecidableEq P] [DecidableEq Q] [Fintype Q] (A : Old F P)
    (com : Committee F Q) (dealers cOld : Finset P) (cNew : Finset Q),
    cOld.card ≤ A.T - 1 → (cNew ∩ com.members).card ≤ com.T' - 1 →
      SameLaw (fun s (ω : (Fin (A.T - 1) → F) × (Q → Fin A.T → F)) =>
        view A com dealers ⟨cOld, cNew, fun _ => ∅⟩ s ω.1 (onPoly A ω.2))

/-- The shift for independent pads: add `w W` to the first sharing, where `W` has value 1 at 0 and
zeros at the corrupt old parties, and add `w W(x j) V_i(y_i k)` to the pad of each member `k` of
committee `i` to its dealer `j`. It is a translation of the coins, so a bijection. -/
noncomputable def pairShift (A : Old F P) (com : Fin 2 → Committee F Q) (dealer : Fin 2 → P)
    (cOld : Finset P) (cNew : Finset Q) (w : F) : Coins A Q :=
  (higher (A.T - 1) (C w * vanisher cOld A.x),
   fun k j => ∑ i, if dealer i = j ∧ k ∈ (com i).members then
     w * (vanisher cOld A.x).eval (A.x j) * (corruptVanisher (com i) cNew).eval ((com i).y k)
     else 0)

/-- **Independent pads hide the secret in the same two runs.** With at most `T - 1` corrupt old
parties, at most `T' - 1` corrupt members in each committee and two distinct honest dealers, the
shift by `w` keeps the view of both runs and moves the secret from `s` to `s + w`. -/
def PairPadsHide : Prop :=
  ∀ (F P Q : Type) [Field F] [DecidableEq P] [DecidableEq Q] (A : Old F P) (com : Fin 2 → Committee F Q)
    (dealer : Fin 2 → P) (cOld : Finset P) (cNew : Finset Q),
    cOld.card ≤ A.T - 1 → (∀ i, dealer i ∉ cOld) → dealer 0 ≠ dealer 1 →
    (∀ i, (cNew ∩ (com i).members).card ≤ (com i).T' - 1) →
    ∀ (w s : F) (ω : Coins A Q),
      twoViews A com dealer cOld cNew (s + w) (ω + pairShift A com dealer cOld cNew w).1
          (ω + pairShift A com dealer cOld cNew w).2
        = twoViews A com dealer cOld cNew s ω.1 ω.2

/-- **The same, as one law for all secrets.** Over a finite field, with finitely many parties and
the premises of `PairPadsHide`, uniform coins give the view of the two runs one distribution for
all secrets. -/
def PairPadsSameLaw : Prop :=
  ∀ (F P Q : Type) [Field F] [Fintype F] [DecidableEq P] [Fintype P] [DecidableEq Q] [Fintype Q]
    (A : Old F P) (com : Fin 2 → Committee F Q) (dealer : Fin 2 → P) (cOld : Finset P)
    (cNew : Finset Q),
    cOld.card ≤ A.T - 1 → (∀ i, dealer i ∉ cOld) → dealer 0 ≠ dealer 1 →
    (∀ i, (cNew ∩ (com i).members).card ≤ (com i).T' - 1) →
      SameLaw (fun s (ω : Coins A Q) => twoViews A com dealer cOld cNew s ω.1 ω.2)

end Enrol
