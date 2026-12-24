import Enrol.Statement.Committees

/-!
# One pad serves one source sharing and one committee

Theorem 4 of `proofs/lower-bounds/enrolment.md` has the premise that each pad serves one source sharing
and one committee. The protocol meets it by the dealer's durable note (one statement for each order
number) and by the rule that a party holds one share. The two claims below show what happens on
independent ideal pads when either half fails. Beside `T - 1` corrupt old parties, the two deals of one
honest dealer can give the secret, although each deal alone hides it. So steps of the kind `LostStep`
need not join on pads that they share.

In the real protocol each second statement under one order number is unsafe, also one to the same
committee, since it opens the commitments once too often (section 11 of `proofs/enrolled-pads.md`).
That loss lies outside this model.
-/

namespace Enrol

open Polynomial

/-- **One pad, two committees.** Let one honest old party `j` deal from one sharing to two committees on
one table of independent pads, beside exactly `T - 1` corrupt old parties and `T' - 1` corrupt members
in each committee. If an honest `k` in both committees has `V_0(y_0 k) ≠ V_1(y_1 k)`, the view of the
two runs fixes the secret. -/
def OneDealerFixes : Prop :=
  ∀ (F P Q : Type) [Field F] [DecidableEq P] [DecidableEq Q] (A : Old F P) (com : Fin 2 → Committee F Q)
    (j : P) (cOld : Finset P) (cNew : Finset Q) (k : Q),
    cOld.card = A.T - 1 → j ∉ cOld → (∀ i, (cNew ∩ (com i).members).card = (com i).T' - 1) →
    (∀ i, k ∈ (com i).members) → k ∉ cNew →
    (corruptVanisher (com 0) cNew).eval ((com 0).y k) ≠ (corruptVanisher (com 1) cNew).eval ((com 1).y k) →
    Fixes (fun s (ω : Coins A Q) => twoViews A com (fun _ => j) cOld cNew s ω.1 ω.2)

/-- **One pad, two source sharings.** Let one honest old party `j` deal to one committee twice on one
table of independent pads: from the first sharing, and from a sharing `g` that the adversary knows
(a fixed polynomial). Beside exactly `T - 1` corrupt old parties and no corrupt candidate, the two views
fix the secret once the committee has a member `k` outside the base. -/
def TwoSourcesFix : Prop :=
  ∀ (F P Q : Type) [Field F] [DecidableEq P] [DecidableEq Q] (A : Old F P) (com : Committee F Q)
    (j : P) (cOld : Finset P) (g : F[X]) (k : Q),
    cOld.card = A.T - 1 → j ∉ cOld → k ∈ com.members → k ∉ com.B →
    Fixes (fun s (ω : Coins A Q) =>
      (view A com {j} ⟨cOld, ∅, fun _ => ∅⟩ s ω.1 ω.2, runView A com {j} ⟨cOld, ∅, fun _ => ∅⟩ g ω.2))

end Enrol
