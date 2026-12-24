import LateApproval.Statement.Three
import LateApproval.Statement.Two
import MoulinTables.Statement.Two.Honest

/-! # Frazil after a late approval: honest parties sign

The coordinator, its choices and the tests on a run are those of `MoulinTables/Statement/Honest` and `Two/Honest`. In the *late run* each application approves
just before the first request that waits for it. In the *silent run* nobody approves. The field `signed` of the book holds the messages of complete lists. The claims are for each fixed function in place of the hash. No claim gives
the chance that the stock verifier accepts. By `Transparent` the rates of `MoulinTables` hold for the late run. -/
noncomputable section
namespace LateApproval
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (commitment)

namespace Three
open MoulinTables
variable {p : Profile} (C C' : Finset p.Party) (Q : ℕ)
/-- A run behind the gate under a key, with the function `H` as the hash. -/
def run {α : Type} (H : Bytes → Out) (key : Key) (A : Late p α) : PMF (((α × Gate p) × Book p) × Vault p) :=
  fixed H ((around C C' Q (door.gated A)).serve (keeper key) {})
/-- **Lists sign after a late approval.** Both lists serve as in `SignsWhen`, and a list that passes makes its message released, signed late and approved. If the first
request after List masks all positions, a signer sends bodies on at most one view of the first list. -/
def SignsLate : Prop := ∀ (p : Profile) (C C' : Finset p.Party) (Q : ℕ) (v : Choices p) (H : Bytes → Out) (key : Key) (msg msg' : Bytes),
  Runs C Q v key → C ⊆ C' → #C' ≤ p.f → ∀ r ∈ (run C C' Q H key (door.prompt (coordinate C v msg msg'))).support,
    let o := r.1.1.1; let B := r.1.2; let err := digitError v.digits p.T₂; let l := v.first key.1.2 o.sums msg
    (Serves H key r.2 l err o.sums B o.first ∧
      ∀ x ∈ o.first, x.position + 1 < v.stock → AllPicked H key r.2 l → Serves H key r.2 (v.second key.1.2 o.sums x msg') err o.sums B o.second) ∧
    (∀ ν, (o.first ≠ none → Excused C B r.1.1.2 msg ν) ∧ (o.second ≠ none → Excused C B r.1.1.2 msg' ν)) ∧
    (v.plan = [v.stock] → ∀ j, ∀ w ∈ B.called j, ∀ w' ∈ B.called j, w.list = l → w'.list = l → Opening w → Opening w' → w = w')
/-- **All tests can pass together,** under the premises of `MaySign`. One point shows this. -/
def MaySignLate : Prop := ∀ (p : Profile) (C C' : Finset p.Party) (Q : ℕ) (v : Choices p) (H : Bytes → Out) (key : Key) (msg msg' : Bytes) (i : ℕ),
  Runs C Q v key → p.rank = Moulin.ranked → 11 ≤ v.digits → p.T₂ ≤ 25 → size key.2.1 ≤ 4 → size key.2.2 ≤ 4 →
  (∀ m ∈ [msg, msg'], Admitted (sampleInBall (H (commitment H key.pub.pk m 0)))) → i + 1 < v.stock →
  ∃ r ∈ (run C C' Q H key (door.prompt (coordinate C v msg msg'))).support, let o := r.1.1.1; let err := digitError v.digits p.T₂
    ∃ x ∈ o.first, ∃ x' ∈ o.second, x.position = i ∧ Met H key r.2 (v.first key.1.2 o.sums msg) err o.sums x ∧
      Met H key r.2 (v.second key.1.2 o.sums x msg') err o.sums x'
/-- **With no approval the list waits.** The coin shows, and so do the numbers of a Mask on all positions if each has a pick. No position passes, and no notion excuses a message. -/
def Waits : Prop := ∀ (p : Profile) (C C' : Finset p.Party) (Q : ℕ) (v : Choices p) (H : Bytes → Out) (key : Key) (msg msg' : Bytes),
  Runs C Q v key → C ⊆ C' → #C' ≤ p.f → ∀ r ∈ (run C C' Q H key (silent (coordinate C v msg msg'))).support, let o := r.1.1.1; let B := r.1.2
    msg ∈ B.signed ∧ (v.plan = [v.stock] → AllPicked H key r.2 (v.first key.1.2 o.sums msg) → ∃ e ∈ B.records 0, e.masks.length = v.stock) ∧
    o.first = none ∧ ∀ ν m, ¬ Excused C B r.1.1.2 m ν
end Three

namespace Two
open MoulinTables (digitError AllPicked Admitted)
open MoulinTables.Two
variable {p : Profile} (C C' : Finset p.Party) (Q : ℕ)
def run {α : Type} (H : Bytes → Out) (key : Key) (A : Late p α) : PMF (((α × Gate p.toProfile) × Book p) × Vault p) :=
  fixed H ((around C C' Q (door.gated A)).serve (keeper key) {})
/-- **Lists sign after a late approval,** as in three rounds. If the first request after List names all positions, a signer sends bodies on at most one view of the first list. -/
def SignsLate : Prop := ∀ (p : Profile) (C C' : Finset p.Party) (Q : ℕ) (v : Choices p) (H : Bytes → Out) (key : Key) (msg msg' : Bytes),
  Runs C Q v key → C ⊆ C' → #C' ≤ p.f → ∀ r ∈ (run C C' Q H key (door.prompt (coordinate C v msg msg'))).support,
    let o := r.1.1.1; let B := r.1.2; let err := digitError v.digits p.T₂; let l := v.from key.1.2 o.sums v.signers msg 0 0
    (Serves H key r.2 l err o.sums B o.first ∧ ∀ x ∈ o.first, x.position + 1 < v.stock → AllPicked H key r.2.masks l →
      Serves H key r.2 (v.from key.1.2 o.sums v.signers' msg' 1 (x.position + 1)) err o.sums B o.second) ∧
    (∀ ν, (o.first ≠ none → Excused C B r.1.1.2 msg ν) ∧ (o.second ≠ none → Excused C B r.1.1.2 msg' ν)) ∧
    (v.plan = [v.stock] → ∀ j, ∀ w ∈ B.called j, ∀ w' ∈ B.called j, w.list = l → w'.list = l → Opening w → Opening w' → w = w')
/-- **All tests can pass together,** under the premises of `Two.MaySign`. -/
def MaySignLate : Prop := ∀ (p : Profile) (C C' : Finset p.Party) (Q : ℕ) (v : Choices p) (H : Bytes → Out) (key : Key) (msg msg' : Bytes) (i : ℕ),
  Runs C Q v key → p.rank = Moulin.ranked → 11 ≤ v.digits → p.T₂ ≤ 25 → size key.2.1 ≤ 4 → size key.2.2 ≤ 4 →
  (∀ m ∈ [msg, msg'], Admitted (sampleInBall (H (commitment H key.pub.pk m 0)))) → i + 1 < v.stock →
  ∃ r ∈ (run C C' Q H key (door.prompt (coordinate C v msg msg'))).support, let o := r.1.1.1; let err := digitError v.digits p.T₂
    ∃ x ∈ o.first, ∃ x' ∈ o.second, x.position = i ∧ Met H key r.2 (v.from key.1.2 o.sums v.signers msg 0 0) err o.sums x ∧
      Met H key r.2 (v.from key.1.2 o.sums v.signers' msg' 1 (i + 1)) err o.sums x'
/-- **With no approval the list waits.** The coin shows, no position passes, and no notion excuses a message. -/
def Waits : Prop := ∀ (p : Profile) (C C' : Finset p.Party) (Q : ℕ) (v : Choices p) (H : Bytes → Out) (key : Key) (msg msg' : Bytes),
  Runs C Q v key → C ⊆ C' → #C' ≤ p.f → ∀ r ∈ (run C C' Q H key (silent (coordinate C v msg msg'))).support,
    msg ∈ r.1.2.signed ∧ r.1.1.1.first = none ∧ ∀ ν m, ¬ Excused C r.1.2 r.1.1.2 m ν
end Two

end LateApproval
