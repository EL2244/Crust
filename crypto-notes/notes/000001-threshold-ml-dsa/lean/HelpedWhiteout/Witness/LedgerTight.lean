import HelpedWhiteout.Witness.LedgerClaims
import HelpedWhiteout.Witness.LedgerRun
/-! # Runs with all rules: the premises on disks can be met, and they are tight -/
noncomputable section
namespace HelpedWhiteout.Book
open Finset
variable {n : ℕ} {B : Board n} {l : History n}

theorem runs {P : History n → Prop} (r : List (Mv n)) (h : B.Sound ∧ Plays B all .start r) (p : P (ends B all r)) : Runs B P :=
  ⟨h.1, _, h.2.reach .start, p⟩
theorem fills (F : Finset (Req n)) (v : Req n → ℕ)
    (h : (∀ rq ∈ F, Complete B l rq ∧ ∃ i, .answered i rq (fun _ => min (v rq) B.E) ∈ l) ∧
      (∀ i rq e, Event.answered i rq e ∈ l → min (v rq) B.E ≤ e ()) ∧ ∑ rq ∈ F, min (v rq) B.E = B.cap) : Fills B l :=
  ⟨F, fun rq => min (v rq) B.E, h.1, fun _ => min_le_right _ _, h.2⟩
instance (j : Fin n) : Decidable (Forked l j) :=
  decidable_of_iff (∃ d ∈ deals l, d.1 = j ∧ ∃ d' ∈ deals l, d'.1 = j ∧ ¬ d.2.2.1 <:+ d'.2.2.1 ∧ ¬ d'.2.2.1 <:+ d.2.2.1) (by
    simp only [Forked, mem_deals]
    exact ⟨fun ⟨d, h, e, d', h', e', s⟩ => ⟨_, _, _, _, _, _, e ▸ h, e' ▸ h', s⟩,
      fun ⟨b, sv, o, b', sv', o', h, h', s⟩ => ⟨(j, b, sv, o), h, rfl, (j, b', sv', o'), h', rfl, s⟩⟩)
def answer (p rid e : ℕ) : Mv n := .answer p rid 0 (some fun _ => e)

/-! ## The limit is reached -/
def full₁ : Bat 3 := bat 1 univ {0, 1}
def full₂ : Bat 3 := bat 2 univ {0, 2} 1 (led 1 ∅)
/-- Parties 0 and 1 sign at the load 1, close and settle. Then party 0 signs at the peak with the help of party 1. -/
def fullRun : List (Mv 3) := [.start 0 0, .start 1 1] ++ make [0, 1] full₁ ++ sign 0 1 ++ sign 1 1 ++
  [answer 0 1 1, answer 1 1 1, .close 0 1, .close 1 1, .settle 0 full₁.triple (some ({0, 1}, 1)), .settle 1 full₁.triple (some ({0, 1}, 1))] ++
  make [0, 1] full₂ ++ sign 0 2 ++ [answer 0 2 2]
theorem full : Full := by
  unfold Full
  exact runs fullRun (by decide +kernel) ⟨LinedBy.lined (bs := [full₁, full₂]) (by decide +kernel),
    ⟨{full₁, full₂}, by decide +kernel⟩, fills {req 1, req 2} (·.rid) (by decide +kernel)⟩

/-! ## Both honest disks are set back in turn -/
def rec₁ : Bat 3 := bat 1 univ {0, 2}
def rec₂ : Bat 3 := bat 2 univ {0, 2} 1 (led 0 {rec₁.triple})
def rec₃ : Bat 3 := bat 3 univ {0, 2} 1 (led 0 {rec₁.triple, rec₂.triple})
def round (b : Bat 3) : List (Mv 3) := make [0, 1] b ++ sign 0 b.rid ++ [answer 0 b.rid 1]
/-- After each restore a new process deals a batch on the ledger of the other honest party. -/
def recRun : List (Mv 3) := [.start 0 0, .start 1 1] ++ round rec₁ ++ [.restore 1 [.empty], .start 1 1] ++ round rec₂ ++
  [.restore 0 [.empty], .start 0 0] ++ round rec₃
theorem recovered : Recovered := ⟨by decide, runs recRun (by decide +kernel)
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ⟨{rec₁, rec₂, rec₃}, by decide +kernel⟩,
    fills {req 1, req 2, req 3} 1 (by decide +kernel)⟩⟩

/-! ## The limit is passed -/
def back₁ : Bat 4 := bat 1 {0, 1, 3} {0, 3}
def back₂ : Bat 4 := bat 2 {1, 2, 3} {2, 3}
/-- Two batches share one honest maker, whose disk is set back between them. -/
def backRun : List (Mv 4) := [.start 0 0, .start 1 1, .start 2 2] ++ make [0, 1] back₁ ++ sign 0 1 ++
  [.restore 1 [.empty], .start 1 1] ++ make [1, 2] back₂ ++ sign 2 2
theorem back_plays : (board 3 3 1 1).Sound ∧ Plays (board 3 3 1 1) all .start backRun := by decide +kernel
theorem back_over : ¬ Within (board 3 3 1 1) (ends (board 3 3 1 1) all backRun) :=
  Over.not_within (F := {req 1, req 2}) (by decide +kernel)
theorem setBack : SetBack := ⟨by decide, runs backRun back_plays
  ⟨by decide +kernel, Split.not_lined (b := back₁) (b' := back₂) (by decide +kernel), back_over⟩⟩
/-- Two batches share the corrupt maker alone. -/
def evenRun : List (Mv 3) := [.start 0 0, .start 1 1] ++ make [0] (bat 1 {0, 2} {0, 2}) ++ sign 0 1 ++ make [1] (bat 2 {1, 2} {1, 2}) ++ sign 1 2
theorem even : Even := fun g hg => by
  obtain rfl | rfl : g = 0 ∨ g = 1 := by omega
  · exact ⟨by decide, runs (B := board 2 2 1 1) evenRun (by decide +kernel)
      ⟨by decide +kernel, by decide +kernel, Over.not_within (F := {req 1, req 2}) (by decide +kernel)⟩⟩
  · exact ⟨by decide, runs backRun back_plays ⟨by decide +kernel, by decide +kernel, back_over⟩⟩
def old₁ : Bat 3 := bat 1 univ {0, 2}
def old₂ : Bat 3 := bat 2 univ {0, 2}
/-- Party 0 deals the first batch and is set back. Both deal the second. Party 1 is set back, and its old process 2 deals the first. -/
def oldRun : List (Mv 3) := [.start 0 0, .start 1 1, .start 2 1, .hello 0 1, .hello 2 1, deal 0 old₁, .restore 0 [.empty], .start 3 0] ++
  make [3, 1] old₂ ++ sign 3 2 ++ [.restore 1 [.empty], deal 2 old₁] ++ sign 0 1
theorem old : Old := ⟨by decide, runs oldRun (by decide +kernel) ⟨fun l' h => by
  have : ∀ l' ∈ (ends (board 2 3 1 1) all oldRun).tails, #{j | j ∉ (board 2 3 1 1).C ∧ Recovering (board 2 3 1 1) l' j} ≤ 1 := by decide +kernel
  convert this l' ((List.mem_tails _ _).2 h), Over.not_within (F := {req 1, req 2}) (by decide +kernel)⟩⟩
theorem tight : Tight := ⟨full, recovered, setBack, even, old⟩
end HelpedWhiteout.Book
