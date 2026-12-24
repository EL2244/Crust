import Gyre.Async.Proof.Runs.RunOpen
import Gyre.Async.Proof.Runs.RunOutShow

set_option linter.unusedSectionVars false

noncomputable section
namespace Gyre.Async
namespace JoinRun

variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A]
variable {c : Ctx K A ℕ} {s : Sid ℕ A}

theorem dealOnly_of_dealFact {y : Fact ℕ A} : DealFact y → DealOnly y := by
  have ent : ∀ e : Entry ℕ A, IsDeal e → ∃ s b D, e = .deal s b D := fun e he => by
    cases e <;> first | exact ⟨_, _, _, rfl⟩ | exact he.elim
  cases y
  case made s l pay => cases pay <;> first | exact fun _ => trivial | exact ent _
  case sent s l pay => cases pay <;> first | exact fun _ => trivial | exact ent _
  case got s l pay => cases pay <;> first | exact fun _ => trivial | exact ent _
  all_goals first | exact fun _ => trivial | exact ent _ | exact id

theorem ripe_of_dealt {D : Stmts ℕ A} {j : ℕ} {x : Proc ℕ A} (h : DealtAt c s D j x) {ys : List (Fact ℕ A)}
    (hy : ∀ y ∈ ys, ∃ k, stepOfFact y = some (s, .pre k)) {vals : List (Step × List A)}
    (hv : (addMem ys x).openedAll s (c.circ.reads s (shape1 c s D) .give) = some vals) :
    Ripe c s D vals (addMem ys x) := by
  refine ⟨hv, h.noFix, fun y hm => ?_, fun st hst => (h.fresh s st).addMem fun y hm => ?_⟩
  · rcases mem_layers hm with hm | hm
    · obtain ⟨k, e⟩ := hy y hm
      exact dealOnly_of_step e
    · exact dealOnly_of_dealFact (h.facts y hm)
  · obtain ⟨k, e⟩ := hy y hm
    rw [e]
    simp only [ne_eq, Option.some.injEq, Prod.mk.injEq, true_and]
    rintro rfl
    simp at hst

theorem act_holdOut {au : ℕ → Signed ℕ A → Bool} {x : Proc ℕ A} {o : Out ℕ A} (hx : x.has (.ok (.committee r4)) = true)
    (h0 : au 0 (.out o) = true) (h1 : au 1 (.out o) = true) :
    c.act Faults.none au x (.out (.holdOut o r4 [1, 2])) = some { facts := [.holds o] } := by
  simp only [Ctx.act, Ctx.actOut, Ctx.actHoldOut, hx]
  simp [Faults.none, Ctx.signedBy, positionSet, r4, Committee.n, Committee.party, h0, h1]

theorem shareFor_keygen (ho : s.out = none) (x : Proc ℕ A) (j : ℕ) : c.shareFor Faults.none x s j = some [] := by
  simp [Ctx.shareFor, ho]

theorem shareFor_shown {τ : State ℕ A} {s0 : Sid ℕ A} {key : Option (A × A)} {sh : ℕ → Share A} {o : Out ℕ A}
    (h : Shown c τ s0 key sh o) (ho : s.out = some o) (hk : s.hd.kind ≠ .sign ∨ key.isSome = true) {k : ℕ} (hk4 : k < 4)
    (x : Proc ℕ A) (hp : x.party = k) (hx : ∀ o, s.out = some o → x.has (.holds o) = true) :
    c.shareFor Faults.none x s (k + 1) = some (sh (k + 1)) := by
  have hj : k + 1 ∈ positions4 := by simp; omega
  have h1 := h.read _ hj
  rw [Nat.add_sub_cancel] at h1
  simp only [Ctx.shareFor, ho, hp, h1, Option.filter_eq_some_iff, hx o ho, h.pass _ hj, h.key, true_and]
  rcases hk with e | e <;> simp [e]

end JoinRun
end Gyre.Async
