import MoulinUnaided.Proof.Box.KeyFactCalls
noncomputable section
namespace MoulinUnaided.Box
open Classical Finset Function Shared.Games Common Shared.Gauss
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {O : Table} {l : Log} {r : ℕ} {j : Party G} {u : Run G} {D : Duo G}

theorem fools_plus (ok : G.Ok) (e : D.1.s.runs[r]? = some u) (k : u.Keying) (n d1 a) :
    Fools O u.home u.sid ((D.plus O n).held r) ((D.book.view r u).ghost O) d1 a ↔ (D.book.view r u).Fools O d1 a := by
  have q (j) : ((D.plus O n).held r j).2 = (D.1.s.held r j).2 + (curve Fq u.home (modq (D.holder u.of).s.1) (nth n r).ψq j,
      -weighed ((D.book.view r u).g O) (curve Fq u.home (modq (D.holder u.of).s.1) (nth n r).ψq j)) := by
    rw [Duo.plus_held O n e]
    cases u with
    | batch => exact k.elim
    | _ => rfl
  refine exists_congr fun s1 => and_congr_right' (and_congr_right' (and_congr (not_congr ?_) ?_))
  · simp only [q, Prod.fst_add, add_right_comm _ _ (modq _)]
    exact onCurve_shift ok _ _
  · simp only [q]
    exact iff_of_eq (congrArg _ (funext fun j => listed_add ..))
theorem fooling_plus (ok : G.Ok) (F : D.Facts O) (M : D.book.Mine O l) (n x) :
    (D.plus O n).Fooling O l.ghost x ↔ D.book.Fooling O x := by
  cases x
  any_goals rfl
  next r j x =>
  cases x
  any_goals rfl
  next d dw a =>
  refine exists_congr fun u => and_congr_right fun e => and_congr_right fun hl => ?_
  rw [Duo.plus_member, Duo.onMember_lead O n e hl]
  have shape := F.shaped r u e j
  have keying (k : u.Keying) (d1) : (∃ γ ∈ l.ghost r, Fools O u.home u.sid ((D.plus O n).held r) γ d1 a) ↔
      (D.book.view r u).Fools O d1 a := by
    rw [M.ghost r u e k, ← fools_plus ok e k n]; simp
  show _ ↔ match (D.1.s.place r j).stage with | .made .. => _ | .resharing .. => _ | _ => False
  generalize D.1.s.place r j = b at shape
  obtain ⟨_, st⟩ := b
  cases st
  case made => exact keying (by have := shape.1; cases u <;> simp_all [Run.Keying]) _
  case resharing => exact keying (by have := shape.1; cases u <;> simp_all [Run.Keying]) _
  all_goals simp [Known.member]
theorem mine_init : (Duo.init : Duo G).book.Mine O ⟨fun _ => none, False⟩ := ⟨nofun, nofun, nofun, nofun, nofun, nofun, nofun⟩

end MoulinUnaided.Box
