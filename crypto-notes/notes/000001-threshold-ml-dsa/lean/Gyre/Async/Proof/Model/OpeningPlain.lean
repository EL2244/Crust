import Gyre.Async.Proof.Model.BasicGroup
import Gyre.Async.Proof.Model.OpeningAlg
import Gyre.Async.Proof.Model.OpeningGate

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Gyre.Async

namespace Opening

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
variable {c : Ctx K A P} {σ : State P A} {pid : ℕ} {x : Proc P A} {r : Res P A}

theorem ok_join {s : Sid P A} (ha : c.actJoin Faults.none x s = some r) : AddsOk c σ pid x r := by
  simp only [Ctx.actJoin, flag_off, Bool.false_or, Bool.false_eq_true, if_false, Option.bind_eq_some_iff,
    Option.ite_none_right_eq_some, Option.some.injEq] at ha
  obtain ⟨j, hj, sh, -, -, rfl⟩ := ha
  refine ⟨List.forall_mem_singleton.2 (party_of_positionIn hj), fun m hm => ?_, fun _ _ _ _ _ k => by simp at k⟩
  simp only [framed, List.mem_filterMap, Option.map_eq_some_iff] at hm
  obtain ⟨l, -, q, hq, rfl⟩ := hm
  rintro _ ⟨⟩
  exact ⟨hq, trivial, fun _ _ _ e => by cases e⟩

theorem ok_echo {s : Sid P A} {k : Dec} (ha : c.actEcho Faults.none x s k = some r) : AddsOk c σ pid x r := by
  simp only [Ctx.actEcho, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at ha
  obtain ⟨y, -, e, -, -, rfl⟩ := ha
  exact addsOk_plain (List.forall_mem_cons.2 ⟨rfl, toAll_plain fun _ => rfl⟩) (by simp)

theorem ok_hold {s : Sid P A} {k : Dec} (ha : c.actHold Faults.none x s k = some r) : AddsOk c σ pid x r := by
  simp only [Ctx.actHold, flag_off, Bool.false_or, Option.bind_eq_some_iff, Option.ite_none_right_eq_some,
    Option.some.injEq, Bool.and_eq_true] at ha
  obtain ⟨y, -, e, -, ⟨⟨he, -⟩, -⟩, rfl⟩ := ha
  exact addsOk_one (show _ ∈ x.mem by simpa [Proc.has] using he) (by simp)

theorem ok_dealing {au : P → Signed P A → Bool} {a : DealAct P A} (ha : c.actDealing Faults.none au x a = some r) :
    AddsOk c σ pid x r := by
  obtain ⟨h1, h2, -⟩ := Basic.deal_adds ha
  refine addsOk_plain (fun y hy => ?_) (by simp [h2])
  have k := h1.kinds y hy
  cases y
  case made s l pay => cases pay <;> first | rfl | (cases a <;> simp [Basic.factKind, Basic.payKind, Basic.dealKinds] at k)
  case got s l pay => cases pay <;> first | rfl | (cases a <;> simp [Basic.factKind, Basic.payKind, Basic.dealKinds] at k)
  all_goals first | rfl | (cases a <;> simp [Basic.factKind, Basic.dealKinds] at k)

end Opening

end Gyre.Async
