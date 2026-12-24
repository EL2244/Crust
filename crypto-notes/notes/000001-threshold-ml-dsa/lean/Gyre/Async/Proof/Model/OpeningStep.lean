import Gyre.Async.Proof.Model.BasicLuck
import Gyre.Async.Proof.Model.OpeningMul
import Gyre.Async.Proof.Model.OpeningPlain

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Gyre.Async

namespace Opening

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
variable {c : Ctx K A P} {σ : State P A} {pid : ℕ} {x : Proc P A} {r : Res P A}

theorem act_ok (H : Premises c σ) (hx : σ.procs[pid]? = some x) {a : Local P A}
    (ha : c.act Faults.none (c.auth σ) x a = some r) (hS : ∀ dg, .tookSums dg ∈ r.facts → ¬ c.LuckySums dg)
    (hC : ∀ s st j pf, .tookCheck s st j pf ∈ r.facts → ¬ c.LuckyCheck s st j pf)
    (hL : ∀ s st j k D pf xs, .took s st j k D pf xs ∈ r.facts → ¬ c.LuckyVec s st j k D pf xs) :
    AddsOk c σ pid x r := by
  cases a with
  | deal a => exact ok_dealing ha
  | attempts a => exact ok_attempt (au := c.auth σ) H hx ha
  | out a => exact ok_out H hx ha
  | join s => exact ok_join ha
  | echo s k => exact ok_echo ha
  | hold s k => exact ok_hold ha
  | send s l pay => exact ok_send H hx ha
  | arith a =>
    cases a with
    | toKings s st => exact ok_toKings H hx ha
    | king s st js m => exact ok_king H hx ha
    | opened s st js cols => exact ok_opened H hx ha
    | showPts s st => exact ok_showPts H hx ha
    | showDec s st js m => exact ok_showDec H hx ha
    | part s st => exact ok_part H hx ha
    | kingSum s st => exact ok_kingSum H hx ha
    | digestEcho s st => exact ok_digestEcho H hx ha
    | digestHold s st => exact ok_digestHold ha
    | check s st => exact ok_check H hx ha
    | take s st js => exact ok_takeSums H hx ha hS hC
    | fallback s => exact ok_fallback ha
    | mulSend s st salts => exact ok_mulSend H hx ha
    | proofEcho s st run j => exact ok_proofEcho H hx ha
    | proofHold s st run j => exact ok_proofHold ha
    | endsShow s st run j => exact ok_endsShow H hx ha
    | endsDec s st run j js => exact ok_endsDec H hx ha
    | mulKing s st js m => exact ok_mulKing H hx ha hL
    | mulTake s st js cols => exact ok_opened H hx ha

theorem step_ok (H : Premises c σ) {act : Act P A} {σ' : State P A} (h : c.step Faults.none act σ = some σ')
    (hN : c.NoLuck σ') : Inv c σ' := by
  cases act with
  | start p life =>
    simp only [Ctx.step, Option.ite_none_left_eq_some, Option.some.injEq] at h
    obtain ⟨hc, rfl⟩ := h
    exact inv_append H.inv rfl rfl (by simpa using hc) rfl
  | stop pid =>
    simp only [Ctx.step, Option.map_eq_some_iff] at h
    obtain ⟨x, hx, rfl⟩ := h
    exact inv_set H.inv (running_get hx) rfl rfl (fun y k => k) (fun y k => Or.inl k) (fun y k => Or.inl k)
      (H.inv.proved x (List.mem_of_getElem? (running_get hx)))
  | approve pid y =>
    simp only [Ctx.step, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨x, hx, -, rfl⟩ := h
    exact inv_add H.inv (running_get hx) (addsOk_one trivial (by simp))
  | loc pid a =>
    simp only [Ctx.step, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨x, hx, r, hr, rfl⟩ := h
    have had : ∀ {z}, z ∈ r.facts → (σ.add pid x r).Had z := fun hz =>
      ⟨_, set_mem (running_get hx), List.mem_append_left _ hz⟩
    exact inv_add H.inv (running_get hx) (act_ok H (running_get hx) hr (fun _ k => hN.2.1 _ (had k))
      (fun _ _ _ _ k => hN.2.2.1 _ _ _ _ (had k)) fun _ _ _ _ _ _ _ k => hN.2.2.2 _ _ _ _ _ _ _ (had k))
  | arrive pid idx =>
    simp only [Ctx.step, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨x, hx, y, hy, -, rfl⟩ := h
    exact inv_add H.inv (running_get hx) (ok_take H (Or.inr ⟨y, List.mem_of_getElem? hy, rfl⟩))
  | inject pid q m =>
    simp only [Ctx.step, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq,
      flag_off, Bool.false_or] at h
    obtain ⟨x, hx, hq, rfl⟩ := h
    exact inv_add H.inv (running_get hx) (ok_take H (Or.inl hq))
  | read pid w e =>
    simp only [Ctx.step, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨x, hx, -, rfl⟩ := h
    exact inv_set H.inv (running_get hx) rfl rfl (fun y k => k) (fun y k => Or.inl k) (fun y k => Or.inl k)
      (H.inv.proved x (List.mem_of_getElem? (running_get hx)))

variable (c) in
structure Rows : Prop where
  oneProcess : c.Always State.OneProcess
  oneDecision : c.Always State.OneDecision
  oneProof : c.Always State.OneProof
  joinedOk : c.Always c.JoinedOk
  oneFamily : c.AlwaysNoLuck (c.OneFamily Faults.none)
  keysBound : c.Always c.KeysBound
  pointsOnHeld : c.Always (c.PointsOnHeld Faults.none)

theorem inv_reach (R : Rows c) (hG : c.Good) : ∀ σ, c.Reachable Faults.none σ → c.NoLuck σ → Inv c σ := by
  intro σ hR
  induction hR with
  | refl => exact fun _ => ⟨by simp [State.init], by simp [State.init], by simp [State.init], by simp [State.init]⟩
  | @tail a b hab hstep ih =>
    intro hN
    obtain ⟨act, hact⟩ := hstep
    have hNa := Basic.noLuck_step hact hN
    exact step_ok ⟨hG, ih hNa, R.oneProcess hG a hab, R.oneDecision hG a hab, R.oneProof hG a hab,
      R.joinedOk hG a hab, R.oneFamily hG a hab hNa, R.keysBound hG a hab, R.pointsOnHeld hG a hab⟩ hact hN

end Opening

end Gyre.Async
