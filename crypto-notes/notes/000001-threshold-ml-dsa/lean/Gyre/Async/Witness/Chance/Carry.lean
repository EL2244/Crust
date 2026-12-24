import Gyre.Async.Proof.Digests.NamedSend
import Gyre.Async.Witness.Chance.Fix
import Gyre.Async.Witness.Chance.Spec
import Gyre.Async.Witness.Keys.Trace
open Gyre.Async.Game Common
noncomputable section
namespace Gyre.Async.Digests.Witness
open Gyre.Async.Arith Gyre.Async.JoinRun Gyre.Async.JoinRun.Kg Gyre.Async.Basic Gyre.Async.Rename Gyre.Async.Corrupt Gyre.Async.Game.Wit Classical
open Gyre.Async.Base
open Gyre.Async.Wit48
variable {c : Ctx Fq U ℕ} {σ τ υ : State ℕ U} {n g k : ℕ}

structure Calm (c : Ctx Fq U ℕ) (σ : State ℕ U) : Prop where
  once : ∀ x ∈ σ.procs, ∀ s l y y', Fact.made s l y ∈ x.mem → Fact.made s l y' ∈ x.mem → y'.name = y.name → y' = y
  net : ∀ g, Fixes σ g → ∀ y ∈ σ.net, ∀ fr, y.x.2 = .frame fr → onPay g fr.pay = fr.pay
  read : ∀ g, Fixes σ g → ∀ w lg e, c.valid .none (c.auth σ) w lg e = true → onEntry g e = e
  good : ∀ g, Fixes σ g → ∀ x ∈ σ.procs, ∀ s i H r, c.actGood .none x s i H = some r → onHd g H = H
variable [Pick]
def HasName (p : Game.Setup K48) (υ : State ℕ U) (a : Act ℕ U) : Prop :=
  ∃ a', Digested p a' ∧ (named p (p.hide υ).procs a').bind (p.resolve ones 0 υ) = some a
theorem accepted_named (p : Game.Setup K48) (H a) : accepted p H ones 0 0 c υ a =
    (((named p (p.hide υ).procs a).bind (p.resolve ones 0 υ)).bind (c.step .none · υ)).filter fun σ' => p.Capped σ' := by
  have : (named p (p.hide υ).procs a).bind (p.move ones 0 (c.step .none) · υ) =
      (((named p (p.hide υ).procs a).bind (p.resolve ones 0 υ)).bind (c.step .none · υ)).filter fun σ' => p.Capped σ' := by
    cases named p (p.hide υ).procs a <;> rfl
  rw [← this]
  simp only [accepted, reply]
  cases (named p (p.hide υ).procs a).bind (p.move ones 0 (c.step .none) · υ) <;> rfl
omit [Pick] in
theorem name_shut (g : Leaf ℕ U → Leaf ℕ U) (y : Pay ℕ U) : (onPay g (shut y)).name = y.name := by
  cases y <;> try rfl
  rename_i e; cases e <;> rfl
theorem name_same {a} (h0 : Kg.Steps c .none .init υ) (hn : Nice a) (h : c.step .none a υ = some τ)
    (d : Digested (capped n g k) a) (e : named (capped n g k) ((capped n g k).hide υ).procs a = some a) :
    HasName (capped n g k) υ a := ⟨a, d, by rw [e, Option.bind_some, resolve_nice h0 hn h]⟩

variable (hG : c.Good) (hI : c.I = nodes) (hcor : ∀ q, c.cor q = false)
include hG hI in
theorem name_loc (hR : Kg.Steps c .none .init σ) (C : Calm c σ) {c' : Ctx Fq U ℕ}
    (h0 : Kg.Steps c' .none .init (asCorrupt 3 4 σ)) {a b x r} (hx : σ.running a = some x) (e : x.party ≠ 3)
    (hr : c.act .none (c.auth σ) x b = some r) (hn : Nice (.loc a b : Act ℕ U))
    (h : c'.step .none (.loc a b) (asCorrupt 3 4 σ) = some τ) : HasName (capped n g k) (asCorrupt 3 4 σ) (.loc a b) := by
  have hm := List.mem_of_getElem? (running_some.1 hx).1
  rcases b with b | _ | _ | _ | _ | _ | _ | ⟨s, l, y⟩
  · cases b
    case deal s b ks N => exact ⟨.loc a (.deal (.deal s b [] N)), rfl, resolve_nice (n := n) (g := g) (k := k) h0 hn h⟩
    case good s i H =>
      refine name_same h0 hn h (C.good _ (fixes_digest hG hI hR _) x hm s i H r hr) ?_
      simp only [named, C.good _ (fixes_behind hG hI hR (p := capped n g k) rfl) x hm s i H r hr]
    all_goals exact name_same h0 hn h trivial rfl
  case send =>
    have hy : Fact.made s l y ∈ x.mem := by
      simp only [Ctx.act, Ctx.actSend, Option.bind_eq_some_iff] at hr
      obtain ⟨_, -, hr⟩ := hr
      have := (ite_some hr).1
      simp only [Bool.and_eq_true, Proc.has, decide_eq_true_eq] at this
      exact this.1.1
    refine ⟨.loc a (.send s l (onPay (digest (capped n g k)) (shut y))), ⟨_, rfl⟩, ?_⟩
    rw [send_resolve, running_keep hx e, Option.bind_some, name_shut]
    cases hz : x.mem.findSome? (sel s l y.name) with
    | none => simpa [sel] using List.findSome?_eq_none_iff.1 hz _ hy
    | some z =>
      obtain ⟨f, hf, e1⟩ := List.exists_of_findSome?_eq_some hz
      obtain ⟨rfl, e2⟩ := sel_iff.1 e1
      rw [C.once x hm s l y z hy hf e2]; rfl
  all_goals exact name_same h0 hn h trivial rfl
include hG hI hcor in
theorem step_named {act} (hR : Kg.Steps c .none .init σ) (C : Calm c σ) (hn : Nice act) (h : c.step .none act σ = some τ) :
    asCorrupt 3 4 τ = asCorrupt 3 4 σ ∨ ∃ a, Nice a ∧ HasName (capped n g k) (asCorrupt 3 4 σ) a ∧
      (c.withCor fun q => decide (q = 3)).step .none a (asCorrupt 3 4 σ) = some (asCorrupt 3 4 τ) := by
  have hw := auth_wider (σ := σ) (p := 3) (g := 4) hcor
  have hS := signed_reach hcor σ hR.reach
  have h0 := steps_asCorrupt (p := 3) (g := 4) hcor (by decide) hR
  have go {a} (hn : Nice a) (d : Digested (capped n g k) a)
      (e : named (capped n g k) ((capped n g k).hide (asCorrupt 3 4 σ)).procs a = some a) {υ}
      (h : (c.withCor fun q => decide (q = 3)).step .none a (asCorrupt 3 4 σ) = some υ) :
      ∃ a, Nice a ∧ HasName (capped n g k) (asCorrupt 3 4 σ) a ∧
        (c.withCor fun q => decide (q = 3)).step .none a (asCorrupt 3 4 σ) = some υ := ⟨a, hn, name_same h0 hn h d e, h⟩
  cases act with
  | start q life =>
    simp only [Ctx.step, hcor, Bool.false_eq_true, if_false, none_apply, Option.some.injEq] at h
    subst h
    refine .inr (go (a := .start (if q = 3 then 4 else q) life) trivial trivial rfl ?_)
    by_cases e : q = 3 <;> simp [Ctx.step, Ctx.withCor, asCorrupt, idle, e]
  | stop a =>
    simp only [Ctx.step, Option.map_eq_some_iff] at h
    obtain ⟨x, hx, rfl⟩ := h
    by_cases e : x.party = 3
    · left; rw [asCorrupt, set_idle (x' := { x with up := false }) (running_some.1 hx).1 e rfl rfl]; rfl
    · refine .inr (go (a := .stop a) trivial trivial rfl ?_)
      simp only [Ctx.step, running_keep hx e, Option.map_some]
      simp [asCorrupt, List.map_set, idle, e]
  | approve a y =>
    simp only [Ctx.step, Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, h⟩ := h
    obtain ⟨hy, rfl⟩ := ite_some h
    by_cases e : x.party = 3
    · exact .inl (add_idle hx e _)
    · refine .inr (go (a := .approve a y) hn trivial rfl ?_)
      simp only [none_apply, Ctx.looseCommittee_none, Bool.false_or] at hy
      simp only [Ctx.step, running_keep hx e, Option.bind_some, mayApprove_one hy, Bool.or_true, if_true, add_keep e]
  | loc a b =>
    simp only [Ctx.step, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨x, hx, r, hr, rfl⟩ := h
    by_cases e : x.party = 3
    · exact .inl (add_idle hx e _)
    · have st : (c.withCor fun q => decide (q = 3)).step .none (.loc a b) (asCorrupt 3 4 σ) =
          some (asCorrupt 3 4 (σ.add a x r)) := by
        simp only [Ctx.step, running_keep hx e, Option.bind_some, act_cor,
          act_wider hw (hS x (List.mem_of_getElem? (running_some.1 hx).1)) hr, Option.map_some, add_keep e]
      exact .inr ⟨_, hn, name_loc hG hI hR C h0 hx e hr hn st, st⟩
  | arrive a i =>
    simp only [Ctx.step, Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, y, hy, h⟩ := h
    obtain ⟨hq, rfl⟩ := ite_some h
    by_cases e : x.party = 3
    · exact .inl (add_idle hx e _)
    by_cases e0 : c.take Faults.none (c.auth σ) x y.p y.x.2 = []
    · left; rw [e0, add_nothing hx]
    by_cases e1 : y.p = 3
    · have hm := List.mem_of_getElem? hy
      have fix {g} (hg : Fixes σ g) : onMsg g y.x.2 = y.x.2 := by
        cases hm' : y.x.2 with
        | frame fr => simp only [onMsg, C.net g hg y hm fr hm']
        | give => rfl
        | obj => exact (e0 (by rw [hm']; rfl)).elim
      refine .inr (go (a := .inject a y.p y.x.2) (inject_nice hR hm _ _) (fix (fixes_digest hG hI hR _))
        (by simp only [named, fix (fixes_behind hG hI hR (p := capped n g k) rfl)]) ?_)
      simp only [Ctx.step, running_keep hx e, Option.bind_some, take_cor, take_wider hw e0, add_keep e]
      simp [Ctx.withCor, e1]
    · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 (show y ∈ (asCorrupt 3 4 σ).net from
        List.mem_filter.2 ⟨List.mem_of_getElem? hy, by simpa using e1⟩)
      refine .inr (go (a := .arrive a j) trivial trivial rfl ?_)
      simp only [Ctx.step, running_keep hx e, Option.bind_some, hj, take_cor, take_wider hw e0, add_keep e, hq, if_true]
  | inject a q m =>
    simp only [Ctx.step, Option.bind_eq_some_iff] at h
    obtain ⟨x, -, h⟩ := h
    simp [hcor] at h
  | read a w en =>
    simp only [Ctx.step, Option.bind_eq_some_iff] at h
    obtain ⟨x, hx, h⟩ := h
    obtain ⟨hv, rfl⟩ := ite_some h
    by_cases e : x.party = 3
    · left
      rw [asCorrupt, set_idle (running_some.1 hx).1 e]
      exacts [rfl, rfl, rfl]
    · simp only [none_apply, Bool.false_or] at hv
      refine .inr (go (a := .read a w en) trivial (C.read _ (fixes_digest hG hI hR _) _ _ _ hv)
        (by simp only [named, C.read _ (fixes_behind hG hI hR (p := capped n g k) rfl) _ _ _ hv]) ?_)
      simp only [Ctx.step, running_keep hx e, Option.bind_some, valid_cor, valid_wider hw hv, Bool.or_true, if_true]
      simp [asCorrupt, List.map_set, idle, e]
include hG hI hcor in
theorem acts_named (calm : ∀ σ, Kg.Steps c .none .init σ → Calm c σ) {N} (h : Kg.Upto c .none N .init τ)
    (hc : (capped n g k).Capped (asCorrupt 3 4 τ)) : ∃ acts : List (Act ℕ U), acts.length ≤ N ∧ (∀ a ∈ acts, Digested (capped n g k) a) ∧
      acts.foldlM (accepted (capped n g k) Pick.H ones 0 0 (c.withCor fun q => decide (q = 3))) .init =
        some (asCorrupt 3 4 τ) := by
  generalize e0 : (State.init : State ℕ U) = σ₀ at h
  rw [← e0]
  induction h with
  | refl => subst e0; exact ⟨[], Nat.zero_le _, by simp, rfl⟩
  | @tail N _ υ τ act h1 hn _ h ih =>
    subst e0
    rcases step_named (n := n) (g := g) (k := k) hG hI hcor h1.steps (calm _ h1.steps) hn h with e | ⟨a, ha, ⟨a', d', e'⟩, st⟩
    · rw [e] at hc ⊢; exact (ih hc rfl).imp fun _ r => ⟨r.1.trans (Nat.le_succ _), r.2⟩
    obtain ⟨acts, l, d, e⟩ := ih (capped_of (Kg.Steps.act st ha) hc) rfl
    refine ⟨acts ++ [a'], by simpa using l, by simpa [or_imp, forall_and] using ⟨d, d'⟩, ?_⟩
    rw [List.foldlM_append, e]
    simp [accepted_named, e', st, hc]
end Gyre.Async.Digests.Witness
