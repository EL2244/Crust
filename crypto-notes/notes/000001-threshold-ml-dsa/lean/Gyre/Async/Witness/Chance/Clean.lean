import Gyre.Async.Witness.Chance.CleanAct
import Gyre.Async.Witness.Chance.CleanBase
import Gyre.Async.Witness.Keygen.Plain
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Digests.Witness
open Gyre.Async.Basic Gyre.Async.Rename Gyre.Async.JoinRun.Kg Classical
variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] {c : Ctx K A ℕ} {σ : State ℕ A}

def SignedIn (σ : State ℕ A) (st : Stmt ℕ A) : Prop := ∃ w ∈ σ.sigs, w.x = .stmt st
theorem signedIn_of_ok (hc : ∀ q, c.cor q = false) (s b h st) (k : Ctx.stmtOk .none (c.auth σ) s b h st = true) :
    SignedIn σ st := by
  simp only [Ctx.stmtOk, Bool.and_eq_true, Option.any_eq_true, Ctx.auth, hc, Bool.false_or, List.any_eq_true,
    decide_eq_true_eq] at k
  obtain ⟨-, q, -, w, hw, -, e⟩ := k
  exact ⟨w, hw, e⟩
theorem sigs_step {a τ} (h : c.step .none a σ = some τ) : ∀ w ∈ σ.sigs, w ∈ τ.sigs := by
  intro w hw
  cases a <;> simp only [Ctx.step, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.ite_none_right_eq_some,
    Option.ite_none_left_eq_some, Option.some.injEq] at h
  all_goals
    casesm* _ ∧ _, ∃ _, _
    subst τ
    first | exact hw | exact List.mem_append_right _ hw
theorem take_backs (hc : ∀ q, c.cor q = false) {x q m mm} : ∀ y ∈ c.take .none (c.auth σ) x q m, Backs (SignedIn σ) mm y := by
  intro y hy
  cases m with
  | frame fr =>
    rcases takeFrame_kinds y hy with ⟨H, rfl⟩ | rfl
    · trivial
    · rcases fr with ⟨s, i, a, l, b, pay⟩
      cases pay <;> try trivial
      simp only [Ctx.take, Ctx.takeFrame] at hy
      split_ifs at hy with h1 h2
      · exact signedIn_of_ok hc _ _ _ _ h2
      all_goals cases hy
  | give => rw [(Output.takeGive_mem hy).1]; trivial
  | obj => cases hy
theorem act_backs {S S' au x b r pid} (h : c.act .none au x b = some r) (hn : Nice (.loc pid b))
    (hau : ∀ s b h st, Ctx.stmtOk .none au s b h st = true → S st) (hx : ∀ z ∈ x.mem, Backs S x.mem z)
    (hs : ∀ st, .stmt st ∈ r.sigs → S' st) (hS : ∀ st, S st → S' st) : ∀ y ∈ r.facts, Backs S' (r.facts ++ x.mem) y := by
  have hk := act_kinds h
  cases b with
  | deal a => exact deal_backs h hau hx hs hS
  | arith a => exact calc_backs (au := au) h hn
  | out a =>
    refine fun y hy => backs_of_kind ?_
    have := hk y hy
    cases a <;> simp only [actKinds, outKinds, List.mem_cons, List.not_mem_nil, or_false] at this ⊢ <;> omega
  | _ =>
    refine fun y hy => backs_of_kind ?_
    have := hk y hy
    simp only [actKinds, List.mem_cons, List.not_mem_nil, or_false] at this ⊢
    omega
theorem steps_backs (hc : ∀ q, c.cor q = false) (h : Steps c .none .init σ) :
    ∀ x ∈ σ.procs, ∀ y ∈ x.mem, Backs (SignedIn σ) x.mem y := by
  induction h with
  | refl => simp [State.init]
  | @tail σ τ _ h ih =>
    obtain ⟨a, hn, h⟩ := h
    have hS : ∀ st, SignedIn σ st → SignedIn τ st := fun st ⟨w, hw, e⟩ => ⟨w, sigs_step h w hw, e⟩
    intro x' hx' y hy
    obtain ⟨n, hn'⟩ := List.mem_iff_getElem?.1 hx'
    rcases mem_origin h hn' hy with ⟨x, hx, hf⟩ | ⟨x, fs, hx, hA, hf⟩
    · obtain ⟨x1, hx1, hl⟩ := step_later h hx
      rw [hn'] at hx1
      cases hx1
      exact (ih x (List.mem_of_getElem? hx) y hf).mono hS hl.mem
    have hxm := List.mem_of_getElem? (running_some.1 hx).1
    cases a with
    | loc _ b =>
      obtain ⟨rfl, r, hr, rfl⟩ := hA
      simp only [Ctx.step, hx, Option.bind_some, hr, Option.map_some, Option.some.injEq] at h
      subst h
      rw [add_self _ hx] at hn'
      cases hn'
      exact act_backs hr hn (signedIn_of_ok hc) (ih x hxm)
        (fun st e => ⟨_, List.mem_append_left _ (List.mem_map_of_mem e), rfl⟩) hS y hf
    | approve => obtain ⟨-, -, rfl⟩ := hA; rw [List.mem_singleton.1 hf]; trivial
    | arrive => obtain ⟨-, _, -, -, rfl⟩ := hA; exact (take_backs hc y hf).mono hS fun _ => id
    | inject => obtain ⟨-, -, rfl⟩ := hA; exact (take_backs hc y hf).mono hS fun _ => id
    | _ => exact hA.elim

variable (hG : c.Good) (hc : ∀ q, c.cor q = false) (h : Steps c .none .init σ) {g : Leaf ℕ A → Leaf ℕ A} (hg : Fixes σ g)
include hG hc h hg
theorem digest_fixed {x dg} (hx : x ∈ σ.procs) (hd : .digestEchoed dg ∈ x.mem) : onDigest g dg = dg := by
  obtain ⟨s, st, run, pub, hu, e⟩ := steps_backs hc h x hx _ hd
  have k : onSts g dg.deal = dg.deal := by
    rw [e, Pub.deal]
    cases hp : pub.deals with
    | nil => rfl
    | cons D _ => exact used_fixed hG hc h.reach hg hx hu D (hp ▸ List.mem_cons_self)
  rw [onDigest, k]
theorem made_fixed {x s l pay} (hx : x ∈ σ.procs) (hm : .made s l pay ∈ x.mem) : onPay g pay = pay := by
  have hr := h.reach
  have B := steps_backs hc h x hx
  have k := B _ hm
  cases pay with
  | deal H key item =>
    obtain ⟨j, sh, keys, h1, h2, -⟩ := (Dealing.inv_reach hG hr).facts x hx _ hm
    rw [onPay, hg s j H ⟨x, hx, keys, sh, h1, h2⟩]
  | stmt st => obtain ⟨w, hw, e⟩ := k; rw [onPay, signed_fixed hG hc hr hg hw e]
  | ask H hs => obtain ⟨i, e⟩ := k; rw [onPay, first_fixed hG hc hr hg hx e]
  | forward i H lf => obtain ⟨i, e⟩ := k; rw [onPay, first_fixed hG hc hr hg hx e]
  | answer b D lvs =>
    have e : onSts g D = D := (List.map_congr_left fun z hz => by
      obtain ⟨w, hw, e⟩ := k z hz
      rw [signed_fixed hG hc hr hg hw e]; rfl).trans (List.map_id _)
    rw [onPay, e]
  | echo e =>
    cases e with
    | deal s' b D =>
      rw [onPay, onEntry, held_fixed hG hc hr hg hx (.inr (((loc_reach c σ hr x hx).1 _ hm).2 _ rfl))]
    | _ => rfl
  | digest dg => rw [onPay, digest_fixed hG hc h hg hx k]
  | check st pf =>
    obtain ⟨dg, e, hd⟩ := k
    have e' : onProof g pf = pf := by rw [onProof, e, Option.map_some, digest_fixed hG hc h hg hx (B _ hd), ← e]
    rw [onPay, e']
  | proof => exact (steps_open h x hx _ hm trivial).elim
  | proofEcho => exact (steps_open h x hx _ hm trivial).elim
  | _ => rfl
theorem net_fixed {y} (hy : y ∈ σ.net) {fr} (e : y.x.2 = .frame fr) : onPay g fr.pay = fr.pay := by
  rcases ((Dealing.inv_reach hG h.reach).net y hy fr e).2 with e | ⟨x, hx, sh, -, hm⟩
  · rw [e]; rfl
  · exact made_fixed hG hc h hg hx hm
theorem read_fixed {w lg e} (hv : c.valid .none (c.auth σ) w lg e = true) : onEntry g e = e :=
  read_fixed_of hG hc h.reach hg hv
theorem good_fixed {x s i H r} (hx : x ∈ σ.procs) (ha : c.actGood .none x s i H = some r) : onHd g H = H :=
  good_fixed_of hG hc h.reach hg hx ha
end Gyre.Async.Digests.Witness
