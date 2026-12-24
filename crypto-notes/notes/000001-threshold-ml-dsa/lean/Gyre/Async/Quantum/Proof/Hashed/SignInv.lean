import Gyre.Async.Proof.Model.BasicClaims
import Gyre.Async.Quantum.Proof.Hashed.SignMap
import Gyre.Async.Witness.Digests.Once
import Gyre.Async.Witness.Keygen.Plain
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Hashed.Sign
open Gyre.Async Gyre.Async.Ctx Gyre.Async.Basic Gyre.Async.JoinRun Gyre.Async.JoinRun.Kg Gyre.Async.Dealing
variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] {c : Ctx K A ℕ} {σ τ : State ℕ A}

def Tidy : Fact ℕ A → Prop
  | .proofEchoed .. | .proofHeld .. | .got _ _ (.proof ..) => False
  | .made _ _ (.answer _ _ lvs) | .got _ _ (.answer _ _ lvs) => ∀ a ∈ lvs, ∀ b ∈ lvs, a.l = b.l → a = b
  | _ => True
theorem tidy_of_kind {y : Fact ℕ A} (h : factKind y ∉ [23, 24, 111, 208, 211]) : Tidy y := by
  cases y with
  | made _ _ pay => cases pay <;> simp_all [factKind, payKind, Tidy]
  | got _ _ pay => cases pay <;> simp_all [factKind, payKind, Tidy]
  | _ => simp_all [factKind, Tidy]
theorem act_tidy (J : Dealing.Inv c σ) {x} (hm : x ∈ σ.procs) {au b r pid} (h : c.act .none au x b = some r) (hn : Nice (.loc pid b))
    (hx : ∀ y ∈ x.mem, Tidy y) : ∀ y ∈ r.facts, Tidy y := by
  have hk := act_kinds h
  have byKind : (∀ n ∈ actKinds b, n ∉ [23, 24, 111, 208, 211]) → ∀ y ∈ r.facts, Tidy y := fun hb y hy =>
    tidy_of_kind (hb _ (hk y hy))
  cases b with
  | deal a =>
    cases a
    case answer s b l =>
      simp only [Ctx.act, Ctx.actDealing, Ctx.actAnswer, Option.bind_eq_some_iff] at h
      obtain ⟨y, hy, H, hH, pay, -, h⟩ := h
      split at h
      · rename_i H' ls
        obtain ⟨t, rfl⟩ := ite_some h
        simp only [memberSet, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at t
        obtain ⟨ks, hd⟩ := dealtHd_mem hH
        obtain ⟨-, j, sh, hj, hw⟩ := J.facts x hm _ hd
        obtain ⟨rfl, -⟩ := (J.once x hm).2 _ _ _ _ _ hj (live_joined hy)
        have on : ∀ k ∈ ls, ∀ lf ∈ leafAt s H k l, lf.l = k := fun k hk lf e => by
          rw [Option.mem_def, leafAt_root (Option.ite_none_right_eq_some.1 e).1
            (hw.rootOf (t.1.2.2 k hk) fun e => t.1.1.2.1 (e ▸ hk)), Option.some.injEq] at e
          rw [← e]
          rfl
        have one : ∀ p : ℕ → Bool, ∀ a ∈ (ls.filter p).filterMap fun k => leafAt s H k l,
            ∀ b ∈ (ls.filter p).filterMap fun k => leafAt s H k l, a.l = b.l → a = b := fun p a ha b hb e => by
          obtain ⟨k, hk, ha⟩ := List.mem_filterMap.1 ha
          obtain ⟨k', hk', hb⟩ := List.mem_filterMap.1 hb
          obtain rfl : k = k' := (on k (List.mem_of_mem_filter hk) a ha).symm.trans (e.trans (on k' (List.mem_of_mem_filter hk') b hb))
          exact Option.some.inj (ha.symm.trans hb)
        intro z hz
        rw [List.mem_singleton.1 hz, toPosition]
        split <;> exact one _
      · cases h
    all_goals exact byKind (by simp [actKinds, dealKinds])
  | attempts a => exact byKind (by simp [actKinds])
  | out a => exact byKind (by cases a <;> simp [actKinds, outKinds])
  | join => exact byKind (by simp [actKinds])
  | echo => exact byKind (by simp [actKinds])
  | hold => exact byKind (by simp [actKinds])
  | send => exact byKind (by simp [actKinds])
  | arith a =>
    cases a <;> first | exact hn.elim | skip
    case proofHold s st run j =>
      simp only [Ctx.act, Ctx.actCalc, Ctx.actProofHold, Option.bind_eq_some_iff] at h
      obtain ⟨_, -, pf, -, h⟩ := h
      have := (ite_some h).1
      simp only [none_apply, Bool.false_or, Bool.and_eq_true, Proc.has, decide_eq_true_eq] at this
      exact (hx _ this.1.1).elim
    all_goals
      simp only [Ctx.act, Ctx.actCalc, Ctx.actToKings, Ctx.actKing, Ctx.actOpened, Ctx.actShowPts, Ctx.actShowDec, Ctx.actPart,
        Ctx.actKingSum, Ctx.actDigestEcho, Ctx.actDigestHold, Ctx.actCheck, Ctx.actTake, Ctx.actFallback,
        Ctx.actEndsShow, Ctx.actEndsDec, Ctx.actMulKing, Option.bind_eq_some_iff, Option.ite_none_right_eq_some,
        Option.some.injEq] at h
      repeat (obtain ⟨_, h⟩ := h)
      intro y hy
      simp only [List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil,
        apply_ite (y ∈ ·), toAll] at hy
      try split_ifs at hy
      all_goals casesm* _ ∨ _, ∃ _, _, _ ∧ _
      all_goals first | contradiction | (subst y; (try split_ifs) <;> trivial)
theorem steps_tidy (hG : c.Good) (hc : ∀ q, c.cor q = false) (h : Kg.Steps c .none .init σ) :
    ∀ x ∈ σ.procs, ∀ y ∈ x.mem, Tidy y := by
  induction h with
  | refl => simp [State.init]
  | @tail σ _ h0 h ih =>
    obtain ⟨a, hn, h⟩ := h
    have J := inv_reach hG (Kg.Steps.reach h0)
    intro x' hx' y hy
    obtain ⟨n, hn'⟩ := List.mem_iff_getElem?.1 hx'
    rcases mem_origin h hn' hy with ⟨x, hx, hy⟩ | ⟨x, fs, hx, hA, hy⟩
    · exact ih x (List.mem_of_getElem? hx) y hy
    have hxm := running_mem hx
    cases a with
    | loc _ b => obtain ⟨-, r, hr, rfl⟩ := hA; exact act_tidy J hxm hr hn (ih x hxm) y hy
    | approve => obtain ⟨-, -, rfl⟩ := hA; rw [List.mem_singleton.1 hy]; trivial
    | arrive =>
      obtain ⟨-, m, hm, -, rfl⟩ := hA
      cases e : m.x.2 with
      | frame fr =>
        rw [e] at hy
        rcases takeFrame_mem hy with rfl | ⟨_, _, rfl, -⟩
        · rcases (J.net m (List.mem_of_getElem? hm) fr e).2 with k | ⟨z, hz, _, -, k⟩
          · rw [k]; trivial
          have k1 := ih z hz _ k
          have k2 := steps_open h0 z hz _ k
          generalize fr.pay = pay at k1 k2
          cases pay <;> trivial
        · trivial
      | give =>
        rw [e] at hy
        simp only [Ctx.take, Ctx.takeGive] at hy
        split at hy
        · rw [List.mem_singleton.1 hy]; trivial
        · cases hy
      | obj => rw [e] at hy; cases hy
    | inject => obtain ⟨-, k, -⟩ := hA; simp [hc] at k
    | _ => exact hA.elim
theorem dealt_once (hG : c.Good) (hr : c.Reachable .none τ) (s i H H') (d : Dealing.Dealt τ s i H) (d' : Dealing.Dealt τ s i H')
    (e : H.b = H'.b) : H = H' := by
  obtain ⟨⟨x, hx, ks, sh, j, d⟩, x', hx', ks', sh', j', d'⟩ := And.intro d d'
  have J := inv_reach hG hr
  obtain rfl := same_process c hr hx hx' (Option.some.inj ((J.facts x hx _ j).1.symm.trans (J.facts x' hx' _ j').1)) j j'
  exact ((Digests.Once.inv_reach τ hr x hx).dealt _ _ _ _ _ d d' e).2
end Gyre.Async.Hashed.Sign
