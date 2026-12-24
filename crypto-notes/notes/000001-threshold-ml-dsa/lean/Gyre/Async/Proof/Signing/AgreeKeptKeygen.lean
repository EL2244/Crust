import Gyre.Async.Proof.Signing.From
set_option linter.unusedSectionVars false
namespace Gyre.Async.Both
open Gyre.Async.Basic Gyre.Async.Opening
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
variable {c c' : Ctx K A P} {au : P → Signed P A → Bool} {x x' : Proc P A} {r : Res P A} {σ : State P A}

def Began (M : List (Fact P A)) : Fact P A → Prop
  | .opened s st _ => ∃ run pub, .used s st run pub ∈ M
  | .used s _ _ pub => (∃ j sh, .joined s j sh ∈ M) ∧ ∀ y ∈ pub.vals, .opened s y.1 y.2 ∈ M
  | _ => True
theorem Began.mono {M M' : List (Fact P A)} (h : ∀ y ∈ M, y ∈ M') {z : Fact P A} (hz : Began M z) : Began M' z := by
  cases z
  case opened => obtain ⟨a, b, k⟩ := hz; exact ⟨a, b, h _ k⟩
  case used => obtain ⟨⟨a, b, k⟩, k'⟩ := hz; exact ⟨⟨a, b, h _ k⟩, fun y hy => h _ (k' y hy)⟩
  all_goals trivial
theorem began_toAll {M : List (Fact P A)} {s : Sid P A} {j : ℕ} {pay : ℕ → Pay P A} : ∀ z ∈ toAll s j pay, Began M z :=
  forall_mem_toAll.2 fun _ _ => ⟨fun _ => trivial, fun _ => trivial⟩
theorem began_used {s : Sid P A} {st run pub y} (fs : List (Fact P A)) (hl : c.live x s = some y)
    (hg : c.gate .none x s st run = some pub) : Began (fs ++ x.mem) (.used s st run pub) :=
  ⟨⟨_, _, List.mem_append_right _ (live_some hl).2⟩,
    fun z hz => List.mem_append_right _ ((pubFor_spec (gate_spec hg).1).2.2.1 z hz)⟩
theorem began_step {s : Sid P A} {st run xs} (fs : List (Fact P A)) (h : x.usedStep s st run = true) :
    Began (fs ++ x.mem) (.opened s st xs) := by
  obtain ⟨z, hz, e⟩ := List.any_eq_true.1 h
  cases z <;> simp only [Bool.false_eq_true, decide_eq_true_eq] at e
  obtain ⟨rfl, rfl, rfl⟩ := e
  exact ⟨_, _, List.mem_append_right _ hz⟩

theorem calc_began {a : Calc P A} (h : c.actCalc .none au x a = some r) : ∀ z ∈ r.facts, Began (r.facts ++ x.mem) z := by
  cases a
  all_goals simp only [Ctx.actCalc, Ctx.actToKings, Ctx.actKing, Ctx.actOpened, Ctx.actShowPts, Ctx.actShowDec,
    Ctx.actPart, Ctx.actKingSum, Ctx.actDigestEcho, Ctx.actDigestHold, Ctx.actCheck, Ctx.actTake, Ctx.actFallback,
    Ctx.actMulSend, Ctx.actProofEcho, Ctx.actProofHold, Ctx.actEndsShow, Ctx.actEndsDec, Ctx.actMulKing,
    Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
  case toKings s st =>
    obtain ⟨y, hl, pub, hg, -, rfl⟩ := h
    exact List.forall_mem_cons.2 ⟨began_used _ hl hg, forall_mem_ite.2 ⟨fun _ => List.forall_mem_singleton.2
      ⟨_, _, List.mem_append_left _ (List.mem_cons_self ..)⟩, fun _ => began_toAll⟩⟩
  case showPts s st =>
    obtain ⟨y, hl, pub, hg, -, rfl⟩ := h
    exact List.forall_mem_cons.2 ⟨began_used _ hl hg, forall_mem_ite.2 ⟨fun _ => List.forall_mem_singleton.2
      ⟨_, _, List.mem_append_left _ (List.mem_cons_self ..)⟩, fun _ => began_toAll⟩⟩
  case king s st js m =>
    obtain ⟨y, -, hc, rfl⟩ := h
    exact List.forall_mem_cons.2 ⟨trivial, began_toAll⟩
  case opened s st js cols =>
    obtain ⟨y, -, hc, rfl⟩ := h
    simp only [Faults.none, Bool.false_or, Bool.and_eq_true] at hc
    exact List.forall_mem_singleton.2 (began_step _ hc.1.1.1.1.1)
  case mulTake s st js cols =>
    obtain ⟨y, -, hc, rfl⟩ := h
    simp only [Faults.none, Bool.false_or, Bool.and_eq_true] at hc
    exact List.forall_mem_singleton.2 (began_step _ hc.1.1.1.1.1)
  case showDec s st js m =>
    obtain ⟨y, -, hc, rfl⟩ := h
    simp only [Faults.none, Bool.false_or, Bool.and_eq_true] at hc
    exact List.forall_mem_singleton.2 (began_step _ hc.1.1)
  case part s st =>
    obtain ⟨y, hl, pub, hg, -, rfl⟩ := h
    refine List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_cons.2 ⟨began_used _ hl hg, ?_⟩, ?_⟩, ?_⟩
    · exact forall_mem_ite.2 ⟨fun _ => List.forall_mem_singleton.2 ⟨_, _, List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_self ..)))⟩, fun _ _ k => nomatch k⟩
    · refine List.forall_mem_map.2 fun k _ => ?_
      split_ifs <;> trivial
    · exact forall_mem_ite.2 ⟨fun _ _ k => (nomatch k), fun _ => List.forall_mem_singleton.2 trivial⟩
  case kingSum s st =>
    obtain ⟨y, -, pub, -, -, rfl⟩ := h
    exact List.forall_mem_cons.2 ⟨trivial, began_toAll⟩
  case digestEcho s st =>
    obtain ⟨y, -, pub, -, -, rfl⟩ := h
    exact List.forall_mem_cons.2 ⟨trivial, began_toAll⟩
  case check s st =>
    obtain ⟨y, -, pub, -, dg, -, -, rfl⟩ := h
    exact List.forall_mem_cons.2 ⟨trivial, began_toAll⟩
  case take s st js =>
    obtain ⟨y, -, pub, hm, dg, -, zs, -, -, rfl⟩ := h
    exact List.forall_mem_cons.2 ⟨trivial, List.forall_mem_cons.2 ⟨⟨_, _, List.mem_append_right _
      (startedOn_mem (Opening.filter_some hm).1)⟩, List.forall_mem_map.2 fun _ _ => trivial⟩⟩
  case mulSend s st salts =>
    obtain ⟨y, hl, pub, hg, -, rfl⟩ := h
    refine List.forall_mem_cons.2 ⟨began_used _ hl hg, List.forall_mem_cons.2 ⟨trivial, forall_mem_ite.2 ⟨fun _ => ?_, fun _ =>
      List.forall_mem_append.2 ⟨began_toAll, began_toAll⟩⟩⟩⟩
    exact forall_mem_ite.2 ⟨fun _ => List.forall_mem_singleton.2
      ⟨_, _, List.mem_append_left _ (List.mem_cons_self ..)⟩, fun _ _ k => nomatch k⟩
  case proofEcho s st run j =>
    obtain ⟨y, -, pub, -, pf, -, -, rfl⟩ := h
    exact List.forall_mem_cons.2 ⟨trivial, began_toAll⟩
  case endsShow s st run j =>
    obtain ⟨y, -, pub, -, pf, -, -, rfl⟩ := h
    exact List.forall_mem_cons.2 ⟨trivial, began_toAll⟩
  case mulKing s st js m =>
    obtain ⟨y, -, pub, -, zs, -, -, rfl⟩ := h
    exact List.forall_mem_append.2 ⟨List.forall_mem_cons.2 ⟨trivial, List.forall_mem_map.2 fun _ _ => trivial⟩,
      began_toAll⟩
  case digestHold s st =>
    obtain ⟨y, -, dg, -, -, rfl⟩ := h
    exact List.forall_mem_singleton.2 trivial
  case proofHold s st run j =>
    obtain ⟨y, -, pf, -, -, rfl⟩ := h
    exact List.forall_mem_singleton.2 trivial
  all_goals
    obtain ⟨y, -, -, rfl⟩ := h
    exact List.forall_mem_singleton.2 trivial

theorem began_of_kind {M : List (Fact P A)} {z : Fact P A} (h : factKind z ≠ 16 ∧ factKind z ≠ 18) : Began M z := by
  cases z <;> first | trivial | exact absurd rfl h.1 | exact absurd rfl h.2

theorem act_began {b : Local P A} (h : c.act .none au x b = some r) : ∀ z ∈ r.facts, Began (r.facts ++ x.mem) z := by
  intro z hz
  have hk := act_kinds h z hz
  cases b with
  | arith a => exact calc_began (au := au) h z hz
  | deal a => exact began_of_kind ⟨fun e => by cases a <;> simp [e, actKinds, dealKinds] at hk,
      fun e => by cases a <;> simp [e, actKinds, dealKinds] at hk⟩
  | out a =>
    cases a with
    | give s j =>
      simp only [Ctx.act, Ctx.actOut, Ctx.actGive, Option.bind_eq_some_iff, Option.ite_none_right_eq_some,
        Option.some.injEq] at h
      obtain ⟨y, hl, pub, hg, q, -, -, rfl⟩ := h
      rcases List.mem_cons.1 hz with rfl | hz
      · exact began_used _ hl hg
      · split_ifs at hz
        · rw [List.mem_singleton.1 hz]; trivial
        · cases hz
    | _ => exact began_of_kind ⟨fun e => by simp [e, actKinds, outKinds] at hk, fun e => by simp [e, actKinds, outKinds] at hk⟩
  | _ => exact began_of_kind ⟨fun e => by simp [e, actKinds] at hk, fun e => by simp [e, actKinds] at hk⟩

theorem began (c : Ctx K A P) : ∀ σ, c.From .none σ → ∀ (a : ℕ) x, σ.procs[a]? = some x → ∀ z ∈ x.mem, Began x.mem z := by
  refine reach_inductF c .none (fun σ h a x hx => by simp [h.1] at hx) fun σ σ' act _ I h a x' hx' z hz => ?_
  cases hx : σ.procs[a]? with
  | none =>
    rw [(step_new h hx hx').2.2.1] at hz
    cases hz
  | some x =>
    rcases step_row h hx hx' with rfl | ⟨-, -, rfl⟩ | ⟨-, fs, rfl, hA⟩ | ⟨w, e, -, -, -, rfl⟩
    · exact I a _ hx z hz
    · exact I a x hx z hz
    · rcases List.mem_append.1 hz with hz | hz
      · have take : ∀ {q m}, fs = c.take .none (c.auth σ) x q m → Began (fs ++ x.mem) z := fun e =>
          began_of_kind (by have := Basic.take_kinds z (e ▸ hz); omega)
        cases act with
        | approve b t =>
          rw [hA.2.2, List.mem_singleton] at hz
          subst hz
          trivial
        | loc b l =>
          obtain ⟨-, r, hr, rfl⟩ := hA
          exact act_began hr z hz
        | arrive b idx =>
          obtain ⟨-, m, -, -, e⟩ := hA
          exact take e
        | inject b q m => exact take hA.2.2
        | _ => exact hA.elim
      · exact (I a x hx z hz).mono fun _ k => List.mem_append_right _ k
    · exact I a x hx z hz

def Kept (c c' : Ctx K A P) (σ : State P A) : Prop :=
  ∀ s r pub mm (V : Step → List A), σ.Had (.used s (.w r) 1 pub) → pub.msg = some mm →
    (∀ u ∈ Step.lam r :: c.circ.reads s (c.shape .none s 1 pub.deal) (.lam r), σ.Had (.opened s u (V u))) →
    c'.attemptResult s (c.shape .none s 1 pub.deal) mm V r = c.attemptResult s (c.shape .none s 1 pub.deal) mm V r

theorem openedAt_of_mem {s : Sid P A} {u xs} (h : .opened s u xs ∈ x.mem) : ∃ xs', x.openedAt s u = some xs' :=
  Option.isSome_iff_exists.1 (List.findSome?_isSome_iff.2 ⟨_, h, by simp⟩)

theorem serves_same {s : Sid P A} {η f L V} : ∀ k, (∀ a < k, ∀ j mm, c.serves .none s η f L V a = some j → f j = some mm →
    c'.attemptSetSigns .none s η L V mm a = c.attemptSetSigns .none s η L V mm a) → c'.serves .none s η f L V k = c.serves .none s η f L V k
  | 0, _ => rfl
  | k + 1, h => by
    simp only [Ctx.serves, serves_same k fun a ha => h a (by omega)]
    exact Option.bind_congr fun j hj => Option.map_congr fun mm hm => by rw [h k (by omega) j mm hj hm]

end Gyre.Async.Both
