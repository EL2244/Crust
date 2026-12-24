import Gyre.Async.Proof.Fallback.LuckHonest
import Gyre.Async.Proof.Fallback.LuckVecKeygen
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Luck.Mul
open Classical Gyre.Async.Hiding Gyre.Async.Luck.Vec
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
variable {c : Ctx K A P} {W : Sid P A → List (Stmts P A) → Step → ℕ → List (List A × ℕ) → ℕ → A} {l : Later K A P}

section Set
attribute [local semireducible] Ctx.wire
theorem live_set : (setMul c W l).live = c.live := rfl
theorem myPt_set : (setMul c W l).myPt = c.myPt := rfl
theorem stepVals_set : (setMul c W l).stepVals = c.stepVals := rfl
theorem stepPt_set : (setMul c W l).stepPt = c.stepPt := rfl
theorem giveVals_set : (setMul c W l).giveVals = c.giveVals := rfl
theorem checkOn_set : (setMul c W l).checkOn = c.checkOn := rfl
theorem decodes_set : (setMul c W l).decodes = c.decodes := rfl
theorem listLen_set : (setMul c W l).listLen = c.listLen := rfl
theorem gate_set : (setMul c W l).gate = c.gate := by
  funext F x s st run
  simp only [Ctx.gate, Ctx.pubFor, needs_set]
  rfl
theorem mulOn_set : (setMul c W l).mulOn = c.mulOn := by
  funext F x s st run
  simp only [Ctx.mulOn, gate_set, listLen_set]
  rfl

variable {au : P → Signed P A → Bool} {x : Proc P A}
theorem mulSend_set {s st salts} (h : ∀ y pub, c.live x s = some y → c.gate .none x s st 2 = some pub →
    (setMul c W l).proofOn .none s pub st y.1 (c.myPt x s) salts = c.proofOn .none s pub st y.1 (c.myPt x s) salts) :
    (setMul c W l).actMulSend .none x s st salts = c.actMulSend .none x s st salts := by
  unfold Ctx.actMulSend
  rw [live_set, gate_set]
  simp only [Opening.flag_off, Bool.false_eq_true, if_false, myPt_set, stepVals_set, colsOn_set, masksOn_set, wires_set]
  cases hy : c.live x s with
  | none => rfl
  | some y =>
    cases hp : c.gate .none x s st 2 with
    | none => rfl
    | some pub =>
      have e := h y pub hy hp
      simp only [Ctx.proofOn, colsOn_set, masksOn_set, wires_set] at e
      simp only [Option.bind_some, e]
theorem endsShow_set {s st run j} (h : run ≠ 1 → ∀ pub pf, c.mulOn .none x s st run = some pub →
    x.heldProof s st run j = some pf →
      l.2 s (c.shapes .none s pub.deals) pub st j pf = c.mulForms s (c.shapes .none s pub.deals) pub st j pf) :
    (setMul c W l).actEndsShow .none x s st run j = c.actEndsShow .none x s st run j := by
  unfold Ctx.actEndsShow
  rw [live_set, mulOn_set]
  simp only [Opening.flag_off, Bool.false_eq_true, if_false]
  cases hp : c.mulOn .none x s st run with
  | none => rfl
  | some pub =>
    cases hf : x.heldProof s st run j with
    | none => rfl
    | some pf =>
      have e : (setMul c W l).endsOn .none s pub st run j pf (c.myPt x s) = c.endsOn .none s pub st run j pf (c.myPt x s) := by
        by_cases h1 : run = 1
        · simp only [Ctx.endsOn, h1, if_true, wires_set]
          rfl
        · simp only [Ctx.endsOn, h1, if_false, wires_set, Ctx.endVals, ← h h1 pub pf hp hf]
          rfl
      simp only [Option.bind_some, myPt_set, e]
theorem takeVec_set {s st k D m j} (h : ∀ pf, x.heldProof s st 2 j = some pf → W s D st j pf.hashes = c.weight s D st j pf.hashes) :
    (setMul c W l).takeVec .none x s st k D m j = c.takeVec .none x s st k D m j := by
  unfold Ctx.takeVec
  refine congrArg _ (funext fun pay => ?_)
  cases pay <;> try rfl
  dsimp only
  cases hs : Ctx.stands .none x s st 2 j with
  | none => rfl
  | some pf => simp only [Option.bind_some, ← h pf (Basic.filter_some hs)]; rfl
theorem mulKing_set {s st js m} (h : ∀ pub j pf, c.mulOn .none x s st 2 = some pub → x.heldProof s st 2 j = some pf →
    W s pub.deals st j pf.hashes = c.weight s pub.deals st j pf.hashes) :
    (setMul c W l).actMulKing .none x s st js m = c.actMulKing .none x s st js m := by
  unfold Ctx.actMulKing
  rw [live_set, mulOn_set]
  cases hp : c.mulOn .none x s st 2 with
  | none => rfl
  | some pub =>
    simp only [Option.bind_some, fun k j => takeVec_set (l := l) (k := k) (m := m) (h pub j · hp)]
    rfl
theorem act_set {b : Local P A}
    (hS : ∀ s st salts y pub, b = .arith (.mulSend s st salts) → c.live x s = some y → c.gate .none x s st 2 = some pub →
      (setMul c W l).proofOn .none s pub st y.1 (c.myPt x s) salts = c.proofOn .none s pub st y.1 (c.myPt x s) salts)
    (hE : ∀ s st run j pub pf, run ≠ 1 → c.mulOn .none x s st run = some pub → x.heldProof s st run j = some pf →
      W s pub.deals st j pf.hashes = c.weight s pub.deals st j pf.hashes ∧
      l.2 s (c.shapes .none s pub.deals) pub st j pf = c.mulForms s (c.shapes .none s pub.deals) pub st j pf) :
    (setMul c W l).act .none au x b = c.act .none au x b := by
  cases b with
  | arith a =>
    cases a with
    | mulSend s st salts => exact mulSend_set fun y pub => hS s st salts y pub rfl
    | endsShow s st run j => exact endsShow_set fun h pub pf hp hf => (hE s st run j pub pf h hp hf).2
    | mulKing s st js m => exact mulKing_set fun pub j pf hp hf => (hE s st 2 j pub pf (by decide) hp hf).1
    | _ =>
      simp only [Ctx.act, Ctx.actCalc, Ctx.actToKings, Ctx.actKing, Ctx.actOpened, Ctx.actShowPts, Ctx.actShowDec,
        Ctx.actPart, Ctx.actKingSum, Ctx.actDigestEcho, Ctx.actDigestHold, Ctx.actFallback, Ctx.actCheck, Ctx.actTake,
        Ctx.actProofEcho, Ctx.actProofHold, Ctx.actEndsDec, gate_set, mulOn_set, decodes_set, stepVals_set, stepPt_set,
        listLen_set, checkOn_set, wires_set, live_set] <;> rfl
  | out a => cases a <;> simp only [Ctx.act, Ctx.actOut, Ctx.actGive, gate_set, giveVals_set, stepPt_set] <;> rfl
  | attempts a =>
    cases a
    simp only [Ctx.act, Ctx.actAttempt]
    rfl
  | _ => rfl
theorem step_set (σ : State P A) (a : Act P A) (h : ∀ pid b, a ≠ .loc pid b) :
    (setMul c W l).step .none a σ = c.step .none a σ := by
  cases a with
  | loc pid b => exact absurd rfl (h pid b)
  | _ => rfl
end Set

variable {au : P → Signed P A → Bool} {x : Proc P A}
variable (R : Sid P A → List (Stmts P A) → Step → ℕ → Proof P A → Prop)
def Needs (x : Proc P A) : Fact P A → Prop
  | .used s st run _ => run ≠ 1 → run = 2 ∧ x.provedIn s st 2 = true
  | .proofEchoed s st run j pf => run ≠ 1 → ∃ pub, x.startedOn s st run = some pub ∧ R s pub.deals st j pf
  | .proofHeld s st run j pf => .proofEchoed s st run j pf ∈ x.mem
  | .took s st j _ ds pf _ => R s ds st j pf
  | _ => True
def Met (σ : State P A) : Prop := ∀ x ∈ σ.procs, ∀ y ∈ x.mem, Needs R x y
variable {R}
theorem Met.mono {R' : Sid P A → List (Stmts P A) → Step → ℕ → Proof P A → Prop} {σ : State P A} (h : Met R σ)
    (hR : ∀ s ds st j pf, R s ds st j pf → R' s ds st j pf) : Met R' σ := fun x hx y hy => by
  have := h x hx y hy
  cases y <;> try exact this
  · exact fun e => (this e).imp fun _ k => ⟨k.1, hR _ _ _ _ _ k.2⟩
  · exact hR _ _ _ _ _ this
theorem held_met (h : ∀ y ∈ x.mem, Needs R x y) {s st run j pub pf} (hr : run ≠ 1) (hp : c.mulOn .none x s st run = some pub)
    (hf : x.heldProof s st run j = some pf) : R s pub.deals st j pf := by
  obtain ⟨pub', e, k⟩ := h _ (h _ (Opening.heldProof_mem hf)) hr
  obtain rfl : pub' = pub := Option.some.inj (e.symm.trans (Basic.filter_some hp))
  exact k

def Why (c : Ctx K A P) (x : Proc P A) (b : Local P A) (fs : List (Fact P A)) : Fact P A → Prop
  | .used s st run _ => run ≠ 1 → run = 2 ∧ x.provedIn s st 2 = false ∧ ∃ j pf, .proved s st 2 j pf ∈ fs
  | .proofEchoed s st run j pf => b = .arith (.proofEcho s st run j) ∧ x.firstProof s st run j = some pf ∧
      (∃ pub, c.mulOn .none x s st run = some pub) ∧ ∀ s st run pub, .used s st run pub ∉ fs
  | .proofHeld s st run j pf => .proofEchoed s st run j pf ∈ x.mem
  | _ => True
variable {r : Res P A} {b : Local P A} {fs : List (Fact P A)}
theorem why_toAll {s j} {pay : ℕ → Pay P A} : ∀ y ∈ toAll s j pay, Why c x b fs y := fun y hy => by
  rcases Opening.mem_toAll hy with rfl | ⟨l, rfl⟩ <;> trivial
theorem calc_why {a : Calc P A} (h : c.actCalc .none au x a = some r) : ∀ y ∈ r.facts, Why c x (.arith a) r.facts y := by
  generalize hfs : r.facts = fs
  rw [← hfs]
  nth_rewrite 2 [hfs]
  cases a
  all_goals simp only [Ctx.actCalc, Ctx.actToKings, Ctx.actKing, Ctx.actOpened, Ctx.actShowPts, Ctx.actShowDec,
    Ctx.actPart, Ctx.actKingSum, Ctx.actDigestEcho, Ctx.actDigestHold, Ctx.actCheck, Ctx.actTake, Ctx.actFallback,
    Ctx.actMulSend, Ctx.actProofEcho, Ctx.actProofHold, Ctx.actEndsShow, Ctx.actEndsDec, Ctx.actMulKing,
    Opening.flag_off, Bool.false_eq_true, if_false, Bool.false_or,
    Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
  case toKings s st =>
    obtain ⟨y, -, pub, -, -, rfl⟩ := h
    refine List.forall_mem_cons.2 ⟨fun e => absurd rfl e, ?_⟩
    split
    · exact List.forall_mem_singleton.2 trivial
    · exact why_toAll
  case showPts s st =>
    obtain ⟨y, -, pub, -, -, rfl⟩ := h
    refine List.forall_mem_cons.2 ⟨fun e => absurd rfl e, ?_⟩
    split
    · exact List.forall_mem_singleton.2 trivial
    · exact why_toAll
  case king => obtain ⟨y, -, -, rfl⟩ := h; exact List.forall_mem_cons.2 ⟨trivial, why_toAll⟩
  case opened => obtain ⟨y, -, -, rfl⟩ := h; exact List.forall_mem_singleton.2 trivial
  case mulTake => obtain ⟨y, -, -, rfl⟩ := h; exact List.forall_mem_singleton.2 trivial
  case showDec => obtain ⟨y, -, -, rfl⟩ := h; exact List.forall_mem_singleton.2 trivial
  case endsDec => obtain ⟨y, -, -, rfl⟩ := h; exact List.forall_mem_singleton.2 trivial
  case fallback => obtain ⟨y, -, -, rfl⟩ := h; exact List.forall_mem_singleton.2 trivial
  case digestHold => obtain ⟨y, -, _, -, -, rfl⟩ := h; exact List.forall_mem_singleton.2 trivial
  case kingSum => obtain ⟨y, -, _, -, -, rfl⟩ := h; exact List.forall_mem_cons.2 ⟨trivial, why_toAll⟩
  case digestEcho => obtain ⟨y, -, _, -, -, rfl⟩ := h; exact List.forall_mem_cons.2 ⟨trivial, why_toAll⟩
  case endsShow => obtain ⟨y, -, _, -, _, -, -, rfl⟩ := h; exact List.forall_mem_cons.2 ⟨trivial, why_toAll⟩
  case check => obtain ⟨y, -, _, -, _, -, -, rfl⟩ := h; exact List.forall_mem_cons.2 ⟨trivial, why_toAll⟩
  case proofEcho s st run j =>
    obtain ⟨y, -, pub, hp, pf, hf, -, rfl⟩ := h
    refine List.forall_mem_cons.2 ⟨⟨rfl, hf, ⟨pub, hp⟩, fun s st run pub e => ?_⟩, why_toAll⟩
    rcases List.mem_cons.1 (hfs ▸ e) with e | e
    · cases e
    · rcases Opening.mem_toAll e with e | ⟨_, e⟩ <;> cases e
  case part s st =>
    obtain ⟨y, -, pub, -, -, rfl⟩ := h
    refine List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_cons.2 ⟨fun e => absurd rfl e, ?_⟩, ?_⟩, ?_⟩
    · split <;> simp [Why]
    · intro z hz
      obtain ⟨k, -, rfl⟩ := List.mem_map.1 hz
      split <;> simp [Why]
    · split <;> simp [Why]
  case mulSend s st salts =>
    obtain ⟨y, -, pub, -, hv, rfl⟩ := h
    refine List.forall_mem_cons.2 ⟨fun _ => ⟨rfl, by simpa using (Bool.and_eq_true_iff.1 hv).2, _, _,
      by rw [← hfs]; exact List.mem_cons_of_mem _ List.mem_cons_self⟩, List.forall_mem_cons.2 ⟨trivial, ?_⟩⟩
    split
    · split <;> simp [Why]
    · exact List.forall_mem_append.2 ⟨why_toAll, why_toAll⟩
  case proofHold s st run j =>
    obtain ⟨y, -, pf, hp, hv, rfl⟩ := h
    refine List.forall_mem_singleton.2 ?_
    simp only [Bool.and_eq_true] at hv
    simpa [Why, Proc.has] using hv.1.1
  case mulKing s st js m =>
    obtain ⟨y, -, pub, hp, zs, -, -, rfl⟩ := h
    refine List.forall_mem_append.2 ⟨List.forall_mem_cons.2 ⟨trivial, fun z hz => ?_⟩, why_toAll⟩
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hz
    trivial
  case take s st js =>
    obtain ⟨y, -, pub, -, dg, hd, zs, hz, -, rfl⟩ := h
    refine List.forall_mem_cons.2 ⟨trivial, List.forall_mem_cons.2 ⟨trivial, fun z hz' => ?_⟩⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hz'
    trivial
theorem why_of_kind {y : Fact P A} (h : Basic.factKind y ∉ [16, 23, 24]) : Why c x b fs y := by
  cases y <;> first | trivial | simp [Basic.factKind] at h
theorem act_why (h : c.act .none au x b = some r) : ∀ y ∈ r.facts, Why c x b r.facts y := by
  intro y hy
  have hk := Basic.act_kinds h y hy
  cases b with
  | arith a => exact calc_why (au := au) h y hy
  | deal a =>
    refine why_of_kind fun e => ?_
    cases a <;> simp only [Basic.actKinds, Basic.dealKinds, List.mem_cons, List.not_mem_nil, or_false] at hk e <;> omega
  | out a =>
    cases a with
    | give s =>
      simp only [Ctx.act, Ctx.actOut, Ctx.actGive, Option.bind_eq_some_iff, Option.ite_none_right_eq_some,
        Option.some.injEq] at h
      obtain ⟨z, -, pub, -, q, -, -, rfl⟩ := h
      rcases List.mem_cons.1 hy with rfl | hy
      · exact fun e => absurd rfl e
      · split at hy
        · obtain rfl := List.mem_singleton.1 hy
          trivial
        · cases hy
    | _ =>
      refine why_of_kind fun e => ?_
      simp only [Basic.actKinds, Basic.outKinds, List.mem_cons, List.not_mem_nil, or_false] at hk e
      omega
  | _ =>
    refine why_of_kind fun e => ?_
    simp only [Basic.actKinds, List.mem_cons, List.not_mem_nil, or_false] at hk e
    omega

theorem startedOn_append {s st run} (h : ∀ pub, .used s st run pub ∉ fs) :
    ({ x with mem := fs ++ x.mem } : Proc P A).startedOn s st run = x.startedOn s st run := by
  simp only [Proc.startedOn, List.findSome?_append]
  rw [List.findSome?_eq_none_iff.2 fun y hy => ?_]
  · rfl
  · cases y <;> try rfl
    refine if_neg ?_
    rintro ⟨rfl, rfl, rfl⟩
    exact h _ hy
theorem needs_append (h : ∀ y ∈ x.mem, Needs R x y) (hw : ∀ y ∈ fs, Why c x b fs y)
    (he : ∀ s st run j pub pf, b = .arith (.proofEcho s st run j) → run ≠ 1 → c.mulOn .none x s st run = some pub →
      x.firstProof s st run j = some pf → R s pub.deals st j pf)
    (ht : ∀ s st j k ds pf xs, .took s st j k ds pf xs ∈ fs → R s ds st j pf) :
    ∀ y ∈ fs ++ x.mem, Needs R { x with mem := fs ++ x.mem } y := by
  intro y hy
  rcases List.mem_append.1 hy with hy | hy
  · have k := hw y hy
    cases y <;> try trivial
    · intro e
      obtain ⟨rfl, -, j, pf, k⟩ := k e
      exact ⟨rfl, List.any_eq_true.2 ⟨_, List.mem_append_left _ k, by simp⟩⟩
    · intro e
      obtain ⟨rfl, k1, ⟨pub, k2⟩, k3⟩ := k
      exact ⟨pub, (startedOn_append (k3 _ _ _)).trans (Basic.filter_some k2), he _ _ _ _ _ _ rfl e k2 k1⟩
    · exact List.mem_append_right _ k
    · exact ht _ _ _ _ _ _ _ hy
  · have k := h y hy
    cases y <;> try trivial
    · intro e
      obtain ⟨rfl, k'⟩ := k e
      obtain ⟨z, hz, k'⟩ := List.any_eq_true.1 k'
      exact ⟨rfl, List.any_eq_true.2 ⟨z, List.mem_append_right _ hz, k'⟩⟩
    · intro e
      obtain ⟨pub, k1, k2⟩ := k e
      refine ⟨pub, (startedOn_append fun pub' hp => ?_).trans k1, k2⟩
      obtain ⟨rfl, k3⟩ := h _ (Opening.startedOn_mem k1) e
      cases k3.symm.trans (hw _ hp e).2.1
    · exact List.mem_append_right _ k
theorem Met.step {σ σ' : State P A} {a : Act P A} (h : Met R σ) (hs : c.step .none a σ = some σ')
    (he : ∀ pid x s st run j pub pf, a = .loc pid (.arith (.proofEcho s st run j)) → σ.running pid = some x → run ≠ 1 →
      c.mulOn .none x s st run = some pub → x.firstProof s st run j = some pf → R s pub.deals st j pf) : Met R σ' := by
  intro x' hx'
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hx'
  cases hn : σ.procs[i]? with
  | none => rw [(Basic.step_new hs hn hi).2.2.1]; exact fun _ h => nomatch h
  | some x =>
    have hx := h x (List.mem_of_getElem? hn)
    have quiet : ∀ {fs : List (Fact P A)}, (∀ y ∈ fs, Basic.factKind y ∉ [16, 17, 23, 24]) →
        ∀ y ∈ fs ++ x.mem, Needs R { x with mem := fs ++ x.mem } y := fun hq =>
      needs_append (c := c) (b := .join (c.line ⟨⟨0, .sign, ⟨[], 0, 0⟩, 0, 0, []⟩, []⟩)) hx (fun y hy => why_of_kind fun e => hq y hy (by simp at e ⊢; omega))
        (fun _ _ _ _ _ _ e => nomatch e) fun _ _ _ _ _ _ _ e => absurd (by simp [Basic.factKind]) (hq _ e)
    rcases Basic.step_row hs hn hi with rfl | ⟨_, _, rfl⟩ | ⟨hup, fs, rfl, hA⟩ | ⟨w, e, _, _, _, rfl⟩
    · exact hx
    · exact fun y hy => by have := hx y hy; cases y <;> exact this
    · cases a with
      | approve p t =>
        obtain ⟨-, -, rfl⟩ := hA
        exact quiet (by simp [Basic.factKind])
      | loc p b =>
        obtain ⟨rfl, r, hr, rfl⟩ := hA
        refine needs_append hx (act_why hr) (fun s st run j pub pf e => he _ x s st run j pub pf (by rw [e])
          (Basic.running_some.2 ⟨hn, hup⟩)) fun s st j k ds pf xs hm => ?_
        have hk := Basic.act_kinds hr _ hm
        cases b with
        | arith b =>
          obtain ⟨sh, pub, m, -, hp, rfl, hv⟩ := Rows.calc_king (au := c.auth σ) hr hm
          exact held_met hx (by decide) hp (Basic.filter_some (Opening.takeVec_spec hv).2.1)
        | deal a => cases a <;> simp [Basic.factKind, Basic.actKinds, Basic.dealKinds] at hk
        | out a => cases a <;> simp [Basic.factKind, Basic.actKinds, Basic.outKinds] at hk
        | _ => simp [Basic.factKind, Basic.actKinds] at hk
      | arrive p idx =>
        obtain ⟨-, m, -, -, rfl⟩ := hA
        exact quiet fun y hy e => by have := Basic.take_kinds y hy; simp at e; omega
      | inject p q m =>
        obtain ⟨-, -, rfl⟩ := hA
        exact quiet fun y hy e => by have := Basic.take_kinds y hy; simp at e; omega
      | _ => exact hA.elim
    · exact fun y hy => by have := hx y hy; cases y <;> exact this
end Gyre.Async.Luck.Mul
