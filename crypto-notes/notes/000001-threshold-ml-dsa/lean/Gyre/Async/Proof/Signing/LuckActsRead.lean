import Gyre.Async.Proof.Model.BasicGroup
import Gyre.Async.Proof.Signing.LuckArgs
open Common
noncomputable section
namespace Gyre.Async.Base.Luck
open Classical Function Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join
variable {L : Type} [Field L] [Algebra Fq L]

def hdsIn : Fact ℕ (V L) → List (HdT L)
  | .good s i H .. | .got s i (.deal H ..) | .first s i H => [hdT s i H]
  | .held (.deal s _ sts) => sts.flatMap fun z => (List.range (z.2.about.length + 1)).flatMap fun i =>
      (z.2.on i).toList.map fun y => hdT s i y.hd
  | _ => []
def pfsIn : Fact ℕ (V L) → List (PfT L)
  | .got s j (.check st pf) | .proofHeld s st _ j pf | .proved s st _ j pf => [pfT s st j pf]
  | _ => []
def digsIn : Fact ℕ (V L) → List (Digest ℕ (V L))
  | .digestHeld dg => [dg]
  | .got _ _ (.check _ pf) | .proofHeld _ _ _ _ pf => pf.dg.toList
  | _ => []
def namedD (σ : State ℕ (V L)) : List (HdT L) := σ.procs.flatMap (·.mem.flatMap hdsIn)
def namedG (σ : State ℕ (V L)) : List (Digest ℕ (V L)) := σ.procs.flatMap (·.mem.flatMap digsIn)
def namedK (σ : State ℕ (V L)) : List (PfT L) := σ.procs.flatMap (·.mem.flatMap pfsIn)
def ReadD (R : HdT L → Prop) (σ : State ℕ (V L)) : Prop := ∀ s i H key item, σ.Had (.good s i H key item) → R (hdT s i H)
def ReadG (R : Digest ℕ (V L) → Prop) (σ : State ℕ (V L)) : Prop := ∀ dg, σ.Had (.tookSums dg) → R dg
def ReadK (R : PfT L → Prop) (σ : State ℕ (V L)) : Prop := ∀ s st j pf,
  σ.Had (.got s j (.check st pf)) ∨ σ.Had (.proofHeld s st 1 j pf) ∨ σ.Had (.tookCheck s st j pf) → R (pfT s st j pf)

variable {c : Ctx Fq (V L) ℕ} {σ σ' : State ℕ (V L)} {a : Act ℕ (V L)}

def Why (c : Ctx Fq (V L) ℕ) (x : Proc ℕ (V L)) (rd : Reads L) : Fact ℕ (V L) → Prop
  | .good s i H _ _ => ∃ d ∈ rd.d5, d.hd c = hdT s i H
  | .tookSums dg => rd.dig = some dg
  | .got s j pay => ∀ st pf, pay = .check st pf → ∃ k ∈ rd.k6, k.pf c = pfT s st j pf
  | .proofHeld s st run j pf => run = 1 → .got s j (.check st pf) ∈ x.mem
  | .tookCheck s st j pf => .got s j (.check st pf) ∈ x.mem ∨ .proofHeld s st 1 j pf ∈ x.mem
  | .took s st .. => ∃ pub, .used s st 2 pub ∈ x.mem
  | .used .. => rd = .empty
  | _ => True

variable {x : Proc ℕ (V L)} {au : ℕ → Signed ℕ (V L) → Bool} {r : Res ℕ (V L)} {rd : Reads L}

theorem why_of_kind {y : Fact ℕ (V L)} (h : Basic.factKind y ∉ [8, 16, 17, 24, 208]) : Why c x rd y := by
  cases y with
  | got s j pay => rintro st pf rfl; simp [Basic.factKind, Basic.payKind] at h
  | _ => first | trivial | simp [Basic.factKind] at h

theorem why_toAll {s j} {pay : ℕ → Pay ℕ (V L)} (h : ∀ st pf, pay j ≠ .check st pf) :
    ∀ y ∈ toAll s j pay, Why c x rd y := fun y hy => by
  rcases Opening.mem_toAll hy with rfl | ⟨l, rfl⟩
  · exact fun st pf e => absurd e (h st pf)
  · trivial

omit [Algebra Fq L] in
theorem checkOf_mem {s st pr dg j pf} (h : Ctx.checkOf .none x s st pr dg j = some pf) :
    .got s j (.check st pf) ∈ x.mem ∨ .proofHeld s st 1 j pf ∈ x.mem := by
  have h := Basic.filter_some h
  split_ifs at h
  · exact .inr (Opening.heldProof_mem (Basic.filter_some h))
  · exact .inl (Opening.firstProof_mem h)

theorem deal_why {a : DealAct ℕ (V L)} (h : c.actDealing .none au x a = some r) :
    ∀ y ∈ r.facts, Why c x (readsAct c x (.deal a)) y := by
  intro y hy
  have hk := Basic.act_kinds (b := .deal a) h y hy
  by_cases h8 : Basic.factKind y = 8
  swap
  · refine why_of_kind fun e => ?_
    cases a <;> simp only [Basic.actKinds, Basic.dealKinds, List.mem_cons, List.not_mem_nil, or_false] at hk e <;> omega
  obtain ⟨s', i', H', key, item, rfl⟩ : ∃ s i H key item, y = .good s i H key item := by
    cases y <;> simp only [Basic.factKind] at h8 <;> first | exact ⟨_, _, _, _, _, rfl⟩ | omega
  cases a with
  | deal s b keys N =>
    have hd : ∀ d : Ctx Fq (V L) ℕ, d.asDealer .none = d := fun d => rfl
    have hs : (c.actDeal .none x s b keys N).isSome := by rw [show c.actDeal .none x s b keys N = some r from h]; rfl
    simp only [Ctx.actDealing, Ctx.actDeal, hd, Option.bind_eq_some_iff, Option.ite_none_right_eq_some,
      Option.some.injEq] at h
    obtain ⟨z, hz, prev, hp, -, rfl⟩ := h
    simp only [List.mem_append, List.mem_cons, List.mem_map, reduceCtorEq, false_or, Fact.good.injEq, List.not_mem_nil,
      or_false, and_false, exists_false] at hy
    obtain ⟨rfl, rfl, rfl, -⟩ := hy
    simp only [Why, readsAct, hz, hp, hs, if_true]
    exact ⟨_, rfl, rfl⟩
  | good s i H =>
    have ht : Tested x s i H := by
      by_contra e
      cases (actGood_untested c e).symm.trans h
    simp only [Ctx.actDealing, Ctx.actGood, Option.bind_eq_some_iff] at h
    obtain ⟨z, -, pay, -, h⟩ := h
    split at h
    · obtain rfl := (Basic.ite_some h).2
      simp only [Ctx.goodFacts, List.mem_cons, Fact.good.injEq, reduceCtorEq, List.not_mem_nil, or_false] at hy
      obtain ⟨rfl, rfl, rfl, -⟩ := hy
      simp only [Why, readsAct, ht, if_true]
      exact ⟨_, rfl, rfl⟩
    · cases h
  | _ => simp [Basic.actKinds, Basic.dealKinds, Basic.factKind] at hk

theorem calc_why {a : Calc ℕ (V L)} (h : c.actCalc .none au x a = some r) :
    ∀ y ∈ r.facts, Why c x (readsAct c x (.arith a)) y := by
  cases a
  all_goals simp only [Ctx.actCalc, Ctx.actToKings, Ctx.actKing, Ctx.actOpened, Ctx.actShowPts, Ctx.actShowDec,
    Ctx.actPart, Ctx.actKingSum, Ctx.actDigestEcho, Ctx.actDigestHold, Ctx.actCheck, Ctx.actTake, Ctx.actFallback,
    Ctx.actMulSend, Ctx.actProofEcho, Ctx.actProofHold, Ctx.actEndsShow, Ctx.actEndsDec, Ctx.actMulKing,
    Opening.flag_off, Bool.false_eq_true, if_false, Bool.false_or,
    Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
  case toKings s st =>
    obtain ⟨y, -, pub, -, -, rfl⟩ := h
    refine List.forall_mem_cons.2 ⟨rfl, ?_⟩
    split
    · exact List.forall_mem_singleton.2 trivial
    · exact why_toAll (by simp)
  case showPts s st =>
    obtain ⟨y, -, pub, -, -, rfl⟩ := h
    refine List.forall_mem_cons.2 ⟨rfl, ?_⟩
    split
    · exact List.forall_mem_singleton.2 trivial
    · exact why_toAll (by simp)
  case king => obtain ⟨y, -, -, rfl⟩ := h; exact List.forall_mem_cons.2 ⟨trivial, why_toAll (by simp)⟩
  case opened => obtain ⟨y, -, -, rfl⟩ := h; exact List.forall_mem_singleton.2 trivial
  case mulTake => obtain ⟨y, -, -, rfl⟩ := h; exact List.forall_mem_singleton.2 trivial
  case showDec => obtain ⟨y, -, -, rfl⟩ := h; exact List.forall_mem_singleton.2 trivial
  case endsDec => obtain ⟨y, -, -, rfl⟩ := h; exact List.forall_mem_singleton.2 trivial
  case fallback => obtain ⟨y, -, -, rfl⟩ := h; exact List.forall_mem_singleton.2 trivial
  case digestHold => obtain ⟨y, -, _, -, -, rfl⟩ := h; exact List.forall_mem_singleton.2 trivial
  case kingSum => obtain ⟨y, -, _, -, -, rfl⟩ := h; exact List.forall_mem_cons.2 ⟨trivial, why_toAll (by simp)⟩
  case digestEcho => obtain ⟨y, -, _, -, -, rfl⟩ := h; exact List.forall_mem_cons.2 ⟨trivial, why_toAll (by simp)⟩
  case proofEcho => obtain ⟨y, -, _, -, _, -, -, rfl⟩ := h; exact List.forall_mem_cons.2 ⟨trivial, why_toAll (by simp)⟩
  case endsShow => obtain ⟨y, -, _, -, _, -, -, rfl⟩ := h; exact List.forall_mem_cons.2 ⟨trivial, why_toAll (by simp)⟩
  case part s st =>
    obtain ⟨y, -, pub, -, -, rfl⟩ := h
    refine List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_cons.2 ⟨rfl, ?_⟩, ?_⟩, ?_⟩
    · split <;> simp [Why]
    · intro z hz
      obtain ⟨k, -, rfl⟩ := List.mem_map.1 hz
      split <;> simp [Why]
    · split <;> simp [Why]
  case mulSend s st salts =>
    obtain ⟨y, -, pub, -, -, rfl⟩ := h
    refine List.forall_mem_cons.2 ⟨rfl, List.forall_mem_cons.2 ⟨trivial, ?_⟩⟩
    split
    · split <;> simp [Why]
    · exact List.forall_mem_append.2 ⟨why_toAll (by simp), why_toAll (by simp)⟩
  case proofHold s st run j =>
    obtain ⟨y, -, pf, hp, -, rfl⟩ := h
    refine List.forall_mem_singleton.2 ?_
    rintro rfl
    exact Opening.firstProof_mem hp
  case mulKing s st js m =>
    obtain ⟨y, -, pub, hp, zs, -, -, rfl⟩ := h
    refine List.forall_mem_append.2 ⟨List.forall_mem_cons.2 ⟨trivial, fun z hz => ?_⟩, why_toAll (by simp)⟩
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 hz
    exact ⟨pub, Opening.startedOn_mem (Basic.filter_some hp)⟩
  case check s st =>
    obtain ⟨y, hy, pub, hp, dg, hd, hv, rfl⟩ := h
    refine List.forall_mem_cons.2 ⟨trivial, fun z hz => ?_⟩
    rcases Opening.mem_toAll hz with rfl | ⟨l, rfl⟩
    · rintro _ _ ⟨⟩
      rw [Bool.not_eq_true'] at hv
      simp only [readsAct, hy, hp, hd, hv, Bool.false_eq_true, if_false]
      exact ⟨_, rfl, rfl⟩
    · trivial
  case take s st js =>
    obtain ⟨y, -, pub, -, dg, hd, zs, hz, -, rfl⟩ := h
    refine List.forall_mem_cons.2 ⟨hd, List.forall_mem_cons.2 ⟨trivial, fun z hz' => ?_⟩⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hz'
    obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hk
    obtain ⟨j, -, e⟩ := (Basic.mapM_some hz).2 n k hn
    obtain ⟨pf, e', rfl⟩ := Option.map_eq_some_iff.1 e
    exact checkOf_mem e'

theorem act_why {b : Local ℕ (V L)} (h : c.act .none au x b = some r) :
    ∀ y ∈ r.facts, Why c x (readsAct c x b) y := by
  intro y hy
  have hk := Basic.act_kinds h y hy
  cases b with
  | deal a => exact deal_why h y hy
  | arith a => exact calc_why (au := au) h y hy
  | out a =>
    by_cases h16 : Basic.factKind y = 16
    · cases y <;> simp only [Basic.factKind] at h16 <;> first | rfl | omega
    · refine why_of_kind fun e => ?_
      cases a <;> simp only [Basic.actKinds, Basic.outKinds, List.mem_cons, List.not_mem_nil, or_false] at hk e <;> omega
  | _ =>
    refine why_of_kind fun e => ?_
    simp only [Basic.actKinds, List.mem_cons, List.not_mem_nil, or_false] at hk e
    omega

theorem msg_why {q : ℕ} {m : Msg ℕ (V L)} : ∀ y ∈ c.take .none au x q m, Why c x (readsMsg c au x q m) y := by
  intro y hy
  cases m with
  | frame fr =>
    rcases Basic.takeFrame_kinds y hy with ⟨H, rfl⟩ | rfl
    · trivial
    · obtain ⟨s, j, a, l, b, pay⟩ := fr
      rintro st pf rfl
      have hne : c.takeFrame .none au x q ⟨s, j, a, l, b, .check st pf⟩ ≠ [] := List.ne_nil_of_mem hy
      simp only [readsMsg, hne, if_false]
      exact ⟨_, rfl, rfl⟩
  | give s j v =>
    simp only [Ctx.take, Ctx.takeGive] at hy
    split_ifs at hy
    · obtain rfl := List.mem_singleton.1 hy
      trivial
    · cases hy
  | obj => cases hy

theorem step_why (hs : c.step .none a σ = some σ') {y : Fact ℕ (V L)} (h : σ'.Had y) :
    σ.Had y ∨ ∃ x ∈ σ.procs, Why c x (readsOf c σ a) y := by
  obtain ⟨x', hx', hy⟩ := h
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hx'
  rcases Basic.mem_origin hs hn hy with ⟨x, hx, hy⟩ | ⟨x, fs, hx, hA, hy⟩
  · exact .inl ⟨x, List.mem_of_getElem? hx, hy⟩
  refine .inr ⟨x, List.mem_of_getElem? (Basic.running_some.1 hx).1, ?_⟩
  cases a with
  | approve p t =>
    obtain ⟨-, -, rfl⟩ := hA
    obtain rfl := List.mem_singleton.1 hy
    trivial
  | loc p b =>
    obtain ⟨rfl, r, hr, rfl⟩ := hA
    simpa only [readsOf, hx, Option.map_some, Option.getD_some] using act_why hr y hy
  | arrive p idx =>
    obtain ⟨rfl, m, hm, hp, rfl⟩ := hA
    simpa only [readsOf, hx, hm, hp, Option.bind_some, Option.map_some, Option.getD_some, if_true] using msg_why y hy
  | inject p q m =>
    obtain ⟨rfl, hq, rfl⟩ := hA
    have hq : c.cor q = true := hq
    simpa only [readsOf, hx, hq, Option.map_some, Option.getD_some, if_true] using msg_why y hy
  | _ => exact hA.elim

theorem ReadD.step {R : HdT L → Prop} (h : ReadD R σ) (hs : c.step .none a σ = some σ')
    (hR : ∀ d ∈ (readsOf c σ a).d5, R (d.hd c)) : ReadD R σ' := fun s i H key item hy => by
  rcases step_why hs hy with hy | ⟨x, -, d, hd, e⟩
  · exact h s i H key item hy
  · exact e ▸ hR d hd
theorem ReadG.step {R : Digest ℕ (V L) → Prop} (h : ReadG R σ) (hs : c.step .none a σ = some σ')
    (hR : ∀ dg ∈ (readsOf c σ a).dig, R dg) : ReadG R σ' := fun dg hy => by
  rcases step_why hs hy with hy | ⟨x, -, e⟩
  · exact h dg hy
  · exact hR dg e
theorem ReadK.step {R : PfT L → Prop} (h : ReadK R σ) (hs : c.step .none a σ = some σ')
    (hR : ∀ k ∈ (readsOf c σ a).k6, R (k.pf c)) : ReadK R σ' := fun s st j pf hy => by
  rcases hy with hy | hy | hy <;> rcases step_why hs hy with hy | ⟨x, hx, e⟩
  · exact h s st j pf (.inl hy)
  · obtain ⟨k, hk, e⟩ := e st pf rfl
    exact e ▸ hR k hk
  · exact h s st j pf (.inr (.inl hy))
  · exact h s st j pf (.inl ⟨x, hx, e rfl⟩)
  · exact h s st j pf (.inr (.inr hy))
  · exact h s st j pf (e.imp (fun e => ⟨x, hx, e⟩) fun e => .inl ⟨x, hx, e⟩)
theorem reads_used (hs : c.step .none a σ = some σ') {s st run pub} (h : σ'.Had (.used s st run pub))
    (hn : ¬ σ.Had (.used s st run pub)) : readsOf c σ a = ⟨none, none, none⟩ :=
  ((step_why hs h).resolve_left hn).elim fun _ e => e.2

def Names (c : Ctx Fq (V L) ℕ) (F : List (Fact ℕ (V L))) (rd : Reads L) : Prop :=
  (∀ d ∈ rd.d5, d.hd c ∈ F.flatMap hdsIn) ∧ (∀ dg ∈ rd.dig, dg ∈ F.flatMap digsIn) ∧ ∀ k ∈ rd.k6, k.pf c ∈ F.flatMap pfsIn
theorem names_empty {F} : Names c F .empty := ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h)⟩

theorem names_counted {s b i H} (h : Ctx.countedHere .none x s b i = some H) : Names c x.mem (.atHd s i H) := by
  refine ⟨?_, fun _ h => (by cases h), fun _ h => (by cases h)⟩
  rintro _ ⟨⟩
  obtain ⟨sts, hD, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (List.mem_of_find?_eq_some h)
  obtain ⟨z, hz, e⟩ := List.mem_filterMap.1 hy
  refine List.mem_flatMap.2 ⟨_, Opening.gateDeal_held hD, List.mem_flatMap.2 ⟨z, hz, List.mem_flatMap.2 ⟨i, ?_, ?_⟩⟩⟩
  · have : i - 1 < z.2.about.length := by
      by_contra hl
      simp [Stmt.on, List.getElem?_eq_none (Nat.le_of_not_lt hl)] at e
    exact List.mem_range.2 (by omega)
  · rw [e]
    exact List.mem_singleton.2 rfl

theorem names_act (b : Local ℕ (V L)) :
    Names c ((((c.act .none au x b).map (·.facts)).getD []) ++ x.mem) (readsAct c x b) := by
  have old : ∀ {rd F}, Names c x.mem rd → Names c (F ++ x.mem) rd := fun h => by
    simp only [Names, List.flatMap_append, List.mem_append]
    exact ⟨fun d hd => .inr (h.1 d hd), fun d hd => .inr (h.2.1 d hd), fun d hd => .inr (h.2.2 d hd)⟩
  have counted : ∀ s b i, Names c x.mem (((Ctx.countedHere .none x s b i).map (Reads.atHd s i)).getD .empty) :=
    fun s b i => by
      cases h : Ctx.countedHere .none x s b i with
      | none => exact names_empty
      | some H => exact names_counted h
  unfold readsAct
  split
  · next s b keys N =>
    split
    · next y prev hy hp =>
      split_ifs with hs
      · refine ⟨?_, fun _ h => (by cases h), fun _ h => (by cases h)⟩
        rintro _ ⟨⟩
        obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 hs
        have hd : ∀ d : Ctx Fq (V L) ℕ, d.asDealer .none = d := fun d => rfl
        rw [show c.act .none au x (.deal (.deal s b keys N)) = some r from hr]
        simp only [Ctx.actDeal, hd, hy, hp, Option.bind_some] at hr
        obtain rfl := (Basic.ite_some hr).2
        exact List.mem_flatMap.2 ⟨.good s y.1 (c.mkHeader s y.1 prev N keys y.2) [] [], by simp,
          List.mem_singleton.2 rfl⟩
      · exact names_empty
    · exact names_empty
  · split_ifs with ht
    · rcases ht with ⟨key, item, hf⟩ | ht
      · refine old ⟨?_, fun _ h => (by cases h), fun _ h => (by cases h)⟩
        rintro _ ⟨⟩
        exact List.mem_flatMap.2 ⟨_, (Opening.frame_mem hf).1, List.mem_singleton.2 rfl⟩
      · exact old (names_counted ht)
    · exact names_empty
  · exact old (counted _ _ _)
  · exact old (counted _ _ _)
  · exact old (counted _ _ _)
  · next s b i _ =>
    cases hf : x.firstHd s b i with
    | none => exact names_empty
    | some H =>
      refine old ⟨?_, fun _ h => (by cases h), fun _ h => (by cases h)⟩
      rintro _ ⟨⟩
      obtain ⟨y, hy, e⟩ := List.exists_of_findSome?_eq_some hf
      cases y <;> simp at e
      obtain ⟨⟨rfl, rfl, -⟩, rfl⟩ := e
      exact List.mem_flatMap.2 ⟨_, hy, List.mem_singleton.2 rfl⟩
  · next s st =>
    split
    · next y pub dg hy hp hd =>
      split_ifs with hv
      · exact names_empty
      refine ⟨fun _ h => (by cases h), ?_, ?_⟩
      · rintro _ ⟨⟩
        exact List.mem_flatMap.2 ⟨_, List.mem_append_right _ (Calc.heldDigest_mem hd).1, List.mem_singleton.2 rfl⟩
      · rintro _ ⟨⟩
        refine List.mem_flatMap.2 ⟨.proved s st 1 y.1 (c.checkOn .none s pub st y.1 dg (c.myPt x s)),
          List.mem_append_left _ ?_, List.mem_singleton.2 rfl⟩
        simp [Ctx.act, Ctx.actCalc, Ctx.actCheck, hy, hp, hd, hv]
    · exact names_empty
  · refine old ⟨fun _ h => (by cases h), fun dg hd => ?_, fun _ h => (by cases h)⟩
    exact List.mem_flatMap.2 ⟨_, (Calc.heldDigest_mem hd).1, List.mem_singleton.2 rfl⟩
  · split_ifs
    · split
      · next pub pf _ hf =>
        refine old ⟨fun _ h => (by cases h), fun dg hd => ?_, ?_⟩
        · exact List.mem_flatMap.2 ⟨_, Opening.heldProof_mem hf, Option.mem_toList.2 hd⟩
        · rintro _ ⟨⟩
          exact List.mem_flatMap.2 ⟨_, Opening.heldProof_mem hf, List.mem_singleton.2 rfl⟩
      · exact names_empty
    · exact names_empty
  · exact names_empty

theorem names_msg (q : ℕ) (m : Msg ℕ (V L)) : Names c (c.take .none au x q m ++ x.mem) (readsMsg c au x q m) := by
  unfold readsMsg
  split
  · next s j a l b st pf =>
    split_ifs with hn
    · exact names_empty
    obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ hn
    have hg : Fact.got s j (.check st pf) ∈ c.take .none au x q (.frame ⟨s, j, a, l, b, .check st pf⟩) ++ x.mem := by
      refine List.mem_append_left _ ?_
      rcases Basic.takeFrame_kinds y hy with ⟨H, rfl⟩ | rfl
      · simp only [Ctx.takeFrame, Pay.dealerHd] at hy
        split_ifs at hy <;> simp at hy
      · exact hy
    refine ⟨fun _ h => (by cases h), fun dg hd => List.mem_flatMap.2 ⟨_, hg, Option.mem_toList.2 hd⟩, ?_⟩
    rintro _ ⟨⟩
    exact List.mem_flatMap.2 ⟨_, hg, List.mem_singleton.2 rfl⟩
  · exact names_empty

theorem Names.state {x' : Proc ℕ (V L)} (h : Names c x'.mem rd) (hx : x' ∈ σ.procs) :
    (∀ d ∈ rd.d5, d.hd c ∈ namedD σ) ∧ (∀ dg ∈ rd.dig, dg ∈ namedG σ) ∧ ∀ k ∈ rd.k6, k.pf c ∈ namedK σ :=
  ⟨fun d hd => List.mem_flatMap.2 ⟨x', hx, h.1 d hd⟩, fun d hd => List.mem_flatMap.2 ⟨x', hx, h.2.1 d hd⟩,
    fun d hd => List.mem_flatMap.2 ⟨x', hx, h.2.2 d hd⟩⟩

theorem reads_after (c : Ctx Fq (V L) ℕ) (σ : State ℕ (V L)) (a : Act ℕ (V L)) :
    (∀ d ∈ (readsOf c σ a).d5, d.hd c ∈ namedD ((c.step .none a σ).getD σ)) ∧
    (∀ dg ∈ (readsOf c σ a).dig, dg ∈ namedG ((c.step .none a σ).getD σ)) ∧
    ∀ k ∈ (readsOf c σ a).k6, k.pf c ∈ namedK ((c.step .none a σ).getD σ) := by
  have emp : ∀ σ' : State ℕ (V L), (∀ d ∈ (Reads.empty : Reads L).d5, d.hd c ∈ namedD σ') ∧
      (∀ dg ∈ (Reads.empty : Reads L).dig, dg ∈ namedG σ') ∧ ∀ k ∈ (Reads.empty : Reads L).k6, k.pf c ∈ namedK σ' :=
    fun _ => ⟨fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h)⟩
  cases a with
  | loc pid b =>
    simp only [readsOf, Ctx.step]
    cases hx : σ.running pid with
    | none => exact emp _
    | some x =>
      have h := names_act (c := c) (au := c.auth σ) (x := x) b
      simp only [Option.map_some, Option.getD_some, Option.bind_some]
      cases hr : c.act .none (c.auth σ) x b with
      | none =>
        rw [hr] at h
        exact Names.state (x' := x) h (List.mem_of_getElem? (Basic.running_some.1 hx).1)
      | some r =>
        rw [hr] at h
        exact Names.state (x' := { x with mem := r.facts ++ x.mem }) h (List.mem_of_getElem? (Basic.add_self r hx))
  | arrive pid idx =>
    simp only [readsOf, Ctx.step]
    cases hx : σ.running pid with
    | none => exact emp _
    | some x =>
      cases σ.net[idx]? with
      | none => exact emp _
      | some y =>
        simp only [Option.map_some, Option.getD_some, Option.bind_some]
        split_ifs
        · exact Names.state (x' := { x with mem := _ ++ x.mem }) (names_msg _ _)
            (List.mem_of_getElem? (Basic.add_self _ hx))
        · exact emp _
  | inject pid q m =>
    simp only [readsOf, Ctx.step]
    cases hx : σ.running pid with
    | none => exact emp _
    | some x =>
      simp only [Option.map_some, Option.getD_some, Option.bind_some, Opening.flag_off, Bool.false_or]
      split_ifs
      · exact Names.state (x' := { x with mem := _ ++ x.mem }) (names_msg _ _)
          (List.mem_of_getElem? (Basic.add_self _ hx))
      · exact emp _
  | _ => exact emp _

theorem reads_named (c : Ctx Fq (V L) ℕ) (σ : State ℕ (V L)) (a : Act ℕ (V L)) :
    (∀ d ∈ (readsOf c σ a).d5, d.hd c ∈ namedD σ ∨ d.hd c ∈ namedD ((c.step .none a σ).getD σ)) ∧
    (∀ dg ∈ (readsOf c σ a).dig, dg ∈ namedG σ ∨ dg ∈ namedG ((c.step .none a σ).getD σ)) ∧
    ∀ k ∈ (readsOf c σ a).k6, k.pf c ∈ namedK σ ∨ k.pf c ∈ namedK ((c.step .none a σ).getD σ) :=
  have h := reads_after c σ a
  ⟨fun d hd => .inr (h.1 d hd), fun d hd => .inr (h.2.1 d hd), fun d hd => .inr (h.2.2 d hd)⟩
end Gyre.Async.Base.Luck
