import Gyre.Async.Statement.Acts.Attempts
/-! # What the arithmetic acts of boxes O, K, M, P and C add

This module defines what an arithmetic act adds to the state. These are the acts of the group `Calc`, which covers the
acts of box O (openings), box K (checks), box M (products after a fallback), box P (sumcheck proofs) and box C. Other
modules read the arithmetic acts through the definitions here.

An act of the group `Calc` needs a live member. It posts nothing and signs nothing. Each fact that it adds has the
following properties:

- The fact is of an arithmetic kind.
- The fact names the session of the act.
- Each fact that the act uses passed the gate of rule R8.
- Each frame that the act adds is either kept at the member's own position or made for another member.

The lemma `Calc.adds` states these facts.

An arithmetic frame holds no key, leaf or statement, and no echo of a decision.
The lemma `attempt_adds` states that the act of box C adds exactly one result. -/

set_option linter.unusedSectionVars false

namespace Gyre.Async

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]

def Pay.Arith : Pay P A → Prop
  | .toKing .. | .fromKing .. | .shown .. | .part .. | .sums .. | .digest _ | .check .. | .mulVec .. | .proof ..
  | .proofEcho .. | .ends .. => True
  | _ => False

def Fact.Arith : Fact P A → Prop
  | .used .. | .king .. | .opened .. | .digestEchoed _ | .digestHeld _ | .fellBack _ | .proved .. | .proofEchoed ..
  | .proofHeld .. | .endsOn .. | .ends .. | .tookSums _ | .tookCheck .. | .took .. => True
  | .made _ _ pay | .got _ _ pay => pay.Arith
  | _ => False

def Fact.OfSid (s : Sid P A) : Fact P A → Prop
  | .used s' .. | .king s' .. | .opened s' .. | .fellBack s' | .proved s' .. | .proofEchoed s' .. | .proofHeld s' ..
  | .endsOn s' .. | .ends s' .. | .tookCheck s' .. | .took s' .. | .made s' .. | .got s' .. => s' = s
  | .digestEchoed dg | .digestHeld dg | .tookSums dg => dg.sid = s
  | _ => False

namespace Calc

/-- The session of an arithmetic act. Every constructor of `Calc` carries its session as its first argument, and `sid`
returns that argument. -/
def sid : Calc P A → Sid P A
  | .toKings s _ | .king s .. | .opened s .. | .showPts s _ | .showDec s .. | .part s _ | .kingSum s _
  | .digestEcho s _ | .digestHold s _ | .check s _ | .take s .. | .fallback s | .mulSend s .. | .proofEcho s ..
  | .proofHold s .. | .endsShow s .. | .endsDec s .. | .mulKing s .. | .mulTake s .. => s

structure Adds (c : Ctx K A P) (F : Faults) (x : Proc P A) (s : Sid P A) (j : ℕ) (r : Res P A) : Prop where
  posts : r.posts = []
  sigs : r.sigs = []
  arith : ∀ z ∈ r.facts, z.Arith
  sid : ∀ z ∈ r.facts, z.OfSid s
  used : ∀ {s' st run pub}, .used s' st run pub ∈ r.facts → s' = s ∧ c.gate F x s st run = some pub
  got : ∀ {s' l pay}, .got s' l pay ∈ r.facts → s' = s ∧ l = j
  made : ∀ {s' l pay}, .made s' l pay ∈ r.facts → s' = s ∧ l ∈ s.members ∧ l ≠ j

variable {c : Ctx K A P} {F : Faults} {x : Proc P A} {s : Sid P A} {j : ℕ}

def May (c : Ctx K A P) (F : Faults) (x : Proc P A) (s : Sid P A) (j : ℕ) : Fact P A → Prop
  | .used s' st run pub => s' = s ∧ c.gate F x s st run = some pub
  | .got s' l pay => pay.Arith ∧ s' = s ∧ l = j
  | .made s' l pay => pay.Arith ∧ s' = s ∧ l ∈ s.members ∧ l ≠ j
  | z => z.Arith ∧ z.OfSid s

theorem adds_of_may {fs : List (Fact P A)} (h : ∀ z ∈ fs, May c F x s j z) : Adds c F x s j { facts := fs } where
  posts := rfl
  sigs := rfl
  arith z hz := by
    have hm := h z hz
    cases z <;> first | exact hm | exact hm.1 | trivial
  sid z hz := by
    have hm := h z hz
    cases z <;> first | exact hm.1 | exact hm.2.1 | exact hm.2
  used hz := h _ hz
  got hz := (h _ hz).2
  made hz := (h _ hz).2

theorem may_toAll {pay : ℕ → Pay P A} (hp : ∀ l, (pay l).Arith) : ∀ z ∈ toAll s j pay, May c F x s j z := by
  intro z hz
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hz
  split
  · exact ⟨hp _, rfl, rfl⟩
  · exact ⟨hp _, rfl, hl, ‹_›⟩

theorem dealer_member {pub : Pub P A} {k : ℕ} (h : k ∈ Ctx.dealersOn F s pub) : k ∈ s.members := by
  obtain ⟨d, hd, rfl⟩ := List.mem_map.1 h
  obtain ⟨i, hi, e⟩ := List.mem_filterMap.1 hd
  obtain ⟨H, -, rfl⟩ := Option.map_eq_some_iff.1 e
  exact hi

theorem echoedDigest_mem {st : Step} {dg : Digest P A} (h : x.echoedDigest s st = some dg) :
    .digestEchoed dg ∈ x.mem ∧ dg.sid = s ∧ dg.st = st := by
  obtain ⟨y, hy, e⟩ := List.exists_of_findSome?_eq_some h
  cases y <;> simp at e
  obtain ⟨e1, rfl⟩ := e
  exact ⟨hy, e1⟩

theorem heldDigest_mem {st : Step} {dg : Digest P A} (h : x.heldDigest s st = some dg) :
    .digestHeld dg ∈ x.mem ∧ dg.sid = s ∧ dg.st = st := by
  obtain ⟨y, hy, e⟩ := List.exists_of_findSome?_eq_some h
  cases y <;> simp at e
  obtain ⟨e1, rfl⟩ := e
  exact ⟨hy, e1⟩

theorem adds {au : P → Signed P A → Bool} {a : Calc P A} {r : Res P A} (h : c.actCalc F au x a = some r) :
    ∃ y, c.live x a.sid = some y ∧ Adds c F x a.sid y.1 r := by
  have one : ∀ {z : Fact P A} {j : ℕ} {s : Sid P A}, May c F x s j z → Adds c F x s j { facts := [z] } :=
    fun hz => adds_of_may (List.forall_mem_singleton.2 hz)
  have all : ∀ {z : Fact P A} {j : ℕ} {s : Sid P A} {pay : ℕ → Pay P A}, May c F x s j z → (∀ l, (pay l).Arith) →
      Adds c F x s j { facts := z :: toAll s j pay } :=
    fun hz hp => adds_of_may (List.forall_mem_cons.2 ⟨hz, may_toAll hp⟩)
  cases a
  all_goals simp only [Ctx.actCalc, Ctx.actToKings, Ctx.actKing, Ctx.actOpened, Ctx.actShowPts, Ctx.actShowDec,
    Ctx.actPart, Ctx.actKingSum, Ctx.actDigestEcho, Ctx.actDigestHold, Ctx.actCheck, Ctx.actTake, Ctx.actFallback,
    Ctx.actMulSend, Ctx.actProofEcho, Ctx.actProofHold, Ctx.actEndsShow, Ctx.actEndsDec, Ctx.actMulKing,
    Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
  case toKings s st =>
    obtain ⟨y, hy, pub, hp, -, rfl⟩ := h
    refine ⟨y, hy, adds_of_may (List.forall_mem_cons.2 ⟨⟨rfl, hp⟩, ?_⟩)⟩
    split
    · exact List.forall_mem_singleton.2 ⟨trivial, rfl⟩
    · exact may_toAll fun _ => trivial
  case showPts s st =>
    obtain ⟨y, hy, pub, hp, -, rfl⟩ := h
    refine ⟨y, hy, adds_of_may (List.forall_mem_cons.2 ⟨⟨rfl, hp⟩, ?_⟩)⟩
    split
    · exact List.forall_mem_singleton.2 ⟨trivial, rfl⟩
    · exact may_toAll fun _ => trivial
  case king s st js m =>
    obtain ⟨y, hy, -, rfl⟩ := h
    exact ⟨y, hy, all ⟨trivial, rfl⟩ fun _ => trivial⟩
  case part s st =>
    obtain ⟨y, hy, pub, hp, -, rfl⟩ := h
    refine ⟨y, hy, adds_of_may (List.forall_mem_append.2 ⟨List.forall_mem_append.2 ⟨List.forall_mem_cons.2
      ⟨⟨rfl, hp⟩, ?_⟩, ?_⟩, ?_⟩)⟩
    · split
      · exact List.forall_mem_singleton.2 ⟨trivial, rfl⟩
      · simp
    · intro z hz
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hz
      split
      · exact ⟨trivial, rfl, rfl⟩
      · exact ⟨trivial, rfl, dealer_member (List.mem_of_mem_take
          (List.mem_of_mem_filter (List.mem_of_mem_filter hk))), ‹_›⟩
    · split
      · simp
      · exact List.forall_mem_singleton.2 ⟨trivial, rfl⟩
  case kingSum s st =>
    obtain ⟨y, hy, pub, -, -, rfl⟩ := h
    exact ⟨y, hy, all ⟨trivial, rfl⟩ fun _ => trivial⟩
  case digestEcho s st =>
    obtain ⟨y, hy, pub, -, -, rfl⟩ := h
    exact ⟨y, hy, all ⟨trivial, rfl⟩ fun _ => trivial⟩
  case digestHold s st =>
    obtain ⟨y, hy, dg, hd, -, rfl⟩ := h
    exact ⟨y, hy, one ⟨trivial, (echoedDigest_mem hd).2.1⟩⟩
  case check s st =>
    obtain ⟨y, hy, pub, -, dg, -, -, rfl⟩ := h
    exact ⟨y, hy, all ⟨trivial, rfl⟩ fun _ => trivial⟩
  case take s st js =>
    obtain ⟨y, hy, pub, -, dg, hd, zs, -, -, rfl⟩ := h
    have hs : dg.sid = s := by
      split at hd
      · exact (echoedDigest_mem hd).2.1
      · exact (heldDigest_mem hd).2.1
    refine ⟨y, hy, adds_of_may (List.forall_mem_cons.2 ⟨⟨trivial, hs⟩, List.forall_mem_cons.2
      ⟨⟨trivial, rfl⟩, fun z hz => ?_⟩⟩)⟩
    obtain ⟨w, -, rfl⟩ := List.mem_map.1 hz
    exact ⟨trivial, rfl⟩
  case mulSend s st salts =>
    obtain ⟨y, hy, pub, hp, -, rfl⟩ := h
    refine ⟨y, hy, adds_of_may (List.forall_mem_cons.2 ⟨⟨rfl, hp⟩, List.forall_mem_cons.2 ⟨⟨trivial, rfl⟩, ?_⟩⟩)⟩
    split
    · split
      · exact List.forall_mem_singleton.2 ⟨trivial, rfl⟩
      · simp
    · exact List.forall_mem_append.2 ⟨may_toAll fun _ => trivial, may_toAll fun _ => trivial⟩
  case proofEcho s st run j =>
    obtain ⟨y, hy, pub, -, pf, -, -, rfl⟩ := h
    exact ⟨y, hy, all ⟨trivial, rfl⟩ fun _ => trivial⟩
  case proofHold s st run j =>
    obtain ⟨y, hy, pf, -, -, rfl⟩ := h
    exact ⟨y, hy, one ⟨trivial, rfl⟩⟩
  case endsShow s st run j =>
    obtain ⟨y, hy, pub, -, pf, -, -, rfl⟩ := h
    exact ⟨y, hy, all ⟨trivial, rfl⟩ fun _ => trivial⟩
  case mulKing s st js m =>
    obtain ⟨y, hy, pub, -, zs, -, -, rfl⟩ := h
    refine ⟨y, hy, adds_of_may (List.forall_mem_append.2 ⟨List.forall_mem_cons.2 ⟨⟨trivial, rfl⟩, fun z hz => ?_⟩,
      may_toAll fun _ => trivial⟩)⟩
    obtain ⟨w, -, rfl⟩ := List.mem_map.1 hz
    exact ⟨trivial, rfl⟩
  all_goals
    obtain ⟨y, hy, -, rfl⟩ := h
    exact ⟨y, hy, one ⟨trivial, rfl⟩⟩

theorem attempt_adds {au : P → Signed P A → Bool} {a : AttemptAct P A} {r : Res P A} (h : c.actAttempt F au x a = some r) :
    ∃ s b y j sg, a = .result s b ∧ c.live x s = some y ∧ c.outcome F x s b = some (j, some sg) ∧
      r = { facts := [.result s j sg] } := by
  cases a with
  | result s b =>
    simp only [Ctx.actAttempt, Ctx.actResult, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨y, hy, z, hz, sg, hsg, rfl⟩ := h
    exact ⟨s, b, y, z.1, sg, rfl, hy, by rw [hz, ← hsg], rfl⟩

end Calc

end Gyre.Async
