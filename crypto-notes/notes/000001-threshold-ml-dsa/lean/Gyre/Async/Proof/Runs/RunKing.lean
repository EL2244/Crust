import Gyre.Async.Proof.Model.OpeningKings
import Gyre.Async.Proof.Runs.RunOpen

set_option linter.unusedSectionVars false

noncomputable section
namespace Gyre.Async
namespace JoinRun
open Gyre.Async.Opening

variable {K A : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A]
variable {c : Ctx K A ℕ} {s : Sid ℕ A} {D : Stmts ℕ A}

abbrev ds4 : List ℕ := [1, 2, 3, 4]

def partRes (c : Ctx K A ℕ) (s : Sid ℕ A) (pub : Pub ℕ A) (st : Step) (j : ℕ) (kf : ℕ → ℕ → A) : Res ℕ A :=
  let xs := trueVals c s pub st j
  { facts := .used s st 1 pub :: ((kings ds4 xs.length).filter fun k => decide (j ∈ groupIn Faults.none s.f ds4 k)).map
      fun k => if k = j then .got s j (.part st (c.partVals Faults.none s st ds4 k j xs kf))
        else .made s k (.part st (c.partVals Faults.none s st ds4 k j xs kf)) }

theorem act_part {j : ℕ} {y : Proc ℕ A} {pub : Pub ℕ A} {st : Step} {kf : ℕ → ℕ → A} (hc : CalmAt c s D j y)
    (hf : Fresh y s st) (hg : c.gate Faults.none y s st 1 = some pub) (hp : pub.deals = [D])
    (hm : c.modeOn Faults.none s pub st = .mul) (hne : trueVals c s pub st 0 ≠ [])
    (hds : Ctx.dealersOn Faults.none s pub = ds4) (hfb : y.has (.fellBack s) = false)
    (hkeys : ∀ k ∈ kings ds4 (trueVals c s pub st j).length, j ∈ groupIn Faults.none s.f ds4 k →
      ∀ pr ∈ padPairs Faults.none s.f ds4 k j, Ctx.keyHere Faults.none y s pub j pr = some (kf pr.1 pr.2))
    (au : ℕ → Signed ℕ A → Bool) :
    c.act Faults.none au y (.arith (.part s st)) = some (partRes c s pub st j kf) := by
  obtain ⟨sh, hl⟩ := hc.live
  have hv : c.stepVals Faults.none s pub st (c.myPt y s) = trueVals c s pub st j :=
    stepVals_congr (hc.agree hp) st
  have hne' : trueVals c s pub st j ≠ [] := by
    intro e
    apply hne
    have := stepVals_length c Faults.none s pub st (c.truePt s j) (c.truePt s 0)
    simp only [trueVals] at e ⊢
    rw [e, List.length_nil] at this
    exact List.eq_nil_of_length_eq_zero this.symm
  have hall : ((kings ds4 (trueVals c s pub st j).length).filter fun k =>
      decide (j ∈ groupIn Faults.none s.f ds4 k)).all (Ctx.hasKeys Faults.none y s pub j) = true := by
    simp only [List.all_eq_true, List.mem_filter, decide_eq_true_eq, Ctx.hasKeys, hds]
    rintro k ⟨hk, hkj⟩
    intro pr hpr
    rw [hkeys k hk hkj pr hpr]; rfl
  have hfilt : ((kings ds4 (trueVals c s pub st j).length).filter fun k =>
      decide (j ∈ groupIn Faults.none s.f ds4 k)).filter (fun k => Faults.none .partLackingKey ||
        Ctx.hasKeys Faults.none y s pub j k) =
      (kings ds4 (trueVals c s pub st j).length).filter fun k => decide (j ∈ groupIn Faults.none s.f ds4 k) := by
    refine List.filter_eq_self.2 fun k hk => ?_
    simp only [Faults.none, Bool.false_or]
    exact List.all_eq_true.1 hall k hk
  have hpv : ∀ k ∈ (kings ds4 (trueVals c s pub st j).length).filter (fun k =>
      decide (j ∈ groupIn Faults.none s.f ds4 k)),
      c.partVals Faults.none s st ds4 k j (trueVals c s pub st j)
        (fun i l => (Ctx.keyHere Faults.none y s pub j (i, l)).getD 0) =
      c.partVals Faults.none s st ds4 k j (trueVals c s pub st j) kf := by
    intro k hk
    obtain ⟨hk1, hk2⟩ := List.mem_filter.1 hk
    refine partVals_congr fun pr hpr => ?_
    rw [hkeys k hk1 (of_decide_eq_true hk2) pr hpr]; rfl
  have hcond : (decide (c.modeOn Faults.none s pub st = .mul) && !y.usedStep s st 1 &&
      (decide (trueVals c s pub st j = []) || !y.has (.fellBack s))) = true := by
    simp [hm, hf.usedStep, hfb]
  simp only [Ctx.act, Ctx.actCalc, Ctx.actPart, hl, Option.bind_some, hg, hv, hds, hcond, if_true]
  simp only [Faults.none, Bool.false_or] at hfilt
  simp only [hne', if_false, List.nil_append, hfilt, hall, if_true, List.append_nil, Faults.none, Bool.false_or,
    partRes, Option.some.injEq]
  simp only [List.singleton_append]
  refine congrArg (fun l => ({ facts := Fact.used s st 1 pub :: l } : Res ℕ A)) (List.map_congr_left fun k hk => ?_)
  rw [hpv k hk]

theorem group4 {k : ℕ} (hk : k ∈ ds4) (f : ℕ) (hf : f = 1) :
    (groupIn Faults.none f ds4 k).Nodup ∧ (∀ l ∈ groupIn Faults.none f ds4 k, 1 ≤ l ∧ l ≤ 4) ∧
      (groupIn Faults.none f ds4 k).length = 2 * f + 1 ∧ k ∈ groupIn Faults.none f ds4 k := by
  subst hf
  simp only [ds4, List.mem_cons, List.mem_nil_iff, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl <;> decide

def kingSumRes (c : Ctx K A ℕ) (s : Sid ℕ A) (pub : Pub ℕ A) (st : Step) (k : ℕ) : Res ℕ A :=
  { facts := .king s st 1 :: toAll s k fun _ => .sums st ((kingVals ds4 (trueVals c s pub st 0).length k).map
      fun v => (trueVals c s pub st 0).getD v 0) }

theorem trueVals_length (c : Ctx K A ℕ) (s : Sid ℕ A) (pub : Pub ℕ A) (st : Step) (j : ℕ) :
    (trueVals c s pub st j).length = (trueVals c s pub st 0).length :=
  stepVals_length c Faults.none s pub st _ _

theorem trueVals_isPoly (c : Ctx K A ℕ) (s : Sid ℕ A) (pub : Pub ℕ A) (st : Step) (v : ℕ) :
    IsPoly K (2 * s.f) (fun h => (trueVals c s pub st h).getD v 0) := by
  have := polyList_getD (stepVals_polyList_two c Faults.none s pub st fun i H v => truePt_isPoly c s i H v) v
  rwa [show s.f + s.f = 2 * s.f by omega] at this

theorem act_kingSum {k : ℕ} {y : Proc ℕ A} {pub : Pub ℕ A} {st : Step} {kf : ℕ → ℕ → ℕ → A} (h4 : Four s)
    (hN : 4 ≤ c.I.N) (hlive : ∃ sh, c.live y s = some (k, sh))
    (hagree : Agree c Faults.none s pub (c.myPt y s) (c.truePt s k)) (hstart : y.startedOn s st 1 = some pub)
    (hm : c.modeOn Faults.none s pub st = .mul) (hL : trueVals c s pub st 0 ≠ [])
    (hds : Ctx.dealersOn Faults.none s pub = ds4) (hk : k ∈ kings ds4 (trueVals c s pub st 0).length)
    (hking : y.has (.king s st 1) = false)
    (hvec : ∀ h ∈ groupIn Faults.none s.f ds4 k, y.vecOf s h (19, some st, 1, 0) =
      some (c.partVals Faults.none s st ds4 k h (trueVals c s pub st h) (kf h)))
    (hkey : ∀ a ∈ groupIn Faults.none s.f ds4 k, ∀ b ∈ groupIn Faults.none s.f ds4 k,
      kf a (min a b) (max a b) = kf b (min a b) (max a b)) (au : ℕ → Signed ℕ A → Bool) :
    c.act Faults.none au y (.arith (.kingSum s st)) = some (kingSumRes c s pub st k) := by
  obtain ⟨sh, hl⟩ := hlive
  have hf1 : s.f = 1 := h4.2.1
  have hk4 : k ∈ ds4 := List.mem_of_mem_take hk
  obtain ⟨hgn, hg4, hglen, -⟩ := group4 hk4 s.f hf1
  have hlen : c.listLen Faults.none y s pub st = (trueVals c s pub st 0).length := by
    simp only [Ctx.listLen, stepVals_congr hagree st]; exact trueVals_length c s pub st k
  have hL0 : (trueVals c s pub st 0).length ≠ 0 := fun e => hL (List.eq_nil_of_length_eq_zero e)
  have hmul : c.mulOn Faults.none y s st 1 = some pub := by
    simp [Ctx.mulOn, Faults.none, hstart, hm, hlen, hL0]
  have hlenp : ∀ h, (c.partVals Faults.none s st ds4 k h (trueVals c s pub st h) (kf h)).length =
      (kingVals ds4 (trueVals c s pub st 0).length k).length := by
    intro h; simp [Ctx.partVals, trueVals_length]
  have hvecs : Ctx.hasVecs y s (19, some st, 1, 0) (groupIn Faults.none s.f ds4 k)
      (fun _ => (kingVals ds4 (trueVals c s pub st 0).length k).length) = true := by
    simp only [Ctx.hasVecs, List.all_eq_true]
    intro h hh
    rw [hvec h hh]
    simp [hlenp]
  have hsum := sumParts_true c s st ds4 k (trueVals c s pub st 0).length (fun h => trueVals c s pub st h) kf
    (fun v h => (trueVals c s pub st h).getD v 0) hgn (fun l hl => by have := hg4 l hl; omega) hglen
    (fun h _ => ⟨trueVals_length c s pub st h, fun v _ => rfl⟩) (fun v _ => trueVals_isPoly c s pub st v) hkey
  have hsum' : sumParts (groupIn Faults.none s.f ds4 k) (kingVals ds4 (trueVals c s pub st 0).length k).length
      (fun h => (y.vecOf s h (19, some st, 1, 0)).getD []) =
      (kingVals ds4 (trueVals c s pub st 0).length k).map fun v => (trueVals c s pub st 0).getD v 0 := by
    rw [← hsum]
    unfold sumParts
    refine List.map_congr_left fun i _ => congrArg List.sum (List.map_congr_left fun h hh => ?_)
    show ((y.vecOf s h (19, some st, 1, 0)).getD []).getD i 0 = _
    rw [hvec h hh]; rfl
  simp only [Ctx.act, Ctx.actCalc, Ctx.actKingSum, hl, Option.bind_some, hmul, hds, hlen, hk, hking, hvecs,
    Faults.none, Bool.false_or, decide_true, Bool.not_false, Bool.true_and, if_true, hsum']
  rfl

def trueDigest (c : Ctx K A ℕ) (s : Sid ℕ A) (D : Stmts ℕ A) (pub : Pub ℕ A) (st : Step) : Digest ℕ A :=
  ⟨s, D, st, trueVals c s pub st 0⟩

def digestRes (c : Ctx K A ℕ) (s : Sid ℕ A) (D : Stmts ℕ A) (pub : Pub ℕ A) (st : Step) (j : ℕ) : Res ℕ A :=
  { facts := .digestEchoed (trueDigest c s D pub st) :: toAll s j fun _ => .digest (trueDigest c s D pub st) }

theorem kingOf_mem {L v : ℕ} (hv : v < L) : kingOf ds4 v ∈ kings ds4 L := by
  simp only [kingOf, kings]
  have h4 : v % 4 < 4 := Nat.mod_lt _ (by decide)
  have : v % 4 < L := lt_of_le_of_lt (Nat.mod_le _ _) hv
  rw [List.getD_eq_getElem _ _ (by simpa using h4)]
  exact List.mem_iff_getElem.2 ⟨v % 4, by simp; omega, by simp⟩

theorem act_digestEcho {j : ℕ} {y : Proc ℕ A} {pub : Pub ℕ A} {st : Step} (hlive : ∃ sh, c.live y s = some (j, sh))
    (hagree : Agree c Faults.none s pub (c.myPt y s) (c.truePt s j)) (hstart : y.startedOn s st 1 = some pub)
    (hp : pub.deals = [D]) (hm : c.modeOn Faults.none s pub st = .mul) (hL : trueVals c s pub st 0 ≠ [])
    (hds : Ctx.dealersOn Faults.none s pub = ds4) (hecho : y.echoedDigest s st = none)
    (hvec : ∀ k ∈ kings ds4 (trueVals c s pub st 0).length, y.vecOf s k (20, some st, 1, 0) =
      some ((kingVals ds4 (trueVals c s pub st 0).length k).map fun v => (trueVals c s pub st 0).getD v 0))
    (au : ℕ → Signed ℕ A → Bool) :
    c.act Faults.none au y (.arith (.digestEcho s st)) = some (digestRes c s D pub st j) := by
  obtain ⟨sh, hl⟩ := hlive
  have hlen : c.listLen Faults.none y s pub st = (trueVals c s pub st 0).length := by
    simp only [Ctx.listLen, stepVals_congr hagree st]; exact trueVals_length c s pub st j
  have hL0 : (trueVals c s pub st 0).length ≠ 0 := fun e => hL (List.eq_nil_of_length_eq_zero e)
  have hmul : c.mulOn Faults.none y s st 1 = some pub := by
    simp [Ctx.mulOn, Faults.none, hstart, hm, hlen, hL0]
  have hvecs : Ctx.hasVecs y s (20, some st, 1, 0) (kings ds4 (trueVals c s pub st 0).length)
      (fun k => (kingVals ds4 (trueVals c s pub st 0).length k).length) = true := by
    simp only [Ctx.hasVecs, List.all_eq_true]
    intro k hk
    rw [hvec k hk]
    simp
  have hjoin : joinSums ds4 (trueVals c s pub st 0).length (fun k => (y.vecOf s k (20, some st, 1, 0)).getD []) =
      trueVals c s pub st 0 := by
    have e1 : joinSums ds4 (trueVals c s pub st 0).length (fun k => (y.vecOf s k (20, some st, 1, 0)).getD []) =
        joinSums ds4 (trueVals c s pub st 0).length
          (fun k => (kingVals ds4 (trueVals c s pub st 0).length k).map fun v => (trueVals c s pub st 0).getD v 0) := by
      unfold joinSums
      refine List.map_congr_left fun v hv => ?_
      show ((y.vecOf s (kingOf ds4 v) (20, some st, 1, 0)).getD []).getD (v / ds4.length) 0 = _
      rw [hvec _ (kingOf_mem (List.mem_range.1 hv))]; rfl
    rw [e1, joinSums_true ds4 (by decide) (by decide)]
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
  have hdeal : pub.deal = D := by simp [Pub.deal, hp]
  simp only [Ctx.act, Ctx.actCalc, Ctx.actDigestEcho, hl, Option.bind_some, hmul, hds, hlen, hecho, hvecs, hjoin,
    hdeal, Option.isNone_none, Bool.true_and, if_true]
  rfl

theorem act_digestHold {j : ℕ} {y : Proc ℕ A} {pub : Pub ℕ A} {st : Step} (h4 : Four s) (ht : s.t ≤ 4)
    (hlive : ∃ sh, c.live y s = some (j, sh)) (hecho : y.echoedDigest s st = some (trueDigest c s D pub st))
    (hheld : y.heldDigest s st = none)
    (hgot : ∀ h ∈ positions4, Fact.got s h (.digest (trueDigest c s D pub st)) ∈ y.mem) (au : ℕ → Signed ℕ A → Bool) :
    c.act Faults.none au y (.arith (.digestHold s st)) = some { facts := [.digestHeld (trueDigest c s D pub st)] } := by
  obtain ⟨sh, hl⟩ := hlive
  have hcount : (s.members.filter fun h => y.has (.got s h (.digest (trueDigest c s D pub st)))).length = 4 := by
    rw [h4.2.2, List.filter_eq_self.2 fun h hh => by simpa [Proc.has] using hgot h hh]
    rfl
  simp only [Ctx.act, Ctx.actCalc, Ctx.actDigestHold, hl, Option.bind_some, hecho, hheld, Faults.none,
    Bool.false_eq_true, ↓reduceIte, hcount, Option.isNone_none, Bool.true_and]
  rw [if_pos (by simpa using ht)]

def checkRes (c : Ctx K A ℕ) (s : Sid ℕ A) (D : Stmts ℕ A) (pub : Pub ℕ A) (st : Step) (j : ℕ) : Res ℕ A :=
  { facts := .proved s st 1 j (c.checkOn Faults.none s pub st j (trueDigest c s D pub st) (c.truePt s j)) ::
      toAll s j fun _ => .check st (c.checkOn Faults.none s pub st j (trueDigest c s D pub st) (c.truePt s j)) }

theorem act_check {j : ℕ} {y : Proc ℕ A} {pub : Pub ℕ A} {st : Step} (hlive : ∃ sh, c.live y s = some (j, sh))
    (hagree : Agree c Faults.none s pub (c.myPt y s) (c.truePt s j)) (hstart : y.startedOn s st 1 = some pub)
    (hm : c.modeOn Faults.none s pub st = .mul) (hL : trueVals c s pub st 0 ≠ [])
    (hheld : y.heldDigest s st = some (trueDigest c s D pub st)) (hproved : y.provedIn s st 1 = false)
    (au : ℕ → Signed ℕ A → Bool) :
    c.act Faults.none au y (.arith (.check s st)) = some (checkRes c s D pub st j) := by
  obtain ⟨sh, hl⟩ := hlive
  have hlen : c.listLen Faults.none y s pub st = (trueVals c s pub st 0).length := by
    simp only [Ctx.listLen, stepVals_congr hagree st]; exact trueVals_length c s pub st j
  have hL0 : (trueVals c s pub st 0).length ≠ 0 := fun e => hL (List.eq_nil_of_length_eq_zero e)
  have hmul : c.mulOn Faults.none y s st 1 = some pub := by
    simp [Ctx.mulOn, Faults.none, hstart, hm, hlen, hL0]
  simp only [Ctx.act, Ctx.actCalc, Ctx.actCheck, hl, Option.bind_some, hmul, hheld, Faults.none, Bool.false_or,
    if_false, hproved, Bool.not_false, if_true, checkOn_congr hagree st j]
  rfl

def takeRes (c : Ctx K A ℕ) (s : Sid ℕ A) (D : Stmts ℕ A) (pub : Pub ℕ A) (st : Step) : Res ℕ A :=
  { facts := .tookSums (trueDigest c s D pub st) :: .opened s st (padded s.f (trueVals c s pub st 0)) ::
      positions4.map fun j => .tookCheck s st j (c.checkOn Faults.none s pub st j (trueDigest c s D pub st) (c.truePt s j)) }

theorem act_take {j : ℕ} {y : Proc ℕ A} {pub : Pub ℕ A} {st : Step} (h4 : Four s) (hN : 4 ≤ c.I.N)
    (hlive : ∃ sh, c.live y s = some (j, sh))
    (hagree : Agree c Faults.none s pub (c.myPt y s) (c.truePt s j)) (hstart : y.startedOn s st 1 = some pub)
    (hm : c.modeOn Faults.none s pub st = .mul) (hL : trueVals c s pub st 0 ≠ [])
    (hproved : (c.shapeOn Faults.none s pub).proved = false)
    (hheld : y.heldDigest s st = some (trueDigest c s D pub st)) (hopen : y.openedAt s st = none)
    (hchk : ∀ k ∈ positions4, y.firstProof s st 1 k =
      some (c.checkOn Faults.none s pub st k (trueDigest c s D pub st) (c.truePt s k)))
    (au : ℕ → Signed ℕ A → Bool) :
    c.act Faults.none au y (.arith (.take s st positions4)) = some (takeRes c s D pub st) := by
  obtain ⟨sh, hl⟩ := hlive
  obtain ⟨hn, hf, hmem⟩ := h4
  have hlen : c.listLen Faults.none y s pub st = (trueVals c s pub st 0).length := by
    simp only [Ctx.listLen, stepVals_congr hagree st]; exact trueVals_length c s pub st j
  have hL0 : (trueVals c s pub st 0).length ≠ 0 := fun e => hL (List.eq_nil_of_length_eq_zero e)
  have hmul : c.mulOn Faults.none y s st 1 = some pub := by
    simp [Ctx.mulOn, Faults.none, hstart, hm, hlen, hL0]
  set dg := trueDigest c s D pub st with hdg
  set U := fun k => c.chkOn Faults.none s pub st k dg (c.truePt s k) with hU
  have hof : ∀ k ∈ positions4, Ctx.checkOf Faults.none y s st false dg k =
      some (c.checkOn Faults.none s pub st k dg (c.truePt s k)) := by
    intro k hk
    simp [Ctx.checkOf, hchk k hk, Faults.none, Ctx.checkOn, Ctx.mkCheck]
  have hzs : (positions4.mapM fun k => (Ctx.checkOf Faults.none y s st false dg k).map fun pf => (k, pf)) =
      some (positions4.map fun k => (k, c.checkOn Faults.none s pub st k dg (c.truePt s k))) := by
    simp [positions4, hof 1 (by simp), hof 2 (by simp), hof 3 (by simp), hof 4 (by simp)]
  have hP : PolyList K (2 * s.f) (fun k => [U k]) := by
    have := Opening.chk_isPoly c Faults.none s pub st dg
    rw [show s.f + s.f = 2 * s.f by omega] at this
    exact ⟨[U], by simpa using this, fun k => rfl⟩
  have hvec : ∀ k ∈ positions4, (((positions4.map fun k => (k, c.checkOn Faults.none s pub st k dg (c.truePt s k))).lookup k).map
      (·.ts)).getD [] = [U k] := by
    intro k hk
    simp only [positions4, List.mem_cons, List.mem_nil_iff, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> simp [List.lookup, Ctx.checkOn, Ctx.mkCheck, hU]
  have hd := decode_polyList c hP (js := positions4) (by decide) (by intro l hl; simp at hl; omega)
    (by rw [hf]; decide) hvec
  have hz : c.chkOn Faults.none s pub st 0 dg (c.truePt s 0) = weighted (c.digestW dg) dg.sums := Opening.chk_zero c _ _ _ _ _ _
  have hposn : positionSet s.n positions4 = true := by rw [hn]; decide
  have hfl : ∀ fl : Flag, Faults.none fl = false := fun _ => rfl
  have hwd : Ctx.weighed Faults.none dg = dg := by simp [Ctx.weighed, hfl]
  have h1 := hd.1
  have h2 := hd.2
  simp only [List.length_singleton] at h1 h2
  simp only [Ctx.act, Ctx.actCalc, Ctx.actTake, hl, Option.bind_some, hmul, hheld, hproved, hfl, Bool.false_and,
    Bool.not_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte, Bool.or_self]
  rw [hzs]
  simp only [Option.bind_some, hopen, Option.isNone_none, Bool.true_and, Bool.false_or, hposn, hwd, hf]
  rw [hf] at h1 h2
  simp only [h1, h2, hz]
  simp [takeRes, trueDigest, hdg, positions4]
  exact ⟨hz, by rw [hf]⟩

end JoinRun
end Gyre.Async
