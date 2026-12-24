import Gyre.Async.Proof.Keygen.CoverVals
import Gyre.Async.Proof.Signing.CoverActs
set_option linter.unusedSectionVars false
namespace Gyre.Async.Coupling.Cover
open Gyre.Async.Base.Cover
open Filter Gyre.Async Gyre.Async.Ctx
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
variable {T α β : Type} {l : Filter T} {t₀ : T} {c : Ctx K A P} {o : T → Ctx K A P} {sup : Sid P A → List Shape → List Val}
theorem myPt_orc (c d : Ctx K A P) (x : Proc P A) (s) : (orc c d).myPt x s = c.myPt x s := rfl
theorem shapes_orc (c d : Ctx K A P) (s ds) : (orc c d).shapes .none s ds = c.shapes .none s ds := rfl
theorem mulCols_orc (c d : Ctx K A P) : (orc c d).mulCols = c.mulCols := rfl
theorem mulMasks_orc (c d : Ctx K A P) : (orc c d).mulMasks = c.mulMasks := rfl
theorem stepPt_orc (c d : Ctx K A P) (x : Proc P A) (s pub) : (orc c d).stepPt .none x s pub = c.myPt x s := rfl
theorem modeOn_orc (c d : Ctx K A P) (s pub st) : (orc c d).modeOn .none s pub st = c.modeOn .none s pub st := rfl
namespace Reads
variable (h : Reads l t₀ sup o) {s : Sid P A} (x : Proc P A) (au : P → Signed P A → Bool)
include h

theorem actDeal (b keys N) : Loc l t₀ fun t => (orc c (o t)).actDeal .none x s b keys N :=
  Loc.bind (.const (c.live x s)) fun y => Loc.bind (.const (c.prevFor .none x s b)) fun prev =>
    Loc.cond (.of_all fun _ => rfl) (Loc.res (Loc.append
      (Loc.comp₂ (fun H xs => [Fact.dealt s keys H, .first s y.1 H, .good s y.1 H [] [], .pts s y.1 H xs])
        (h.mkHeader (c := c) (s := s) y.1 prev N keys y.2)
        (Loc.map (L := c.layout s prev) fun v => h.dealPt (c := c) (s := s) y.1 prev N keys y.2 v y.1))
      (Loc.map fun j => Loc.comp₂ (fun H it => Fact.made s j (.deal H (keyOf keys j) it))
        (h.mkHeader (c := c) (s := s) y.1 prev N keys y.2) (h.mkItem (c := c) (s := s) y.1 prev N keys y.2 j)))) (.const _)
theorem actGood (i H) : Loc l t₀ fun t => (orc c (o t)).actGood .none x s i H :=
  Loc.bind (.const (c.live x s)) fun y => Loc.bind (.const _) fun pay => by
    cases pay with
    | deal H' key item =>
      exact Loc.cond (Loc.and (.of_all fun _ => rfl) (h.passLoose i H y.1 key item))
        (h.goodFacts i H y.1 key item).res (.const _)
    | _ => exact .const _
theorem testHere (i H j lvs) : Loc l t₀ fun t => (orc c (o t)).testHere .none x s i H j lvs :=
  Loc.and (.const (c.onHeld .none x s H)) (h.agreeOn i H j lvs)
theorem actForward (b i j) : Loc l t₀ fun t => (orc c (o t)).actForward .none x s b i j :=
  Loc.bind (.const (c.live x s)) fun y => Loc.bind (.const _) fun H => Loc.bind (.const _) fun pay => by
    cases pay with
    | answer _ _ lvs =>
      refine Loc.bind ?_ fun _ => .const _
      filter_upwards [Loc.list (L := lvs) fun lf _ => h.leafOk (c := c) (s := s) i H j y.1 lf] with t e
      exact find?_congr e
    | _ => exact .const _
omit x in
theorem rebuilt (i H j lvs) : Loc l t₀ fun t => [Fact.keyed s i H (((orc c (o t)).keyFrom s lvs).headD 0),
    Fact.pts s i H (((orc c (o t)).layout s H.prev).map ((orc c (o t)).ptFrom s i H j ((orc c (o t)).keyFrom s lvs)
      ((orc c (o t)).itemFrom s i H j lvs)))] :=
  (Loc.map (L := c.layout s H.prev) (h.ptFrom (c := c) (s := s) i H j (c.keyFrom s lvs) (c.itemFrom s i H j lvs))).comp
    fun xs => [Fact.keyed s i H ((c.keyFrom s lvs).headD 0), Fact.pts s i H xs]
theorem actRebuild (b i hs) : Loc l t₀ fun t => (orc c (o t)).actRebuild .none x s b i hs :=
  Loc.bind (.const (c.live x s)) fun y => Loc.bind (.const _) fun H => Loc.bind (.const _) fun _ =>
    Loc.cond (Loc.and (Loc.and (.of_all fun _ => rfl) (h.leavesOk i H y.1 _)) (.const _))
      (Loc.cond ((h.testHere x i H y.1 _).comp fun a => false || a)
        (Loc.res (Loc.append (h.rebuilt i H y.1 _) (.const _))) (.const _))
      (.const _)
theorem actConfirm (b i j) : Loc l t₀ fun t => (orc c (o t)).actConfirm .none x s b i j :=
  Loc.bind (.const (c.live x s)) fun _ => Loc.bind (.const _) fun H => Loc.bind (.const _) fun _ =>
    Loc.bind (.const _) fun lvs =>
      Loc.cond (Loc.and (.of_all fun _ => rfl) ((h.testHere x i H j lvs).comp fun a => !a)) (.const _) (.const _)
theorem helpFrom (b i H r j) : Loc l t₀ fun t => (orc c (o t)).helpFrom .none x s b i H r j :=
  Loc.bind (.const _) fun pay => by
    cases pay with
    | help _ _ k lf =>
      exact Loc.cond ((Loc.and (h.leafOk i H j r lf) (h.agree i H j k)).comp fun a => false || a)
        ((colVals_loc c s H.prev fun v => h.strm s H.b i j k (.point v)).comp fun cs =>
          some (List.zipWith (· + ·) lf.frag (cs.map (evalCol · r)))) (.const _)
    | _ => exact .const _
theorem actRelay (b i j hs) : Loc l t₀ fun t => (orc c (o t)).actRelay .none x s b i j hs :=
  Loc.bind (.const (c.live x s)) fun y => Loc.bind (.const _) fun H => Loc.bind (.const _) fun _ =>
    Loc.cond (Loc.and (Loc.and (.of_all fun _ => rfl) (Loc.all fun k => (h.helpFrom x b i H y.1 k).comp Option.isSome))
        (.const _))
      (Loc.res <| Loc.comp (fun xs => [toPosition s y.1 j (.relay i b xs)]) (Loc.map (L := List.range (c.cols s H.prev).length)
        fun u => interp_loc c.I _ (fun k => (h.helpFrom (c := c) (s := s) x b i H y.1 k).comp
          fun a : Option (List A) => (a.getD []).getD u 0) j)) (.const _)
theorem actDealing (a) : Loc l t₀ fun t => (orc c (o t)).actDealing .none au x a := by
  cases a with
  | deal s b keys N => exact h.actDeal x b keys N
  | good s i H => exact h.actGood x i H
  | forward s b i j => exact h.actForward x b i j
  | rebuild s b i hs => exact h.actRebuild x b i hs
  | confirm s b i j => exact h.actConfirm x b i j
  | relay s b i j hs => exact h.actRelay x b i j hs
  | _ => exact .of_all fun _ => rfl

theorem pubFor (st run) : Loc l t₀ fun t => (orc c (o t)).pubFor .none x s st run :=
  Loc.bind (.const (c.dealsFor .none x s run)) fun ds =>
    Loc.bind (h.needs (c := c) (η := .first (c.shapes .none s ds)) (gateMsg .none x s) (x.openedAt s) st) fun _ => .const _
theorem gate (st run) : Loc l t₀ fun t => (orc c (o t)).gate .none x s st run :=
  Loc.ofilter (h.pubFor x st run) fun pub => (h.runs s (c.shapeOn .none s pub) pub.vals st).comp fun a =>
    c.hasStep .none s pub st && (false || a) &&
      (false || decide (run = 1 ∨ (run = 2 ∧ c.modeOn .none s pub st = .mul))) &&
      (false || (countedAll .none s pub.deals).all fun D => D.all fun d => (x.ptsOn s d.1 d.2).isSome)
theorem myVals (pub st) : Loc l t₀ fun t => (orc c (o t)).stepVals .none s pub st (c.myPt x s) :=
  h.stepVals (pt := fun _ => c.myPt x s) (fun _ _ _ => .const _) pub st
theorem listLen (pub st) : Loc l t₀ fun t => (orc c (o t)).listLen .none x s pub st := (h.myVals (c := c) (s := s) x pub st).comp List.length
theorem mulOn (st run) : Loc l t₀ fun t => (orc c (o t)).mulOn .none x s st run :=
  Loc.ofilter (.const (x.startedOn s st run)) fun pub => (h.listLen x pub st).comp fun n =>
    decide (c.modeOn .none s pub st = .mul ∧ n ≠ 0)
theorem actToKings (st) : Loc l t₀ fun t => (orc c (o t)).actToKings .none x s st :=
  Loc.bind (.const (c.live x s)) fun y => Loc.bind (h.gate x st 1) fun pub => by
    filter_upwards [(h.myVals (c := c) (s := s) x pub st).ev] with t e
    simp only [stepPt_orc, modeOn_orc, e]
    rfl
theorem actShowPts (st) : Loc l t₀ fun t => (orc c (o t)).actShowPts .none x s st :=
  Loc.bind (.const (c.live x s)) fun y => Loc.bind (h.gate x st 1) fun pub => by
    filter_upwards [(h.myVals (c := c) (s := s) x pub st).ev] with t e
    simp only [stepPt_orc, modeOn_orc, e]
    rfl
omit x in
theorem partVals (st ds k j xs key) : Loc l t₀ fun t => (orc c (o t)).partVals .none s st ds k j xs key :=
  Loc.map fun v => Loc.comp (fun ps : List A => c.I.w (groupIn .none s.f ds k) j 0 • xs.getD v 0 + ps.sum)
    (Loc.map (L := padPairs .none s.f ds k j) fun y =>
      Loc.cond (.const _) (h.strm _ _ _ _ _ _) ((h.strm s 1 y.1 y.2 (key y.1 y.2) (padUse .none st v)).comp fun a => -a))
theorem actPart (st) : Loc l t₀ fun t => (orc c (o t)).actPart .none x s st :=
  Loc.bind (.const (c.live x s)) fun y => Loc.bind (h.gate x st 1) fun pub => by
    have e : ∀ᶠ t in l, ∀ k ∈ dealersOn .none s pub, (orc c (o t)).partVals .none s st (dealersOn .none s pub) k y.1
        ((orc c (o t₀)).stepVals .none s pub st (c.myPt x s)) (fun i l => (keyHere .none x s pub y.1 (i, l)).getD 0) =
        (orc c (o t₀)).partVals .none s st (dealersOn .none s pub) k y.1
        ((orc c (o t₀)).stepVals .none s pub st (c.myPt x s)) (fun i l => (keyHere .none x s pub y.1 (i, l)).getD 0) :=
      Loc.list fun k _ => h.partVals st _ k _ _ _
    filter_upwards [(h.myVals (c := c) (s := s) x pub st).ev, e] with t e1 e2
    simp only [myPt_orc, modeOn_orc, e1]
    congr 5
    refine List.map_congr_left fun k hk => ?_
    rw [e2 k (List.mem_of_mem_take (List.mem_of_mem_filter (List.mem_of_mem_filter hk)))]
theorem actKingSum (st) : Loc l t₀ fun t => (orc c (o t)).actKingSum .none x s st :=
  Loc.bind (.const (c.live x s)) fun y => Loc.bind (h.mulOn x st 1) fun pub => by
    filter_upwards [(h.listLen (c := c) (s := s) x pub st).ev] with t e
    simp only [e]
theorem actDigestEcho (st) : Loc l t₀ fun t => (orc c (o t)).actDigestEcho .none x s st :=
  Loc.bind (.const (c.live x s)) fun y => Loc.bind (h.mulOn x st 1) fun pub => by
    filter_upwards [(h.listLen (c := c) (s := s) x pub st).ev] with t e
    simp only [e]
theorem actCheck (st) : Loc l t₀ fun t => (orc c (o t)).actCheck .none x s st :=
  Loc.bind (.const (c.live x s)) fun y => Loc.bind (h.mulOn x st 1) fun pub => Loc.bind (.const (x.heldDigest s st)) fun dg =>
    (h.checkOn (c := c) (s := s) (pt := fun _ => c.myPt x s) (fun _ _ _ => .const _) pub st y.1 dg).comp fun pf =>
      if false || !x.provedIn s st 1 then
        some ({ facts := .proved s st 1 y.1 pf :: toAll s y.1 fun _ => .check st pf } : Res P A) else none
theorem actTake (st js) : Loc l t₀ fun t => (orc c (o t)).actTake .none x s st js :=
  Loc.bind (.const (c.live x s)) fun y => Loc.bind (h.mulOn x st 1) fun pub => Loc.bind (.const (x.heldDigest s st)) fun dg => by
    filter_upwards [(h.digestW dg).ev] with t e
    have w (t) : (orc c (o t)).digestW (weighed .none dg) = (o t).digestW dg := rfl
    simp only [w, e]
    rfl
theorem actProofEcho (st run j) : Loc l t₀ fun t => (orc c (o t)).actProofEcho .none x s st run j :=
  Loc.bind (.const (c.live x s)) fun _ => Loc.bind (h.mulOn x st run) fun _ => .of_all fun _ => rfl
theorem actEndsShow (st run j) : Loc l t₀ fun t => (orc c (o t)).actEndsShow .none x s st run j :=
  Loc.bind (.const (c.live x s)) fun y => Loc.bind (h.mulOn x st run) fun pub =>
    Loc.bind (.const (x.heldProof s st run j)) fun pf => Loc.cond (.const _)
      ((h.endsOn (c := c) (s := s) (pt := fun _ => c.myPt x s) (fun _ _ _ => .const _) pub st run j pf).comp fun xs =>
        some ({ facts := .endsOn s st run j pf :: toAll s y.1 fun _ => .ends st run j xs } : Res P A)) (.const _)
theorem takeVec (st k D m j) : Loc l t₀ fun t => (orc c (o t)).takeVec .none x s st k D m j := by
  refine Loc.bind (.const _) fun pay => ?_
  cases pay with
  | mulVec _ xs salt =>
    refine Loc.bind (.const _) fun pf => ?_
    filter_upwards [(h.weight s D st j pf.hashes).ev] with t e
    have w (t) : (orc c (o t)).weight = (o t).weight := rfl
    simp only [w, e]
  | _ => exact .const _
theorem actMulKing (st js m) : Loc l t₀ fun t => (orc c (o t)).actMulKing .none x s st js m :=
  Loc.bind (.const (c.live x s)) fun y => Loc.bind (h.mulOn x st 2) fun pub =>
    Loc.bind (Loc.mapM fun j => (h.takeVec x st y.1 pub.deals m j).comp (Option.map fun z => (j, z))) fun _ => .of_all fun _ => rfl
theorem mkProof (ys pub st j cols ms w salts) : Loc l t₀ fun t => (orc c (o t)).mkProof s ys pub st j cols ms w salts :=
  Loc.app (fun t (ω : ℕ → A) => let hs := s.positions.map fun k => (vecFor cols ms k, salts.getD (k - 1) 0)
      let ts := (List.range (s.f + 1)).map fun g => ms.getD g 0 + weighted ω (cols.map fun col => col.getD g 0)
      (⟨none, hs, ts, (o t).mulMasked s ys pub st j hs ts w⟩ : Proof P A))
    (h.weight s pub.deals st j _) ((h.mulMasked s ys pub st j _ _ w).comp fun v => (⟨none, _, _, v⟩ : Proof P A))
def sendFacts (c : Ctx K A P) (x : Proc P A) (s : Sid P A) (st : Step) (salts : List ℕ) (j : ℕ) (pub : Pub P A)
    (xs : List A) (pf : Proof P A) : Option (Res P A) :=
  let w := c.wires .none s pub (c.myPt x s); let ys := c.shapes .none s pub.deals
  if x.has (.fellBack s) && !x.provedIn s st 2 then
    some { facts := .used s st 2 pub :: .proved s st 2 j pf ::
      if xs = [] then (if (x.openedAt s st).isNone then [.opened s st []] else []) else
        toAll s j (fun k => .mulVec st (vecFor (c.mulCols s ys st j xs w) (c.mulMasks s ys st j w) k) (salts.getD (k - 1) 0)) ++
          toAll s j fun _ => .proof st pf }
  else none
theorem actMulSend (st salts) : Loc l t₀ fun t => (orc c (o t)).actMulSend .none x s st salts := by
  refine Loc.bind (.const (c.live x s)) fun y => Loc.bind (h.gate x st 2) fun pub => ?_
  let w := c.wires .none s pub (c.myPt x s); let ys := c.shapes .none s pub.deals
  have key := Loc.app (fun t xs => sendFacts c x s st salts y.1 pub xs
      ((orc c (o t)).mkProof s ys pub st y.1 (c.mulCols s ys st y.1 xs w) (c.mulMasks s ys st y.1 w) w salts))
    (h.myVals (c := c) (s := s) x pub st) ((h.mkProof (c := c) ys pub st y.1 _ _ w salts).comp (sendFacts c x s st salts y.1 pub _))
  refine Loc.of_ev (key.ev.mono fun t e => ?_)
  simpa only [sendFacts, colsOn, masksOn, wires_orc, myPt_orc, shapes_orc, mulCols_orc, mulMasks_orc, w, ys, Faults.none, Bool.false_or, Bool.false_eq_true, if_false] using e
theorem actCalc (a) : Loc l t₀ fun t => (orc c (o t)).actCalc .none au x a := by
  cases a with
  | toKings s st => exact h.actToKings x st
  | showPts s st => exact h.actShowPts x st
  | part s st => exact h.actPart x st
  | kingSum s st => exact h.actKingSum x st
  | digestEcho s st => exact h.actDigestEcho x st
  | check s st => exact h.actCheck x st
  | take s st js => exact h.actTake x st js
  | proofEcho s st run j => exact h.actProofEcho x st run j
  | endsShow s st run j => exact h.actEndsShow x st run j
  | mulKing s st js m => exact h.actMulKing x st js m
  | mulSend s st salts => exact h.actMulSend x st salts
  | _ => exact .of_all fun _ => rfl
theorem outcome (r) : Loc l t₀ fun t => (orc c (o t)).outcome .none x s r :=
  Loc.bind (.const _) fun pub => Loc.bind (.const _) fun xs => Loc.omap (.const _) fun m =>
    (h.attemptResult (c := c) (s := s) (η := c.shapeOn .none s pub) (valsAt ((.lam r, xs) :: pub.vals)) m r).comp
      fun z => (pub.msgs.length, z)
theorem readShare (q o' j) : Loc l t₀ fun t => (orc c (o t)).readShare q o' j := by
  unfold Ctx.readShare
  refine Loc.omap (.const _) fun y => ?_
  cases y with
  | encrypted r z => exact Loc.map fun y => (h.pad q o'.sid j r y.2).comp fun a => y.1 - a
  | shown z => exact .const _
theorem shareFor (F : Faults) (j) : Loc l t₀ fun t => (orc c (o t)).shareFor F x s j := by
  unfold Ctx.shareFor
  split
  · exact .const _
  · exact Loc.ofilter (h.readShare _ _ _) fun _ => .of_all fun _ => rfl
theorem actJoin (F : Faults) : Loc l t₀ fun t => (orc c (o t)).actJoin F x s :=
  Loc.bind (.const _) fun j => Loc.bind (h.shareFor x F j) fun _ => .of_all fun _ => rfl
theorem actGive (j) : Loc l t₀ fun t => (orc c (o t)).actGive .none x s j :=
  Loc.bind (.const (c.live x s)) fun _ => Loc.bind (h.gate x .give 1) fun pub => Loc.bind (.const (s.party' j)) fun q =>
    (h.giveVals (c := c) (s := s) (pt := fun _ => c.myPt x s) (fun _ _ _ => .const _) pub j).comp fun v =>
      if decide (q = x.party) || ((x.lg s).decision s .fix).isNone then
        some ({ facts := .used s .give 1 pub :: if q = x.party ∧ (x.givenBy q s).isNone then [.given q s v] else []
                posts := [(q, .give s j v)] } : Res P A)
      else none
theorem actAck : Loc l t₀ fun t => (orc c (o t)).actAck .none x s :=
  Loc.bind (.const _) fun j => Loc.bind (.const _) fun v =>
    (Loc.map (L := v.zipIdx) fun y => (h.pad x.party s j x.life y.2).comp fun a => y.1 + a).comp fun z =>
      if binaryOpenings v then signObj x s (.ack s x.life z) else none
theorem act (b) : Loc l t₀ fun t => (orc c (o t)).act .none au x b := by
  cases b with
  | deal a => exact h.actDealing x au a
  | arith a => exact h.actCalc x au a
  | attempts a => cases a with
    | result s r => exact Loc.bind (.const (c.live x s)) fun _ => Loc.bind (h.outcome x r) fun _ => .const _
  | out a => cases a with
    | give s j => exact h.actGive x j
    | ack s => exact h.actAck x
    | _ => exact .of_all fun _ => rfl
  | join s => exact h.actJoin x .none
  | _ => exact .of_all fun _ => rfl
omit h x au in
theorem step_other (d : Ctx K A P) {a : Act P A} (ha : ∀ pid b, a ≠ .loc pid b) (σ) :
    (orc c d).step .none a σ = c.step .none a σ := by
  cases a with
  | loc pid b => exact (ha pid b rfl).elim
  | approve pid y => cases y <;> rfl
  | read pid w e => cases e <;> rfl
  | inject pid q m => cases m <;> rfl
  | arrive pid idx =>
    simp only [Ctx.step]
    congr
  | _ => rfl
omit x au in
theorem step (a : Act P A) (σ) :
    Loc l t₀ fun t => (orc c (o t)).step .none a σ := by
  by_cases ha : ∃ pid b, a = .loc pid b
  · obtain ⟨pid, b, rfl⟩ := ha
    exact Loc.bind (.const (σ.running pid)) fun x => Loc.omap (h.act x (c.auth σ) b) fun _ => .const _
  · push Not at ha
    simpa only [step_other _ ha] using Loc.const _
end Reads
end Gyre.Async.Coupling.Cover
