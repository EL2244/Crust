import GyreHelped.Links.Proof.Places.Rules
import GyreHelped.Links.Proof.Places.Holds
import GyreHelped.Links.Proof.Places.Neat
/-! # The parties read streams at near places alone -/
noncomputable section
namespace GyreHelped.Links.Places
open Classical Finset Function Common Common.Channels GyreHelped.Engine GyreHelped.Engine.Lazy
variable {p : Setup} {L : Layer.LockField} {κ : Capsule Key} (sees : Role p → Prop) (E : Rho → Mat) (sl : Key.Slots L)

/-- A reply, with the parties' state cut. -/
abbrev out {α : Type} (r : α × State p L) : α × State p L := (r.1, cutParties r.2)
theorem cut_batch (n : ℕ) (st : Step p) {s : State p L} (h : Neat s) :
    Cut out (Links.procStep (κ := κ) sees E sl (.inl n) st s) (Links.procStep sees E sl (.inl n) st (cutParties s)) := by
  simp only [Links.procStep, show (cutParties s).batches = s.batches.map cutLink from rfl, List.getElem?_map]
  cases hx : s.batches[n]? with
  | none => exact .pure rfl
  | some x =>
    have few := h.batches x (List.mem_of_getElem? hx)
    simp only [Option.map_some, signAt_cut, show (cutLink x).core.party = x.core.party from rfl, show (cutLink x).rid = x.rid from rfl,
      show (cutLink x).core.view = x.core.view from rfl, show (cutLink x).dg = x.dg from rfl,
      show (cutLink x).core.dealNamed.length = x.core.dealNamed.length from List.length_map _]
    split
    · refine (cut_step sees _ _ _ _ _ _ _ x (fun a b d e y => ?_) fun v d e i hi => ?_).map fun y => ?_
      · have := sign_deals E x _ e
        exact congrArg (List.map · _) ((twin_link y).sent p.κ _ this.1 this.2 _)
      · have := sign_shows E x _ e
        exact (twin_link x).covers few _ _ (by omega)
      · simp only [out, cutParties, List.map_set]
    · exact .pure rfl

variable (hp : p.Ok) (hs : L.ℓ * sl.d ≤ 3124)
include hp hs
theorem cut_key (n : ℕ) (st : Step p) {s : State p L} (h : Neat s) :
    Cut out (Links.procStep (κ := κ) sees E sl (.inr n) st s) (Links.procStep sees E sl (.inr n) st (cutParties s)) := by
  simp only [Links.procStep, show (cutParties s).keys = s.keys.map cutLink from rfl, List.getElem?_map]
  cases hx : s.keys[n]? with
  | none => exact .pure rfl
  | some x =>
    have few := h.keys x (List.mem_of_getElem? hx)
    have forms (y : Links.Proc p L 1) := (twin_link y).formsSent sl hp hs (dealt_link sl y)
    simp only [Option.map_some, show (cutLink x).core.party = x.core.party from rfl, show (cutLink x).core.run = x.core.run from rfl,
      show (cutLink x).core.view = x.core.view from rfl, show (cutLink x).dg = x.dg from rfl, show (cutLink x).kid = x.kid from rfl,
      show (cutLink x).core.halted = x.core.halted from rfl, show (cutParties s).born = s.born from rfl,
      show (cutLink x).core.dealNamed.length = x.core.dealNamed.length from List.length_map _,
      show ((cutLink x).core.dealNamed = []) = (x.core.dealNamed = []) from propext List.map_eq_nil_iff]
    cases x.core.party with
    | inr i =>
      cases st <;> try exact .pure rfl
      refine .ite (fun _ => (cut_prepare sees x true).bind fun y => ?_) fun _ => .pure rfl
      rw [← forms y, show (cutLink y).core.dealNamed = y.core.dealNamed.map (cutNamed p) from rfl, getLastD_cut]
      exact (Cut.values ..).seq fun _ => .pure (by simp only [out, cutParties, List.map_set])
    | inl j =>
      have e := keyAt_cut E sl hp hs x x.core.view
      have deals := fun a b d => key_deals E sl x x.core.view (a := a) (b := b) (d := d)
      have shows := fun v d => key_shows E sl x x.core.view (v := v) (d := d)
      have last := (twin_link x).toHolders sl hp hs
      generalize x.keyAt E sl x.core.view = c at e deals shows ⊢
      generalize (cutLink x).keyAt E sl x.core.view = c' at e ⊢
      have step (echo l) (kid : Option Digest) : Cut (fun r => (r.1, cutLink r.2)) (stepProc (κ := κ) sees (.inr n) j .keyNext echo
          (fun y cnt => if x.core.dealNamed = [] then (List.finRange p.M).map (formsSent sl y.table y.core) else (List.finRange p.M).map
            (Deal.sent (Key.geo p.M p.h) cnt (y.core.streams y.table (.inr ()) x.core.dealNamed.length) j)) l c st { x with kid })
          (stepProc sees (.inr n) j .keyNext echo
          (fun y cnt => if x.core.dealNamed = [] then (List.finRange p.M).map (formsSent sl y.table y.core) else (List.finRange p.M).map
            (Deal.sent (Key.geo p.M p.h) cnt (y.core.streams y.table (.inr ()) x.core.dealNamed.length) j)) l c' st
            (cutLink { x with kid })) := by
        rw [← stepProc_map sees trim _ _ _ _ _ _ c', ← e, stepProc_map]
        refine cut_step sees _ _ _ _ _ _ _ _ (fun a b d e y => ?_) fun v d e i hi => ?_
        · have := deals a b d e
          rw [forms y]
          split
          · rfl
          · exact congrArg (List.map · _) ((twin_link y).sent 1 _ this.1 this.2 _)
        · have := shows v d e
          exact (twin_link { x with kid }).covers few _ _ (show coversUsed x.core.view + i < _ by omega)
      have rest : Cut out ((fun y => (y.1, { s with keys := s.keys.set n y.2 })) <$> stepProc (κ := κ) sees (.inr n) j .keyNext
          (x.kid.elim (.keyEcho x.core.run x.dg) (.kid x.core.run))
          (fun y cnt => if x.core.dealNamed = [] then (List.finRange p.M).map (formsSent sl y.table y.core) else (List.finRange p.M).map
            (Deal.sent (Key.geo p.M p.h) cnt (y.core.streams y.table (.inr ()) x.core.dealNamed.length) j)) [] c st x)
          ((fun y => (y.1, { cutParties s with keys := (s.keys.map cutLink).set n y.2 })) <$> stepProc sees (.inr n) j .keyNext
          (x.kid.elim (.keyEcho x.core.run x.dg) (.kid x.core.run))
          (fun y cnt => if x.core.dealNamed = [] then (List.finRange p.M).map (formsSent sl y.table y.core) else (List.finRange p.M).map
            (Deal.sent (Key.geo p.M p.h) cnt (y.core.streams y.table (.inr ()) x.core.dealNamed.length) j)) [] c' st (cutLink x)) :=
        (step _ [] x.kid).map fun y => by simp only [out, cutParties, List.map_set]
      cases c <;> cases c' <;> simp only [Plan.map, reduceCtorEq] at e
      case echo.echo k k' =>
        cases k <;> cases k' <;> simp only [Plan.map, Plan.echo.injEq, reduceCtorEq, Plan.pass.injEq] at e
        case pass.pass o o' =>
          cases st <;> try exact rest
          have er : o'.rho = o.rho := (congrArg Key.Held.rho e :).symm
          have et : o'.t = o.t := (congrArg Key.Held.t e :).symm
          have eh : (cutLink x).core.toHolders sl (cutLink x).table o' = x.core.toHolders sl x.table o := by
            rw [← last]
            exact (congrArg (x.core.toHolders sl x.table) e :).symm
          simp only [er, et, eh]
          refine .ite (fun _ => .pure rfl) fun _ => (Cut.hash _).seq fun kid => (Cut.signal _ rfl).seq fun _ =>
            (step _ _ (some kid)).bind fun y => Cut.seq (Cut.eachOf_id fun b => ?_) fun _ =>
              .pure (by simp only [out, cutParties, List.map_set])
          cases b with
          | inl => exact .pure rfl
          | inr => exact .ite (fun _ => .pure rfl) fun _ => Cut.tag ..
        all_goals cases st <;> exact rest
      case sealed.sealed v k v' k' =>
        cases st <;> try exact rest
        refine (step _ [] x.kid).map fun y => ?_
        dsimp only
        split_ifs <;> simp only [out, cutParties, List.map_set]
      all_goals cases st <;> exact rest

theorem cut_answer (cap : ℕ) (H : Bytes → Out) (mv : Move p L κ) (s : State p L) (hw : whole mv = false) (h : Neat s) :
    Cut out (Links.answerWith sees cap H E sl mv s) (Links.answerWith sees cap H E sl mv (cutParties s)) := by
  have pad1 (r a j S d) := cut_pad (κ := κ) (L := L) sees j S fun i b => Cut.use r a (.inr i) b (.pad1 d) rfl
  have pad2 (r a j S d) := cut_pad (κ := κ) (L := L) sees j S fun i b => Cut.use r a (.inr i) b (.pad2 d) rfl
  have pad3 (r a j S d) := cut_pad (κ := κ) (L := L) sees j S fun i b => Cut.use r a (.inr i) b (.pad3 d) rfl
  have hand (r a b o lab g) := Cut.use (p := p) (κ := κ) (L := L) r a b o (.handoff lab g) rfl
  have took (a) : (cutParties s).took a = s.took a := rfl
  cases mv with
  | oracle x => exact (Cut.ask x).map fun _ => rfl
  | raw x =>
    refine (Cut.links (.raw x)).map fun v => ?_
    have : ofRaw x = none := Option.isSome_eq_false_iff.1 hw |> Option.isNone_iff_eq_none.1
    show (v, _) = (cutOut ofRaw x v, _)
    unfold cutOut
    rw [this]
    rfl
  | first x r keys => exact (Cut.links _).map fun _ => rfl
  | second x r fresh cts => exact (Cut.links _).map fun _ => rfl
  | third x r cts tags =>
    simp only [Links.answerWith, show (cutParties s).keys.length = s.keys.length from List.length_map _]
    exact .ite (fun _ => (Cut.links _).bind fun _ => .ite (fun _ => (Cut.hash _).seq fun _ => (Cut.signal _ rfl).seq fun _ =>
      .pure (by simp only [out, cutParties, List.map_append, List.map_cons, List.map_nil]; rfl)) fun _ => .pure rfl) fun _ => .pure rfl
  | start j r t =>
    have e := helperKey_read E sl hp hs s j r (fun k => (k.1, k.2.rho, k.2.t)) fun _ => rfl
    simp only [Links.answerWith, show (cutParties s).batches.length = s.batches.length from List.length_map _]
    generalize s.helperKey E sl j r = o at e ⊢
    generalize (cutParties s).helperKey E sl j r = o' at e ⊢
    rcases o with _ | ⟨kid, o⟩ <;> rcases o' with _ | ⟨kid', o'⟩ <;>
      simp only [Option.map_some, Option.map_none, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at e
    · exact .pure rfl
    · obtain ⟨rfl, e1, e2⟩ := e
      simp only [e1, e2]
      exact .ite (fun _ => (Cut.nonce ..).seq fun _ => (Cut.signal _ rfl).seq fun _ =>
        .pure (by simp only [out, cutParties, List.map_append, List.map_cons, List.map_nil]; rfl)) fun _ => .pure rfl
  | join n ns =>
    simp only [Links.answerWith, show (cutParties s).batches = s.batches.map cutLink from rfl, List.getElem?_map]
    cases s.batches[n]? with
    | none => exact .pure rfl
    | some x =>
      exact .ite (fun _ => (Cut.hash _).seq fun _ => (Cut.signal _ rfl).seq fun _ =>
        .pure (by simp only [out, cutParties, List.map_set]; rfl)) fun _ => .pure rfl
  | step n st =>
    cases n with
    | inl n => exact cut_batch sees E sl n st h
    | inr n => exact cut_key sees E sl hp hs n st h
  | handoff n rq =>
    simp only [Links.answerWith, show (cutParties s).batches = s.batches.map cutLink from rfl, List.getElem?_map]
    cases s.batches[n]? with
    | none => exact .pure rfl
    | some x =>
      simp only [Option.map_some, signAt_cut, show (cutLink x).core.party = x.core.party from rfl, show (cutLink x).rid = x.rid from rfl,
        show (cutLink x).core.view = x.core.view from rfl, show (cutLink x).core.run = x.core.run from rfl]
      cases x.core.party with
      | inr => exact .pure rfl
      | inl a =>
        cases x.rid with
        | none => exact .pure rfl
        | some rid =>
          have e := helperKey_cut E sl hp hs s a x.core.run
          dsimp only
          generalize s.helperKey E sl a x.core.run = o at e ⊢
          generalize (cutParties s).helperKey E sl a x.core.run = o' at e ⊢
          cases x.signAt E x.core.view <;> try exact .pure rfl
          rcases o with _ | ⟨kid, o⟩ <;> rcases o' with _ | ⟨kid', o'⟩ <;>
            simp only [Option.map_some, Option.map_none, reduceCtorEq, Option.some.injEq, Prod.map, id, Prod.mk.injEq] at e
          · exact .pure rfl
          · obtain ⟨rfl, e⟩ := e
            refine .ite (fun hr => ?_) fun _ => .pure rfl
            have hl : rq.level ≤ p.M := levels_le hp _ hr.1.2.2.2.1
            have el : o'.levels rq.level = o.levels rq.level := by
              have := congrFun (congrArg Key.Held.levels e) rq.level
              simpa only [Key.Held.trim, if_pos hl] using this
            rw [el]
            refine (Cut.hash _).seq fun lab => Cut.seq (Cut.mapM (fun g => Cut.each_id fun j => ?_) _) fun _ =>
              (Cut.signal _ rfl).seq fun _ => Cut.seq (Cut.each_id fun _ => ?_) fun _ => .pure rfl
            · exact .ite (fun _ => hand ..) fun _ => .pure rfl
            · exact .ite (fun _ => Cut.tag ..) fun _ => .pure rfl
  | nonce i r =>
    simp only [Links.answerWith, holderKey_cut E sl hp hs]
    exact .ite (fun _ => (Cut.nonce ..).seq fun _ => (Cut.signal _ rfl).seq fun _ => .pure rfl) fun _ => .pure rfl
  | accept i r rid rq pub τ =>
    simp only [Links.answerWith, holderKey_cut E sl hp hs, show (cutParties s).nonces = s.nonces from rfl]
    split
    · refine .ite (fun _ => (Cut.hash _).seq fun lab => (Cut.test ..).seq fun _ => .ite (fun _ => Cut.seq
        (Cut.mapM (fun g => Cut.each_id fun a => ?_) _) fun _ => (Cut.signal _ rfl).seq fun _ => .pure rfl)
        fun _ => (Cut.signal _ rfl).map fun _ => rfl) fun _ => .pure rfl
      exact .ite (fun _ => hand ..) fun _ => .pure rfl
    · exact .pure rfl
  | receive i r kid pk y m τ =>
    have hc := heldCount_lt hp sl hs
    simp only [Links.answerWith, keyProc_cut, Option.map_map, show (cutParties s).accepted = s.accepted from rfl,
      show ((fun x : Links.Proc p L 1 => x.core.dealNamed ≠ []) ∘ cutLink) = fun x => x.core.dealNamed ≠ [] from
        funext fun x => congrArg Not (propext List.map_eq_nil_iff)]
    refine .ite (fun _ => (Cut.tested ..).seq fun _ => .ite (fun _ => (cut_streams sees ..).bind fun st =>
      (Cut.receive ..).seq fun _ => .pure ?_) fun _ => .pure rfl) fun _ => .pure rfl
    have hw : ∀ v < heldCount p.N sl.d, Deal.holderShare (fun a => ((y a).getD · 0)) (fun a =>
        Deal.maskTaken (Deal.maskSeeds p.N p.T a.val) (fun _ => st (.inl a)) i (m a)) v = Deal.holderShare (fun a => ((y a).getD · 0))
          (fun a => Deal.maskTaken (Deal.maskSeeds p.N p.T a.val) (fun _ => cutNamed p st (.inl a)) i (m a)) v := fun v hv => by
      unfold Deal.holderShare
      refine sum_congr rfl fun a _ => congrArg (_ * ·) (congrArg (_ + ·) (Deal.maskTaken_congr ?_ ?_))
      all_goals exact (if_pos (near_use _ (by simp [Deal.Use.tag]) (by omega))).symm
    have e (w w' : ℕ → Fq) (hw : ∀ v < heldCount p.N sl.d, w v = w' v) : shares (p := p) sl w = shares sl w' := by
      refine Prod.ext (funext fun v => hw _ (by have := v.2; unfold heldCount; omega)) (funext fun i' => funext fun c => ?_)
      refine congrArg sl.elt (funext fun d => hw _ ?_)
      have : (i'.val * 256 + c.val) * sl.d + d.val < p.N * 256 * sl.d := by nlinarith [i'.2, c.2, d.2]
      unfold heldCount
      omega
    rw [e _ _ hw]
    rfl
  | round1 a msg =>
    simp only [Links.answerWith, took, show (cutParties s).msg1 = s.msg1 from rfl]
    split
    · exact .ite (fun _ => (Cut.hash _).seq fun _ => (Cut.signal _ rfl).seq fun _ => (pad1 ..).seq fun _ => .pure rfl)
        fun _ => .pure rfl
    · exact .pure rfl
  | round2 a e =>
    simp only [Links.answerWith, took, holderKey_cut E sl hp hs, show (cutParties s).msg1 = s.msg1 from rfl]
    split
    · exact .ite (fun _ => (Cut.digest ..).seq fun _ => (Cut.hash _).seq fun _ => (Cut.signal _ rfl).seq fun _ =>
        (pad2 ..).seq fun _ => .pure rfl) fun _ => .pure rfl
    · exact .pure rfl
  | round3 a psi psi' =>
    simp only [Links.answerWith, took, holderKey_cut E sl hp hs, show (cutParties s).msg1 = s.msg1 from rfl,
      show (cutParties s).e2 = s.e2 from rfl, keyProc_cut, Option.map_map,
      show ((fun x : Links.Proc p L 1 => x.key) ∘ cutLink) = fun x => x.key from rfl]
    split
    · refine .ite (fun _ => (Cut.digest ..).seq fun _ => .ite (fun _ => (Cut.hash _).seq fun _ => ?_)
        fun _ => (Cut.signal _ rfl).map fun _ => rfl) fun _ => .pure rfl
      exact .ite (fun _ => (Cut.use _ _ _ _ _ rfl).seq fun _ => (Cut.ask _).seq fun _ => (Cut.pure rfl).seq fun _ =>
        (Cut.signal _ rfl).seq fun _ => (pad3 ..).seq fun _ => .pure rfl)
        fun _ => (Cut.pure rfl).seq fun _ => (Cut.signal _ rfl).seq fun _ => (pad3 ..).seq fun _ => .pure rfl
    · exact .pure rfl

omit hp hs in
theorem partiesCut : PartiesCut := fun _ _ sl _ sees cap H E mv s hp hs hw h => cut_answer sees E sl hp hs cap H mv s hw h
end GyreHelped.Links.Places
