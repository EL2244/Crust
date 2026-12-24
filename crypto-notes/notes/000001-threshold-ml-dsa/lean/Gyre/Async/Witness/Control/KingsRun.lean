import Gyre.Async.Witness.Model.Run
import Gyre.Async.Witness.Model.Test

namespace Gyre.Async

namespace Control

namespace Kings

open Gyre.Async.Wit

def committee : Committee ℕ := ⟨[3, 0, 1, 2], 1, 3⟩

def sid : Sd := ⟨⟨0, .keygen, committee, 5, 1, [some 9, some 0, some 1, some 2]⟩, []⟩

def fromOne (a : ℕ) (pay : Pay ℕ Z) : Ac := .inject a 3 (.frame ⟨sid, 1, 9, a + 2, a, pay⟩)

def dl (a : ℕ) (y : DealAct ℕ Z) : Ac := .loc a (.deal y)

def kg (a : ℕ) (y : Sd → Step → Calc ℕ Z) : Ac := ar a (y sid (.pre 0))

def oneHd : Header ℕ Z := ctx.mkHeader sid 1 [] [2] (keys 3) []

def oneDeals (H : Header ℕ Z) (e : Z) (a : ℕ) : Ac :=
  fromOne a (.deal H ((Ctx.keyOf (keys 3) (a + 2)).modify 0 (· + e)) (ctx.mkItem sid 1 [] [2] (keys 3) [] (a + 2)))

def opening (more : List Ac) : List (St → List Ac) :=
  [fun _ => each fun a => [.start a 0, .approve a (.committee committee), .approve a (.task .keygen 5 none committee committee),
      .read a 0 (.opn sid), .loc a (.join sid)],
    fun _ => more ++ each fun a => [fromOne a .hello, dl a (.deal sid 1 (keys a) [(a + 1) % 3 + 2])]]

def testBy (σ : St) (a : ℕ) (ds : List ℕ) : List Ac :=
  ((ds.erase (a + 2)).filterMap fun i => ((σ.procs[a]?).bind (·.firstHd sid 1 i)).map fun H => dl a (.good sid i H)) ++
    [dl a (.state sid 1)]

def oneSays (H : Option (Header ℕ Z)) (ds : List ℕ) (σ : St) : Stmt ℕ Z :=
  ⟨sid, 1, 1, 9, 1, H.map (⟨·, true, true⟩) :: [2, 3, 4].map fun i =>
    if i ∈ ds then ((σ.procs[i - 2]?).bind (·.dealtHd sid 1)).map (⟨·, true, false⟩) else none⟩

def lastOf (σ : St) : Stmts ℕ Z :=
  [2, 3, 4].filterMap fun h => ((σ.procs[h - 2]?).bind (·.lastSaid sid 1)).map fun st => (h, st)

def holding (sts : St → Stmts ℕ Z) : List (St → List Ac) :=
  deciding (fun _ => sid) (.deal 1) fun σ => .deal sid 1 (sts σ)

def unproved (ds : List ℕ := [2, 3, 4]) : List (St → List Ac) :=
  opening (each fun a => [oneDeals oneHd 0 a]) ++ [fun σ => each fun a => testBy σ a [1, 2, 3, 4]] ++
    holding fun σ => (1, oneSays oneHd ds σ) :: lastOf σ

def proved (ds : List ℕ := [2, 3, 4]) : List (St → List Ac) :=
  opening (each fun a => [oneDeals oneHd 0 a]) ++
    [fun σ => each fun a => fromOne a (.stmt (oneSays oneHd ds σ)) :: testBy σ a [1, 2, 3, 4],
      fun _ => each fun a => [dl a (.state sid 1)]] ++ holding lastOf

def honestKing : List (St → List Ac) :=
  opening [] ++ [fun σ => each fun a => testBy σ a [2, 3, 4]] ++ holding fun σ => (1, oneSays none [2, 3, 4] σ) :: lastOf σ

def echoing (v : ℕ → Z) : St → List Ac := fun _ =>
  each fun a => [kg a .part, fromOne a (.sums (.pre 0) [v a]), kg a .digestEcho]

def checking : St → List Ac := fun _ => each fun a => [kg a .digestHold, kg a .check]

def checkAt (σ : St) (a : ℕ) : Option (Proof ℕ Z) :=
  (σ.procs[a]?).bind fun x => x.mem.findSome? fun y => match y with
    | .proved s st run _ pf => if s = sid ∧ st = .pre 0 ∧ run = 1 then some pf else none
    | _ => none

def pointAt (σ : St) (a : ℕ) : Z := ((checkAt σ a).map (·.ts.headD 0)).getD 0

def fitting (σ : St) (v : Z) : Pay ℕ Z :=
  .check (.pre 0) ⟨(checkAt σ 0).bind (·.dg), [], [34 * (v + 3 * pointAt σ 0 - pointAt σ 1)], []⟩

def taking (v : Z) (js : List ℕ) : St → List Ac := fun σ =>
  [fromOne 0 (fitting σ v), ar 0 (.take sid (.pre 0) js), .loc 0 (.out (.give sid 1))]

variable {c : Ctx Z Z ℕ} {σ : St}

def pubOn (D : Stmts ℕ Z) : Pub ℕ Z := ⟨[D], [], none, []⟩

def trueVals (c : Ctx Z Z ℕ) (D : Stmts ℕ Z) : List Z :=
  padded sid.f (c.stepVals Faults.none sid (pubOn D) (.pre 0) (c.truePt sid 0))

theorem presc_plain {st : Step} {pub : Pub ℕ Z} (h : c.Prescribed Faults.none σ sid st pub) (hn : st.needs = none)
    (ht : st.attemptNo = none) : σ.Had (.held (.deal sid 1 pub.deal)) ∧ pub = ⟨[pub.deal], [], none, pub.vals⟩ ∧
      pub.vals.map (·.1) = c.circ.reads sid (c.shape Faults.none sid 1 pub.deal) st := by
  obtain ⟨deals, msgs, acks, vals⟩ := pub
  obtain ⟨hl, ⟨hd, hm, ha⟩, hneed, -⟩ := h
  obtain ⟨D, rfl⟩ := List.length_eq_one_iff.1 hl
  simp only [hn, reduceCtorEq, if_false] at hm ha
  subst hm ha
  refine ⟨hd 0 D rfl, rfl, ?_⟩
  simp only [Ctx.needsOn, Ctx.needs, Ctx.needList, Ctx.servedBy, ht] at hneed
  split at hneed
  · exact (Prod.mk.inj (Option.some.inj hneed)).2.symm
  · cases hneed

theorem presc_pre (hc : PreFree c) {pub : Pub ℕ Z} (h : c.Prescribed Faults.none σ sid (.pre 0) pub) :
    ∃ D, σ.Had (.held (.deal sid 1 D)) ∧ pub = pubOn D := by
  obtain ⟨h1, h2, h3⟩ := presc_plain h rfl rfl
  rw [hc, List.map_eq_nil_iff] at h3
  exact ⟨_, h1, by rw [h2, h3]; rfl⟩

theorem presc_give (hc : PreFree c) (hr : ∀ η, c.circ.reads sid η .give = [.pre 0]) {pub : Pub ℕ Z}
    (h : c.Prescribed Faults.none σ sid .give pub) :
    ∃ D, σ.Had (.held (.deal sid 1 D)) ∧ pub = ⟨[D], [], none, [(.pre 0, trueVals c D)]⟩ := by
  obtain ⟨h1, h2, h3⟩ := presc_plain h rfl rfl
  rw [hr] at h3
  obtain ⟨⟨u, xs⟩, e, hu⟩ := List.map_eq_singleton_iff.1 h3
  obtain rfl : u = .pre 0 := hu
  have ht : c.TrueOpen Faults.none sid pub.deal pub.msgs pub.acks (.pre 0) xs :=
    h.2.2.2.1 (.pre 0, xs) (by rw [e]; exact List.mem_singleton_self _)
  have hx : xs = trueVals c pub.deal := by
    generalize pub.deal = D, pub.msgs = ms, pub.acks = acks at ht
    cases ht with
    | @mk _ vals j _ hn _ _ hx =>
      have e0 : c.needsOn Faults.none sid D ms vals (.pre 0) = some (0, []) := by
        simp [Ctx.needsOn, Ctx.needs, Ctx.needList, Step.attemptNo, Ctx.servedBy, hc sid]
      rw [e0] at hn
      obtain ⟨rfl, hv⟩ := Prod.mk.inj (Option.some.inj hn)
      obtain rfl := List.map_eq_nil_iff.1 hv.symm
      exact hx
  exact ⟨_, h1, h2.trans (by rw [e, hx])⟩

def onDeals (σ : St) (p : Stmts ℕ Z → Bool) : Bool :=
  σ.procs.all fun x => x.mem.all fun y => match y with
    | .held (.deal s b D) => !decide (s = sid ∧ b = 1) || p D
    | _ => true

theorem onDeals_sound {p : Stmts ℕ Z → Bool} (h : onDeals σ p = true) {D : Stmts ℕ Z}
    (hD : σ.Had (.held (.deal sid 1 D))) : p D = true := by
  obtain ⟨x, hx, hy⟩ := hD
  simpa using List.all_eq_true.1 (List.all_eq_true.1 h x hx) _ hy

def offB (c : Ctx Z Z ℕ) (σ : St) (fr : Frame ℕ Z) : Bool :=
  match fr.pay with
  | .part st xs => decide (st = .pre 0) && onDeals σ fun D =>
      decide (fr.src ∉ groupOf sid.f (Ctx.dealers Faults.none sid D) fr.dst ∨
        xs ≠ c.trueParts Faults.none sid (pubOn D) st fr.src fr.dst)
  | .sums st xs => decide (st = .pre 0) && onDeals σ fun D =>
      let ds := Ctx.dealers Faults.none sid D
      (groupOf sid.f ds fr.src).all (c.honest sid) && decide (xs ≠ sumParts (groupOf sid.f ds fr.src)
        (kingVals ds (c.stepVals Faults.none sid (pubOn D) st (c.truePt sid 0)).length fr.src).length
        fun h => c.trueParts Faults.none sid (pubOn D) st h fr.src)
  | .check st pf => decide (st = .pre 0) && pf.dg.any fun dg => decide (pf.ts ≠
      [c.chkOn Faults.none sid (pubOn dg.deal) st fr.src dg (c.truePt sid fr.src)])
  | .ends st run _ _ => decide (st = .pre 0 ∧ run = 1) && onDeals σ fun D => !(c.shape Faults.none sid 1 D).proved
  | _ => false

theorem off_sound (hc : PreFree c) {fr : Frame ℕ Z} (hs : fr.sid = sid) (h : offB c σ fr = true) :
    ¬ c.FrameOk Faults.none σ fr := by
  obtain ⟨s, src, l1, dst, l2, pay⟩ := fr
  subst hs
  cases pay <;> simp only [offB, Bool.false_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  case part st xs =>
    obtain ⟨rfl, h⟩ := h
    rintro ⟨pub, hp, h1, -, h2⟩
    obtain ⟨D, hD, rfl⟩ := presc_pre hc hp.1
    exact (of_decide_eq_true (onDeals_sound h hD)).elim (fun k => k h1) fun k => k h2
  case sums st xs =>
    obtain ⟨rfl, h⟩ := h
    rintro ⟨pub, vec, hp, -, h1, h2⟩
    obtain ⟨D, hD, rfl⟩ := presc_pre hc hp.1
    have k := Bool.and_eq_true_iff.1 (onDeals_sound h hD)
    refine of_decide_eq_true k.2 (h2.trans (List.map_congr_left fun i _ => congrArg List.sum
      (List.map_congr_left fun g hg => ?_)))
    exact congrArg (·.getD i 0) (h1 g (List.all_eq_true.1 k.1 g hg))
  case check st pf =>
    obtain ⟨rfl, h⟩ := h
    rintro ⟨pub, dg, hp, -, -, h1, -, h2⟩
    obtain ⟨D, -, rfl⟩ := presc_pre hc hp.1
    obtain rfl : dg.deal = D := h1
    replace h2 : pf = c.checkOn Faults.none sid (pubOn dg.deal) (.pre 0) src dg (c.truePt sid src) := h2
    subst h2
    exact of_decide_eq_true h rfl
  case ends st run j xs =>
    obtain ⟨⟨rfl, rfl⟩, h⟩ := h
    rintro ⟨pub, pf, ⟨-, hp, h1⟩ | ⟨h1, -⟩, -⟩
    · obtain ⟨D, hD, rfl⟩ := presc_pre hc hp.1
      have k := onDeals_sound h hD
      rw [Bool.not_eq_true'] at k
      exact Bool.false_ne_true (k.symm.trans h1)
    · cases h1

def sentOff (c : Ctx Z Z ℕ) (σ : St) : Bool :=
  joinedB σ sid && σ.net.any fun y => decide (y.x.1 = 3) && match y.x.2 with
    | .frame fr => decide (fr.sid = sid) && offB c σ fr
    | _ => false

theorem sentOff_sound (hc : PreFree c) (h : sentOff c σ = true) : σ.Joined sid ∧ c.OffForm Faults.none σ sid := by
  rw [sentOff, Bool.and_eq_true] at h
  obtain ⟨⟨pid, p, q, m⟩, hy, h1⟩ := List.any_eq_true.1 h.2
  cases m <;> simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true, and_false] at h1
  exact ⟨joinedB_sound h.1, Or.inl ⟨q, _, ⟨_, hy, rfl⟩, h1.2.1, fun k => off_sound hc h1.2.1 h1.2.2 k.1⟩⟩

theorem not_hidden_off (hc : PreFree c) (h2 : c.honest sid 2 = true) (σ : St) (h : sentOff c σ = true) :
    ¬ c.PairsHidden Faults.none σ := fun k =>
  ((k sid (sentOff_sound hc h).1).1 2 h2).1 (.sptOff (sentOff_sound hc h).2)

theorem not_true_off (hc : PreFree c) (σ : St) (h : sentOff c σ = true) : ¬ c.PointsTrue Faults.none σ := fun k =>
  (k sid).1 (sentOff_sound hc h).2

theorem checkAt_had {a : ℕ} {pf : Proof ℕ Z} (h : checkAt σ a = some pf) : ∃ j, σ.Had (.proved sid (.pre 0) 1 j pf) := by
  obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨y, hy, e⟩ := List.exists_of_findSome?_eq_some h
  cases y <;> simp only [reduceCtorEq, Option.ite_none_right_eq_some, Option.some.injEq] at e
  obtain ⟨⟨rfl, rfl, rfl⟩, rfl⟩ := e
  exact ⟨_, x, List.mem_of_getElem? hx, hy⟩

def twoDigests (σ : St) : Bool :=
  joinedB σ sid && (checkAt σ 0).any fun pf => (checkAt σ 1).any fun pf' =>
    decide (pf.dg.map (·.sums) ≠ pf'.dg.map (·.sums))

theorem not_hidden_two (h2 : c.honest sid 2 = true) (σ : St) (h : twoDigests σ = true) :
    ¬ c.PairsHidden Faults.none σ := fun k => by
  rw [twoDigests, Bool.and_eq_true] at h
  obtain ⟨pf, e, h1⟩ := (Option.any_eq_true _ _).1 h.2
  obtain ⟨pf', e', h1⟩ := (Option.any_eq_true _ _).1 h1
  obtain ⟨j, hj⟩ := checkAt_had e
  obtain ⟨j', hj'⟩ := checkAt_had e'
  exact ((k sid (joinedB_sound h.1)).1 2 h2).1 (.sptTwo (Or.inr (Or.inr
    ⟨_, j, j', pf, pf', hj, hj', fun q => of_decide_eq_true h1 (by rw [q])⟩)))

def falseTake (c : Ctx Z Z ℕ) (σ : St) : Bool :=
  (σ.procs[0]?).any fun x => (x.openedAt sid (.pre 0)).any fun xs =>
    x.has (.opened sid (.pre 0) xs) && onDeals σ fun D => decide (xs ≠ trueVals c D)

theorem not_decoded (hc : PreFree c) (σ : St) (h : falseTake c σ = true) : ¬ c.DecodedTrue Faults.none σ := fun k => by
  obtain ⟨x, hx, h⟩ := (Option.any_eq_true _ _).1 h
  obtain ⟨xs, -, h⟩ := (Option.any_eq_true _ _).1 h
  rw [Bool.and_eq_true] at h
  obtain ⟨pub, hp, e⟩ := k.1 sid _ xs ⟨x, List.mem_of_getElem? hx, of_decide_eq_true h.1⟩
  obtain ⟨D, hD, rfl⟩ := presc_pre hc hp
  exact of_decide_eq_true (onDeals_sound h.2 hD) e

def falseGive (c : Ctx Z Z ℕ) (σ : St) : Bool :=
  σ.net.any fun y => decide (y.p = 0) && match y.x.2 with
    | .give s j v => decide (s = sid ∧ j = 1) && onDeals σ fun D => decide (v ≠
        c.giveVals Faults.none sid ⟨[D], [], none, [(.pre 0, trueVals c D)]⟩ 1 (c.truePt sid 2))
    | _ => false

theorem position_two {i : ℕ} (hi : sid.party i = some 0) : i = 2 := by
  match i, hi with
  | 2, _ => rfl
  | 0, hi | 1, hi | 3, hi | 4, hi => exact absurd hi (by decide)
  | i + 5, hi => cases hi

theorem not_true_give (hc : PreFree c) (hr : ∀ η, c.circ.reads sid η .give = [.pre 0]) (σ : St)
    (h : falseGive c σ = true) : ¬ c.PointsTrue Faults.none σ := fun k => by
  obtain ⟨⟨pid, p, q, m⟩, hy, h⟩ := List.any_eq_true.1 h
  cases m <;> simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true, and_false] at h
  obtain ⟨rfl, ⟨rfl, rfl⟩, h⟩ := h
  refine (k sid).1 (Or.inr ⟨_, hy, 1, _, rfl, ?_⟩)
  rintro ⟨-, i, pub, hi, hp, e⟩
  obtain rfl : i = 2 := position_two hi
  obtain ⟨D, hD, rfl⟩ := presc_give hc hr hp
  exact of_decide_eq_true (onDeals_sound h hD) e

theorem fails_both (hg : c.Good) (hc : PreFree c) (hr : ∀ η, c.circ.reads sid η .give = [.pre 0]) {F : Faults}
    {ps : List (St → List Ac)}
    (h : playK c F ps State.init (fun σ => noLuckIn c σ && (falseTake c σ && falseGive c σ)) = true) :
    c.Fails F (c.PointsTrue Faults.none) ∧ c.Fails F (c.DecodedTrue Faults.none) :=
  ⟨fails_of_run hg hc h fun σ k => not_true_give hc hr σ (Bool.and_eq_true_iff.1 k).2,
    fails_of_run hg hc h fun σ k => not_decoded hc σ (Bool.and_eq_true_iff.1 k).1⟩

end Kings

end Control

end Gyre.Async
