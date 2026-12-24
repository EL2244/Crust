import Gyre.Async.Witness.Control.KingsList
import Gyre.Async.Witness.Control.KingsRun

namespace Gyre.Async

namespace Control

namespace KingsFive

open Gyre.Async.Wit

def circFive : Circ Z Z ℕ :=
  { circ with
    prods := fun _ _ _ _ => [(one (.a 1 0 1), one (.a 1 0 0), one (.a 1 1 1)), (one (.a 1 0 1), one (.a 1 0 1), ⟨0, 0⟩)]
    zero := fun _ _ _ _ _ _ => .a 2 0 2
    mu := fun _ _ _ j g => .a 2 (j - 1) g
    runs := fun s η vals st => match st with
      | .pre _ => decide (s.n = 5 ∧ s.f = 1 ∧ 4 ≤ s.t)
      | st => circ.runs s η vals st }

def endsFive (j : ℕ) (pf : Proof ℕ Z) : ℕ → Form Z Z Wire
  | 0 => one (.a 1 0 1)
  | 1 =>
    let w := Kings.weights ((pf.dg.map (·.sums)).getD [])
    ⟨w 0 • LinearMap.proj (Wire.a 1 0 0) + w 1 • LinearMap.proj (Wire.a 1 0 1), 0⟩
  | _ => ⟨(LinearMap.proj (Wire.a 1 1 1) : (Wire → Z) →ₗ[Z] Z) - (j : Z) • LinearMap.proj (Wire.a 1 3 0), pf.ts.headD 0⟩

def ctxFive : Ctx Z Z ℕ :=
  { ctx with
    digestW := fun dg => Kings.weights dg.sums
    chkForms := fun _ _ _ _ j pf => endsFive j pf
    mulForms := fun _ _ _ _ _ _ _ => ⟨0, 0⟩
    circ := circFive }

theorem mulOn_five {s : Sd} {ys : List Shape} {vals : List (Step × List Z)} {k : ℕ} (h : ctxFive.MulOn s ys vals k) :
    k = 0 ∧ s.hd.kind = .keygen ∧ s.n = 5 ∧ s.f = 1 ∧ ys ≠ [] ∧ ∀ y ∈ ys, 3 ≤ y.eta := by
  obtain ⟨hk, -, hr, hne, hy⟩ := h
  have hr' : s.n = 5 ∧ s.f = 1 ∧ 4 ≤ s.t := of_decide_eq_true hr
  by_cases hg : s.hd.kind = .keygen
  · have : k < 1 := by simpa only [ctxFive, circFive, circ, hg, if_true] using hk
    exact ⟨by omega, hg, hr'.1, hr'.2.1, hne, fun y hy' => by have := hy y hy'; omega⟩
  · simp [ctxFive, circFive, circ, hg] at hk

theorem mulFresh_five : ∀ s ys vals vals' u u', ctxFive.UseIn s ys vals u → ctxFive.UseIn s ys vals' u' →
    (∃ b, Ctx.UseFrom u b ∧ ctxFive.InRows s ys b (ctxFive.useWire s ys u)) ∧
      (ctxFive.useWire s ys u = ctxFive.useWire s ys u' → u = u') := by
  intro s ys vals vals' u u' hu hu'
  have hz : ∀ {v k col g i}, ctxFive.UseIn s ys v (.zero k col g i) → k = 0 ∧ col = 0 ∧ g = 1 ∧ i = 1 := by
    rintro v k col g i ⟨h0, -, hc, h1, h2, h3, h4⟩
    obtain ⟨hk, -, -, hf, -⟩ := mulOn_five h0
    have hc' : col < (2 + s.f) / (s.f + 1) := hc
    rw [hf] at hc' h2 h4
    omega
  have hm : ∀ {v k j g}, ctxFive.UseIn s ys v (.mu k j g) → k = 0 ∧ 1 ≤ j ∧ j ≤ 5 ∧ g ≤ 1 := by
    rintro v k j g ⟨h0, -, hj, hg⟩
    obtain ⟨hk, -, hn, hf, -⟩ := mulOn_five h0
    have := List.mem_range'_1.1 (List.mem_filter.1 hj).1
    omega
  have hn : ∀ {v k i}, ctxFive.UseIn s ys v (.nu k i) → k = 0 ∧ i = 1 := by
    rintro v k i ⟨h0, h1, h2⟩
    obtain ⟨hk, -, -, hf, -⟩ := mulOn_five h0
    omega
  have two : ∀ {v k}, ctxFive.MulOn s ys v k → ctxFive.readsM s ys = true →
      ∃ y0 y1, ys = [y0, y1] ∧ 3 ≤ y1.eta := by
    intro v k h0 hr
    have hl := readsM_ctx (s := s) (ys := ys) hr
    match ys, hl, (mulOn_five h0).2.2.2.2.2 with
    | [y0, y1], _, hy => exact ⟨y0, y1, rfl, hy y1 (by simp)⟩
  refine ⟨?_, fun he => ?_⟩
  · cases u with
    | zero k col g i =>
      obtain ⟨y0, y1, rfl, hy⟩ := two hu.1 hu.2.1
      exact ⟨2, le_rfl, 0, 2, y1, rfl, by omega, rfl, (by omega : 0 < 5), by omega⟩
    | mu k j g =>
      have := hm hu
      obtain ⟨y0, y1, rfl, hy⟩ := two hu.1 hu.2.1
      exact ⟨2, le_rfl, j - 1, g, y1, rfl, by omega, rfl, (by omega : j - 1 < 5), by omega⟩
    | nu k i =>
      obtain ⟨-, hg, -, -, hne, hy⟩ := mulOn_five hu.1
      obtain ⟨y0, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
      refine ⟨1, rfl, 3, 0, y0, rfl, le_rfl, rfl, ?_, ?_⟩
      · simp [ctxFive, circFive, circ, hg]
      · have := hy y0 (by simp)
        omega
  · cases u <;> cases u' <;> simp only [Ctx.useWire, ctxFive, circFive, circ, Wire.a.injEq] at he
    case zero.zero =>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hz hu
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hz hu'
      rfl
    case zero.mu => have := hm hu'; omega
    case mu.zero => have := hm hu; omega
    case mu.mu k j g k' j' g' =>
      have h1 := hm hu
      have h2 := hm hu'
      obtain ⟨rfl, rfl, rfl⟩ : k = k' ∧ j = j' ∧ g = g' := by omega
      rfl
    case nu.nu =>
      obtain ⟨rfl, rfl⟩ := hn hu
      obtain ⟨rfl, rfl⟩ := hn hu'
      rfl
    all_goals omega

theorem oneUse_five : ∀ s η V, ∃ role, ctxFive.OneUse s η V role := by
  intro s η V
  refine ⟨roleOf s, fun hk r _ w hw => ?_, fun k hk hr => ?_, fun hs _ k hk => ⟨fun g hg => ?_, fun hg => ?_,
    fun _ _ _ _ _ _ => rfl⟩, Role.onPacks_of_unread fun _ _ => rfl⟩
  · simp only [ctxFive, circFive, circ, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> simp only [roleOf, hk]
  · have hg : s.hd.kind = .keygen := by
      by_contra h
      simp only [ctxFive, circFive, circ, h, if_false] at hk
      omega
    have hk0 : k = 0 := by simp only [ctxFive, circFive, circ, hg, if_true] at hk; omega
    have hf : s.f = 1 := (of_decide_eq_true hr).2.1
    subst hk0
    rw [if_pos (show ctxFive.circ.mode s η 0 = .mul by simp only [ctxFive, circFive, circ, hf, if_true])]
    have hx : ∀ r g, r < 3 → (one (.a 1 r g)).Serves (roleOf s) .secret := fun r g hr =>
      serves_one (by simp only [roleOf, hg]; rw [if_neg (by omega), if_neg (by omega)])
    refine ⟨fun i hi => ?_, List.forall_mem_cons.2 ⟨⟨.secret, trivial, hx 0 1 (by omega), hx 0 0 (by omega),
      hx 1 1 (by omega)⟩, List.forall_mem_singleton.2 ⟨.secret, trivial, hx 0 1 (by omega), hx 0 1 (by omega),
        fun _ _ _ _ => rfl⟩⟩⟩
    have hi1 : i = 1 := by rw [hf] at hi; simpa using hi
    subst hi1
    simp only [ctxFive, circFive, circ, roleOf, hg, if_true]
  · have hg1 := List.mem_range'_1.1 hg
    cases hkind : s.hd.kind with
    | sign => exact absurd hkind hs
    | keygen =>
      have h3 : 4 + k ≠ 3 := by omega
      have h4 : 4 ≤ 4 + k := by omega
      have e1 : 4 + k - 4 = k := by omega
      have e2 : g - 1 + 1 = g := by omega
      simp only [Ctx.coefWire, ctxFive, circFive, circ, hkind, if_true, roleOf, h3, h4, if_false, e1, e2]
    | reshare =>
      have hk0 : k = 0 := by simpa only [Sid.chunks', hkind, reduceCtorEq, if_false, Nat.lt_one_iff] using hk
      have e2 : g - 1 + 1 = g := by omega
      simp only [Ctx.coefWire, ctxFive, circFive, circ, hkind, reduceCtorEq, if_false, roleOf, hk0, e2]
  · match k with
    | 0 => exact serves_one (w := .a 1 1 1) (by simp [roleOf, hg])
    | 1 => exact serves_one (w := .a 1 1 0) (by simp [roleOf, hg])
    | k + 2 => exact serves_one (w := .a 1 2 0) (by simp [roleOf, hg])

theorem goodFive : ctxFive.Good :=
  { good with
    chkComplete := by
      intro s η pub k j dg x h _
      have hf : s.f = 1 := f_of_mul (η := η) (k := k) h
      simp [Ctx.endsMeet, Ctx.chkEnds, Ctx.mkCheck, Ctx.chkPoint, Ctx.preVals, weighted, onFirst, ctxFive, circFive, ctx,
        circ, hf, endsFive, one, Form.ev, List.range_succ, Kings.weights]
      ring
    mulComplete := by
      intro s ys pub k j x salts _
      simp [Ctx.endsMeet, Ctx.endVals, ctxFive, Form.ev]
    mulFresh := Ctx.mulFresh_of_wires mulFresh_five
    oneUse := oneUse_five }

theorem preFreeFive : PreFree ctxFive := preFree

def committee : Committee ℕ := ⟨[3, 0, 1, 2, 4], 1, 4⟩

def sid : Sd := ⟨⟨0, .keygen, committee, 5, 1, [some 9, some 0, some 1, some 2, some 3]⟩, []⟩

variable {σ : St}

def trueVals (D : Stmts ℕ Z) : List Z :=
  padded sid.f (ctxFive.stepVals Faults.none sid (Kings.pubOn D) (.pre 0) (ctxFive.truePt sid 0))

theorem presc_plain {st : Step} {pub : Pub ℕ Z} (h : ctxFive.Prescribed Faults.none σ sid st pub)
    (hn : st.needs = none) (ht : st.attemptNo = none) :
    σ.Had (.held (.deal sid 1 pub.deal)) ∧ pub = ⟨[pub.deal], [], none, pub.vals⟩ ∧
      pub.vals.map (·.1) = ctxFive.circ.reads sid (ctxFive.shape Faults.none sid 1 pub.deal) st := by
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

theorem presc_pre {pub : Pub ℕ Z} (h : ctxFive.Prescribed Faults.none σ sid (.pre 0) pub) :
    ∃ D, σ.Had (.held (.deal sid 1 D)) ∧ pub = Kings.pubOn D := by
  obtain ⟨h1, h2, h3⟩ := presc_plain h rfl rfl
  rw [preFreeFive, List.map_eq_nil_iff] at h3
  exact ⟨_, h1, by rw [h2, h3]; rfl⟩

theorem presc_give {pub : Pub ℕ Z} (h : ctxFive.Prescribed Faults.none σ sid .give pub) :
    ∃ D, σ.Had (.held (.deal sid 1 D)) ∧ pub = ⟨[D], [], none, [(.pre 0, trueVals D)]⟩ := by
  obtain ⟨h1, h2, h3⟩ := presc_plain h rfl rfl
  obtain ⟨⟨u, xs⟩, e, hu⟩ := List.map_eq_singleton_iff.1 (h3.trans (rfl : _ = [Step.pre 0]))
  obtain rfl : u = .pre 0 := hu
  have ht : ctxFive.TrueOpen Faults.none sid pub.deal pub.msgs pub.acks (.pre 0) xs :=
    h.2.2.2.1 (.pre 0, xs) (by rw [e]; exact List.mem_singleton_self _)
  have hx : xs = trueVals pub.deal := by
    generalize pub.deal = D, pub.msgs = ms, pub.acks = acks at ht
    cases ht with
    | @mk _ vals j _ hn _ _ hx =>
      have e0 : ctxFive.needsOn Faults.none sid D ms vals (.pre 0) = some (0, []) := by
        simp [Ctx.needsOn, Ctx.needs, Ctx.needList, Step.attemptNo, Ctx.servedBy, preFreeFive sid]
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

def falseTake (σ : St) : Bool :=
  (σ.procs[0]?).any fun x => (x.openedAt sid (.pre 0)).any fun xs =>
    x.has (.opened sid (.pre 0) xs) && onDeals σ fun D => decide (xs ≠ trueVals D)

theorem not_decoded (σ : St) (h : falseTake σ = true) : ¬ ctxFive.DecodedTrue Faults.none σ := fun k => by
  obtain ⟨x, hx, h⟩ := (Option.any_eq_true _ _).1 h
  obtain ⟨xs, -, h⟩ := (Option.any_eq_true _ _).1 h
  rw [Bool.and_eq_true] at h
  obtain ⟨pub, hp, e⟩ := k.1 sid _ xs ⟨x, List.mem_of_getElem? hx, of_decide_eq_true h.1⟩
  obtain ⟨D, hD, rfl⟩ := presc_pre hp
  exact of_decide_eq_true (onDeals_sound h.2 hD) e

def falseGive (σ : St) : Bool :=
  σ.net.any fun y => decide (y.p = 0) && match y.x.2 with
    | .give s j v => decide (s = sid ∧ j = 1) && onDeals σ fun D => decide (v ≠
        ctxFive.giveVals Faults.none sid ⟨[D], [], none, [(.pre 0, trueVals D)]⟩ 1 (ctxFive.truePt sid 2))
    | _ => false

theorem position_two {i : ℕ} (hi : sid.party i = some 0) : i = 2 := by
  match i, hi with
  | 2, _ => rfl
  | 0, hi | 1, hi | 3, hi | 4, hi | 5, hi => exact absurd hi (by decide)
  | i + 6, hi => cases hi

theorem not_true_give (σ : St) (h : falseGive σ = true) : ¬ ctxFive.PointsTrue Faults.none σ := fun k => by
  obtain ⟨⟨pid, p, q, m⟩, hy, h⟩ := List.any_eq_true.1 h
  cases m <;> simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true, and_false] at h
  obtain ⟨rfl, ⟨rfl, rfl⟩, h⟩ := h
  refine (k sid).1 (Or.inr ⟨_, hy, 1, _, rfl, ?_⟩)
  rintro ⟨-, i, pub, hi, hp, e⟩
  obtain rfl : i = 2 := position_two hi
  obtain ⟨D, hD, rfl⟩ := presc_give hp
  exact of_decide_eq_true (onDeals_sound h hD) e

end KingsFive

end Control

end Gyre.Async
