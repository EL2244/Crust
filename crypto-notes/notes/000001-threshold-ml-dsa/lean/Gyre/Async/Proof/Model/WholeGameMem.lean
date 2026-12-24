import Gyre.Async.Proof.Model.BasicGroup
import Gyre.Async.Proof.Model.DealingInv
import Gyre.Async.Proof.Model.OpeningEcho
import Gyre.Async.Proof.Model.OpeningMul

set_option linter.unusedSectionVars false

namespace Gyre.Async.Whole.Mem

open Gyre.Async.Opening

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]

def Started (m : List (Fact P A)) (s : Sid P A) (st : Step) (run : ℕ) : Prop := ∃ pub, Fact.used s st run pub ∈ m

variable (c : Ctx K A P)

def lenOn (s : Sid P A) (pub : Pub P A) (st : Step) : ℕ := (c.stepVals .none s pub st (c.truePt s 0)).length

def Sends (m : List (Fact P A)) (s : Sid P A) (j l : ℕ) : Pay P A → Prop
  | .toKing st _ => Started m s st 1 ∧ st ≠ .give
  | .shown st _ | .part st _ | .check st _ => Started m s st 1
  | .fromKing st run _ => Started m s st run ∧ (run = 2 → .king s st 2 ∈ m) ∧ (run = 1 → ∃ js, positionSet s.n js = true ∧
      2 * s.f + 1 ≤ js.length ∧ ∀ h ∈ js, ∃ xs, .got s h (.toKing st xs) ∈ m)
  | .proof st _ => Started m s st 2
  | .ends st run _ _ => Started m s st run
  | .proofEcho st run i pf => Started m s st run ∧ .proofEchoed s st run i pf ∈ m
  | .mulVec st xs salt => Started m s st 2 ∧ ∃ pf, .proved s st 2 j pf ∈ m ∧ pf.hashes[l - 1]? = some (xs, salt)
  | .sums st xs => ∃ (pub : Pub P A) (vec : ℕ → List A), .used s st 1 pub ∈ m ∧ c.modeOn .none s pub st = .mul ∧
      (∀ h ∈ groupOf s.f (Ctx.dealers .none s pub.deal) j, .got s h (.part st (vec h)) ∈ m) ∧
      xs = sumParts (groupOf s.f (Ctx.dealers .none s pub.deal) j)
        (kingVals (Ctx.dealers .none s pub.deal) (lenOn c s pub st) j).length vec
  | .digest dg => ∃ (pub : Pub P A) (vec : ℕ → List A), .used s dg.st 1 pub ∈ m ∧ c.modeOn .none s pub dg.st = .mul ∧
      (∀ k ∈ kings (Ctx.dealers .none s pub.deal) (lenOn c s pub dg.st), .got s k (.sums dg.st (vec k)) ∈ m) ∧
      dg = ⟨s, pub.deal, dg.st, joinSums (Ctx.dealers .none s pub.deal) (lenOn c s pub dg.st) vec⟩
  | _ => True

def Ok (m : List (Fact P A)) : Fact P A → Prop
  | .made s l pay => pay.Arith → ∃ j sh, .joined s j sh ∈ m ∧ Sends c m s j l pay
  | .got s h pay => pay.Arith → (∃ sh, .joined s h sh ∈ m ∧ Sends c m s h h pay) ∨
      (h ∈ s.members ∧ ∃ j sh, .joined s j sh ∈ m ∧ h ≠ j)
  | .king s st run => run = 2 → ∃ j sh js, .joined s j sh ∈ m ∧ positionSet s.n js = true ∧ js.length = 2 * s.f + 1 ∧
      ∀ h ∈ js, ∃ D pf xs salt, .took s st h j D pf xs ∈ m ∧ .got s h (.mulVec st xs salt) ∈ m
  | .proofEchoed s st run _ pf => (run = 1 → pf.hashes = [] ∧ pf.ts.length = 1 ∧
      ∃ dg, pf.dg = some dg ∧ .digestHeld dg ∈ m ∧ dg.sid = s ∧ dg.st = st) ∧ (run ≠ 1 → pf.dg = none) ∧
      Started m s st run
  | .digestEchoed dg => Sends c m dg.sid 0 0 (.digest dg)
  | .opened s st _ => Started m s st 1 ∨ Started m s st 2
  | _ => True

structure Inv (m : List (Fact P A)) : Prop where
  ok : ∀ z ∈ m, Ok c m z
  first : ∀ s h pay pay', .got s h pay ∈ m → .got s h pay' ∈ m → pay.Arith → pay'.name = pay.name →
    pay' = pay ∨ ∃ sh, .joined s h sh ∈ m

variable {c} {m m' : List (Fact P A)} {x : Proc P A} {s : Sid P A}

theorem Sends.mono (hm : m ⊆ m') {j l : ℕ} {pay : Pay P A} (h : Sends c m s j l pay) : Sends c m' s j l pay := by
  have st : ∀ {st run}, Started m s st run → Started m' s st run := fun ⟨p, k⟩ => ⟨p, hm k⟩
  cases pay
  case toKing => exact ⟨st h.1, h.2⟩
  case fromKing =>
    exact ⟨st h.1, fun e => hm (h.2.1 e), fun e => (h.2.2 e).imp fun _ k =>
      ⟨k.1, k.2.1, fun i hi => (k.2.2 i hi).imp fun _ g => hm g⟩⟩
  case proofEcho => exact ⟨st h.1, hm h.2⟩
  case mulVec => exact ⟨st h.1, h.2.imp fun _ k => ⟨hm k.1, k.2⟩⟩
  case sums =>
    obtain ⟨pub, vec, a, b, d, e⟩ := h
    exact ⟨pub, vec, hm a, b, fun h k => hm (d h k), e⟩
  case digest =>
    obtain ⟨pub, vec, a, b, d, e⟩ := h
    exact ⟨pub, vec, hm a, b, fun h k => hm (d h k), e⟩
  all_goals first | exact st h | trivial

theorem Ok.mono (hm : m ⊆ m') {z : Fact P A} (h : Ok c m z) : Ok c m' z := by
  cases z
  case made => exact fun a => (h a).imp fun _ k => k.imp fun _ k => ⟨hm k.1, k.2.mono hm⟩
  case got =>
    exact fun a => (h a).imp (fun ⟨sh, k⟩ => ⟨sh, hm k.1, k.2.mono hm⟩)
      fun ⟨k, j, sh, k1, k2⟩ => ⟨k, j, sh, hm k1, k2⟩
  case king =>
    intro e
    obtain ⟨j, sh, js, a, b, d, k⟩ := h e
    refine ⟨j, sh, js, hm a, b, d, fun i hi => ?_⟩
    obtain ⟨D, pf, xs, salt, k1, k2⟩ := k i hi
    exact ⟨D, pf, xs, salt, hm k1, hm k2⟩
  case proofEchoed =>
    refine ⟨fun e => ?_, h.2.1, h.2.2.imp fun _ k => hm k⟩
    obtain ⟨a, b, dg, k1, k2, k3⟩ := h.1 e
    exact ⟨a, b, dg, k1, hm k2, k3⟩
  case digestEchoed dg => exact Sends.mono (s := dg.sid) (j := 0) (l := 0) (pay := .digest dg) hm h
  case opened => exact h.imp (Exists.imp fun _ k => hm k) (Exists.imp fun _ k => hm k)
  all_goals trivial

theorem ok_kind {z : Fact P A} (h : Basic.factKind z ∉ [17, 18, 23, 26, 108, 109, 112, 208, 209, 212]) : Ok c m z := by
  cases z
  case made pay => exact fun a => absurd (by cases pay <;> first | exact a.elim | simp [Basic.factKind, Basic.payKind]) h
  case got pay => exact fun a => absurd (by cases pay <;> first | exact a.elim | simp [Basic.factKind, Basic.payKind]) h
  case king => exact absurd (by simp [Basic.factKind]) h
  case proofEchoed => exact absurd (by simp [Basic.factKind]) h
  case digestEchoed => exact absurd (by simp [Basic.factKind]) h
  case opened => exact absurd (by simp [Basic.factKind]) h
  all_goals trivial

theorem ok_toAll {j : ℕ} {sh : Share A} (hj : .joined s j sh ∈ m) {pay : ℕ → Pay P A}
    (hp : ∀ l ∈ s.members, Sends c m s j l (pay l)) : ∀ z ∈ toAll s j pay, Ok c m z := by
  intro z hz
  obtain ⟨l, hl, ⟨rfl, rfl⟩ | ⟨-, rfl⟩⟩ := Basic.mem_toAll hz
  · exact fun _ => Or.inl ⟨sh, hj, hp l hl⟩
  · exact fun _ => ⟨j, sh, hj, hp l hl⟩

theorem started_of_used {st : Step} {run : ℕ} (h : x.usedStep s st run = true) : Started x.mem s st run := by
  obtain ⟨z, hz, e⟩ := List.any_eq_true.1 h
  cases z <;> simp only [decide_eq_true_eq, Bool.false_eq_true] at e
  obtain ⟨rfl, rfl, rfl⟩ := e
  exact ⟨_, hz⟩

theorem mulOn_used {st : Step} {run : ℕ} {pub : Pub P A} (h : c.mulOn .none x s st run = some pub) :
    .used s st run pub ∈ x.mem ∧ c.modeOn .none s pub st = .mul := by
  obtain ⟨h1, h2⟩ := Option.filter_eq_some_iff.1 h
  exact ⟨startedOn_mem h1, (of_decide_eq_true h2).1⟩

theorem vecOf_sums {h : ℕ} {st : Step} {xs : List A} (hv : x.vecOf s h (20, some st, 1, 0) = some xs) :
    .got s h (.sums st xs) ∈ x.mem := by
  obtain ⟨pay, hp, e⟩ := Option.bind_eq_some_iff.1 hv
  obtain ⟨hm, hn⟩ := frame_mem hp
  cases pay <;> simp_all [Pay.name]

theorem positions_get {β : Type} (g : ℕ → β) {l : ℕ} (hl : l ∈ s.positions) : (s.positions.map g)[l - 1]? = some (g l) := by
  have := List.mem_range'_1.1 hl
  rw [List.getElem?_map, Sid.positions, List.getElem?_range' (by omega)]
  simp only [Option.map_some, one_mul]
  congr 2
  omega

theorem calc_ok {au : P → Signed P A → Bool} {a : Calc P A} {r : Res P A} (h : c.actCalc .none au x a = some r)
    (old : x.mem ⊆ m) (new : r.facts ⊆ m) : ∀ z ∈ r.facts, Ok c m z := by
  have oldS : ∀ {s st run}, Started x.mem s st run → Started m s st run := fun ⟨p, k⟩ => ⟨p, old k⟩
  have len : ∀ s pub st, c.listLen .none x s pub st = lenOn c s pub st := fun s pub st => stepVals_length ..
  have vecs : ∀ {s nm hs len h}, Ctx.hasVecs x s nm hs len = true → h ∈ hs →
      x.vecOf s h nm = some ((x.vecOf s h nm).getD []) := fun hv hh => by
    obtain ⟨v, e, -⟩ := (Option.any_eq_true _ _).1 (List.all_eq_true.1 hv _ hh)
    rw [e, Option.getD_some]
  cases a
  all_goals simp only [Ctx.actCalc, Ctx.actToKings, Ctx.actKing, Ctx.actOpened, Ctx.actShowPts, Ctx.actShowDec,
    Ctx.actPart, Ctx.actKingSum, Ctx.actDigestEcho, Ctx.actDigestHold, Ctx.actCheck, Ctx.actTake, Ctx.actFallback,
    Ctx.actMulSend, Ctx.actProofEcho, Ctx.actProofHold, Ctx.actEndsShow, Ctx.actEndsDec, Ctx.actMulKing, groupIn,
    Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq, Basic.none_apply,
    Bool.false_or, Bool.false_eq_true, if_false, Bool.and_eq_true] at h
  case toKings s st =>
    obtain ⟨y, hy, pub, -, hg, rfl⟩ := h
    refine List.forall_mem_cons.2 ⟨trivial, fun z hz => ?_⟩
    split_ifs at hz
    · rw [List.mem_singleton.1 hz]
      exact Or.inl ⟨pub, new (List.mem_cons_self ..)⟩
    · exact ok_toAll (old (live_spec hy).2)
        (fun _ _ => by exact ⟨⟨pub, new (List.mem_cons_self ..)⟩, of_decide_eq_true hg.1.1⟩) z hz
  case showPts s st =>
    obtain ⟨y, hy, pub, -, -, rfl⟩ := h
    refine List.forall_mem_cons.2 ⟨trivial, fun z hz => ?_⟩
    split_ifs at hz
    · rw [List.mem_singleton.1 hz]
      exact Or.inl ⟨pub, new (List.mem_cons_self ..)⟩
    · exact ok_toAll (old (live_spec hy).2) (fun _ _ => by exact ⟨pub, new (List.mem_cons_self ..)⟩) z hz
  case king s st js n =>
    obtain ⟨y, hy, hg, rfl⟩ := h
    obtain ⟨hjs, hq, hsome, -⟩ := decodes_spec hg.2
    exact List.forall_mem_cons.2 ⟨fun e => absurd e (by decide), ok_toAll (old (live_spec hy).2) fun _ _ => by
      exact ⟨oldS (started_of_used hg.1.1), fun e => absurd e (by decide),
        fun _ => ⟨js, hjs, hq, fun h hh => (hsome h hh).imp fun _ e => old (vecOf_toKing e)⟩⟩⟩
  case part s st =>
    obtain ⟨y, hy, pub, -, -, rfl⟩ := h
    intro z hz
    simp only [List.cons_append, List.mem_cons, List.mem_append] at hz
    rcases hz with rfl | ((hz | hz) | hz)
    · trivial
    · split_ifs at hz
      · rw [List.mem_singleton.1 hz]
        exact Or.inl ⟨pub, new (List.mem_cons_self ..)⟩
      · cases hz
    · obtain ⟨k, -, rfl⟩ := List.mem_map.1 hz
      split
      · subst_vars
        exact fun _ => Or.inl ⟨_, old (live_spec hy).2, pub, new (List.mem_cons_self ..)⟩
      · exact fun _ => ⟨_, _, old (live_spec hy).2, pub, new (List.mem_cons_self ..)⟩
    · split_ifs at hz
      · cases hz
      · rw [List.mem_singleton.1 hz]
        trivial
  case kingSum s st =>
    obtain ⟨y, hy, pub, hm, hg, rfl⟩ := h
    exact List.forall_mem_cons.2 ⟨fun e => absurd e (by decide), ok_toAll (old (live_spec hy).2) fun _ _ => by
      exact ⟨pub, _, old (mulOn_used hm).1, (mulOn_used hm).2, fun h hh => old (vecOf_part (vecs hg.2 hh)),
        by rw [len]; rfl⟩⟩
  case digestEcho s st =>
    obtain ⟨y, hy, pub, hm, hg, rfl⟩ := h
    rw [len] at hg ⊢
    refine List.forall_mem_cons.2 ⟨?_, ok_toAll (old (live_spec hy).2) fun _ _ => ?_⟩ <;>
      exact ⟨pub, _, old (mulOn_used hm).1, (mulOn_used hm).2, fun h hh => old (vecOf_sums (vecs hg.2 hh)), rfl⟩
  case check s st =>
    obtain ⟨y, hy, pub, hm, dg, -, -, rfl⟩ := h
    exact List.forall_mem_cons.2 ⟨trivial, ok_toAll (old (live_spec hy).2) fun _ _ => by
      exact ⟨pub, old (mulOn_used hm).1⟩⟩
  case take s st js =>
    obtain ⟨y, hy, pub, hm, dg, -, zs, -, -, rfl⟩ := h
    refine List.forall_mem_cons.2 ⟨trivial, List.forall_mem_cons.2 ⟨Or.inl ⟨pub, old (mulOn_used hm).1⟩,
      fun z hz => ?_⟩⟩
    obtain ⟨w, -, rfl⟩ := List.mem_map.1 hz
    trivial
  case mulSend s st salts =>
    obtain ⟨y, hy, pub, -, -, rfl⟩ := h
    refine List.forall_mem_cons.2 ⟨trivial, List.forall_mem_cons.2 ⟨trivial, fun z hz => ?_⟩⟩
    split at hz
    · split at hz
      · rw [List.mem_singleton.1 hz]
        exact Or.inr ⟨pub, new (List.mem_cons_self ..)⟩
      · cases hz
    · rcases List.mem_append.1 hz with hz | hz
      · exact ok_toAll (old (live_spec hy).2) (fun l hl => by
          exact ⟨⟨pub, new (List.mem_cons_self ..)⟩, _,
            new (List.mem_cons_of_mem _ (List.mem_cons_self ..)), positions_get _ (List.mem_of_mem_filter hl)⟩) z hz
      · exact ok_toAll (old (live_spec hy).2) (fun _ _ => by exact ⟨pub, new (List.mem_cons_self ..)⟩) z hz
  case proofEcho s st run j =>
    obtain ⟨y, hy, pub, hm, pf, -, ⟨hform, -⟩, rfl⟩ := h
    refine List.forall_mem_cons.2 ⟨?_, ok_toAll (old (live_spec hy).2) fun _ _ => by
      exact ⟨⟨pub, old (mulOn_used hm).1⟩, new (List.mem_cons_self ..)⟩⟩
    unfold Ctx.proofForm at hform
    refine ⟨fun e => ?_, fun e => ?_, pub, old (mulOn_used hm).1⟩
    · simp only [if_pos e, Basic.none_apply, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq,
        Option.any_eq_true] at hform
      obtain ⟨⟨-, a, b⟩, dg, hd, e⟩ := hform
      obtain ⟨k1, k2⟩ := Calc.heldDigest_mem hd
      exact ⟨a, b, dg, e, old k1, k2⟩
    · rw [if_neg e] at hform
      exact (of_decide_eq_true hform).1
  case endsShow s st run j =>
    obtain ⟨y, hy, pub, hm, pf, -, -, rfl⟩ := h
    exact List.forall_mem_cons.2 ⟨trivial, ok_toAll (old (live_spec hy).2) fun _ _ => by
      exact ⟨pub, old (mulOn_used hm).1⟩⟩
  case mulKing s st js n =>
    obtain ⟨y, hy, pub, hm, zs, hzs, ⟨⟨-, hjs⟩, hlen⟩, rfl⟩ := h
    obtain ⟨-, hlook⟩ := takes_spec hzs
    refine List.forall_mem_cons.2 ⟨fun _ => ⟨y.1, y.2, js, old (live_spec hy).2, hjs, of_decide_eq_true hlen,
      fun h hh => ?_⟩, List.forall_mem_append.2 ⟨fun z hz => ?_, ok_toAll (old (live_spec hy).2) fun _ _ => by
        exact ⟨⟨pub, old (mulOn_used hm).1⟩, fun _ => new (List.mem_cons_self ..), fun e => absurd e (by decide)⟩⟩⟩
    · obtain ⟨z, hz, hg⟩ := hlook h hh
      obtain ⟨⟨salt, k, -⟩, -⟩ := takeVec_spec (pf := z.1) (xs := z.2) hg
      exact ⟨pub.deals, z.1, z.2, salt, new (List.mem_cons_of_mem _ (List.mem_append_left _
        (List.mem_map.2 ⟨(h, z), lookup_mem hz, rfl⟩))), old k⟩
    · obtain ⟨w, -, rfl⟩ := List.mem_map.1 hz
      trivial
  case opened s st js cols =>
    obtain ⟨y, -, hg, rfl⟩ := h
    exact List.forall_mem_singleton.2 (Or.inl (oldS (started_of_used hg.1.1.1.1.1)))
  case mulTake s st js cols =>
    obtain ⟨y, -, hg, rfl⟩ := h
    exact List.forall_mem_singleton.2 (Or.inr (oldS (started_of_used hg.1.1.1.1.1)))
  case showDec s st js n =>
    obtain ⟨y, -, hg, rfl⟩ := h
    exact List.forall_mem_singleton.2 (Or.inl (oldS (started_of_used hg.1.1)))
  case digestHold s st =>
    obtain ⟨y, -, dg, -, -, rfl⟩ := h
    exact List.forall_mem_singleton.2 trivial
  case proofHold s st run j =>
    obtain ⟨y, -, pf, -, -, rfl⟩ := h
    exact List.forall_mem_singleton.2 trivial
  all_goals
    obtain ⟨y, hy, -, rfl⟩ := h
    exact List.forall_mem_singleton.2 trivial

theorem Inv.add (h : Inv c x.mem) {fs : List (Fact P A)} (hok : ∀ z ∈ fs, Ok c (fs ++ x.mem) z)
    (hgot : ∀ s i pay, .got s i pay ∈ fs → (∃ sh, .joined s i sh ∈ x.mem) ∨
      ((∀ pay', .got s i pay' ∈ fs → pay' = pay) ∧ ((∀ st, pay ≠ .stmt st) → x.frame s i pay.name = none))) :
    Inv c (fs ++ x.mem) := by
  have old : x.mem ⊆ fs ++ x.mem := List.subset_append_right _ _
  have kept : ∀ {s i pay}, .got s i pay ∈ x.mem → x.frame s i pay.name ≠ none := fun {s i pay} k e =>
    List.find?_eq_none.1 e pay (List.mem_filterMap.2 ⟨_, k, by simp⟩) (by simp)
  refine ⟨fun z hz => (List.mem_append.1 hz).elim (hok z) fun k => (h.ok z k).mono old,
    fun s i pay pay' k k' ha hn => ?_⟩
  have ns : ∀ st, pay ≠ .stmt st := fun st e => by subst e; exact ha
  have ns' : ∀ st, pay' ≠ .stmt st := fun st e => by
    subst e
    cases pay <;> first | exact ha.elim | simp [Pay.name] at hn
  rcases List.mem_append.1 k with k | k
  · rcases hgot s i pay k with ⟨sh, j⟩ | ⟨a, b⟩
    · exact Or.inr ⟨sh, old j⟩
    · rcases List.mem_append.1 k' with k' | k'
      · exact Or.inl (a _ k')
      · exact absurd (hn ▸ b ns) (kept k')
  · rcases List.mem_append.1 k' with k' | k'
    · rcases hgot s i pay' k' with ⟨sh, j⟩ | ⟨-, b⟩
      · exact Or.inr ⟨sh, old j⟩
      · exact absurd (hn ▸ b ns') (kept k)
    · exact (h.first s i pay pay' k k' ha hn).imp_right fun ⟨sh, j⟩ => ⟨sh, old j⟩

theorem act_ok {au : P → Signed P A → Bool} {b : Local P A} {r : Res P A} (h : Inv c x.mem)
    (hb : c.act .none au x b = some r) : Inv c (r.facts ++ x.mem) := by
  refine h.add (fun z hz => ?_) fun s i pay k => ?_
  · have hk := Basic.act_kinds hb z hz
    cases b
    case arith a => exact calc_ok (au := au) hb (List.subset_append_right _ _) (List.subset_append_left _ _) z hz
    case deal a =>
      refine ok_kind fun e => ?_
      cases a <;> simp only [Basic.actKinds, Basic.dealKinds, List.mem_cons, List.not_mem_nil, or_false] at hk e <;> omega
    case out a =>
      refine ok_kind fun e => ?_
      cases a <;> simp only [Basic.actKinds, Basic.outKinds, List.mem_cons, List.not_mem_nil, or_false] at hk e <;> omega
    all_goals
      refine ok_kind fun e => ?_
      simp only [Basic.actKinds, List.mem_cons, List.not_mem_nil, or_false] at hk e
      omega
  · obtain ⟨y, hy, rfl⟩ := Basic.act_got_own hb k
    exact Or.inl ⟨y.2, (live_spec hy).2⟩

theorem take_ok {au : P → Signed P A → Bool} {q : P} {g : Msg P A} (h : Inv c x.mem) :
    Inv c (c.take .none au x q g ++ x.mem) := by
  refine h.add (fun z hz => ?_) fun s i pay k => Or.inr ⟨fun pay' k' => ?_, fun ns => ?_⟩
  · rcases Echo.take_kinds hz with ⟨_, _, _, rfl⟩ | ⟨s, i, pay, rfl⟩ | ⟨_, _, _, rfl⟩
    · trivial
    · obtain ⟨fr, -, -, -, -, ⟨y, hy, -, hne⟩, hq, hl⟩ := Basic.take_got hz
      simp only [Basic.none_apply, Bool.false_or, decide_eq_true_eq] at hq hl
      exact fun _ => Or.inr ⟨List.mem_filter.2 ⟨Dealing.party_position hq, by simp [hl.1]⟩, y.1, y.2,
        List.mem_append_right _ (live_spec hy).2, hne⟩
    · trivial
  · obtain ⟨fr, rfl, -, -, rfl, -⟩ := Basic.take_got k
    obtain ⟨fr', e, -, -, rfl, -⟩ := Basic.take_got k'
    cases e
    rfl
  · simpa using (Basic.take_keeps k).2 ns

theorem inv_reach (c : Ctx K A P) : ∀ σ, c.Reachable .none σ → ∀ x ∈ σ.procs, Inv c x.mem := by
  refine Basic.reach_induct c .none (by simp [State.init]) fun σ σ' act _ I h x' hx' => ?_
  obtain ⟨a, ha⟩ := List.mem_iff_getElem?.1 hx'
  cases hn : σ.procs[a]? with
  | none =>
    rw [(Basic.step_new h hn ha).2.2.1]
    exact ⟨by simp, by simp⟩
  | some x =>
    have hM := I x (List.mem_of_getElem? hn)
    rcases Basic.step_row h hn ha with rfl | ⟨_, _, rfl⟩ | ⟨_, fs, rfl, hA⟩ | ⟨w, e, _, _, _, rfl⟩
    · exact hM
    · exact hM
    · cases act with
      | approve b t =>
        obtain ⟨-, -, rfl⟩ := hA
        exact hM.add (List.forall_mem_singleton.2 trivial) fun _ _ _ k => by simp at k
      | loc b l =>
        obtain ⟨-, r, hr, rfl⟩ := hA
        exact act_ok hM hr
      | arrive b idx =>
        obtain ⟨-, g, -, -, rfl⟩ := hA
        exact take_ok hM
      | inject b q g =>
        obtain ⟨-, -, rfl⟩ := hA
        exact take_ok hM
      | _ => exact hA.elim
    · exact hM

end Gyre.Async.Whole.Mem
