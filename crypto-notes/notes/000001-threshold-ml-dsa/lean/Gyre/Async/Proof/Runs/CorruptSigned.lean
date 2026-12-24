import Gyre.Async.Proof.Model.BasicInv

set_option linter.unusedSectionVars false

namespace Gyre.Async
namespace Corrupt
open Gyre.Async.Basic

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]

def Wider (au au' : P → Signed P A → Bool) : Prop := ∀ q b, au q b = true → au' q b = true

theorem stmtOk_wider {au au' : P → Signed P A → Bool} (h : Wider au au') {s : Sid P A} {b j : ℕ} {st : Stmt P A}
    (hs : Ctx.stmtOk Faults.none au s b j st = true) : Ctx.stmtOk Faults.none au' s b j st = true := by
  simp only [Ctx.stmtOk, Bool.and_eq_true, Option.any_eq_true] at hs ⊢
  obtain ⟨h1, q, h2, h3⟩ := hs
  exact ⟨h1, q, h2, h q _ h3⟩

theorem signedBy_wider {au au' : P → Signed P A → Bool} (h : Wider au au') {r : Committee P} {js : List ℕ} {m : ℕ}
    {b : Signed P A} (hs : Ctx.signedBy au r js m b = true) : Ctx.signedBy au' r js m b = true := by
  simp only [Ctx.signedBy, Bool.and_eq_true, List.all_eq_true, Option.any_eq_true] at hs ⊢
  exact ⟨hs.1, fun j hj => (hs.2 j hj).imp fun q k => ⟨k.1, h q _ k.2⟩⟩

def AnswerOk (au : P → Signed P A → Bool) (s : Sid P A) : Pay P A → Prop
  | .answer b sts _ => ∀ z ∈ sts, Ctx.stmtOk Faults.none au s b z.1 z.2 = true
  | _ => True

def FactSigned (au : P → Signed P A → Bool) : Fact P A → Prop
  | .got s h pay => AnswerOk au s pay ∧ ∀ st, pay = .stmt st → Ctx.stmtOk Faults.none au s st.b h st = true
  | .made s _ pay => AnswerOk au s pay
  | _ => True

theorem answerOk_wider {au au' : P → Signed P A → Bool} (h : Wider au au') {s : Sid P A} {pay : Pay P A}
    (hp : AnswerOk au s pay) : AnswerOk au' s pay := by
  cases pay <;> first | trivial | exact fun z hz => stmtOk_wider h (hp z hz)

theorem factSigned_wider {au au' : P → Signed P A → Bool} (h : Wider au au') {y : Fact P A}
    (hy : FactSigned au y) : FactSigned au' y := by
  cases y with
  | got s j pay => exact ⟨answerOk_wider h hy.1, fun st e => stmtOk_wider h (hy.2 st e)⟩
  | made s l pay => exact answerOk_wider h hy
  | _ => trivial

theorem stmtsOf_ok {au : P → Signed P A → Bool} {x : Proc P A} (hx : ∀ y ∈ x.mem, FactSigned au y) {s : Sid P A}
    {b l : ℕ} {st : Stmt P A} (h : st ∈ Ctx.stmtsOf Faults.none au x s b l) :
    Ctx.stmtOk Faults.none au s b l st = true := by
  simp only [Ctx.stmtsOf, List.mem_flatMap] at h
  obtain ⟨y, hy, h⟩ := h
  split at h
  · split at h
    · rename_i e
      obtain ⟨rfl, rfl, rfl⟩ := e
      rw [List.mem_singleton.1 h]
      exact (hx _ hy).2 _ rfl
    · cases h
  · split at h
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 h
      have := (List.mem_filter.1 hz).2
      simp only [Bool.and_eq_true] at this
      exact this.2
    · cases h
  · cases h

theorem stmtsOf_wider {au au' : P → Signed P A → Bool} (h : Wider au au') {x : Proc P A}
    (hx : ∀ y ∈ x.mem, FactSigned au y) : Ctx.stmtsOf Faults.none au' x = Ctx.stmtsOf Faults.none au x := by
  funext s b l
  refine List.flatMap_congr fun y hy => ?_
  split
  · rfl
  · split
    · rename_i e
      obtain ⟨rfl, rfl⟩ := e
      congr 1
      refine List.filter_congr fun z hz => ?_
      have k := (hx _ hy).1 z hz
      by_cases e : z.1 = l
      · subst e
        rw [k, stmtOk_wider h k]
      · simp [e]
    · rfl
  · rfl

variable {c : Ctx K A P}

theorem act_wider {au au' : P → Signed P A → Bool} (h : Wider au au') {x : Proc P A}
    (hx : ∀ y ∈ x.mem, FactSigned au y) {a : Local P A} {r : Res P A} (ha : c.act Faults.none au x a = some r) :
    c.act Faults.none au' x a = some r := by
  have e1 := stmtsOf_wider h hx
  have e2 : Ctx.firstGood Faults.none au' x = Ctx.firstGood Faults.none au x := by
    funext s l i H; simp only [Ctx.firstGood, e1]
  have e3 : Ctx.countsGood Faults.none au' x = Ctx.countsGood Faults.none au x := by
    funext s j l i H; simp only [Ctx.countsGood, e2]
  have e4 : Ctx.goodCount Faults.none au' x = Ctx.goodCount Faults.none au x := by
    funext s j i H; simp only [Ctx.goodCount, e3]
  have e5 : Ctx.aboutNow Faults.none au' x = Ctx.aboutNow Faults.none au x := by
    funext s b j; simp only [Ctx.aboutNow, Ctx.saysDone, e3]
  cases a with
  | deal a =>
    cases a with
    | state s b l u => simpa only [Ctx.act, Ctx.actDealing, Ctx.actState, e5] using ha
    | ask s b i => simpa only [Ctx.act, Ctx.actDealing, Ctx.actAsk, e3, e4] using ha
    | answer s b j => simpa only [Ctx.act, Ctx.actDealing, Ctx.actAnswer, e2, e4] using ha
    | _ => exact ha
  | out a =>
    cases a with
    | holdOut o ro js =>
      simp only [Ctx.act, Ctx.actOut, Ctx.actHoldOut, none_apply, Bool.false_or, Bool.false_and, Bool.or_false,
        Bool.false_eq_true, if_false] at ha ⊢
      obtain ⟨hc, rfl⟩ := ite_some ha
      simp only [Bool.and_eq_true] at hc
      rw [if_pos]
      simp only [Bool.and_eq_true]
      exact ⟨⟨hc.1.1, signedBy_wider h hc.1.2⟩, hc.2⟩
    | _ => exact ha
  | _ => exact ha

theorem take_wider {au au' : P → Signed P A → Bool} (h : Wider au au') {x : Proc P A} {q : P} {m : Msg P A}
    (hne : c.take Faults.none au x q m ≠ []) : c.take Faults.none au' x q m = c.take Faults.none au x q m := by
  cases m with
  | frame fr =>
    obtain ⟨s, i, li, j, lj, pay⟩ := fr
    cases pay with
    | stmt st =>
      simp only [Ctx.take, Ctx.takeFrame] at hne ⊢
      split
      · rename_i e
        rw [if_pos e] at hne
        by_cases k : Ctx.stmtOk Faults.none au s st.b i st = true
        · rw [if_pos k, if_pos (stmtOk_wider h k)]
        · rw [if_neg k] at hne
          exact absurd rfl hne
      · rfl
    | _ => rfl
  | _ => rfl

theorem valid_wider {au au' : P → Signed P A → Bool} (h : Wider au au') {w : ℕ} {lg : Log P A} {e : Entry P A}
    (hv : c.valid Faults.none au w lg e = true) : c.valid Faults.none au' w lg e = true := by
  cases e with
  | deal s b sts =>
    simp only [Ctx.valid, none_apply, Bool.false_eq_true, if_false, Bool.and_eq_true, List.all_eq_true] at hv ⊢
    exact ⟨⟨hv.1.1, fun z hz => stmtOk_wider h (hv.1.2 z hz)⟩, hv.2⟩
  | fix s acks =>
    simp only [Ctx.valid, Ctx.fixOk, none_apply, Bool.false_eq_true, if_false, Bool.and_eq_true, List.all_eq_true,
      Option.any_eq_true, Bool.false_or, Bool.false_and, Bool.or_false] at hv ⊢
    exact ⟨hv.1, hv.2.1, fun z hz => (hv.2.2 z hz).imp fun q k => ⟨k.1, h q _ k.2⟩⟩
  | cert o js =>
    simp only [Ctx.valid, none_apply, Bool.false_or, Bool.and_eq_true] at hv ⊢
    exact ⟨hv.1, hv.2.1, signedBy_wider h hv.2.2⟩
  | _ => exact hv

theorem auth_step {F : Faults} {a : Act P A} {σ τ : State P A} (h : c.step F a σ = some τ) :
    Wider (c.auth σ) (c.auth τ) := by
  obtain ⟨l, hl, -⟩ := sigs_origin h
  intro q b hb
  simp only [Ctx.auth, hl, List.any_append, Bool.or_eq_true] at hb ⊢
  tauto

theorem signed_reach (hcor : ∀ q, c.cor q = false) : ∀ σ, c.Reachable Faults.none σ →
    ∀ x ∈ σ.procs, ∀ y ∈ x.mem, FactSigned (c.auth σ) y := by
  refine reach_induct c Faults.none (fun x hx => by simp [State.init] at hx) ?_
  intro σ τ act hR hs h x' hx' y hy
  have hw := auth_step h
  obtain ⟨a, ha⟩ := List.mem_iff_getElem?.1 hx'
  rcases mem_origin h ha hy with ⟨x, hx, hy⟩ | ⟨x, fs, hx, hA, hy⟩
  · exact factSigned_wider hw (hs x (List.mem_of_getElem? hx) y hy)
  have hxm := List.mem_of_getElem? (running_some.1 hx).1
  cases act with
  | loc a0 b =>
    obtain ⟨rfl, r, hr, rfl⟩ := hA
    have hk := act_kinds hr y hy
    have hτ : τ = σ.add a0 x r := by
      simp only [Ctx.step, hx, Option.bind_some, hr, Option.map_some] at h
      exact (Option.some.inj h).symm
    by_cases k1 : factKind y = 111 ∨ factKind y = 211
    · have : ∃ s b0 j, b = .deal (.answer s b0 j) := by
        rcases b with a | a | a | a | _ | _ | _ | _
        · cases a <;> first | exact ⟨_, _, _, rfl⟩ | (simp [actKinds, dealKinds] at hk; omega)
        · simp [actKinds, calcKinds] at hk; omega
        · simp [actKinds] at hk; omega
        · cases a <;> (simp [actKinds, outKinds] at hk; omega)
        all_goals (simp [actKinds] at hk; omega)
      obtain ⟨s, b0, j, rfl⟩ := this
      simp only [Ctx.act, Ctx.actDealing, Ctx.actAnswer, Option.bind_eq_some_iff] at hr
      obtain ⟨z, -, H, hH, pay, -, hr⟩ := hr
      have hb : H.b = b0 := by
        simp only [Proc.dealtHd, Proc.dealtAt, Option.map_eq_some_iff] at hH
        obtain ⟨⟨ks, H'⟩, hH, rfl⟩ := hH
        obtain ⟨u, -, hu⟩ := List.exists_of_findSome?_eq_some hH
        split at hu
        · split at hu
          · rename_i e
            cases hu
            exact e.2
          · cases hu
        · cases hu
      split at hr
      · obtain ⟨-, rfl⟩ := ite_some hr
        rw [List.mem_singleton.1 hy]
        refine factSigned_wider hw ?_
        have ok : ∀ ls lv, AnswerOk (c.auth σ) s (.answer b0 (List.filterMap (fun l =>
            (Ctx.firstGood Faults.none (c.auth σ) x s l z.1 H).map fun st => (l, st)) ls) lv) := fun ls lv u hu => by
          obtain ⟨l, -, hl⟩ := List.mem_filterMap.1 hu
          obtain ⟨st, hst, rfl⟩ := Option.map_eq_some_iff.1 hl
          exact hb ▸ stmtsOf_ok (hs x hxm) (List.mem_reverse.1 (List.mem_of_find?_eq_some hst))
        unfold toPosition
        split
        · exact ⟨ok _ [], fun st e => by cases e⟩
        · exact ok _ []
      · cases hr
    by_cases k2 : factKind y = 204
    · have : ∃ s b0 l u, b = .deal (.state s b0 l u) := by
        rcases b with a | a | a | a | _ | _ | _ | _
        · cases a <;> first | exact ⟨_, _, _, _, rfl⟩ | (simp [actKinds, dealKinds] at hk; omega)
        · simp [actKinds, calcKinds] at hk; omega
        · simp [actKinds] at hk; omega
        · cases a <;> (simp [actKinds, outKinds] at hk; omega)
        all_goals (simp [actKinds] at hk; omega)
      obtain ⟨s, b0, l, u, rfl⟩ := this
      simp only [Ctx.act, Ctx.actDealing, Ctx.actState, Option.bind_eq_some_iff] at hr
      obtain ⟨z, hz, hr⟩ := hr
      obtain ⟨-, rfl⟩ := ite_some hr
      obtain ⟨j1, j2, -⟩ := (loc_reach c σ hR x hxm).1 _ (live_some hz).2
      rcases List.mem_cons.1 hy with rfl | hy
      · trivial
      obtain ⟨l', -, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := mem_toAll hy
      · refine ⟨trivial, fun st e => ?_⟩
        cases e
        simp [Ctx.stmtOk, j2, party_positionIn j1, hτ, Ctx.auth, State.add]
      · trivial
    · cases y with
      | got s j pay => cases pay <;> first | (simp [factKind, payKind] at k1 k2; done) | exact ⟨trivial, fun st e => by cases e⟩
      | made s j pay => cases pay <;> first | trivial | simp [factKind, payKind] at k1
      | _ => trivial
  | arrive a0 idx =>
    obtain ⟨_, m, hm, hmx, rfl⟩ := hA
    refine factSigned_wider hw ?_
    cases y with
    | got s j pay =>
      refine ⟨?_, (take_keeps hy).1⟩
      obtain ⟨fr, hfr, rfl, rfl, rfl, -⟩ := take_got hy
      obtain ⟨z, hz, -, hok⟩ := net_reach c σ hR m (List.mem_of_getElem? hm)
      rw [show m.x = (x.party, .frame fr) from Prod.ext hmx hfr] at hok
      rcases hok.2.2.2 with e | e
      · rw [e]; trivial
      · exact hs z (List.mem_of_getElem? hz) _ ((loc_reach c σ hR z (List.mem_of_getElem? hz)).1 _ e)
    | made s j pay =>
      have := take_kinds _ hy
      cases pay <;> first | trivial | simp [factKind, payKind] at this
    | _ => trivial
  | inject a0 q m =>
    obtain ⟨_, hq, rfl⟩ := hA
    simp [hcor q, Faults.none] at hq
  | approve a0 t =>
    obtain ⟨_, _, rfl⟩ := hA
    rw [List.mem_singleton.1 hy]
    trivial
  | start => exact hA.elim
  | stop => exact hA.elim
  | read => exact hA.elim

end Corrupt
end Gyre.Async
