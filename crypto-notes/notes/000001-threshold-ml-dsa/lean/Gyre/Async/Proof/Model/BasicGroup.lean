import Gyre.Async.Proof.Model.BasicAct
import Gyre.Async.Proof.Model.OutputActs
import Gyre.Async.Statement.Model.Taken

set_option linter.unusedSectionVars false

namespace Gyre.Async

namespace Basic

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]

def dealKinds : DealAct P A → List ℕ
  | .deal .. => [6, 7, 8, 9, 101]
  | .good .. => [8, 9]
  | .state .. => [12, 104, 204]
  | .ask .. => [110, 210]
  | .answer .. => [111, 211]
  | .forward .. => [103, 203]
  | .rebuild .. => [9, 10, 13, 105, 205]
  | .confirm .. => [13]
  | .help .. => [106, 206]
  | .relay .. => [113, 213]
  | .helped .. => [9]

def calcKinds : List ℕ := [16, 17, 18, 23, 24, 25, 26, 27, 108, 109, 112, 208, 209, 212]

def outKinds : OutAct P A → List ℕ
  | .give .. => [16, 19]
  | .decode .. => [20]
  | .ack _ => [21]
  | .endorse _ => [21]
  | .holdOut .. => [1]

def actKinds : Local P A → List ℕ
  | .deal a => dealKinds a
  | .arith _ => calcKinds
  | .attempts _ => [22]
  | .out a => outKinds a
  | .join _ => [2]
  | .echo .. => [14, 107, 207]
  | .hold .. => [15]
  | .send .. => [3]

variable {c : Ctx K A P} {F : Faults} {au : P → Signed P A → Bool} {x : Proc P A} {r : Res P A}

def May (c : Ctx K A P) (F : Faults) (x : Proc P A) (L : List ℕ) (s : Sid P A) (j : ℕ) : Fact P A → Prop
  | .got s' l pay => s' = s ∧ l = j ∧ 200 + payKind pay ∈ L
  | .made s' _ pay => s' = s ∧ 100 + payKind pay ∈ L
  | .used s' st run pub => s' = s ∧ c.gate F x s st run = some pub ∧ 16 ∈ L
  | z => factKind z ∈ L

theorem groupAdds_of {L : List ℕ} {s : Sid P A} {y : ℕ × Share A} (hy : c.live x s = some y)
    (hp : ∀ q fr, (q, Msg.frame fr) ∉ r.posts) (h : ∀ z ∈ r.facts, May c F x L s y.1 z) : GroupAdds c F x L r where
  kinds z hz := by
    have hm := h z hz
    cases z <;> first | exact hm | exact hm.2.2 | exact hm.2
  frames := hp
  got s' l pay hz := by
    obtain ⟨rfl, rfl, -⟩ := h _ hz
    exact ⟨y, hy, rfl⟩
  made s' l pay hz := by
    obtain ⟨rfl, -⟩ := h _ hz
    exact ⟨y, hy⟩
  used s' st run pub hz := by
    obtain ⟨rfl, h2, -⟩ := h _ hz
    exact ⟨⟨y, hy⟩, h2⟩

theorem may_toPosition {L : List ℕ} {s : Sid P A} {j l : ℕ} {pay : Pay P A} : May c F x L s j (toPosition s j l pay) ↔
    (l = j → 200 + payKind pay ∈ L) ∧ (l ≠ j → 100 + payKind pay ∈ L) := by
  unfold toPosition
  split <;> simp [May, *]

theorem deal_adds {a : DealAct P A} (h : c.actDealing F au x a = some r) :
    GroupAdds c F x (dealKinds a) r ∧ r.posts = [] ∧ ∀ b ∈ r.sigs, ∃ st, b = .stmt st ∧ .said st ∈ r.facts := by
  cases a <;>
    simp only [Ctx.actDealing, Ctx.actDeal, Ctx.actGood, Ctx.actState, Ctx.actAsk, Ctx.actAnswer, Ctx.actForward,
      Ctx.actRebuild, Ctx.actConfirm, Ctx.actHelp, Ctx.actRelay, Ctx.actHelped, Option.bind_eq_some_iff] at h <;>
    obtain ⟨y, hy, h⟩ := h <;>
    (repeat' (first
      | (obtain rfl := Option.some.inj h)
      | (split at h)
      | (simp only [Option.bind_eq_some_iff] at h)
      | (obtain ⟨_, _, h⟩ := h)
      | (cases h))) <;>
    refine ⟨groupAdds_of hy (by simp) ?_, rfl, by simp⟩ <;>
    (try simp only [List.forall_mem_append, List.forall_mem_cons, List.forall_mem_map, forall_mem_toAll,
      Ctx.goodFacts, may_toPosition]) <;>
    simp [May, factKind, dealKinds, payKind]

theorem deal_dealt {a : DealAct P A} (h : c.actDealing F au x a = some r) {s : Sid P A} {keys : List (List A)}
    {H : Header P A} (hd : .dealt s keys H ∈ r.facts) (hF : F Flag.noDealGate = false) :
    (∃ y, c.live x s = some y) ∧ (F Flag.dealTwice = true ∨ x.dealtHd s H.b = none) ∧
      ∀ s' keys' H', .dealt s' keys' H' ∈ r.facts → s' = s ∧ keys' = keys ∧ H' = H := by
  cases a with
  | deal s0 b keys0 N =>
    simp only [Ctx.actDealing, Ctx.actDeal, Option.bind_eq_some_iff] at h
    obtain ⟨y, hy, prev, hprev, h⟩ := h
    obtain ⟨hc, rfl⟩ := ite_some h
    simp only [List.cons_append, List.mem_cons, Fact.dealt.injEq, reduceCtorEq, List.nil_append, List.mem_map,
      and_false, exists_false, or_false] at hd ⊢
    obtain ⟨rfl, rfl, rfl⟩ := hd
    refine ⟨⟨y, hy⟩, ?_, fun _ _ _ h' => h'⟩
    obtain ⟨ds, hds, rfl⟩ := Option.map_eq_some_iff.1 hprev
    have hlen := (mapM_range' hds).1
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at hc
    have hb : ∀ c' : Ctx K A P, (c'.mkHeader s y.1 (c.shapes F s ds) N keys y.2).b = b := fun c' => by
      have h1 : 1 ≤ b := by rcases hc.2 with (h | h) | h <;> omega
      simp only [Header.b, Ctx.mkHeader, Ctx.shapes, List.length_map, List.length_zipIdx, hlen]
      omega
    rw [hb]
    exact hc.1.1.1.1
  | _ =>
    have := (deal_adds h).1.kinds _ hd
    simp [factKind, dealKinds] at this

theorem out_adds {a : OutAct P A} (h : c.actOut F au x a = some r) : GroupAdds c F x (outKinds a) r := by
  obtain ⟨h1, h2, -⟩ := Output.actOut_adds h
  have key : (∀ z ∈ r.facts, factKind z ∈ outKinds a) ∧ ∀ s st run pub, .used s st run pub ∈ r.facts →
      (∃ y, c.live x s = some y) ∧ c.gate F x s st run = some pub := by
    cases a with
    | give s j =>
      obtain ⟨y, pub, q, hy, hg, -, rfl⟩ := Output.actGive_some h
      refine ⟨?_, fun s' st run pub' hz => ?_⟩
      · simp only [List.forall_mem_cons, forall_mem_ite]
        simp [factKind, outKinds]
      · rcases List.mem_cons.1 hz with hz | hz
        · cases hz
          exact ⟨⟨y, hy⟩, hg⟩
        · split at hz <;> simp at hz
    | decode s js =>
      obtain ⟨-, -, -, -, rfl⟩ := Output.actDecode_some h
      simp [factKind, outKinds]
    | ack s =>
      obtain ⟨j, v, -, -, -, h⟩ := Output.actAck_some h
      rw [Output.signObj_some h]
      simp [factKind, outKinds]
    | endorse s =>
      obtain ⟨y, acks, z, -, -, -, h⟩ := Output.actShow_some h
      rw [Output.signObj_some h]
      simp [factKind, outKinds]
    | holdOut o ro js =>
      obtain ⟨-, -, rfl⟩ := Output.actHoldOut_some h
      simp [factKind, outKinds]
  exact ⟨key.1, fun q fr hp => h2 _ hp fr rfl, fun s l pay hz => (h1 _ hz).elim, fun s l pay hz => (h1 _ hz).elim,
    key.2⟩

theorem calc_adds {a : Calc P A} (h : c.act F au x (.arith a) = some r) :
    GroupAdds c F x calcKinds r ∧ r.posts = [] ∧ r.sigs = [] := by
  obtain ⟨y, hy, hA⟩ := Calc.adds (au := au) (a := a) h
  refine ⟨⟨fun z hz => ?_, by simp [hA.posts], fun s l pay hz => ?_, fun s l pay hz => ?_, fun s st run pub hz => ?_⟩,
    hA.posts, hA.sigs⟩
  · have := hA.arith z hz
    cases z with
    | made s l pay => cases pay <;> simp_all [Fact.Arith, Pay.Arith, factKind, payKind, calcKinds]
    | got s l pay => cases pay <;> simp_all [Fact.Arith, Pay.Arith, factKind, payKind, calcKinds]
    | _ => simp_all [Fact.Arith, factKind, calcKinds]
  · obtain ⟨rfl, rfl⟩ := hA.got hz
    exact ⟨y, hy, rfl⟩
  · obtain ⟨rfl, -⟩ := hA.made hz
    exact ⟨y, hy⟩
  · obtain ⟨rfl, hg⟩ := hA.used hz
    exact ⟨⟨y, hy⟩, hg⟩

theorem attempt_adds {a : AttemptAct P A} (h : c.act F au x (.attempts a) = some r) :
    GroupAdds c F x [22] r ∧ r.posts = [] ∧ r.sigs = [] := by
  obtain ⟨s, b, y, j, sg, -, hy, -, rfl⟩ := Calc.attempt_adds (au := au) (a := a) h
  exact ⟨groupAdds_of hy (by simp) (by simp [May, factKind]), rfl, rfl⟩

variable {b : Local P A}

theorem act_cases (h : c.act F au x b = some r) : GroupAdds c F x (actKinds b) r ∨
    (∃ s, b = .join s ∧ c.actJoin F x s = some r) ∨ (∃ s k, b = .echo s k ∧ c.actEcho F x s k = some r) ∨
    (∃ s k, b = .hold s k ∧ c.actHold F x s k = some r) ∨
    ∃ s l pay, b = .send s l pay ∧ c.actSend F x s l pay = some r := by
  cases b with
  | deal a => exact .inl (deal_adds h).1
  | arith a => exact .inl (calc_adds h).1
  | attempts a => exact .inl (attempt_adds h).1
  | out a => exact .inl (out_adds h)
  | join s => exact .inr (.inl ⟨s, rfl, h⟩)
  | echo s k => exact .inr (.inr (.inl ⟨s, k, rfl, h⟩))
  | hold s k => exact .inr (.inr (.inr (.inl ⟨s, k, rfl, h⟩)))
  | send s l pay => exact .inr (.inr (.inr (.inr ⟨s, l, pay, rfl, h⟩)))

theorem act_kinds (h : c.act F au x b = some r) : ∀ y ∈ r.facts, factKind y ∈ actKinds b := by
  rcases act_cases h with hG | ⟨s, rfl, h⟩ | ⟨s, k, rfl, h⟩ | ⟨s, k, rfl, h⟩ | ⟨s, l, pay, rfl, h⟩
  · exact hG.kinds
  · obtain ⟨j, sh, -, -, -, -, -, -, rfl⟩ := actJoin_some h
    simp [factKind, actKinds]
  · obtain ⟨y, e, -, -, -, -, rfl⟩ := actEcho_some h
    simp only [List.forall_mem_cons, forall_mem_toAll]
    simp [factKind, actKinds, payKind]
  · obtain ⟨y, e, -, -, -, -, -, rfl⟩ := actHold_some h
    simp [factKind, actKinds]
  · obtain ⟨y, -, -, -, -, rfl⟩ := actSend_some h
    simp [factKind, actKinds]

theorem act_got_own (h : c.act F au x b = some r) {s : Sid P A} {l : ℕ} {pay : Pay P A}
    (hy : .got s l pay ∈ r.facts) : ∃ y, c.live x s = some y ∧ l = y.1 := by
  have hk := act_kinds h _ hy
  rcases act_cases h with hG | ⟨s, rfl, -⟩ | ⟨s0, k, rfl, h⟩ | ⟨s, k, rfl, -⟩ | ⟨s, l, pay, rfl, -⟩
  · exact hG.got _ _ _ hy
  · simp only [factKind, actKinds, List.mem_singleton] at hk
    omega
  · obtain ⟨y, e, hy0, -, -, -, rfl⟩ := actEcho_some h
    rcases List.mem_cons.1 hy with hy | hy
    · cases hy
    · obtain ⟨l', _, ⟨_, hm⟩ | ⟨_, hm⟩⟩ := mem_toAll hy
      · cases hm
        exact ⟨y, hy0, rfl⟩
      · cases hm
  all_goals
    simp only [factKind, actKinds, List.mem_singleton] at hk
    omega

theorem act_post_frame (h : c.act F au x b = some r) {q : P} {fr : Frame P A} (hp : (q, Msg.frame fr) ∈ r.posts)
    (hF : F Flag.sendAnyParty = false := by rfl) :
    (∃ sh, .joined fr.sid fr.src sh ∈ r.facts ++ x.mem) ∧ fr.srcLife = (fr.sid.life fr.src).getD 0 ∧
      fr.dstLife = (fr.sid.life fr.dst).getD 0 ∧ fr.sid.party fr.dst = some q ∧
      (fr.pay = .hello ∨ .sent fr.sid fr.dst fr.pay ∈ r.facts) := by
  rcases act_cases h with hG | ⟨s, rfl, h⟩ | ⟨s, k, rfl, h⟩ | ⟨s, k, rfl, h⟩ | ⟨s, l, pay, rfl, h⟩
  · exact absurd hp (hG.frames _ _)
  · obtain ⟨j, sh, _, _, _, _, _, _, rfl⟩ := actJoin_some h
    obtain ⟨l, _, he⟩ := List.mem_filterMap.1 hp
    obtain ⟨q', hq', he⟩ := Option.map_eq_some_iff.1 he
    simp only [Prod.mk.injEq, Msg.frame.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨⟨sh, by simp⟩, rfl, rfl, hq', Or.inl rfl⟩
  · obtain ⟨y, e, -, -, -, -, rfl⟩ := actEcho_some h
    simp at hp
  · obtain ⟨y, e, -, -, -, -, -, rfl⟩ := actHold_some h
    simp at hp
  · obtain ⟨y, hy, _, _, _, rfl⟩ := actSend_some h
    simp only [hF, Bool.false_eq_true, ↓reduceIte, List.append_nil, Option.mem_toList] at hp
    obtain ⟨q', hq', he⟩ := Option.map_eq_some_iff.1 hp
    simp only [Prod.mk.injEq, Msg.frame.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨⟨y.2, List.mem_append_right _ (live_some hy).2⟩, rfl, rfl, hq', Or.inr (by simp)⟩

theorem act_post_out (h : c.act F au x b = some r) {q : P} {m : Msg P A} (hp : (q, m) ∈ r.posts)
    (hm : ∀ fr, m ≠ .frame fr) (hF : F Flag.sendAnyParty = false := by rfl) : ∃ a, b = .out a := by
  cases b with
  | out a => exact ⟨a, rfl⟩
  | deal a => simp [(deal_adds h).2.1] at hp
  | arith a => simp [(calc_adds h).2.1] at hp
  | attempts a => simp [(attempt_adds h).2.1] at hp
  | join s =>
    obtain ⟨j, sh, -, -, -, -, -, -, rfl⟩ := actJoin_some h
    obtain ⟨l, _, he⟩ := List.mem_filterMap.1 hp
    obtain ⟨q', -, he⟩ := Option.map_eq_some_iff.1 he
    exact absurd (Prod.mk.inj he).2.symm (hm _)
  | echo s k =>
    obtain ⟨y, e, -, -, -, -, rfl⟩ := actEcho_some h
    simp at hp
  | hold s k =>
    obtain ⟨y, e, -, -, -, -, -, rfl⟩ := actHold_some h
    simp at hp
  | send s l pay =>
    obtain ⟨y, -, -, -, -, rfl⟩ := actSend_some h
    simp only [hF, Bool.false_eq_true, ↓reduceIte, List.append_nil, Option.mem_toList] at hp
    obtain ⟨q', -, he⟩ := Option.map_eq_some_iff.1 hp
    exact absurd (Prod.mk.inj he).2.symm (hm _)

theorem act_post_give (h : c.act Faults.none au x b = some r) {q : P} {s : Sid P A} {j : ℕ} {v : Share A}
    (hp : (q, Msg.give s j v) ∈ r.posts) : ∃ pub, .used s .give 1 pub ∈ r.facts ∧ s.party' j = some q := by
  obtain ⟨a, rfl⟩ := act_post_out h hp (by simp)
  cases a with
  | give s0 j0 =>
    obtain ⟨y, pub, q0, -, -, hq, rfl⟩ := Output.actGive_some h
    simp only [none_apply, Bool.false_eq_true, ↓reduceIte, List.mem_singleton, Prod.mk.injEq, Msg.give.injEq] at hp
    obtain ⟨rfl, rfl, rfl, -⟩ := hp
    exact ⟨pub, by simp, hq⟩
  | decode s0 js =>
    obtain ⟨-, -, -, -, rfl⟩ := Output.actDecode_some h
    simp at hp
  | ack s0 =>
    obtain ⟨j, v, -, -, -, h⟩ := Output.actAck_some h
    rw [Output.signObj_some h] at hp
    cases (mem_toParties hp).1
  | endorse s0 =>
    obtain ⟨y, acks, z, -, -, -, h⟩ := Output.actShow_some h
    rw [Output.signObj_some h] at hp
    cases (mem_toParties hp).1
  | holdOut o ro js =>
    obtain ⟨-, -, rfl⟩ := Output.actHoldOut_some h
    simp at hp

theorem act_post_obj (h : c.act Faults.none au x b = some r) {q q' : P} {g : Signed P A}
    (hp : (q, Msg.obj q' g) ∈ r.posts) : q' = x.party ∧ .obj x.party g ∈ r.facts := by
  obtain ⟨a, rfl⟩ := act_post_out h hp (by simp)
  cases a with
  | give s0 j0 =>
    obtain ⟨y, pub, q0, -, -, hq, rfl⟩ := Output.actGive_some h
    simp at hp
  | decode s0 js =>
    obtain ⟨-, -, -, -, rfl⟩ := Output.actDecode_some h
    simp at hp
  | ack s0 =>
    obtain ⟨j, v, -, -, -, h⟩ := Output.actAck_some h
    rw [Output.signObj_some h] at hp ⊢
    cases (mem_toParties hp).1
    simp
  | endorse s0 =>
    obtain ⟨y, acks, z, -, -, -, h⟩ := Output.actShow_some h
    rw [Output.signObj_some h] at hp ⊢
    cases (mem_toParties hp).1
    simp
  | holdOut o ro js =>
    obtain ⟨-, -, rfl⟩ := Output.actHoldOut_some h
    simp at hp

theorem take_kinds {q : P} {m : Msg P A} :
    ∀ y ∈ c.take F au x q m, factKind y = 7 ∨ factKind y = 19 ∨ 200 ≤ factKind y := by
  intro y hy
  cases m with
  | frame fr => rcases takeFrame_kinds y hy with ⟨H, rfl⟩ | rfl <;> simp [factKind]
  | give s j v =>
    rw [(Output.takeGive_mem hy).1]
    simp [factKind]
  | obj q b => cases hy

theorem take_got {q : P} {m : Msg P A} {s : Sid P A} {h : ℕ} {pay : Pay P A} (hy : .got s h pay ∈ c.take F au x q m) :
    ∃ fr, m = .frame fr ∧ fr.sid = s ∧ fr.src = h ∧ fr.pay = pay ∧
      (∃ y, c.live x s = some y ∧ y.1 = fr.dst ∧ h ≠ y.1) ∧
      (F Flag.frameAnySender || decide (s.party h = some q)) = true ∧
      (F Flag.frameAnyLife || decide (s.life h = some fr.srcLife ∧ s.life fr.dst = some fr.dstLife)) = true := by
  cases m with
  | frame fr =>
    rcases takeFrame_kinds _ hy with ⟨H, e⟩ | e
    · cases e
    · cases e
      exact ⟨fr, rfl, rfl, rfl, rfl, takeFrame_tests hy⟩
  | give s0 j v => cases (Output.takeGive_mem hy).1
  | obj q0 b => cases hy

theorem take_keeps {q : P} {m : Msg P A} {s : Sid P A} {h : ℕ} {pay : Pay P A}
    (hy : .got s h pay ∈ c.take F au x q m) :
    (∀ st, pay = .stmt st → Ctx.stmtOk F au s st.b h st = true) ∧
    ((∀ st, pay ≠ .stmt st) → (F Flag.keepLast || (x.frame s h pay.name).isNone) = true) := by
  obtain ⟨fr, rfl, rfl, rfl, rfl, _⟩ := take_got hy
  revert hy
  simp only [Ctx.take, Ctx.takeFrame]
  repeat' split
  all_goals simp_all

end Basic

end Gyre.Async
