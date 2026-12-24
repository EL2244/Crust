import Gyre.Async.Proof.Model.BasicStep

set_option linter.unusedSectionVars false

namespace Gyre.Async

namespace Basic

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]

def payKind : Pay P A → ℕ
  | .hello => 0
  | .deal .. => 1
  | .forward .. => 3
  | .stmt _ => 4
  | .complaint .. => 5
  | .help .. => 6
  | .relay .. => 13
  | .echo _ => 7
  | .proofEcho .. => 9
  | .ask .. => 10
  | .answer .. => 11
  | .digest _ => 12
  | _ => 8

def factKind : Fact P A → ℕ
  | .ok _ => 0
  | .holds _ => 1
  | .joined .. => 2
  | .sent .. => 3
  | .dealt .. => 6
  | .first .. => 7
  | .good .. => 8
  | .pts .. => 9
  | .keyed .. => 10
  | .said _ => 12
  | .failed .. => 13
  | .echoed _ => 14
  | .held _ => 15
  | .used .. => 16
  | .opened .. => 18
  | .given .. => 19
  | .decoded .. => 20
  | .obj .. => 21
  | .result .. => 22
  | .proofEchoed .. => 23
  | .proofHeld .. => 24
  | .endsOn .. => 25
  | .digestEchoed _ => 26
  | .digestHeld _ => 27
  | .made _ _ pay => 100 + payKind pay
  | .got _ _ pay => 200 + payKind pay
  | _ => 17

theorem forall_mem_toAll {s : Sid P A} {j : ℕ} {pay : ℕ → Pay P A} {Q : Fact P A → Prop} :
    (∀ y ∈ toAll s j pay, Q y) ↔ ∀ l ∈ s.members, (l = j → Q (.got s j (pay j))) ∧ (l ≠ j → Q (.made s l (pay l))) := by
  unfold toAll
  simp only [List.forall_mem_map]
  refine forall₂_congr fun l _ => ?_
  by_cases e : l = j
  · subst e
    simp
  · simp [e]

theorem mem_toAll {s : Sid P A} {j : ℕ} {pay : ℕ → Pay P A} {y : Fact P A} (h : y ∈ toAll s j pay) :
    ∃ l ∈ s.members, (l = j ∧ y = .got s j (pay j)) ∨ (l ≠ j ∧ y = .made s l (pay l)) := by
  unfold toAll at h
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 h
  refine ⟨l, hl, ?_⟩
  by_cases e : l = j
  · subst e
    simp
  · simp [e]

theorem decision_some {lg : Log P A} {s : Sid P A} {k : Dec} {e : Entry P A} (h : lg.decision s k = some e) :
    e ∈ lg ∧ e.dec = some (s, k) := by
  unfold Log.decision at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

theorem joinedAt_some {x : Proc P A} {s : Sid P A} {y : ℕ × Share A} (h : x.joinedAt s = some y) :
    .joined s y.1 y.2 ∈ x.mem := by
  unfold Proc.joinedAt at h
  obtain ⟨z, hz, hz'⟩ := List.exists_of_findSome?_eq_some h
  cases z with
  | joined s' j sh =>
    dsimp only at hz'
    split at hz'
    · rename_i e
      subst e
      cases hz'
      exact hz
    · cases hz'
  | _ => simp at hz'

theorem live_some {c : Ctx K A P} {x : Proc P A} {s : Sid P A} {y : ℕ × Share A} (h : c.live x s = some y) :
    c.current x s = true ∧ .joined s y.1 y.2 ∈ x.mem := by
  unfold Ctx.live at h
  split at h
  · rename_i hc
    exact ⟨hc, joinedAt_some h⟩
  · cases h

theorem heldDec_some {x : Proc P A} {s : Sid P A} {k : Dec} {e : Entry P A} (h : x.heldDec s k = some e) :
    .held e ∈ x.mem ∧ e.dec = some (s, k) := by
  unfold Proc.heldDec at h
  obtain ⟨z, hz, hz'⟩ := List.exists_of_findSome?_eq_some h
  cases z with
  | held e' =>
    dsimp only at hz'
    split at hz'
    · rename_i e1
      cases hz'
      exact ⟨hz, e1⟩
    · cases hz'
  | _ => simp at hz'

theorem dealtHd_none {x : Proc P A} {s : Sid P A} {b : ℕ} (h : x.dealtHd s b = none) {keys : List (List A)}
    {H : Header P A} (hb : H.b = b) : .dealt s keys H ∉ x.mem := by
  intro hm
  simp only [Proc.dealtHd, Option.map_eq_none_iff, Proc.dealtAt] at h
  have := List.findSome?_eq_none_iff.1 h _ hm
  simp [hb] at this

theorem positionIn_some {r : Committee P} {p : P} {j : ℕ} (h : positionIn r p = some j) : r.party j = some p := by
  unfold positionIn at h
  split at h
  · rename_i hp
    cases h
    unfold Committee.party
    rw [if_neg (by omega), Nat.add_sub_cancel, List.getElem?_eq_some_iff]
    exact ⟨List.idxOf_lt_length_of_mem hp, List.getElem_idxOf _⟩
  · cases h

theorem party_positionIn {s : Sid P A} {p : P} {j : ℕ} (h : positionIn s.committee p = some j) : s.party j = some p :=
  positionIn_some h

theorem forall_mem_ite {α : Type} {p : Prop} [Decidable p] {l1 l2 : List α} {Q : α → Prop} :
    (∀ y ∈ (if p then l1 else l2), Q y) ↔ (p → ∀ y ∈ l1, Q y) ∧ (¬p → ∀ y ∈ l2, Q y) := by
  by_cases hp : p <;> simp [hp]

theorem ite_some {α : Type} {p : Prop} [Decidable p] {a r : α} (h : (if p then some a else none) = some r) :
    p ∧ a = r := by
  by_cases hp : p
  · rw [if_pos hp] at h
    exact ⟨hp, Option.some.inj h⟩
  · rw [if_neg hp] at h
    cases h

theorem ite_none_some {α : Type} {p : Prop} [Decidable p] {a r : α} (h : (if p then none else some a) = some r) :
    ¬p ∧ a = r := by
  by_cases hp : p
  · rw [if_pos hp] at h
    cases h
  · rw [if_neg hp] at h
    exact ⟨hp, Option.some.inj h⟩

theorem filter_some {α : Type} {o : Option α} {p : α → Bool} {a : α} (h : o.filter p = some a) : o = some a := by
  cases o with
  | none => cases h
  | some b =>
    simp only [Option.filter] at h
    split at h
    · exact h
    · cases h

theorem mem_toParties {s : Sid P A} {js : List ℕ} {m m' : Msg P A} {q : P} (h : (q, m') ∈ toParties s js m) :
    m' = m ∧ ∃ l ∈ js, s.party l = some q := by
  unfold toParties at h
  obtain ⟨l, hl, he⟩ := List.mem_filterMap.1 h
  obtain ⟨q0, hq0, he⟩ := Option.map_eq_some_iff.1 he
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  exact ⟨rfl, l, hl, hq0⟩

theorem mapM_some {α β : Type} {f : α → Option β} : ∀ {l : List α} {ms : List β}, l.mapM f = some ms →
    ms.length = l.length ∧ ∀ (i : ℕ) (m : β), ms[i]? = some m → ∃ a, l[i]? = some a ∧ f a = some m
  | [], ms, h => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h
    simp
  | a :: l, ms, h => by
    simp only [List.mapM_cons, bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨b, hb, bs, hbs, rfl⟩ := h
    obtain ⟨h1, h2⟩ := mapM_some hbs
    refine ⟨by simp [h1], fun i m hm => ?_⟩
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hm
      subst hm
      exact ⟨a, rfl, hb⟩
    | succ i => simpa using h2 i m (by simpa using hm)

theorem mapM_range' {β : Type} {f : ℕ → Option β} {k : ℕ} {ms : List β} (h : (List.range' 1 k).mapM f = some ms) :
    ms.length = k ∧ ∀ (i : ℕ) (m : β), ms[i]? = some m → f (i + 1) = some m := by
  obtain ⟨hlen, hget⟩ := mapM_some h
  refine ⟨by simpa using hlen, fun i m hi => ?_⟩
  obtain ⟨a, ha, hg⟩ := hget i m hi
  have hij : i < k := by simpa using (List.getElem?_eq_some_iff.1 ha).1
  rw [List.getElem?_range' hij] at ha
  obtain rfl : a = i + 1 := by
    simp only [Option.some.injEq] at ha
    omega
  exact hg

theorem takeFrame_kinds {c : Ctx K A P} {F : Faults} {au : P → Signed P A → Bool} {x : Proc P A} {q : P}
    {fr : Frame P A} : ∀ y ∈ c.takeFrame F au x q fr, (∃ H, y = .first fr.sid fr.src H) ∨ y = .got fr.sid fr.src fr.pay := by
  simp only [Ctx.takeFrame]
  repeat' split
  all_goals simp_all

theorem takeFrame_tests {c : Ctx K A P} {F : Faults} {au : P → Signed P A → Bool} {x : Proc P A} {q : P}
    {fr : Frame P A} {z : Fact P A} (hy : z ∈ c.takeFrame F au x q fr) :
    (∃ y, c.live x fr.sid = some y ∧ y.1 = fr.dst ∧ fr.src ≠ y.1) ∧
      (F Flag.frameAnySender || decide (fr.sid.party fr.src = some q)) = true ∧
      (F Flag.frameAnyLife ||
        decide (fr.sid.life fr.src = some fr.srcLife ∧ fr.sid.life fr.dst = some fr.dstLife)) = true := by
  simp only [Ctx.takeFrame] at hy
  split at hy
  · rename_i hc
    simp only [Bool.and_eq_true, Option.any_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨y, hy1, hy2, hy3⟩, h2⟩, h3⟩ := hc
    exact ⟨⟨y, hy1, hy2, hy3⟩, h2, h3⟩
  · cases hy

section acts

variable {c : Ctx K A P} {F : Faults} {x : Proc P A} {s : Sid P A} {r : Res P A}

theorem actJoin_some (h : c.actJoin F x s = some r) : ∃ j sh,
    (if F Flag.joinAnyPosition then some (s.hd.lives.idxOf (some x.life) + 1) else positionIn s.committee x.party) = some j ∧
    c.shareFor F x s j = some sh ∧ (F Flag.joinClosed || c.current x s) = true ∧
    (F Flag.joinAnyLife || decide (s.life j = some x.life)) = true ∧
    (F Flag.joinUnapproved || if F Flag.taskAnyCommittee then
      x.has (.ok (.task s.hd.kind s.hd.tag s.out s.committee s.hd.target)) else x.approvesTask s) = true ∧
    (F Flag.joinBelowMark || c.aboveMark x s) = true ∧
    r = { facts := [.joined s j sh],
          posts := (s.members.filter fun l => decide (l ≠ j)).filterMap fun l => framed s j l .hello } := by
  simp only [Ctx.actJoin, Option.bind_eq_some_iff] at h
  obtain ⟨j, hj, sh, hsh, h⟩ := h
  obtain ⟨hc, rfl⟩ := ite_some h
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hc
  exact ⟨j, sh, hj, hsh, h1, h2, h3, h4, rfl⟩

theorem actEcho_some {k : Dec} (h : c.actEcho F x s k = some r) : ∃ y e, c.live x s = some y ∧
    Log.decision (if F Flag.echoAgain then (x.lg s).reverse else x.lg s) s k = some e ∧
    (F Flag.echoAgain = false → ∀ e', .echoed e' ∈ x.mem → e'.dec ≠ some (s, k)) ∧
    (∀ s' j m, e = .msg s' j m → (F Flag.echoUnapproved = true ∨ F Flag.echoAnyKey = true) ∨
      ∃ key ∈ s.key, .ok (.msg key m) ∈ x.mem) ∧
    r = { facts := .echoed e :: toAll s y.1 fun _ => .echo e } := by
  simp only [Ctx.actEcho, Option.bind_eq_some_iff] at h
  obtain ⟨y, hy, e, he, h⟩ := h
  obtain ⟨hc, rfl⟩ := ite_some h
  simp only [Bool.and_eq_true] at hc
  refine ⟨y, e, hy, he, fun hF e' he' hd => ?_, fun s' j m hm => ?_, rfl⟩
  · have h1 := hc.1
    simp only [hF, Bool.false_or, Bool.not_eq_true'] at h1
    have := List.any_eq_false.1 h1 _ he'
    simp [hd] at this
  · subst hm
    have h2 := hc.2
    cases hk : F Flag.echoAnyKey
    · simp only [hk, Bool.false_eq_true, if_false, Bool.or_eq_true, Option.any_eq_true, Proc.has,
        decide_eq_true_eq] at h2
      rcases h2 with h2 | ⟨o, ho, ho'⟩
      · exact Or.inl (Or.inl h2)
      · exact Or.inr ⟨o, ho, ho'⟩
    · exact Or.inl (Or.inr rfl)

theorem actHold_some {k : Dec} (h : c.actHold F x s k = some r) : ∃ y e, c.live x s = some y ∧
    (x.lg s).decision s k = some e ∧ (F Flag.holdUnechoed = true ∨ .echoed e ∈ x.mem) ∧ x.heldDec s k = none ∧
    (if F Flag.holdShort then s.t - 1 else s.t) ≤ ((if F Flag.holdAnyPosition then s.positions else s.members).filter fun h =>
      if F Flag.echoAnyHash then (x.frame s h (Pay.echo e).name).isSome else x.has (.got s h (.echo e))).length ∧
    r = { facts := [.held e] } := by
  simp only [Ctx.actHold, Option.bind_eq_some_iff] at h
  obtain ⟨y, hy, e, he, h⟩ := h
  obtain ⟨hc, rfl⟩ := ite_some h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Proc.has, decide_eq_true_eq, Option.isNone_iff_eq_none] at hc
  obtain ⟨⟨h1, h2⟩, h3⟩ := hc
  exact ⟨y, e, hy, he, h1, h2, of_decide_eq_true h3, rfl⟩

theorem actSend_some {l : ℕ} {pay : Pay P A} (h : c.actSend F x s l pay = some r) : ∃ y, c.live x s = some y ∧
    .made s l pay ∈ x.mem ∧ .sent s l pay ∉ x.mem ∧ (F Flag.sendUngreeted || !(x.frames s l).isEmpty) = true ∧
    r = { facts := [.sent s l pay]
          posts := (framed s y.1 l pay).toList ++
            if F Flag.sendAnyParty then (framed s y.1 l pay).toList.flatMap fun z => toParties s s.positions z.2
            else [] } := by
  simp only [Ctx.actSend, Option.bind_eq_some_iff] at h
  obtain ⟨y, hy, h⟩ := h
  obtain ⟨hc, rfl⟩ := ite_some h
  simp only [Bool.and_eq_true, Proc.has, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at hc
  obtain ⟨⟨h1, h2⟩, h3⟩ := hc
  exact ⟨y, hy, h1, h2, h3, rfl⟩

end acts

section gate

variable {c : Ctx K A P} {x : Proc P A} {s : Sid P A}

theorem serves_pos {F : Faults} {η : Shape} {msgOf : ℕ → Option ℕ} {L : List ℕ} {V : Step → List A} :
    ∀ {k j : ℕ}, c.serves F s η msgOf L V k = some j → 1 ≤ j
  | 0, j, h => by
    simp only [Ctx.serves, Option.some.injEq] at h
    omega
  | k + 1, j, h => by
    simp only [Ctx.serves, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨j0, h0, m, _, rfl⟩ := h
    have := serves_pos h0
    split <;> omega

theorem needs_pos {η : Shape} {msgOf : ℕ → Option ℕ} {look : Step → Option (List A)} {st : Step}
    {z : ℕ × List Step} (h : c.needs Faults.none s η msgOf look st = some z) (hn : st.needs = some .msg) : 1 ≤ z.1 := by
  simp only [Ctx.needs] at h
  split at h
  · obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 h
    cases st <;> simp only [Step.needs, reduceCtorEq, Option.some.injEq] at hn <;>
      simp only [Ctx.servedBy, Step.attemptNo, none_apply, Bool.false_eq_true, if_false] at hj <;>
      split at hj <;> first | exact serves_pos hj | cases hj
  · cases h

theorem gateDeal_held {F : Faults} (hF : F Flag.noDealGate = false) (hV : F Flag.countOwnView = false) {b : ℕ}
    {sts : Stmts P A} (h : Ctx.gateDeal F x s b = some sts) : .held (.deal s b sts) ∈ x.mem := by
  simp only [Ctx.gateDeal, Ctx.gateDec, hF, hV, Bool.false_eq_true, if_false, Option.bind_eq_some_iff] at h
  obtain ⟨e, he, h⟩ := h
  obtain ⟨hm, hd⟩ := heldDec_some he
  cases e with
  | deal s1 b1 sts1 =>
    simp only [Entry.dec, Option.some.injEq, Prod.mk.injEq, Dec.deal.injEq] at hd
    obtain ⟨rfl, rfl⟩ := hd
    cases h
    exact hm
  | _ => simp at h

theorem gateMsg_held {F : Faults} (hF : F Flag.noMsgGate = false) {j m : ℕ}
    (h : Ctx.gateMsg F x s j = some m) : .held (.msg s j m) ∈ x.mem := by
  simp only [Ctx.gateMsg, Ctx.gateDec, hF, Bool.false_eq_true, if_false, Option.bind_eq_some_iff] at h
  obtain ⟨e, he, h⟩ := h
  obtain ⟨hm, hd⟩ := heldDec_some he
  cases e with
  | msg s1 j1 m1 =>
    simp only [Entry.dec, Option.some.injEq, Prod.mk.injEq, Dec.msg.injEq] at hd
    obtain ⟨rfl, rfl⟩ := hd
    cases h
    exact hm
  | _ => simp at h

theorem gateFix_held {F : Faults} {g : Flag} (hF : F g = false) {acks : Acks A}
    (h : Ctx.gateFix F x g s = some acks) : .held (.fix s acks) ∈ x.mem := by
  simp only [Ctx.gateFix, Ctx.gateDec, hF, Bool.false_eq_true, if_false, Option.bind_eq_some_iff] at h
  obtain ⟨e, he, h⟩ := h
  obtain ⟨hm, hd⟩ := heldDec_some he
  cases e with
  | fix s1 a1 =>
    simp only [Entry.dec, Option.some.injEq, Prod.mk.injEq] at hd
    obtain ⟨rfl, -⟩ := hd
    cases h
    exact hm
  | _ => simp at h

theorem heldDeals_held {F : Faults} (hF : F Flag.noDealGate = false) (hV : F Flag.countOwnView = false) {k : ℕ}
    {ds : List (Stmts P A)} (h : Ctx.heldDeals F x s k = some ds) :
    ds.length = k ∧ ∀ (i : ℕ) sts, ds[i]? = some sts → .held (.deal s (i + 1) sts) ∈ x.mem :=
  ⟨(mapM_range' h).1, fun i sts hi => gateDeal_held hF hV ((mapM_range' h).2 i sts hi)⟩

theorem dealsFor_some {F : Faults} (hF : F Flag.mulDealsShort = false) {run : ℕ} {ds : List (Stmts P A)}
    (h : c.dealsFor F x s run = some ds) :
    ∃ k, Ctx.heldDeals F x s k = some ds ∧ (if run = 1 then k = 1 else k = 2 ∨ k = 3) := by
  unfold Ctx.dealsFor at h
  split at h
  · exact ⟨1, h, by simp [*]⟩
  · rw [hF, if_neg Bool.false_ne_true] at h
    obtain ⟨d2, h2, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · cases h
      exact ⟨2, h2, by simp [*]⟩
    · exact ⟨3, h, by simp [*]⟩

theorem pubFor_some {F : Faults} {st : Step} {run : ℕ} {pub : Pub P A} (h : c.pubFor F x s st run = some pub) :
    c.dealsFor F x s run = some pub.deals ∧
    ∃ z, c.needs F s (c.shapeOn F s pub) (Ctx.gateMsg F x s)
        (if F Flag.gateWithoutValues then fun _ => some []
          else (if F Flag.readShown then Ctx.withShown x s else x).openedAt s) st = some z ∧
      (if F Flag.readShown then Ctx.withShown x s else x).openedAll s
        (if F Flag.gateWithoutValues then [] else z.2) = some pub.vals ∧
      (if st.needs = some .msg then (List.range' 1 z.1).mapM (Ctx.gateMsg F x s) = some pub.msgs else pub.msgs = []) ∧
      (if st.needs = some .fix then ∃ acks, pub.acks = some acks ∧ Ctx.gateFix F x Flag.noFixGate s = some acks
        else pub.acks = none) := by
  simp only [Ctx.pubFor, Option.bind_eq_some_iff] at h
  obtain ⟨ds, hds, z, hz, vals, hv, h⟩ := h
  cases hn : st.needs with
  | none =>
    rw [hn] at h
    cases h
    exact ⟨hds, z, hz, hv, by simp, by simp⟩
  | some k =>
    rw [hn] at h
    cases k with
    | msg =>
      obtain ⟨ms, hms, rfl⟩ := Option.map_eq_some_iff.1 h
      exact ⟨hds, z, hz, hv, by simpa using hms, by simp⟩
    | fix =>
      obtain ⟨acks, ha, rfl⟩ := Option.map_eq_some_iff.1 h
      exact ⟨hds, z, hz, hv, by simp, by simpa using ha⟩

def HeldAt (x : Proc P A) (s : Sid P A) (st : Step) (pub : Pub P A) : Prop :=
  pub.deals ≠ [] ∧ (∀ (i : ℕ) sts, pub.deals[i]? = some sts → .held (.deal s (i + 1) sts) ∈ x.mem) ∧
    (st.needs = some .msg → pub.msgs ≠ [] ∧
      ∀ (i m : ℕ), pub.msgs[i]? = some m → .held (.msg s (i + 1) m) ∈ x.mem) ∧
    (st.needs = some .fix → ∃ js, pub.acks = some js ∧ .held (.fix s js) ∈ x.mem)

theorem pubFor_held {st : Step} {run : ℕ} {pub : Pub P A} (h : c.pubFor Faults.none x s st run = some pub) :
    HeldAt x s st pub := by
  obtain ⟨hds, z, hz, -, hm, hf⟩ := pubFor_some h
  obtain ⟨k, hk, hrun⟩ := dealsFor_some rfl hds
  obtain ⟨hlen, hd⟩ := heldDeals_held rfl rfl hk
  refine ⟨fun e => ?_, hd, fun hn => ?_, fun hn => ?_⟩
  · rw [e] at hlen
    simp only [List.length_nil] at hlen
    split at hrun <;> omega
  · rw [if_pos hn] at hm
    obtain ⟨hl, hg⟩ := mapM_range' hm
    have := needs_pos hz hn
    exact ⟨fun e => by rw [e] at hl; simp only [List.length_nil] at hl; omega,
      fun i m hi => gateMsg_held rfl (hg i m hi)⟩
  · rw [if_pos hn] at hf
    obtain ⟨acks, h1, h2⟩ := hf
    exact ⟨acks, h1, gateFix_held rfl h2⟩

theorem gate_held {st : Step} {run : ℕ} {pub : Pub P A} (h : c.gate Faults.none x s st run = some pub) :
    HeldAt x s st pub :=
  pubFor_held (filter_some h)

end gate

structure GroupAdds (c : Ctx K A P) (F : Faults) (x : Proc P A) (L : List ℕ) (r : Res P A) : Prop where
  kinds : ∀ y ∈ r.facts, factKind y ∈ L
  frames : ∀ q fr, (q, Msg.frame fr) ∉ r.posts
  got : ∀ s l pay, .got s l pay ∈ r.facts → ∃ y, c.live x s = some y ∧ l = y.1
  made : ∀ s l pay, .made s l pay ∈ r.facts → ∃ y, c.live x s = some y
  used : ∀ s st run pub, .used s st run pub ∈ r.facts → (∃ y, c.live x s = some y) ∧ c.gate F x s st run = some pub

end Basic

end Gyre.Async
