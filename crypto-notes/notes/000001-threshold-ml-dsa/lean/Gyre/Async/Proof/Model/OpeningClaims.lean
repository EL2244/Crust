import Gyre.Async.Proof.Model.OpeningStep

set_option linter.unusedSectionVars false

namespace Gyre.Async

namespace Opening

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
variable {c : Ctx K A P} {σ : State P A}

theorem proved_position (I : Inv c σ) {s : Sid P A} {st : Step} {run j : ℕ} {pf : Proof P A}
    (h : σ.Had (.proved s st run j pf)) : ∃ x ∈ σ.procs, .proved s st run j pf ∈ x.mem ∧ ∃ sh, .joined s j sh ∈ x.mem ∧
      c.honest s j = true := by
  obtain ⟨x, hx, k⟩ := h
  obtain ⟨sh, hj⟩ := I.facts x hx _ k
  have hp : s.party j = some x.party := I.facts x hx _ hj
  exact ⟨x, hx, k, sh, hj, by simp [Ctx.honest, hp, I.honest x hx]⟩

theorem proved_unique (I : Inv c σ) (hP : σ.OneProcess) {s : Sid P A} {st : Step} {run j : ℕ} {pf pf' : Proof P A}
    (h : σ.Had (.proved s st run j pf)) (h' : σ.Had (.proved s st run j pf')) : pf = pf' := by
  obtain ⟨x, hx, k, sh, hj, -⟩ := proved_position I h
  obtain ⟨x', hx', k', sh', hj', -⟩ := proved_position I h'
  obtain ⟨a, ha⟩ := List.mem_iff_getElem?.1 hx
  obtain ⟨b, hb⟩ := List.mem_iff_getElem?.1 hx'
  obtain ⟨rfl, -, -⟩ := hP a b x x' ha hb s j sh j sh' hj hj' (Or.inl rfl)
  obtain rfl : x = x' := Option.some.inj (ha.symm.trans hb)
  exact I.proved x hx s st run j j pf pf' k k'

theorem held_proved (I : Inv c σ) {s : Sid P A} {st : Step} {run j : ℕ} {pf : Proof P A}
    (h : σ.Had (.proofHeld s st run j pf)) (hh : c.honest s j = true) : σ.Had (.proved s st run j pf) := by
  obtain ⟨x, hx, k⟩ := h
  obtain ⟨k2, pub, hR, -⟩ := I.facts x hx _ (I.facts x hx _ k)
  rcases hR with ⟨rfl, -⟩ | ⟨rfl, -⟩
  all_goals
    obtain ⟨-, -, -, -, k3⟩ := I.facts x hx _ k2 rfl hh
    exact (k3 st _ pf rfl).elim (fun k4 => ⟨x, hx, k4⟩) id

theorem proof_unique (I : Inv c σ) (hP : σ.OneProcess) (hPf : σ.OneProof) {s : Sid P A} {st : Step} {run j : ℕ}
    {pf pf' : Proof P A} (h : σ.Had (.proved s st run j pf) ∨ σ.Had (.endsOn s st run j pf))
    (h' : σ.Had (.proved s st run j pf') ∨ σ.Had (.endsOn s st run j pf')) : pf = pf' := by
  have held : ∀ {p : Proof P A}, σ.Had (.endsOn s st run j p) → σ.Had (.proofHeld s st run j p) := fun ⟨x, hx, k⟩ =>
    ⟨x, hx, hPf.2 x hx s st run j _ k⟩
  rcases h with h | h <;> rcases h' with h' | h'
  · exact proved_unique I hP h h'
  · obtain ⟨-, -, -, -, -, hh⟩ := proved_position I h
    exact proved_unique I hP h (held_proved I (held h') hh)
  · obtain ⟨-, -, -, -, -, hh⟩ := proved_position I h'
    exact proved_unique I hP (held_proved I (held h) hh) h'
  · exact hPf.1 s st run j pf pf' (held h) (held h')

theorem used_view (I : Inv c σ) {s : Sid P A} {st : Step} {run : ℕ} {pub : Pub P A} (h : σ.Had (.used s st run pub)) :
    σ.PubHeld s st pub ∧ ∃ p, c.Prescribed Faults.none σ s st p ∧ p.msgs = pub.msgs ∧ p.vals = pub.vals := by
  obtain ⟨x, hx, k⟩ := h
  rcases (I.facts x hx _ k).1 with ⟨-, p⟩ | ⟨-, p⟩
  · exact ⟨p.2.1, pub, p, rfl, rfl⟩
  · exact ⟨p.2.1, pub.first, p.1.1, rfl, rfl⟩

theorem used_attempt (I : Inv c σ) {s : Sid P A} {st : Step} {run r : ℕ} {pub : Pub P A} (hr : st.attemptNo = some r)
    (h : σ.Had (.used s st run pub)) : c.Prescribed Faults.none σ s st pub := by
  obtain ⟨x, hx, k⟩ := h
  rcases (I.facts x hx _ k).1 with ⟨-, p⟩ | ⟨-, p⟩
  · exact p
  · obtain ⟨a, rfl⟩ := pre_of_mul p.1.2
    cases hr

theorem valsAt_cons_self {u : Step} {v : List A} {vals : List (Step × List A)} : valsAt ((u, v) :: vals) u = v := by
  simp [valsAt, List.lookup]

theorem valsAt_cons_ne {u w : Step} {v : List A} {vals : List (Step × List A)} (h : w ≠ u) :
    valsAt ((u, v) :: vals) w = valsAt vals w := by
  have hb : (w == u) = false := by simpa using h
  simp only [valsAt, List.lookup, hb]

theorem earlier_unsigned (hG : c.Good) (hD : σ.OneDecision) {s : Sid P A} {r r' : ℕ} {pub pub' : Pub P A}
    (v : c.Prescribed Faults.none σ s (.lam r) pub) (v' : c.Prescribed Faults.none σ s (.lam r') pub') (hlt : r < r')
    (hlen : pub.msgs.length = pub'.msgs.length) {m : ℕ} (hm : pub.msg = some m) :
    c.attemptResult s (c.shapeOn Faults.none s pub) m
      (valsAt ((.lam r, padded s.f (c.stepVals Faults.none s pub (.lam r) (c.truePt s 0))) :: pub.vals)) r = none := by
  have hb := presc_both hG hD v v'
  have hL := live_eq (st := .lam r) (st' := .lam r') rfl rfl hb
  have hc := msgs_compat hD v.2.1 v'.2.1
  obtain ⟨k1, k2⟩ := (servedBy_attempt (st := .lam r) rfl).1 (presc_needs v).2
  obtain ⟨n', e'⟩ := presc_needs v'
  rw [← deal_eq hD v v'] at n' e'
  obtain ⟨k1', k2'⟩ := (servedBy_attempt (st := .lam r') rfl).1 e'
  rw [← hL] at k1' k2'
  simp only [Ctx.runsAttempt, Ctx.looseAttempt_none, flag_off, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at k1 k1'
  rw [shapeOn_eq (presc_ne v)]
  generalize c.shape Faults.none s 1 pub.deal = η at *
  have hle := attemptSetOf_mono k1.1 hlt.le
  generalize hL0 : c.liveAttempts s η (valsAt pub.vals) = L at k1 k2 k1' k2' hle hL
  rcases hle.eq_or_lt with e | hw
  · have ht := test_congr (F := Faults.none) (r := r) (hb.mono
      (fun u hu => test_needs (hL0 ▸ mem_attemptSetAttempts.2 ⟨k1.1, rfl⟩) (le_refl _) hu)
      fun u hu => test_needs (hL ▸ mem_attemptSetAttempts.2 ⟨k1.1, e⟩) hlt.le hu)
    have p := k1.2
    have p' := k1'.2
    simp only [Ctx.picked, flag_off, Bool.false_or, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
      decide_eq_true_eq, Bool.not_eq_true'] at p p'
    rcases p'.2 r (mem_attemptSetAttempts.2 ⟨k1.1, e⟩) with q | q
    · omega
    · rw [← ht.2.1, p.1] at q
      cases q
  · have late : ∀ a ∈ c.attemptSetAttempts L (c.attemptSetOf L r), ∀ u ∈ c.settleReads Faults.none s η L (valsAt pub'.vals) a,
        u ∈ c.needList Faults.none s η (valsAt pub'.vals) (.lam r') := fun a ha u hu =>
      earlier_needs rfl (hL ▸ mem_earlier (mem_attemptSetAttempts.1 ha).1 ((mem_attemptSetAttempts.1 ha).2 ▸ hw) hu)
    have ht : ∀ a ∈ c.attemptSetAttempts L (c.attemptSetOf L r), a ≤ r → _ := fun a ha hle =>
      (test_congr (F := Faults.none) (r := a) (hb.mono (fun u hu => test_needs (hL0 ▸ ha) hle hu)
        fun u hu => late a ha u (List.mem_append_left _ hu))).2.1
    have hr : r ∈ c.attemptSetAttempts L (c.attemptSetOf L r) := mem_attemptSetAttempts.2 ⟨k1.1, rfl⟩
    have p' := (picked_congr (ht r hr (le_refl _)) fun a ha h => ht a ha h.le).symm.trans k1.2
    obtain ⟨j, hj, -⟩ := serves_mono k2' hw.le
    obtain rfl := serves_agree (msgAt_compat hc)
      (hL0 ▸ (signs_eq (st := .lam r) (st' := .lam r') rfl rfl hb (hL0 ▸ hw.le)).2) k2 hj
    obtain ⟨m', hm', hno⟩ := serves_unsigned hj (hlen ▸ k2') hw
    obtain rfl : m = m' := by
      have h1 : pub.msgs[pub.msgs.length - 1]? = some m := by
        rw [← List.getLast?_eq_getElem?]
        exact hm
      unfold msgAt at hm'
      split_ifs at hm'
      exact hc _ _ _ h1 hm'
    have hnone := List.any_eq_false.1 hno r hr
    rw [p', Bool.true_and, Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hnone
    rw [← hnone]
    refine attemptResult_congr fun w hw => ?_
    have hw' := late r hr w (result_settles p' w hw)
    rcases List.mem_cons.1 hw with rfl | hw
    · rw [valsAt_cons_self]
      exact true_eq hG hD v v' (trueOpen_of_presc v) (v'.2.2.2.1 _ (valsAt_mem (n' ▸ hw'))) fun e => by cases e
    · have hne : w ≠ .lam r := fun e => by
        subst e
        exact lt_irrefl _ (hG.reads_lower s _ _ _ hw).2.1
      rw [valsAt_cons_ne hne]
      exact hb w (reads_needs hw) hw'

end Opening

namespace Ctx

open Gyre.Async.Opening

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
variable {c : Ctx K A P}

theorem noLuck_usedPrescribed (R : Rows c) : c.AlwaysNoLuck (c.UsedPrescribed Faults.none) :=
  fun hG σ hR hN _ _ _ _ ⟨x, hx, k⟩ => ((inv_reach R hG σ hR hN).facts x hx _ k).1

theorem noLuck_pointsTrue (R : Rows c) (hDg : c.Always State.OneDigest)
    (hGv : c.AlwaysNoLuck (c.GivesTrue Faults.none)) : c.AlwaysNoLuck (c.PointsTrue Faults.none) := by
  intro hG σ hR hN s
  have I := inv_reach R hG σ hR hN
  have hD := R.oneDecision hG σ hR
  refine ⟨?_, ?_⟩
  · rintro (⟨q, fr, ⟨y, hy, hyx⟩, rfl, hno⟩ | ⟨y, hy, j, v, hyv, hno⟩)
    · obtain ⟨hdst, hpay, -⟩ := I.net y hy fr (by rw [hyx])
      exact hno ⟨frameOk_of_payOk hpay, fun _ => by rw [hdst, hyx]⟩
    · exact hno (hGv hG σ hR hN y hy s j v hyv)
  · rintro (⟨st, st', run, run', pub, pub', h1, h2, hd⟩ | ⟨st, run, j, pf, pf', h1, h2, hne⟩ |
      ⟨st, j, j', pf, pf', ⟨x, hx, h1⟩, ⟨x', hx', h2⟩, hne⟩)
    · obtain ⟨q1, p1, v1, m1, w1⟩ := used_view I h1
      obtain ⟨q2, p2, v2, m2, w2⟩ := used_view I h2
      rcases hd with ⟨b, D, D', e, e', hne⟩ | ⟨i, m, m', hm, hm', hne⟩ | ⟨r, hr, hr', hne⟩ | ⟨a, ha, a', ha', hne⟩ |
        ⟨u, xs, xs', hu, hu', hne⟩
      · exact hne (deals_compat hD q1 q2 e e')
      · exact hne (msgs_compat hD q1 q2 i m m' hm hm')
      · exact hne (by rw [← m1, ← m2, msgs_eq hG hD v1 v2 hr hr'])
      · exact hne (Entry.fix.inj (hD _ _ (acks_held q1 ha) (acks_held q2 ha') rfl)).2
      · exact hne (presc_vals hG hD v1 v2 u xs xs' (w1 ▸ hu) (w2 ▸ hu'))
    · exact hne (proof_unique I (R.oneProcess hG σ hR) (R.oneProof hG σ hR) h1 h2)
    · obtain ⟨dg, e1, e2, e3, e4⟩ := (hDg hG σ hR).2 x hx s st j pf h1
      obtain ⟨dg', e1', e2', e3', e4'⟩ := (hDg hG σ hR).2 x' hx' s st j' pf' h2
      exact hne (by rw [e1, e1', (hDg hG σ hR).1 dg dg' ⟨x, hx, e4⟩ ⟨x', hx', e4'⟩ (e2.trans e2'.symm)
        (e3.trans e3'.symm)])

theorem noLuck_decodedTrue (R : Rows c) (hS : c.AlwaysNoLuck (c.SharesDecoded Faults.none)) :
    c.AlwaysNoLuck (c.DecodedTrue Faults.none) := fun hG σ hR hN =>
  have I := inv_reach R hG σ hR hN
  ⟨fun _ _ _ ⟨x, hx, h⟩ => I.facts x hx _ h, hS hG σ hR hN, fun _ _ _ _ _ ⟨x, hx, h⟩ => I.facts x hx _ h⟩

theorem noLuck_takenTrue (R : Rows c) : c.AlwaysNoLuck (c.TakenTrue Faults.none) := by
  intro hG σ hR hN
  have I := inv_reach R hG σ hR hN
  refine ⟨fun s st xs pub ⟨x, hx, h⟩ hK => ?_, fun _ _ _ _ _ _ _ ⟨x, hx, h⟩ => I.facts x hx _ h⟩
  obtain ⟨pub', p, e⟩ := I.facts x hx _ h
  obtain ⟨k, rfl⟩ := pre_of_mul hK.2
  have hm : c.circ.mode s (c.shapeOn Faults.none s pub) k = .mul := hK.2
  rw [presc_unique hG (R.oneDecision hG σ hR) p hK.1] at e
  exact ⟨k, rfl, by simpa only [stepVals, preVals, if_pos hm] using e⟩

theorem noLuck_oneChallenge (R : Rows c) : c.AlwaysNoLuck State.OneChallenge := by
  intro hG σ hR hN s r st st' run run' pub pub' hr hr' h1 h2
  have I := inv_reach R hG σ hR hN
  have hD := R.oneDecision hG σ hR
  have p1 := used_attempt I hr h1
  have p2 := used_attempt I hr' h2
  refine ⟨by rw [deals_one p1.1, deals_one p2.1, deal_eq hD p1 p2], msgs_eq hG hD p1 p2 hr hr',
    presc_vals hG hD p1 p2, fun hne => ⟨_, valsAt_mem ?_⟩, fun e => presc_unique hG hD p1 (e ▸ p2)⟩
  obtain ⟨hk, hlt⟩ := attempt_kind hr p1.2.2.2.2.1
  rw [shapeOn_eq (presc_ne p1)] at hlt
  rw [(presc_needs p1).1]
  cases st <;> cases hr
  · exact absurd rfl hne
  · exact reads_needs (hG.psi_reads s _ r hk hlt).1
  · exact reads_needs (hG.psi_reads s _ r hk hlt).2.2

theorem noLuck_oneOutcome (R : Rows c) : c.AlwaysNoLuck State.OneOutcome := by
  rintro hG σ hR hN s st xs xs' ⟨x, hx, k⟩ ⟨x', hx', k'⟩
  have I := inv_reach R hG σ hR hN
  obtain ⟨pub, p, e⟩ := I.facts x hx _ k
  obtain ⟨pub', p', e'⟩ := I.facts x' hx' _ k'
  rw [e, e', presc_unique hG (R.oneDecision hG σ hR) p p']

theorem noLuck_oneSignature (R : Rows c) : c.AlwaysNoLuck State.OneSignature := by
  rintro hG σ hR hN s j sg sg' ⟨x, hx, h1⟩ ⟨x', hx', h2⟩
  have I := inv_reach R hG σ hR hN
  have hD := R.oneDecision hG σ hR
  obtain ⟨r, pub, v, rfl, m, hm, hs⟩ := I.facts x hx _ h1
  obtain ⟨r', pub', v', hj, m', hm', hs'⟩ := I.facts x' hx' _ h2
  rcases lt_trichotomy r r' with hlt | rfl | hlt
  · rw [earlier_unsigned hG hD v v' hlt hj hm] at hs
    cases hs
  · obtain rfl := presc_unique hG hD v v'
    obtain rfl := Option.some.inj (hm.symm.trans hm')
    exact Option.some.inj (hs.symm.trans hs')
  · rw [earlier_unsigned hG hD v' v hlt hj.symm hm'] at hs'
    cases hs'

end Ctx

end Gyre.Async
