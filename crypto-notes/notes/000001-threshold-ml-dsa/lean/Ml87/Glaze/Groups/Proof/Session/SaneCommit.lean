import Ml87.Glaze.Groups.Proof.Session.StepsCheck
-- A copy of `Ml87.Glaze.Joined.Proof.Session.SaneCommit` for keys on small groups.
/-! # Sessions: Commit keeps the simulator's state sane -/
noncomputable section
namespace Glaze.Game.Joined.Sess
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
variable {Γ : Setting} {U : PieceSet Γ.ρ} {Z : ℝ} {j : Party Γ.ρ} {g : Bytes → Out} {N : Test.Counts} {k : Public}
  {t : Top Γ} {s : Sim Γ} {c : Core U Z} {d : Deal Γ.ρ} {a : Rho × Mat} {K : Party Γ.ρ → Party Γ.ρ → B32}

/-- A new commitment that is no known string, on a block whose toss was read. -/
theorem Sane.committed (H : Sane U Z j g N k t s c) {i id h b cm padded} (hh : (t.2 i).pools id = some h) (hst : h.stage b = .fresh)
    (ok : h.tag ≠ none ∧ b < h.order.blocks) (tw : ∃ p ∈ s.pools id, p.spins b ≠ none) (no : ¬ Known s.table (commits s) cm) :
    Sane U Z j g N k (restage t i id h b .committed) { s with made := update s.made (id, b, i) (some (cm, padded)) } c := by
  set s' : Sim Γ := { s with made := update s.made (id, b, i) (some (cm, padded)) }
  have here : s'.made (id, b, i) = some (cm, padded) := update_on
  have off {x} (e : x ≠ (id, b, i)) : s'.made x = s.made x := update_off e
  have here' : commits s' (id, b, i) = some cm := congrArg (Option.map _) here
  have off' {x} (e : x ≠ (id, b, i)) : commits s' x = commits s x := congrArg (Option.map _) (off e)
  have hm : s.made (id, b, i) = none := by
    obtain ⟨-, p, -, -, -, -, e⟩ := H.ledgers i id h hh
    have := (e b).1; rwa [hst] at this
  have hv : s.view (id, b, i) = none := by by_contra e; exact H.view_made e hm
  have seen {x v} (e : s.view x = some v) : x ≠ (id, b, i) := by rintro rfl; rw [hv] at e; cases e
  have used {id' b' i'} := @used_restage Γ t i id h b .committed hh (by rw [hst]; nofun) id' b' i'
  refine { H with
    pools := fun id' p hp => have Q := H.pools id' p hp; { Q with
      hidden := fun l hl => ⟨(Q.hidden l hl).1, (Q.hidden l hl).2.1.trans (restage_none hh ..).symm, (Q.hidden l hl).2.2⟩
      blocks := fun b' ω h => let ⟨y, hy, o⟩ := Q.blocks b' ω h
        ⟨y, hy, o.team, o.tossed, fun n hn => { o.slots n hn with }, fun e l hl => used (o.released e l hl)⟩
      provedHidden := fun x hx e => let ⟨e1, b', m, v, e2, e3, e4, ⟨e5, cms, root, seeds, sum, pads, f1, f2, f3, f4, f5, f6⟩, e6⟩ := Q.provedHidden x hx e
        ⟨e1, b', m, v, e2, e3, e4, ⟨e5, cms, root, seeds, sum, pads, f1, f2, f3, f4, f5, f6.trans (off' (seen e3.1)).symm⟩, e6⟩
      closes := fun b' v cms root seeds e1 e2 e3 e4 => Q.closes b' v cms root seeds e1 e2 e3 (e4.trans (off' (seen e1)))
      closed := fun b' e => let ⟨w, cms, root, seeds, e1, e2, e3, e4⟩ := Q.closed b' e
        ⟨w, cms, root, seeds, e1, e2, e3, fun n hn sum hs => let ⟨pads, e5, z, hz, f, e6, e7⟩ := e4 n hn sum hs
          ⟨pads, e5, z, hz, f, e6, e7.imp_right fun ⟨l, hl, e8⟩ => ⟨l, hl, fun e9 => ?_⟩⟩⟩ }
    ledgers := fun i' id' h' hh' => ?_
    approved := fun i' run M e => H.approved i' run M (restage_approved (t := t) .. ▸ e)
    count := let ⟨F, h1, h2, h3⟩ := H.count
      ⟨F, h1, h2, fun x hx => let ⟨q, hq, e⟩ := h3 x hx; ⟨q, hq, fun l hl => used (e l hl)⟩⟩
    made := fun id' b' i' e => ?_
    view := fun id' b' i' w hw => let ⟨e1, e2, e3, e4⟩ := H.view id' b' i' w hw
      ⟨e1, (off (seen hw)).trans_ne e2, off' (seen hw) ▸ e3, e4⟩
    bare := fun lab l e => let ⟨e1, id', b', m, ct, x, os, ls, q, hq, e2, e3, e4, e5⟩ := H.bare lab l e
      ⟨e1, id', b', m, ct, x, os, ls, q, hq, e2, e3, e4, used e5⟩
    fresh := fun x v e => ?_ }
  · by_cases c : (id', b', l) = (id, b, i)
    · cases c; exact no (.inl (let ⟨z, w, h1, h2⟩ := e2.held_cm (e9.trans here'); ⟨z, w, h1, .inr h2⟩))
    · exact e8 (e9.trans (off' c))
  · obtain ⟨h₀, hh₀, e1, e2, e3, e4⟩ := restage_pools hh hh'
    obtain ⟨hu, q, hq, f1, f2, f3, f4⟩ := H.ledgers i' id' h₀ hh₀
    refine ⟨hu, q, hq, e1.trans f1, e2.trans f2, e3 ▸ f3, fun b' => ?_⟩
    rw [e4, e3]
    split_ifs with e
    · cases e
      obtain rfl : h = h₀ := Option.some.inj (hh.symm.trans hh₀)
      exact ⟨⟨here.trans_ne nofun, hv⟩, fun _ => f2 ▸ ok⟩
    · refine ⟨?_, (f4 b').2⟩
      have := (f4 b').1
      cases st : h₀.stage b' <;> rw [st] at this <;> simp only [StageOk, Viewed, off e, off' e] <;> exact this
  · rw [stageOf_restage hh]
    split_ifs with c
    · cases c; exact ⟨⟨_, rfl, nofun⟩, tw⟩
    · exact H.made id' b' i' (off c ▸ e)
  · by_cases c : x = (id, b, i)
    · subst c
      obtain rfl := Option.some.inj (here'.symm.trans e)
      exact ⟨fun x' e' => by_contra fun c => no (.inr ⟨x', (off' c).symm.trans e'⟩), fun z w h1 h2 => (no (.inl ⟨z, w, h1, .inl h2⟩)).elim⟩
    · have e := (off' c).symm.trans e
      refine ⟨fun x' e' => (H.fresh x v e).1 x' ((off' ?_).symm.trans e'), (H.fresh x v e).2⟩
      rintro rfl
      exact no (.inr ⟨x, e.trans (e'.symm.trans here')⟩)
/-- The operation that commits. -/
theorem commit_sane {R : NowSt U Z} (H : Sane U Z j g N (keyOf d a).pub t R.1.1 R.2.1.1) (hT : ∀ t, Γ.ρ.T - 1 < (Γ.line t).T') {i id h b}
    (hh : (t.2 i).pools id = some h) (ok : h.tag ≠ none ∧ b < h.order.blocks ∧ h.stage b = .fresh) :
    ∀ r ∈ (nowHost U Z g N d a j K (.act i (.commit id h.set h.order b)) R).support, Fine U Z j g N d a (restage t i id h b .committed) r.2 := by
  intro r hr
  obtain ⟨w, hw, rfl⟩ := mem_nowHost.1 hr
  by_cases cl : Known R.1.1.table (commits R.1.1) w.1.1.1
  · exact .inl (.inl (.inr cl))
  obtain ⟨-, p, hp, -, e1, e2, hst⟩ := H.ledgers i id h hh
  have hm : R.1.1.made (id, b, i) = none := by have := (hst b).1; rwa [ok.2.2] at this
  simp only [midBare, midOp, if_pos hm] at hw
  obtain ⟨x, hx, hw⟩ := mem_lawWith_seq.1 hw
  rw [low, lawWith_call] at hx
  obtain ⟨y, hy, hw⟩ := mem_lawWith_seq.1 hw
  obtain ⟨v, hv, hw⟩ := mem_lawWith_seq.1 hw
  obtain ⟨z, hz, hw⟩ := mem_lawWith_seq.1 hw
  rw [(mem_lawWith_sample.1 hy).2] at hv
  have still := low_still (x := .arm (id, b, i)) nofun x hx
  obtain ⟨tw, f1, -, -, H', F, f2⟩ := (still ▸ H).spin hT hp (some i) b v hv
  have still' := ((Runs.each (ok := fun x : Low U Z => ∀ id n y, x ≠ .core id n y) (P := fun _ _ => True) fun n =>
    (Runs.elim (P := fun _ => True) (fun _ => Runs.pure trivial) fun ω _ => Runs.call (x := Low.grow id _ h.set h.order i ((ω i).at n)) nofun).bind fun _ _ => Runs.sample _).law
    (J := fun u : LowSt U Z => u.1.1 = v.2.1.1) (fun x u hx hu r hr => (low_still hx r hr).trans hu) rfl z hz).2
  obtain rfl := mem_lawWith_pure.1 hw
  refine .inr (still' ▸ H'.committed hh ok.2.2 ⟨ok.1, ok.2.1⟩ ⟨_, f1 ▸ put_mem, (f2 (tossed_of_tag e2 ok.1) (e1 ▸ ok.2.1)).1⟩ ?_)
  rw [f1]; exact cl
theorem saneAt3 : SaneAt 3 := by
  intro Γ hρ U Z j g N d a K x hx
  obtain ⟨i, run, id, b, rfl⟩ : ∃ i run id b, x = .step i run (.inr (.commit id b)) := by
    rcases x with _ | ⟨i, run, _ | x⟩ | _ | _
    any_goals cases hx
    cases x <;> cases hx
    exact ⟨_, _, _, _, rfl⟩
  refine keepsSane_step fun t R H hi _ r hr => ?_
  have H' := H.logged (.step i run (.inr (.commit id b)) r.1.1 []) rfl
  have no (e : r = ((.refused, t.2 i), R)) : Fine U Z j g N d a (t.1.add (.step i run (.inr (.commit id b)) r.1.1 []),
      update t.2 i r.1.2) r.2 := by subst e; rw [update_eq_self]; exact .inr H'
  simp only [control] at hr
  split at hr
  · rename_i h hh
    split_ifs at hr with ok
    · obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
      rw [op, lawWith_call] at hy
      have er := mem_lawWith_pure.1 hr
      rw [show r.1.2 = _ from congrArg (·.1.2) er, show r.2 = _ from congrArg (·.2) er]
      exact commit_sane H' (rows_T hρ) hh ok y hy
    · exact no (mem_lawWith_pure.1 hr)
  · exact no (mem_lawWith_pure.1 hr)

end Glaze.Game.Joined.Sess
