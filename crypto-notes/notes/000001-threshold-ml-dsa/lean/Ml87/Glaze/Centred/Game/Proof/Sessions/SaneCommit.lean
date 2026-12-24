import Ml87.Glaze.Centred.Game.Proof.Sessions.SaneOpen
import Ml87.Glaze.Centred.Game.Proof.Sessions.StepsCheck
import Ml87.Glaze.Centred.Game.Proof.Sessions.StepsLoop
-- A copy of `Glaze.Centred.Game.Proof.Sessions.SaneCommit` at the constants of ML-DSA-87.
/-! # Sessions: Commit keeps the simulator's state sane -/
noncomputable section
namespace Glaze.Game.Sess
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
variable {Γ : Setting} {U : PieceSet Γ.ρ} {Z : ℝ} {j : Party Γ.ρ} {g : Bytes → Out} {N : Test.Counts} {k : Public}
  {t : Top Γ} {s : Sim Γ} {c : Core U Z} {d : Deal Γ.ρ} {a : Rho × Mat} {K : Party Γ.ρ → Party Γ.ρ → B32}

/-- A new commitment that meets no older one, on a block whose tosses were read. -/
theorem Sane.committed (H : Sane U Z j g N k t s c) {i id h b cm padded} (hh : (t.2 i).pools id = some h) (hst : h.stage b = .fresh)
    (ok : h.tag ≠ none ∧ b < h.order.blocks) (tw : ∃ p ∈ s.pools id, ∀ n < p.order.K, p.twists (p.order.number b n) ≠ none)
    (no : ¬ Meets s.table (fun x => (s.made x).map (·.1)) s.view id i b cm) :
    Sane U Z j g N k (restage t i id h b (.committed cm)) { s with made := update s.made (id, b, i) (some (cm, padded)) } c := by
  set s' : Sim Γ := { s with made := update s.made (id, b, i) (some (cm, padded)) }
  have here : s'.made (id, b, i) = some (cm, padded) := update_on
  have off {x} (e : x ≠ (id, b, i)) : s'.made x = s.made x := update_off e
  have hm : s.made (id, b, i) = none := by
    obtain ⟨-, p, -, -, -, -, e⟩ := H.ledgers i id h hh
    have := (e b).1; rwa [hst] at this
  have hv : s.view (id, b, i) = none := by by_contra e; exact H.view_made e hm
  have used {id' b' i'} := @used_restage Γ t i id h b (.committed cm) hh (by rw [hst]; nofun) id' b' i'
  refine { H with
    pools := fun id' p hp => have Q := H.pools id' p hp; { Q with
      hidden := fun l hl => ⟨(Q.hidden l hl).1, (Q.hidden l hl).2.trans (restage_none hh ..).symm⟩
      slots := fun b' n ω hn h => let ⟨z, hz, o⟩ := Q.slots b' n ω hn h
        ⟨z, hz, { o with released := fun e l hl => used (o.released e l hl) }⟩
      closed := fun b' e => let ⟨w, seeds, e1, e2, e3⟩ := Q.closed b' e
        ⟨w, seeds, e1, e2, fun n hn => let ⟨pads, e4, z, hz, f, e5, e6⟩ := e3 n hn
          ⟨pads, e4, z, hz, f, e5, e6.imp_right fun ⟨l, hl, e7⟩ => ⟨l, hl, fun x hx e8 => ?_⟩⟩⟩ }
    ledgers := fun i' id' h' hh' => ?_
    approved := fun i' run M e => H.approved i' run M (restage_approved (t := t) .. ▸ e)
    count := let ⟨F, h1, h2, h3⟩ := H.count
      ⟨F, h1, h2, fun x hx => let ⟨q, hq, e⟩ := h3 x hx; ⟨q, hq, fun l hl => used (e l hl)⟩⟩
    made := fun id' b' i' e => ?_
    view := fun id' b' i' w hw => let ⟨e1, x, sd, e2, e3⟩ := H.view id' b' i' w hw
      ⟨e1, x, sd, (off (by rintro ⟨⟩; rw [hm] at e2; cases e2)).trans e2, e3⟩
    bare := fun ct n l e => let ⟨e1, id', b', m, ch, o, q, hq, e2, e3, e4⟩ := H.bare ct n l e
      ⟨e1, id', b', m, ch, o, q, hq, e2, e3, used e4⟩
    commits := fun id' i' b' sd x e => ⟨(H.commits id' i' b' sd x e).1, fun e' y hy e'' => ?_⟩ }
  · by_cases c : (id', b', l) = (id, b, i)
    · cases c
      obtain rfl := Option.some.inj (here.symm.trans hx)
      exact no (.inr (.inr ⟨_, w, e1, e8.symm⟩))
    · exact e7 x ((off c).symm.trans hx) e8
  · obtain ⟨h₀, hh₀, e1, e2, e3, e4⟩ := restage_pools hh hh'
    obtain ⟨hu, q, hq, f1, f2, f3, f4⟩ := H.ledgers i' id' h₀ hh₀
    refine ⟨hu, q, hq, e1.trans f1, e2.trans f2, e3 ▸ f3, fun b' => ?_⟩
    rw [e4, e3]
    split_ifs with e
    · cases e
      obtain rfl : h = h₀ := Option.some.inj (hh.symm.trans hh₀)
      exact ⟨⟨⟨padded, here⟩, hv⟩, fun _ => f2 ▸ ok⟩
    · exact ⟨(f4 b').1.mono (off e) rfl (fun _ _ h => h) rfl fun _ _ _ h => h, (f4 b').2⟩
  · rw [stageOf_restage hh]
    split_ifs with c
    · cases c; exact ⟨⟨_, rfl, nofun⟩, tw⟩
    · exact H.made id' b' i' (off c ▸ e)
  · by_cases c : (id', b', i') = (id, b, i)
    · cases c
      obtain rfl := Option.some.inj (here.symm.trans hy)
      exact no (.inl ⟨sd, e.trans (congrArg some e''.symm)⟩)
    · exact (H.commits id' i' b' sd x e).2 e' y ((off c).symm.trans hy) e''
/-- The loop of Commit reads the tosses of the block. -/
theorem commit_loop (hT : ∀ t, Γ.ρ.T - 1 < (Γ.row t).T') {i id S B b p} {u : LowSt U Z} (H : Sane U Z j g N k t s u.1.1)
    (hp : p ∈ s.pools id) (hB : B = p.order) (ok : p.tag ≠ none ∧ b < p.order.blocks) :
    ∀ r ∈ (lawWith (lowHost U Z g N d a) ((each B.K fun n => do
      let ω ← call (R := Two Ask.Ans Low.Ans) (.inl (.twist id (B.number b n)))
      ω.elim (pure ()) fun ω => call (R := Two Ask.Ans Low.Ans) (.inr (.grow id (B.number b n) S B i (ω i)))
      sample (Common.unif (Pad 11))).serve (both U Z j i) s) u).support,
      Sane U Z j g N k t r.1.2 r.2.1.1 ∧ r.1.2.table = s.table ∧ r.1.2.made = s.made ∧ r.1.2.view = s.view ∧
        ∃ q ∈ r.1.2.pools id, ∀ n < q.order.K, q.twists (q.order.number b n) ≠ none := by
  subst hB
  intro r hr
  rw [lawWith_served] at hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  obtain ⟨e1, e2, e3, e4, q, hq, o, e5⟩ := each_inv (h := under (lowHost U Z g N d a) (both U Z j i)) _
    (fun v (w : Sim Γ × LowSt U Z) => Sane U Z j g N k t w.1 w.2.1.1 ∧ w.1.table = s.table ∧ w.1.made = s.made ∧ w.1.view = s.view ∧
      ∃ q ∈ w.1.pools id, (q.tag ≠ none ∧ q.order = p.order) ∧ ∀ n, v n ≠ none → q.twists (p.order.number b n) ≠ none)
    (fun n v ⟨s', ⟨c', tr⟩, st⟩ _ ⟨H', f1, f2, f3, q, hq, ok', f4⟩ r hr => by
      obtain ⟨x, hx, hr⟩ := mem_lawWith_seq.1 hr
      obtain ⟨z, hz, hr'⟩ := mem_lawWith_seq.1 hr
      rw [lawWith_call] at hx
      obtain ⟨w, hw, rfl⟩ := mem_under.1 hx
      obtain ⟨tw, g1, -, -, g2, F, g3⟩ := H'.twist hT hq (some i) _ w hw
      have same : z.2.1 = w.1.2 ∧ z.2.2.1.1 = w.2.1.1 := by
        rcases e : w.1.1 with _ | ω <;> simp only [e, Option.elim] at hz
        · rw [mem_lawWith_pure.1 hz]; exact ⟨rfl, rfl⟩
        rw [lawWith_call] at hz
        obtain ⟨w', hw', rfl⟩ := mem_under.1 hz
        obtain ⟨w'', hw'', rfl⟩ := mem_lawWith_map.1 hw'
        rw [low, lawWith_call] at hw''
        exact ⟨rfl, low_still (fun _ _ _ _ e => by cases e) _ hw''⟩
      rw [(mem_lawWith_sample.1 hr').2, same.1, same.2]
      refine ⟨g2, by rw [g1]; exact f1, F.made.trans f2, F.view.trans f3, { q with twists := tw }, g1 ▸ put_mem, ok', fun m hm => ?_⟩
      by_cases e : m = n
      · subst e; exact (g3 ok'.1 (by rw [ok'.2]; exact number_lt ok.2 m.2)).1
      · obtain ⟨q', hq', A⟩ := F.pools id q hq
        obtain rfl := Option.mem_unique hq' (g1 ▸ put_mem)
        have := f4 m (by rwa [update_of_ne e] at hm)
        exact (A.twists _ this).trans_ne this)
    ⟨H, rfl, rfl, rfl, p, hp, ⟨ok.1, rfl⟩, fun _ h => absurd rfl h⟩ y hy
  exact ⟨e1, e2, e3, e4, q, hq, by rw [o.2]; exact fun n hn => e5 ⟨n, hn⟩ nofun⟩
/-- The operation that commits. -/
theorem commit_sane {R : NowSt U Z} (H : Sane U Z j g N (keyOf d a).pub t R.1.1 R.2.1.1) (hT : ∀ t, Γ.ρ.T - 1 < (Γ.row t).T') {i id h b}
    (hh : (t.2 i).pools id = some h) (ok : h.tag ≠ none ∧ b < h.order.blocks ∧ h.stage b = .fresh) :
    ∀ r ∈ (nowHost U Z g N d a j K (.act i (.commit id h.set h.order b)) R).support,
      Fine U Z j g N d a (restage t i id h b (.committed r.1.1)) r.2 := by
  intro r hr
  obtain ⟨w, hw, rfl⟩ := mem_nowHost.1 hr
  by_cases cl : Meets R.1.1.table (fun x => (R.1.1.made x).map (·.1)) R.1.1.view id i b w.1.1.1
  · exact .inl (.inr cl)
  obtain ⟨-, p, hp, -, e1, e2, hst⟩ := H.ledgers i id h hh
  have hm : R.1.1.made (id, b, i) = none := by have := (hst b).1; rwa [ok.2.2] at this
  simp only [midBare, midOp, if_pos hm] at hw
  obtain ⟨x, hx, hw⟩ := mem_lawWith_seq.1 hw
  rw [low, lawWith_call] at hx
  obtain ⟨y, hy, hw⟩ := mem_lawWith_seq.1 hw
  obtain ⟨z, hz, hw⟩ := mem_lawWith_seq.1 hw
  rw [(mem_lawWith_sample.1 hy).2] at hz
  have still := low_still (x := .arm (id, b, i)) (fun _ _ _ _ e => by cases e) x hx
  obtain ⟨H', f1, f2, f3, tw⟩ := commit_loop hT (still ▸ H) hp e1 ⟨e2 ok.1 ▸ ok.1, e1 ▸ ok.2.1⟩ z hz
  obtain rfl := mem_lawWith_pure.1 hw
  exact .inr (.inr (H'.committed hh ok.2.2 ⟨ok.1, ok.2.1⟩ tw (by rw [f1, f2, f3]; exact cl)))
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
      update t.2 i r.1.2) r.2 := by subst e; rw [update_eq_self]; exact .inr (.inr H')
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

end Glaze.Game.Sess
