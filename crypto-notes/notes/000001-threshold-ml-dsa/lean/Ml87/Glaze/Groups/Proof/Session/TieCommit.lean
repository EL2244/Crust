import Ml87.Glaze.Groups.Proof.Session.CommitEnd
import Ml87.Glaze.Groups.Proof.Session.TieLight
-- A copy of `Ml87.Glaze.Joined.Proof.Session.TieCommit` for keys on small groups.
/-! # Sessions: the move Commit keeps the tie -/
noncomputable section
namespace Glaze.Game.Joined.Sess
open Common hiding Vec
open Common.Threshold Common.KeyOnly MeasureTheory Function Classical JointTest
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} (U : PieceSet Γ.ρ) (Z : ℝ) (j : Party Γ.ρ) (g : Bytes → Out) (N : Test.Counts) (d : Deal Γ.ρ) (a : Rho × Mat)
  (K K' : Party Γ.ρ → Party Γ.ρ → B32)

theorem operate_commit (i id S B b) (V : Vault Γ) : operate (keyOf d a).pub i (.commit id S B b) V =
    sample (Common.unif B32) >>= fun sd => ora (.padCommit id i b sd) >>= fun cm => ask (.spin id b) >>= fun w =>
      each _ (commitL a i id S B b V sd w) >>= fun r => pure ((cm, padWith 0 fun n => (r n).2), { V with
        seed := update V.seed (id, b) sd
        drawn := fun x => if h : ∃ n : Fin B.K, x = (id, B.number b n) then (r h.choose).1 else V.drawn x }) := by
  refine congrArg _ (funext fun sd => congrArg _ (funext fun cm => congrArg _ (funext fun w => congrArg (each _ · >>= _) (funext fun n => ?_))))
  unfold commitL
  cases w <;> cases V.listed (id, B.number b n) <;> rfl
theorem midOp_commit (o i id S B b) {s : Sim Γ} (h : s.made (id, b, i) = none) : midOp U Z j o K i (.commit id S B b) s =
    low (.arm (id, b, i)) >>= fun _ => sample (Common.unif Dig) >>= fun cm => midCheck U Z j s (some i) (.spin id b) >>= fun w =>
      each _ (commitR U Z i id S B b w.1) >>= fun r =>
        pure ((cm, padWith 0 r), { w.2 with made := update w.2.made (id, b, i) (some (cm, padWith 0 r)) }) := if_pos h
variable {U Z j g N d a K K'}
theorem commit_op {t L R i id b h} (hs : Sane U Z j g N (keyOf d a).pub t R.1.1 R.2.1.1) (ht : Tie U Z d a K K' L R)
    (hh : (t.2 i).pools id = some h) (ok : h.tag ≠ none ∧ b < h.order.blocks ∧ h.stage b = .fresh) :
    Coupled (After U Z j d a K K') 1 0 (leftOp U j g d a i (.commit id h.set h.order b) L) (nowOp U Z j g N d a K i (.commit id h.set h.order b) R) := by
  obtain ⟨⟨⟨L, w⟩, cl⟩, T⟩ := L; obtain ⟨⟨s, m⟩, ⟨c, tr⟩, st⟩ := R
  obtain ⟨hi, q, hq, e1, e2, e3, e4⟩ := hs.ledgers i id h hh
  have made : s.made (id, b, i) = none := by have := (e4 b).1; rwa [ok.2.2] at this
  have view : s.view (id, b, i) = none := by_contra fun c => hs.view_made c made
  obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 fun c => (Option.ne_none_iff_exists'.2 ⟨q, hq⟩) ((ht.pools id).1.1 c)
  have pq := (ht.pools id).2 p hp q hq
  have qk := hs.pools id q hq
  have hq' : q.tossed ≠ none ∧ b < q.order.blocks := ⟨tossed_of_tag e3 ok.1, e2 ▸ ok.2.1⟩
  have hp' : p.tossed ≠ none ∧ b < p.order.blocks := ⟨pq.same.2.2.2.1 ▸ hq'.1, pq.same.2.1 ▸ hq'.2⟩
  have joined : i ∈ p.joined := pq.same.2.2.1 ▸ (qk.hidden i hi).2.1.2 (by rw [hh]; simp)
  have spin (tr st T) := spin_tie U Z j g N d a c tr st (some i) T hp hq pq.same.2.2.2.2.1 pq.same.2.1 hp' hq'
  have loop (sd ω z₀) (c₀ : Core U Z) (T₀ : Table Γ) (fresh : ∀ n, T₀ (.cellPad id i b sd n) = none) :=
    midway_all g N d a (V := L.vault i) (sd := sd) (z₀ := z₀) (c₀ := c₀)
    (t₀ := { tr with law := update tr.law (.seed (id, b, i)) (some ((Common.unif B32).map .seed)) })
    (st₀ := update st (.seed (id, b, i)) (some (.seed sd))) (ω := ω) (ht.keys i).1 (fun n => by
      obtain ⟨e, he, -, -, k, -⟩ := pq.draws i joined hi b hp'.2 n n.2
      exact ⟨e, he, (update_of_ne (fun e => by cases e) ..).trans (k made).1, (update_of_ne (fun e => by cases e) ..).trans (k made).2⟩) fresh
  have stop : w.stop = none := ht.stop.1
  rw [left_op U j g d a i _ (fun _ _ _ _ e => by cases e), now_op, e1, e2, ← pq.same.1, ← pq.same.2.1]
  refine Coupled.map ?_
  rw [operate_commit, midOp_commit U Z j K _ _ _ _ _ _ made, lawWith_sample_seq, low, lawWith_call_seq, low_arm, PMF.bind_map]
  refine coupled_same _ fun sd _ => ?_
  simp only [comp_apply]
  by_cases hit : Touched s.table id i b sd
  · refine coupled_of_supports fun y hy y' hy' => .inl ⟨.hit, ?_, .inr (.inl ⟨id, b, i, sd, ?_⟩)⟩
    · obtain ⟨_, -, hy⟩ := mem_lawWith_seq.1 hy
      obtain ⟨_, -, hy⟩ := mem_lawWith_seq.1 hy
      obtain ⟨_, -, hy⟩ := mem_lawWith_seq.1 hy
      rw [mem_lawWith_pure.1 hy]
      simp only [Watch.note, Watch.halt, update_self, stop, if_pos ((ht.seen.2 id i b sd).2 hit), Option.none_or]
    · obtain ⟨cm, hcm, hy'⟩ := mem_lawWith_seq.1 hy'
      obtain ⟨v, hv, hy'⟩ := mem_lawWith_seq.1 hy'
      obtain ⟨r, hr, hy'⟩ := mem_lawWith_seq.1 hy'
      rw [(mem_lawWith_sample.1 hcm).2] at hv
      obtain ⟨_, ω, tw, c', -, -, -, -, rfl⟩ := right_support (spin _ _ T) v hv
      obtain ⟨x, -, -, -, k2, -⟩ := right_support (loop sd ω L.pools c' (fun _ => none) fun _ => rfl) r hr
      have := k2 (.seed (id, b, i)) fun _ _ e => by cases e
      rw [mem_lawWith_pure.1 hy']
      exact ⟨by simp, this.2.trans (update_self ..), this.1.trans (by dsimp only; rw [update_self]), hit⟩
  have cm0 : w.cm (id, b, i) = none := (congrFun ht.ghosts.2.2 (id, b, i)).trans (congrArg (Option.map _) made)
  have empty (y) (u : Under id i b sd y) : T y = none := by
    have := ht.table y
    rw [u.empty hit, if_neg] at this
    · exact this.symm
    · rcases u with rfl | ⟨n, rfl⟩ <;> exact fun h => h.2.1 cm0
  rw [lawWith_seq, lawWith_sample_seq]
  erw [link_ora]
  simp only [tabled, empty _ (.inl rfl), Option.elim_none, PMF.map_comp, PMF.bind_map]
  refine coupled_same (Common.unif Dig) fun cm _ => ?_
  simp only [comp_apply]
  rw [lawWith_seq, lawWith_seq, link_ask, PMF.bind_map]
  refine coupled_bind (spin _ _ _) ?_
  rintro _ _ ⟨ω, tw, c', f1, f2, f3, rfl, rfl⟩
  simp only [comp_apply, lawWith_seq]
  refine coupled_bind (loop sd ω _ c' _ fun n => (update_of_ne (fun e => by cases e) ..).trans (empty _ (.inr ⟨n, rfl⟩))) fun r r' k => Coupled.pure ?_
  have seen : ¬ Touched w.seen id i b sd := fun c => hit ((ht.seen.2 id i b sd).1 c)
  by_cases meet : Known w.seen w.cm cm
  · exact .inl ⟨.coll, by simp only [Watch.note, Watch.halt, update_self, stop, if_neg seen, if_pos meet, Option.none_or], trivial⟩
  refine .inr ⟨congrArg (fun f => (cm, padWith 0 f)) (funext fun n => ?_),
    tie_committed (p := { p with spins := tw }) (q := { q with spins := tw }) (ht.spun hp hq f3 f2) hi update_on update_on f1 made view hit
    (fun n ct x o ℓ => ?_) k (fun n => ?_) (fun x hx => dif_neg fun ⟨n, e⟩ => hx n e) ?_ rfl rfl rfl ?_⟩
  · obtain ⟨-, -, -, -, -, k⟩ := k
    obtain ⟨_, _, -, k, -⟩ := k n _ rfl
    exact congrArg Prod.snd k
  · by_contra c
    obtain ⟨-, b', n', v, e, k, -⟩ := qk.provedHidden _ hi c
    rw [← pq.same.2.1] at e
    rw [← (p.order.number_inj n.2 e.2 e.1).1] at k; exact absurd (k.1.symm.trans view) nofun
  · have e : ∃ n' : Fin p.order.K, (id, p.order.number b n) = (id, p.order.number b n') := ⟨n, rfl⟩
    rw [dif_pos e, ← (p.order.number_fin_inj (Prod.mk.inj e.choose_spec).2).2]
  · simp only [Watch.note, Watch.halt, update_self, stop, if_neg seen, if_neg meet, Option.none_or]
  · exact fun c => c.elim (·.elim (ht.stop.2 ∘ .inl) fun c => meet (ht.known.2 c)) (ht.stop.2 ∘ .inr)
theorem tieAt3 : TieAt 3 := by
  intro Γ _ U Z j g N d a K K' x hx
  obtain ⟨i, run, id, b, rfl⟩ : ∃ i run id b, x = .step i run (.inr (.commit id b)) := by
    unfold kind at hx; split at hx <;> first | exact ⟨_, _, _, _, rfl⟩ | cases hx
  refine keepsTie_step U Z j g N d a K K' i run _ fun t L R _ _ hs ht => ?_
  simp only [control]
  split
  · split_ifs with ok
    · rw [op, lawWith_call_seq, lawWith_call_seq]
      refine coupled_bind (commit_op hs ht ‹_› ok) fun r r' e => Coupled.pure ?_
      rcases e with e | ⟨e, k⟩
      exacts [.inl e, .inr ⟨by rw [e], k⟩]
    · exact Coupled.pure (.inr ⟨rfl, ht⟩)
  · exact Coupled.pure (.inr ⟨rfl, ht⟩)

end Glaze.Game.Joined.Sess
