import HelpedWhiteout.Proof.StoreBind
/-! # The last binder finds the point, the challenge and the hint ahead -/
noncomputable section
namespace HelpedWhiteout.Sessions
open Common Common.Hop Classical Finset Function
open scoped ENNReal
namespace Store
variable {G : Setting} (g : (z : Pt G) → Pt.Ans z) (i₀ : Given G) (s : Pair)
abbrev late : CodeOn G (Mid G) := totalled (fun _ => sample (Setting.gauss G)) (Setting.gauss G) i₀ s

/-- A lost run stays lost. -/
theorem stay (x : Call G) (L : Log G) (K : Mid G) (F : x.Reply × Log G × Mid G → ℝ≥0∞) (d : K.lost)
    (z : ∀ r L' K', K'.lost → F (r, L', K') = 0) : avg (fixed g (step (late i₀ s) x (L, K))) F = 0 := by
  cases x with
  | h y => simp only [step, av_map]; exact avg_zero fun _ => z _ _ _ d
  | com x sd => simp only [step, av_map]; exact avg_zero fun _ => z _ _ _ d
  | lend j β k =>
    simp only [step]; split_ifs
    · simp only [late, totalled, lending, StateT.run, av_map, av_bind, av_pure]
      exact avg_zero fun _ => avg_zero fun _ => z _ _ _ d
    · exact (av_pure ..).trans (z _ _ _ d)
  | commit i β k =>
    simp only [step]; split_ifs
    · simp only [late, totalled, veiled, shutting, StateT.run, av_map]
      exact avg_zero fun _ => z _ _ _ (.inl d)
    · exact (av_pure ..).trans (z _ _ _ d)
  | bind i β rq =>
    simp only [step]
    rcases L.token (rq.rid, rq.k, i) with _ | t
    · exact (av_pure ..).trans (z _ _ _ d)
    simp only [Option.elim]; split_ifs
    · simp only [late, totalled, showing, StateT.run, av_map, av_bind, av_pure]
      exact avg_zero fun _ => avg_zero fun _ => z _ _ _ d
    · exact (av_pure ..).trans (z _ _ _ d)
  | answer i β k sd =>
    simp only [step]
    rcases L.token (β.rid, k, i) with _ | ⟨sent, _ | rq, sp⟩
    · exact (av_pure ..).trans (z _ _ _ d)
    · exact (av_pure ..).trans (z _ _ _ d)
    simp only [Option.elim]; split_ifs
    swap; · exact (av_pure ..).trans (z _ _ _ d)
    obtain ⟨seen, l, e, -, hl⟩ := looked_at g i₀.a.2 β rq sd K
    have d' := hl.2 (.inl d)
    rw [av_map]
    refine (av_bind ..).trans ((e _).trans ?_)
    rcases challengeAt i₀.a.2 (hAt g) (comAt g K.cells) β.S rq sd with _ | ⟨ct, c⟩
    · exact (av_pure ..).trans (z _ _ _ d')
    dsimp only; split_ifs <;> simp only [av_bind, av_pure]
    exacts [z _ _ _ d', avg_zero fun _ => z _ _ _ d', z _ _ _ d']

/-- One call, on related states. -/
theorem step_le (x : Call G) (L : Log G) (K : Mid G) (K' : Kept G) (Y : Place → Pair) (F : x.Reply × Log G × Mid G → ℝ≥0∞)
    (F' : x.Reply × Log G × Kept G × (Place → Pair) → ℝ≥0∞) (h : L.Inv) (T : Tie g i₀.a.2 s L K K' Y)
    (z : ∀ r L' K, K.lost → F (r, L', K) = 0) (le : ∀ r L K K' Y, Tie g i₀.a.2 s L K K' Y → F (r, L, K) ≤ F' (r, L, K', Y)) :
    avg (fixed g (step (late i₀ s) x (L, K))) F ≤ avg (fixed g (step (ahead false i₀ s) x (L, K', Y))) F' := by
  have skip (r) : avg (fixed g (pure (r, L, K))) F ≤ avg (fixed g (pure (r, L, K', Y))) F' := by
    rw [av_pure, av_pure]; exact le _ _ _ _ _ T
  cases x with
  | h y => simp only [step, av_map]; exact avg_le_avg fun _ _ => le _ _ _ _ _ T
  | com x sd =>
    simp only [step, av_map, late, totalled, veiled, ahead, T.cells]; exact avg_le_avg fun _ _ => le _ _ _ _ _ T
  | lend j β k =>
    simp only [step]; split_ifs with c
    swap; · exact skip _
    simp only [late, totalled, lending, ahead, StateT.run, av_map, av_bind, av_pure]
    exact avg_le_avg fun y _ => avg_le_avg fun δ _ => le _ _ _ _ _ (T.lend h c y δ _ _)
  | commit i β k =>
    simp only [step]; split_ifs with c
    swap; · exact skip _
    simp only [late, totalled, veiled, shutting, ahead, StateT.run, av_map]
    refine avg_le_avg fun v _ => ?_
    by_cases a : K.lost ∨ ((β.rid, k, i), v.1) ∈ K.seen
    · exact (z _ _ _ a).le.trans zero_le
    · exact le _ _ _ _ _ (T.commit c.2.2 v a)
  | bind i β rq =>
    simp only [step]
    rcases e : L.token (rq.rid, rq.k, i) with _ | t
    · exact skip _
    simp only [Option.elim]; split_ifs with c
    swap; · exact skip _
    simp only [late, totalled, showing, ahead, StateT.run, av_map, av_bind, av_pure, av_sample]
    rw [avg_swap]
    refine avg_le_avg fun sd _ => ?_
    by_cases a : ∀ j ∈ (β.S \ G.C).erase i, (j, β, rq) ∈ L.bound
    · rw [if_pos a]
      have nd : NoDraw (row β.S fun j => if j ∈ G.C then onPad (rq.rid, rq.k, j) (rq.L j) else pure (K'.pad (rq.rid, rq.k, j)) : On G _) :=
        noDraw_row _ fun j => by split_ifs; exacts [fun _ => trivial, trivial]
      simp only [Bool.false_eq_true, if_false, av_bind, av_eval g nd, av_sample, av_eval g (noDraw_onH _), av_pure]
      refine avg_le_avg fun y _ => le _ _ _ _ _ (T.bind h e c y sd _ _ _ _ _ (.inl ?_))
      have hi := (signs h c.1 (c.2.1.symm ▸ e)).2.1
      have w (p) : w1Of i₀.a.2 β.S rq (update (eval g (row β.S fun j => if j ∈ G.C then onPad (rq.rid, rq.k, j) (rq.L j)
          else pure (K'.pad (rq.rid, rq.k, j)) : On G _)) i p) = highAt g i₀.a.2 (update K'.pad (rq.rid, rq.k, i) p) β rq :=
        w1Of_congr _ fun j m => by
          by_cases n : j = i
          · subst n; simp only [update_self, if_neg (mem_sdiff.1 hi).2]
          · rw [update_of_ne n, update_of_ne fun z => n (congrArg (·.2.2) z), eval_row]
            simp only [if_pos m]; split_ifs <;> rfl
      simp only [Kept.write, update_self, w]
      exact ⟨a, ⟨_, rfl⟩, rfl, trivial⟩
    · simp only [if_neg a, av_bind, av_sample, av_pure]
      exact avg_le_avg fun y _ => le _ _ _ _ _ (T.bind h e c y sd _ _ _ _ _ (.inr ⟨a, rfl, rfl, rfl⟩))
  | answer i β k sd =>
    simp only [step]
    rcases e : L.token (β.rid, k, i) with _ | ⟨sent, _ | rq, sp⟩
    · exact skip _
    · exact skip _
    simp only [Option.elim]; split_ifs with c
    swap; · exact skip _
    obtain ⟨seen, l, ev, hs, hl⟩ := looked_at g i₀.a.2 β rq sd K
    have nd := noDraw_challenged i₀.a.2 (hash := onH (G := G)) noDraw_onH (noDraw_onCom K'.cells) β.S rq sd
    rw [av_map, av_map]
    refine ((av_bind ..).trans (ev _)).trans_le (le_trans ?_ ((av_bind ..).trans (av_eval g nd _)).ge)
    rw [eval_challenged, show (fun y => eval g (onH y)) = hAt g from rfl,
      show (fun x o => eval g (onCom K'.cells x o)) = comAt g K.cells by rw [T.cells]; rfl]
    by_cases a : l
    · refine le_trans (le_of_eq ?_) zero_le
      rcases challengeAt i₀.a.2 (hAt g) (comAt g K.cells) β.S rq sd with _ | ⟨ct, c⟩
      · exact (av_pure ..).trans (z _ _ _ a)
      dsimp only; split_ifs <;> simp only [av_bind, av_pure]
      exacts [z _ _ _ a, avg_zero fun _ => z _ _ _ a, z _ _ _ a]
    obtain ⟨m, -, own⟩ := signs h c.1 e
    have T₁ := T.look hs hl a
    rcases o : challengeAt i₀.a.2 (hAt g) (comAt g K.cells) β.S rq sd with _ | ⟨ct, ch⟩
    · dsimp only; rw [av_pure, av_pure]; exact le _ _ _ _ _ (T₁.spend e c.2 [] (by simp) (by simp))
    obtain ⟨p, hc⟩ := T.passed hs hl a h m (Prod.mk.inj (own rq rfl).1).1.symm o
    have T₂ := T₁.spend e c.2 [(rq, ch)] (by simp) (List.forall_mem_singleton.2 ⟨ct, p, hc⟩)
    have d := done_spend e [(rq, ch)] h c.1 rfl
    have tests := T₁.tests e c.2 h c.1 rfl p
    dsimp only
    by_cases pk : G.Peak ch
    swap; · simp only [if_pos pk, av_pure]; exact le _ _ _ _ _ T₂
    simp only [if_neg (not_not.2 pk)]
    by_cases last : ∀ j ∈ (β.S \ G.C).erase i, (j, rq) ∈ K'.said
    · have done j m := (T₁.said _ _ _ _ (tests.2 last j m)).1
      have f := full_of_done e h c.1 rfl done
      have sh := ((T.shown (rq.rid, rq.k)).resolve_left (by rw [(own rq rfl).1]; exact not_closed e c.2 h c.1)).1
      simp only [if_pos last, if_pos (tests.2 last), av_bind, av_pure, T.hint β rq f, ← p.2 β f, hintAt, ← hc, clip, if_pos pk, Option.elim, ← sh]
      exact le _ _ _ _ _ (T₂.close d p (closed_last e c.2 _ h c.1 rfl done) _ _)
    · simp only [if_neg last, if_neg (mt tests.1 last), av_bind, av_pure]
      exact avg_le_avg fun u _ => le _ _ _ _ _ (T₂.say d p u _)
end Store
open Store in
theorem Plan.stores : Plan.Stores := fun G _ w B => by
  have (z : Pt G) : Countable z.Ans := by rcases z with (_ | _) | _ <;> infer_instance
  refine on_le_dead Pt.law (fun s => s.2.1.Inv) (fun s => s.2.2.lost)
    (fun g s t => s.1 = t.1 ∧ s.2.1 = t.2.1 ∧ Tie g s.1.1.a.2 s.1.2 s.2.1 s.2.2 t.2.2.1 t.2.2.2) (fun x s h => ?_) (fun g x s F d z => ?_)
    (fun g F F' le => ?_) (fun g x s t F F' h r z le => ?_) (fun g f s d => ?_) (fun g f s t h r => ?_) B
  · exact leaves_bind (step_inv _ x s.2 h) fun _ h => h
  · rw [av_map]; exact stay g s.1.1 s.1.2 x _ _ _ d fun r L K d => z _ _ d
  · rw [av_map, av_map]; exact avg_le_avg fun x _ => le _ _ _ .empty ⟨rfl, rfl, .empty ..⟩
  · obtain ⟨a, L, K⟩ := s; obtain ⟨_, _, K', Y⟩ := t; obtain ⟨rfl, rfl, T⟩ := r
    rw [av_map, av_map]
    exact step_le g a.1 a.2 x L K K' Y _ _ h T (fun r L K d => z _ _ d) fun r L K K' Y T => le _ _ _ ⟨rfl, rfl, T⟩
  · rw [fixed_map, map_true]; exact avg_zero fun r => by simp [unlost, d, indB]
  · obtain ⟨a, L, K⟩ := s; obtain ⟨_, _, K', Y⟩ := t; obtain ⟨rfl, rfl, T⟩ := r
    rw [fixed_map, fixed_map, map_true, map_true]
    refine avg_le_avg fun r _ => ?_
    by_cases u : unlost f r.1 r.2 a.1 L K
    · rw [decide_eq_true u, decide_eq_true (T.unset h u.1 a.1 L)]
    · rw [decide_eq_false u]; exact zero_le
end HelpedWhiteout.Sessions
