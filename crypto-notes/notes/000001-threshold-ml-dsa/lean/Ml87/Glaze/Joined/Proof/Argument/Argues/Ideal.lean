import Ml87.Glaze.Joined.Proof.Argument.Argues.Ends
-- A copy of `Glaze.Joined.Proof.Argument.Argues.Ideal` at the constants of ML-DSA-87.
/-! # The environment beside the board is the game over the board against the reduction -/
noncomputable section
namespace Glaze.Game.Joined.Arguing
open Common hiding Vec
open Common.KeyOnly hiding Only
open Common.Threshold Function Classical JointTest Common.Hop Glaze.Game.Argument.Host
open Finset hiding image
variable {Γ : Setting} {S : Session Γ} {g : Fixed Γ} {C : Finset (Party Γ.ρ)} {k : Public} {Qa Qs : ℕ} {f : S.State → Sid → Option (Order Γ)}

theorem board_move_of (claim : ∀ {i run w log st state x z o b n d os}, Begins C k i run Qa Qs log st state x o n d → Claim (S := S) g C k i run Qa Qs w log st state os x z o d b)
    (base : Base g C f) (late : S.late = false) : BoardMoves g S C Qa Qs k f := by
  rintro x ⟨w, n, d, b⟩ ⟨⟨wl, st, d'⟩, log, state, z⟩ rel
  obtain ⟨good, rfl, rfl, rfl, logs, sh⟩ : Good C (Γ.ρ.N * Qa) f k w n ∧ d' = d ∧ z = (w.z, b) ∧ state = w.state ∧ Logs C w.log wl log ∧
    ∀ l ∉ C, Shadow (w.state l) (st l) ∧ Faces d l (st l) := rel
  have still : Boarded C (Γ.ρ.N * Qa) k f (w, n, d', b) ((wl, st, d'), ⟨log, w.state, w.z, b⟩) := ⟨good, rfl, rfl, rfl, logs, sh⟩
  have next {i s t d''} (a : Shadow s t) (f : Faces d'' i t) (far : ∀ id l, l ≠ i → d''.faked (id, l) = d'.faked (id, l)) (l) (hl : l ∉ C) :
      Shadow (update w.state i s l) (update st i t l) ∧ Faces d'' l (update st i t l) := by
    by_cases e : l = i
    · subst e; simp only [update_self]; exact ⟨a, f⟩
    · simp only [update_of_ne e]; exact ⟨(sh l hl).1, fun id p m => far id l e ▸ (sh l hl).2 id p m⟩
  cases x with
  | oracle y =>
    rcases y with y | y | y
    · simp only [under, hosting, extractor, lawWith_pure, lawWith_map, law_only g Qa Qs (p := move₂ (.oracle _)) (.call trivial), PMF.pure_map]
      exact Coupled.pure (.inr ⟨rfl, still⟩)
    · simp only [under, hosting, extractor, lawWith_pure, lawWith_map, law_only g Qa Qs (p := move₂ (.oracle _)) (.call trivial), PMF.pure_map]
      exact Coupled.pure (.inr ⟨rfl, still⟩)
    · simp only [under, hosting, extractor, lawWith_map, lawWith_call, boardHost, serving, shut_map, law_pen, PMF.map_comp]
      exact Tied.maps _ fun r hr => .inr ⟨rfl, good, rfl, rfl, rfl, logs, fun l hl => ⟨(sh l hl).1, fun id p m => by
        simp only [Function.comp]; rw [show r.2.faked = _ from pen_faked hr]; exact (sh l hl).2 id p m⟩⟩
  | corrupt i => simp only [under, hosting, extractor, lawWith_pure, PMF.pure_map]; exact Coupled.pure (.inr ⟨rfl, still⟩)
  | ideal c x =>
    rcases x with x | x <;> simp only [under, hosting, extractor, lawWith_map, law_ideal g Qa Qs logs.corrupt] <;> by_cases hc : ∀ l ∈ c, l ∈ C
    · simp only [if_pos hc, lawWith_map, lawWith_sample, ideal₂, PMF.map_comp]
      exact Tied.maps _ fun r hr => .inr ⟨rfl, good.moved (c := c) (x := .inl x) base.orders hr, rfl, rfl, rfl, logs, sh⟩
    · simp only [if_neg hc, lawWith_pure, PMF.pure_map]; exact Coupled.pure (.inr ⟨rfl, still⟩)
    · rcases c with _ | l
      · simp only [if_pos hc, lawWith_map, lawWith_sample, ideal₂, ideal₃, Option.elim_none, pure_map', PMF.pure_map]
        exact Coupled.pure (.inr ⟨rfl, still⟩)
      · simp only [if_pos hc, lawWith_map, lawWith_sample, ideal₂, Option.elim_some, PMF.map_comp]
        exact Tied.maps _ fun r hr => .inr ⟨rfl, good.moved (c := some l) (x := .inr x) base.orders hr, rfl, rfl, rfl, logs, sh⟩
    · simp only [if_neg hc, lawWith_pure, PMF.pure_map]; exact Coupled.pure (.inr ⟨rfl, still⟩)
  | step i run x =>
    rcases x with t | ⟨x, os⟩
    · have iff : (i ∉ C ∧ (model₂ Γ realTest S Qa Qs).allows log i run (.inl t) ∧ ((Sum.inl t : _ ⊕ In₂ Γ).isLeft → ∀ t, ¬ log.Started i run t)) ↔
          May C Qa Qs w.log i run (.inl t) := by simp only [logs.started]; rfl
      simp only [under, hosting, extractor, lawWith_seq, law_move g i Qa Qs logs.corrupt _ _ late, iff]
      by_cases may : May C Qa Qs w.log i run (.inl t)
      swap; · simp only [if_neg may, lawWith_pure, PMF.pure_bind, PMF.pure_map]; exact Coupled.pure (.inr ⟨rfl, still⟩)
      obtain ⟨μ, hμ, e⟩ := (calm (g := g) (run := run) (cap := Γ.ρ.N * Qa) (x := .inl t) (good.sound i may.1) good.sized id).law
      simp only [if_pos may, lawWith_map, lawWith_serve, Input.bare, Sum.map_inl, id, e, PMF.map_comp, PMF.bind_map, PMF.map_bind]
      refine Tied.both μ fun r hr => ?_
      simp only [Function.comp, lawWith_seq, law_only g Qa Qs ((only_control ..).via fun x _ => only_echo _ _ x), PMF.pure_bind, lawWith_pure, PMF.pure_map]
      exact Coupled.pure (.inr ⟨rfl, good.step (x := .inl t) (hμ r hr), rfl, rfl, rfl, logs.command t _ _,
        next ((hμ r hr).shadow _ (sh i may.1).1) (sh i may.1).2 fun _ _ _ => rfl⟩)
    have iff : (i ∉ C ∧ (model₂ Γ realTest S Qa Qs).allows wl i run (.inr x)) ↔ May C Qa Qs w.log i run (.inr (x, os)) :=
      and_congr_right' ((logs.kept.allows (.inl rfl)).symm.trans (and_iff_left nofun).symm)
    simp only [under, hosting]
    rw [extractor_step]
    simp only [iff]
    by_cases may : May C Qa Qs w.log i run (.inr (x, os))
    swap; · simp only [if_neg may, lawWith_pure, PMF.pure_map]; exact Coupled.pure (.inr ⟨rfl, still⟩)
    have al (x') (e : Like x x') : (model₂ Γ realTest S Qa Qs).allows log i run (.inr x') := (logs.caps.allows e).1 may.2.1
    simp only [if_pos may, lawWith_map, lawWith_serve, PMF.map_comp]
    refine Coupled.map (Tied.imp (Tied.comp (Wp.tied (loose_call C _ i os) (steps base may.1 (good.sound i may.1) good.sized (good.room may)) ⟨rfl, rfl⟩)
      (claim (w := wl) (b := b) (os := os) ⟨late, logs.corrupt, may.1, al, good.sound i may.1, (sh i may.1).1, (sh i may.1).2⟩)) ?_)
    rintro ⟨⟨y, s⟩, ⟨z', o, π⟩, n', d'', b'⟩ _ ⟨⟨_, _⟩, ⟨rfl, _, a | a, rfl, rfl⟩, x', like, tr, rfl, f, far⟩
    swap; · exact .inl (.inr a.2)
    refine .inr ⟨rfl, good.step (x := .inr (x, os)) a, rfl, rfl, rfl, logs.step like os _ _, ?_⟩
    simp only [Function.comp, ending, Play.stepped] at tr ⊢
    rw [tr]; exact next (a.shadow _ (sh i may.1).1) f far

end Glaze.Game.Joined.Arguing
