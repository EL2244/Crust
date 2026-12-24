import Glaze.Game.Quantum.At228.Proof.Argument.Argues.Answer
/-! # The environment beside the board is the game over the board against the reduction -/
namespace Glaze.Game.At228.Argument.Host
export Glaze.Game.Argument.Host (Fixed Like Shadow Special Tied Won Wp coins_merge first game₂ join_still law_ideal law_move law_only ledgerAt merge only_control only_echo shut_map track)
end Glaze.Game.At228.Argument.Host
namespace Glaze.Game.At228.Argument.Host.Tied
export Glaze.Game.Argument.Host.Tied (both comp imp maps)
end Glaze.Game.At228.Argument.Host.Tied
namespace Glaze.Game.At228.Argument.Host.Wp
export Glaze.Game.Argument.Host.Wp (tied)
end Glaze.Game.At228.Argument.Host.Wp
noncomputable section
namespace Glaze.Game.At228.Argument.Host
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Common.Hop
open Finset hiding image
variable {Γ : Setting} (g : Fixed Γ) (C : Finset (Party Γ.ρ)) (k : Public) (Qa Qs Qr : ℕ)

theorem Begins.claim {g : Fixed Γ} {C k i run Qa Qs Qr w log st state x z b n d os} (hK : 0 < Γ.ρ.K)
    (h : Begins C k i run Qa Qs Qr log st state x z n d) : Claim g C k i run Qa Qs Qr w log st state os x z d b := by
  by_cases hx : Special (.inr x)
  swap; · exact h.calm hx
  cases x <;> try exact hx.elim
  exacts [h.join, h.list hK, h.prove, h.answer]
/-- The relation between the two worlds with the board. -/
def Boarded (v : Run Γ × Noted Γ × Desk Γ × Ideal Γ) (u : Outer Γ × Config (scheme₂ Γ)) : Prop :=
  Good C k v.1 v.2.1 ∧ u.1.2.2 = v.2.2.1 ∧ u.2.shared = merge v.1.coins v.2.2.2 ∧ u.2.state = v.1.state ∧ Logs C v.1.log u.1.1 u.2.log ∧
    ∀ l ∉ C, Shadow (v.1.state l) (u.1.2.1 l) ∧ Faces v.2.2.1 l (u.1.2.1 l)
theorem board_move (tame : g.Tame) (hK : 0 < Γ.ρ.K) (x : Move (scheme₃ Γ)) (v u) (rel : Boarded C k v u) :
    Tied (fun r r' => r.1 = r'.1 ∧ Boarded C k r.2 r'.2) (under (boardHost C (Γ.ρ.N * Qa)) (hosting g C Qa Qs Qr) x v)
      (under (game₂ g Qa Qs Qr) (extractor C Qa Qs Qr k) x u) := by
  obtain ⟨w, n, d, b⟩ := v
  obtain ⟨⟨wl, st, d'⟩, log, state, z⟩ := u
  obtain ⟨good, rfl, rfl, rfl, logs, sh⟩ : Good C k w n ∧ d' = d ∧ z = merge w.coins b ∧ state = w.state ∧ Logs C w.log wl log ∧
    ∀ l ∉ C, Shadow (w.state l) (st l) ∧ Faces d l (st l) := rel
  have still : Boarded C k (w, n, d', b) ((wl, st, d'), ⟨log, w.state, merge w.coins b⟩) := ⟨good, rfl, rfl, rfl, logs, sh⟩
  have next {i s t d''} (a : Shadow s t) (f : Faces d'' i t) (far : ∀ id l, l ≠ i → d''.faked (id, l) = d'.faked (id, l)) (l) (hl : l ∉ C) :
      Shadow (update w.state i s l) (update st i t l) ∧ Faces d'' l (update st i t l) := by
    by_cases e : l = i
    · subst e; simp only [update_self]; exact ⟨a, f⟩
    · simp only [update_of_ne e]; exact ⟨(sh l hl).1, fun id p m => far id l e ▸ (sh l hl).2 id p m⟩
  cases x with
  | oracle y =>
    rcases y with y | y | y
    · simp only [under, hosting, extractor, lawWith_pure, lawWith_map, law_only g Qa Qs Qr (p := move₂ (.oracle _)) (.call trivial),
        PMF.pure_map]
      exact Coupled.pure ⟨rfl, still⟩
    · simp only [under, hosting, extractor, lawWith_pure, lawWith_map, law_only g Qa Qs Qr (p := move₂ (.oracle _)) (.call trivial),
        PMF.pure_map]
      exact Coupled.pure ⟨rfl, still⟩
    · simp only [under, hosting, extractor, lawWith_map, lawWith_call, boardHost, serving, shut_map, law_pen, PMF.map_comp]
      exact Tied.maps _ fun r hr => ⟨rfl, good, rfl, rfl, rfl, logs, fun l hl => ⟨(sh l hl).1, fun id p m => by
        simp only [Function.comp]; rw [show r.2.faked = _ from pen_faked hr]; exact (sh l hl).2 id p m⟩⟩
  | corrupt i => simp only [under, hosting, extractor, lawWith_pure, PMF.pure_map]; exact Coupled.pure ⟨rfl, still⟩
  | ideal c x =>
    simp only [under, hosting, extractor, lawWith_map, law_ideal g Qa Qs Qr logs.corrupt]
    by_cases hc : ∀ l ∈ c, l ∈ C
    · simp only [if_pos hc, lawWith_map, lawWith_sample, coins_merge, PMF.map_comp]
      exact Tied.maps _ fun r hr => ⟨rfl, good.coins hc hr, rfl, rfl, rfl, logs, sh⟩
    · simp only [if_neg hc, lawWith_pure, PMF.pure_map]; exact Coupled.pure ⟨rfl, still⟩
  | step i run x =>
    rcases x with t | ⟨x, os⟩
    · have iff : (i ∉ C ∧ (model₂ Γ Qa Qs Qr).allows log i run (.inl t) ∧ ((Sum.inl t : _ ⊕ In₂ Γ).isLeft → ∀ t, ¬ log.Started i run t)) ↔
          May C Qa Qs Qr w.log i run (.inl t) := by simp only [logs.started]; rfl
      simp only [under, hosting, extractor, lawWith_seq, law_move g i Qa Qs Qr logs.corrupt, iff]
      by_cases may : May C Qa Qs Qr w.log i run (.inl t)
      swap; · simp only [if_neg may, lawWith_pure, PMF.pure_bind, PMF.pure_map]; exact Coupled.pure ⟨rfl, still⟩
      obtain ⟨μ, hμ, e⟩ := (calm (g := g) (run := run) (x := .inl t) (good.sound i may.1) good.sized id).law
      simp only [if_pos may, show ¬ Empty₃ (Γ := Γ) (.inl t) from nofun, if_false, lawWith_map, lawWith_serve, Input.bare, Sum.map_inl, id, e,
        PMF.map_comp, PMF.bind_map, PMF.map_bind]
      refine Tied.both μ fun r hr => ?_
      simp only [Function.comp, lawWith_seq, law_only g Qa Qs Qr ((only_control ..).via fun x _ => only_echo _ _ x), PMF.pure_bind,
        lawWith_pure, PMF.pure_map]
      exact Coupled.pure ⟨rfl, good.step (x := .inl t) (hμ r hr), rfl, rfl, rfl, logs.command t _ _,
        next ((hμ r hr).shadow _ (sh i may.1).1) (sh i may.1).2 fun _ _ _ => rfl⟩
    have iff : (i ∉ C ∧ (model₂ Γ Qa Qs Qr).allows wl i run (.inr x)) ↔ May C Qa Qs Qr w.log i run (.inr (x, os)) :=
      and_congr_right' ((logs.kept.allows (.inl rfl)).symm.trans (and_iff_left nofun).symm)
    simp only [under, hosting]
    rw [extractor_step]
    simp only [iff]
    by_cases may : May C Qa Qs Qr w.log i run (.inr (x, os))
    swap; · simp only [if_neg may, lawWith_pure, PMF.pure_map]; exact Coupled.pure ⟨rfl, still⟩
    have al (x') (e : Like x x') : (model₂ Γ Qa Qs Qr).allows log i run (.inr x') := (logs.caps.allows e).1 may.2.1
    by_cases ne : Empty₃ (Γ := Γ) (.inr (x, os))
    · have like : Like x (.pool1 0 ∅ 0) := by
        cases x <;> try cases ne
        rename_i id S B; cases B; exacts [.inr (.inr ⟨id, S, rfl, rfl⟩), nomatch ne]
      have tr : track g i k run (.inr (.pool1 0 ∅ 0)) (.inner .refused) (st i) = st i :=
        congrArg (fun l => (((st i).1.1, l, (st i).1.2.2), (st i).2)) (show ledgerAt g k i run (.inr (.join 0 ∅ 0)) _ _ = _ by
          rw [ledgerAt, control, if_neg fun m => notMem_empty _ m.2.1]; rfl)
      simp only [if_pos may, if_pos ne, before, pure_bind, law_rest logs.corrupt may.1 (al _ like),
        join_still fun m => notMem_empty i m.2.1, lawWith_pure, PMF.pure_bind, afterLaw, PMF.pure_map, ending, tr, update_eq_self]
      exact Coupled.pure ⟨rfl, good.skip, rfl, rfl, (update_eq_self ..).symm, logs.step like os _ _, by
        simpa only [Run.stepped, update_eq_self] using sh⟩
    simp only [if_pos may, if_neg ne, lawWith_map, lawWith_serve, PMF.map_comp]
    refine Coupled.map (Tied.imp (Tied.comp (Wp.tied (loose_call C _ i os) (steps tame may.1 (good.sound i may.1) good.sized (good.room may ne))
      ⟨rfl, rfl⟩) (Begins.claim (w := wl) (b := b) (os := os) hK
        ⟨logs.corrupt, may.1, al, good.sound i may.1, good.sized, (sh i may.1).1, (sh i may.1).2⟩)) ?_)
    rintro ⟨⟨y, s⟩, ⟨z', o⟩, n', d'', b'⟩ _ ⟨⟨_, _⟩, ⟨rfl, _, a, rfl, rfl⟩, x', like, tr, rfl, f, far⟩
    refine ⟨rfl, good.step (x := .inr (x, os)) a, rfl, rfl, rfl, logs.step like os _ _, ?_⟩
    simp only [Function.comp, ending, Run.stepped] at tr ⊢
    rw [tr]; exact next (a.shadow _ (sh i may.1).1) f far

/-! ## The verdict -/
theorem Logs.won {g : Fixed Γ} {C w₃ w w₂ Qa Qs Qr f} (h : Logs C w₃ w w₂) (bad : ∀ l, w₃.Corrupt l ↔ l ∈ C)
    (a : Won g (model₃ Γ Qa Qs Qr) f w₃) : Won g (model₂ Γ Qa Qs Qr) f w₂ := by
  have agreed {s x y} : (model₂ Γ Qa Qs Qr).Agreed w₂ s x y = (model₃ Γ Qa Qs Qr).Agreed w₃ s x y := by
    simp only [Model.Agreed, Model.Enough, Model.Honest, Log.Party, h.started, h.corrupt, bad, h.noted, exists_false, and_false]
  have reach {s x y} (r : (model₂ Γ Qa Qs Qr).Reach w₂ s x y) : (model₃ Γ Qa Qs Qr).Reach w₃ s x y := by
    induction r with
    | first => exact .first
    | next _ m ih => exact .next ih (agreed ▸ m)
  refine ⟨⟨a.1.1, .inl ?_, fun x r => ?_⟩, fun x l t => a.2 x ?_ ?_⟩
  · exact h.pub ▸ a.1.2.1.resolve_right fun ⟨_, _, _, _, _, _, _, m⟩ => (h.noted ..).2 m
  · have := a.1.2.2 x (reach r)
    simp only [Model.Fit, Model.Honest, Log.Party, h.corrupt, bad, h.noted, exists_false, and_false] at this ⊢
    exact this
  · cases l with
    | first => exact .first
    | next _ _ _ m => obtain ⟨_, _, _, _, _, m⟩ := m; exact ((h.noted ..).1 m).elim
  · obtain ⟨r, e, c, hc, i, e', run, m⟩ := t
    exact ⟨r, e, c, hc, i, e', run, (h.started ..).1 m⟩

end Glaze.Game.At228.Argument.Host
