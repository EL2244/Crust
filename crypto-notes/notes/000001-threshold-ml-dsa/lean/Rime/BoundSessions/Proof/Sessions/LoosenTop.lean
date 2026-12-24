import Rime.BoundSessions.Proof.Sessions.LoosenStep
import Rime.Proof.OpenSessions.OnceRel
open Common.Hop Rime.Recorded
noncomputable section
namespace Rime.BoundSessions.Loosen
open Classical Shared.Games Shared.GamesRime Common Rime.Tool
open Function (update update_self update_of_ne)
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {C' : PieceSet (Gs ρ W)} {g : (y : Y ρ W) → YAns ρ W y}
theorem load_form {G : Setting} (C' : PieceSet G) (i E k A star img shares lost) : ∃ r shares' lost',
    (∀ (T : Signer G) rho ks group links log, Dealt.answer (T := T) C' (.load i E k)
      ⟨rho, A, ks, star, img, shares, lost, group, links, log⟩ = pure (r, ⟨rho, A, ks, star, img, shares', lost', group, links, log⟩)) ∧
    (r = false ∧ shares' = shares ∨ r = true ∧ shares i = none ∧ ∃ E', shares' = update shares i (some (E', k))) := by
  rcases star with _ | _ | y <;> rcases img with _ | img <;> try exact ⟨false, shares, lost, fun _ _ _ _ _ _ => rfl, .inl ⟨rfl, rfl⟩⟩
  simp only [Dealt.answer]
  generalize (if i ∈ C'.1 then E else _) = E'
  split_ifs with a b
  · exact ⟨true, _, lost, fun _ _ _ _ _ _ => rfl, .inr ⟨rfl, a.2, E', rfl⟩⟩
  · exact ⟨false, shares, true, fun _ _ _ _ _ _ => rfl, .inl ⟨rfl, rfl⟩⟩
  · exact ⟨false, shares, lost, fun _ _ _ _ _ _ => rfl, .inl ⟨rfl, rfl⟩⟩
theorem step_le {s : Dealt.State (Upper ρ W)} {t : State ρ W} {lk} (h : Tied g s t lk) (x : Dealt.Call (Upper ρ W))
    (F : x.Reply × Dealt.State (Upper ρ W) → ℝ≥0∞) (F' : x.Reply × State ρ W × Lo ρ W → ℝ≥0∞)
    (le : ∀ r s' t' lk', Tied g s' t' lk' → F (r, s') ≤ F' (r, t', relink s' lk')) :
    avg (fixed (pull g) (Dealt.answer C' x s)) F ≤
      avg (lawWith (low C' g) (host x t) (relink s lk)) fun r => F' (r.1.1, r.1.2, r.2) := by
  have stay (r) := le r s t lk h
  have same {s' : Dealt.State (Upper ρ W)} (r) (a : s'.links = s.links) (a' : s'.ks = s.ks) (b : s'.group = s.group)
      (c : s'.shares = s.shares) : F (r, s') ≤ F' (r, t, relink s' lk) :=
    le r s' t lk (h.keep a a' (fun _ e => b ▸ e) (fun _ _ e => c ▸ e) fun i E k e => h.keys i E k (c ▸ e))
  have one {β : Type} {a} {b : β} {Φ : β → ℝ≥0∞} (h : F a ≤ Φ b) : avg (fixed (pull g) (pure a)) F ≤
      avg (fixed (V := Dealt.Ora.Ans (T := Lower ρ W)) (fun z => g (.inr z)) (pure b)) Φ :=
    (avg_pure ..).trans_le (h.trans_eq (avg_pure ..).symm)
  obtain ⟨rho, A, ks, star, im, shares, lost, group, links, log⟩ := s
  cases x with
  | request i l free y => rw [host, mean_map]; exact moves h free y F F' le
  | s x => rw [host, mean_map, low_below]; exact one (stay _)
  | f y => rw [host, mean_map, low_below]; exact one (stay _)
  | tries =>
    rw [host, mean_map, low_below]
    cases star with
    | none =>
      simp only [Dealt.answer, relink, if_true]
      rw [fixed_map, fixed_map, avg_map, avg_map]
      exact avg_le_avg fun r _ => same _ rfl rfl rfl rfl
    | some y => simp only [Dealt.answer, relink, reduceCtorEq, if_false]; exact one (stay _)
  | deal img =>
    rw [host, mean_map, low_below]
    rcases star with _ | _ | y <;> cases im <;> exact one (same _ rfl rfl rfl rfl)
  | load i E k =>
    rw [host, mean_map, low_below]
    obtain ⟨r, sh, lo, e, o⟩ := load_form C' i E k A star im shares lost
    rw [relink, e, e]
    rcases o with ⟨rfl, rfl⟩ | ⟨rfl, a, E', rfl⟩
    · exact one (same _ rfl rfl rfl rfl)
    refine one (le _ _ _ _ (h.keep rfl rfl (fun _ => id) (fun j _ u => ?_) fun j E₁ k₁ u => ?_))
    · have n : j ≠ i := fun c => by subst c; exact nomatch a.symm.trans u
      exact (update_of_ne n ..).trans u
    · by_cases n : j = i
      · subst n; simp only [update_self] at u ⊢; cases u; rfl
      · simp only [update_of_ne n] at u ⊢; exact h.keys j E₁ k₁ u
  | name gid vs =>
    rw [host, mean_map, low_below]
    rcases im with _ | im
    · exact one (stay _)
    simp only [Dealt.answer, relink]
    by_cases a : group = none ∧ ∀ i, Honest (G := Gs ρ W) i → (shares i).isSome
    · simp only [if_pos a]
      exact one (le _ _ _ _ (h.keep rfl rfl (fun _ u => nomatch a.1.symm.trans u) (fun _ _ => id) h.keys))
    · simp only [if_neg a]; exact one (stay _)
theorem finish_eq (c o) (s : Dealt.State (Upper ρ W)) (lk) :
    fixed (pull g) (finish (Upper ρ W) c o s) = fixed (fun z => g (.inr z)) (finish (Lower ρ W) c o (relink s lk)) := by
  obtain ⟨_, _, _, _, _, _, _ | _, _ | γ, _, _⟩ := s
  · rfl
  · refine (congrArg _ (Sess.verdict_via ..)).trans (.trans ?_ (congrArg _ (Sess.verdict_via ..)).symm)
    refine (fixed_via (fun _ => noDraw_call _) _).trans (.trans ?_ (fixed_via (fun _ => noDraw_call _) _).symm)
    rfl
  all_goals rfl
theorem avg_start (T : Signer (Gs ρ W)) (τ) (Φ : Dealt.Input (Gs ρ W) × Dealt.State T → ℝ≥0∞) : avg (fixed τ (start T)) Φ =
    avg (unif Key) fun rho => avg (unif Mat) fun A => avg (unif (Fin ρ.n → Key)) fun ks => Φ ((rho, A, fun i => (W.identity.gen (ks i)).1),
      ⟨rho, A, ks, none, none, fun _ => none, false, none, fun _ => T.empty, []⟩) := by
  simp only [start, bind, Prog.bind, sample, fixed, Hyb.avg_bind', pure, avg_pure]
theorem unnoted {n u} (c : Bool) : ¬ Ref (Noted.empty : Noted ρ W) n u c := by
  cases c <;> rintro ⟨_, _, ⟨⟩⟩
theorem loosens (c : Win) (C' : PieceSet (Gs ρ W))
    (B : Dealt.Input (Gs ρ W) → Prog (Dealt.Call (Upper ρ W)) Dealt.Call.Reply Dealt.Output) :
    (dealtGame (Masked.signer ρ W) c C').chance B ≤ (dealtGame (Share.Masked.signer ρ W) c C').chance ((loosen ρ W).run B) := by
  rw [upper_on, lower_on]
  refine on_le law Agree (fun g F F' le => ?_) (fun g x s y F F' ⟨lk, e, h⟩ le => ?_) (fun g o s y ⟨lk, e, _⟩ => ?_) B
  · rw [fixed_route, avg_start]
    refine le_trans ?_ ((congrArg (avg · F') (fixed_bind g (second (start (Lower ρ W))) _)).trans (avg_bind ..)).ge
    rw [fixed_second]
    refine le_trans ?_ (avg_start _ _ _).ge
    refine avg_le_avg fun rho _ => avg_le_avg fun A _ => avg_le_avg fun ks _ => le_trans ?_ (Eq.ge (avg_pure ..))
    exact le _ _ _ ⟨_, rfl, nofun, fun _ _ => .inr ⟨rfl, rfl⟩, fun _ _ _ _ c r => (unnoted c r).elim,
      fun _ _ _ _ c _ _ _ r => (unnoted c r).elim⟩
  · obtain ⟨t, b⟩ := y
    cases e
    rw [fixed_route]
    refine le_trans ?_ ((congrArg (avg · F') (fixed_map g _ ((host x t).serve _ (relink s lk)))).trans (avg_map ..)).ge
    rw [fixed_serve]
    exact step_le h x F F' fun r s' t' lk' k => le r s' _ ⟨lk', rfl, k⟩
  · obtain ⟨t, b⟩ := y
    cases e
    rw [fixed_route, finish_eq c o s lk, ← fixed_second]; rfl
end Rime.BoundSessions.Loosen
