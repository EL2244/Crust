import Rime.Estimates.Proof.ShownJoinPre
import Rime.Estimates.Repair.Proof.ShownJoinRel
open Common Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Shown
open Rime.Estimates.Shown
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Tool
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {C' : PieceSet (Gs ρ W)} {Tie : Ties ρ W} {g : Table ρ W} {s s' : Upper ρ W} {X : Draw ρ}
  {kept kept' : Fin ρ.n → Option (Loaded ρ W)}
abbrev Bounded (C' : PieceSet (Gs ρ W)) (g : Table ρ W) (x : Dealt.Call (Up ρ W)) (s : Upper ρ W) (X : Draw ρ)
    (kept : Fin ρ.n → Option (Loaded ρ W))    (F : x.Reply × Upper ρ W × Draw ρ → ℝ≥0∞) (F' : x.Reply × Above ρ W × Lower ρ W → ℝ≥0∞) : Prop :=
  avg (fixed g (drawing C' x (s, X))) F ≤ avg ((bare s).map (early s kept)) fun t => avg (fixed g (nested C' x t)) F'
theorem Next.pre {β : Type} {F F'} (N : Next (β := β) C' Tie g F F') (h : Pre C' s kept) (r : β) :
    F (r, s, X) ≤ avg (bare s) fun y => F' (r, early s kept y) :=
  (N.tied r (s, X) _ (.inl ⟨kept, h, rfl⟩)).trans_eq (Hyb.avg_map ..)
theorem avg_early {x : Dealt.Call (Up ρ W)} {F' : _ → ℝ≥0∞} :
    avg ((bare s).map (early s kept)) (fun t => avg (fixed g (nested C' x t)) F') = avg (bare s) fun y =>
      avg (run C' g (host C' x (early s kept y).1) (early s kept y).2) fun r => F' (r.1.1, r.1.2, r.2) :=
  (Hyb.avg_map ..).trans (congrArg _ (funext fun _ => avg_nest ..))
theorem pre_still {x : Dealt.Call (Up ρ W)} {F F'} (N : Next C' Tie g F F') (h : Pre C' s' kept') (r : x.Reply)
    (a : ∀ X', fixed (tab g X') (Dealt.answer C' x s) = .pure (r, s')) (e : bare s' = bare s)
    (b : ∀ y, run C' g (host C' x (early s kept y).1) (early s kept y).2 = .pure ((r, (early s' kept' y).1), (early s' kept' y).2)) :
    Bounded C' g x s X kept F F' := by
  refine avg_drawing fun X' _ => ?_
  rw [a, avg_pure, avg_early]
  refine (N.pre h r).trans (le_of_eq ?_)
  simp only [e, b, avg_pure]
export Rime.Estimates.Shown (piece_first fixed_draw)
theorem run_tries {u : Above ρ W} {t : Lower ρ W} (a : t.star = none) : run C' g (host C' .tries u) t =
    (Rest.starLaw (Gs ρ W) ρ.family).map fun r => ((r.map fun _ => 0, r.elim u fun x => { u with y := x.1 }), { t with star := some r }) := by
  refine (run_map ..).trans ((congrArg _ (run_below _)).trans ?_)
  simp only [Rest.Dealt.answer, if_pos a]
  rw [fixed_map, fixed_draw, PMF.map_comp]
  exact congrArg (PMF.map · _) (funext fun o => by cases o <;> rfl)
theorem pre_tries (ht : ρ.t < ρ.n) {F F'} (N : Next C' Tie g F F') (h : Pre C' s kept) : Bounded C' g .tries s X kept F F' := by
  by_cases a : s.star = none
  swap
  · exact pre_still N h none (fun _ => by simp only [Dealt.answer, if_neg a]; rfl) rfl fun y => run_one (x := .tries) (r := none)
      (by simp only [Rest.Dealt.answer]; rw [if_neg (by simpa [early] using a)]; rfl)
  refine avg_drawing fun X' _ => le_of_le_of_eq ?_ avg_early.symm
  have p (o) : Pre C' { s with star := o } kept := ⟨h.group, h.links, h.log, .inl (h.shares.resolve_right fun ⟨_, _, e, _⟩ => by
    cases a.symm.trans e)⟩
  have up : fixed (tab g X') (Dealt.answer C' .tries s) =
      (tryLaw (Gs ρ W)).map fun o => (o.map fun _ => 0, { s with star := some (o.map (0, ·)) }) := by
    simp only [Dealt.answer, if_pos a]
    rw [fixed_map, fixed_draw, piece_first ht, PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun o => by cases o <;> rfl)
  obtain ⟨rho, A, ks, star, img, shares, lost, group, links, log⟩ := s
  cases a
  rw [up, Hyb.avg_map]
  refine le_of_le_of_eq ?_ (avg_pure ..).symm
  rw [run_tries rfl, Hyb.avg_map, Rest.starLaw, Hyb.avg_bind']
  refine Hyb.avg_mono _ fun o => ?_
  cases o with
  | none =>
    refine le_of_le_of_eq ?_ (avg_pure ..).symm
    exact (N.pre (p (some none)) none).trans_eq (avg_pure ..)
  | some E =>
    refine le_of_le_of_eq ?_ (Hyb.avg_map ..).symm
    exact N.pre (p (some (some (0, E)))) (some 0)
theorem pre_deal (img) {F F'} (N : Next C' Tie g F F') (h : Pre C' s kept) : Bounded C' g (.deal img) s X kept F F' := by
  obtain ⟨rho, A, ks, star, _ | img', shares, lost, group, links, log⟩ := s
  · obtain ⟨-, b, c⟩ := h.shares.resolve_right fun ⟨_, _, _, e, _⟩ => nomatch e
    cases b; cases c
    rcases star with _ | _ | x
    · exact pre_still N h none (fun _ => rfl) rfl fun y => run_one (x := .deal img) rfl
    · exact pre_still N h none (fun _ => rfl) rfl fun y => run_one (x := .deal img) rfl
    · exact pre_still (s' := ⟨rho, A, ks, _, some (update img C' (Common.image A x.2)), _, lost, group, links, log⟩) N
        ⟨h.group, h.links, h.log, .inr ⟨x, _, rfl, rfl, update_self .., fun _ => ⟨rfl, fun _ e => by cases e⟩⟩⟩ (some (Common.image A x.2)) (fun _ => rfl) rfl
        fun y => run_one (x := .deal img) rfl
  · rcases star with _ | _ | x <;> exact pre_still N h none (fun _ => rfl) rfl fun y => run_one (x := .deal img) rfl
export Rime.Estimates.Shown (starred_other images)
theorem pre_load (i E k) {F F'} (N : Next C' Tie g F F') (h : Pre C' s kept) : Bounded C' g (.load i E k) s X kept F F' := by
  obtain ⟨rho, A, ks, star, img, shares, lost, group, links, log⟩ := s
  rcases h.shares with ⟨a, -⟩ | ⟨x, img, a, b, c, d⟩
  · cases a
    rcases star with _ | _ | x <;> exact pre_still N h false (fun _ => rfl) rfl fun y => rfl
  cases a; cases b
  by_cases q : i ∉ W.C ∧ kept i = none
  swap
  · refine pre_still N h false (fun _ => congrArg PMF.pure (if_neg fun p => q ⟨p.1, ?_⟩)) rfl fun y =>
      congrArg (fun r => PMF.pure (r, _)) (if_neg fun p => q ⟨p.1, p.2.1⟩)
    simpa using (d i).1.symm.trans p.2
  have q' : Honest (G := Gs ρ W) i ∧ shares i = none := ⟨q.1, (d i).1.trans (by rw [q.2]; rfl)⟩
  by_cases p : ∀ C ∈ held (G := Gs ρ W) i, C ≠ C' → Common.image A (E C) = img C
  · refine pre_still (s' := ⟨rho, A, ks, _, _, update shares i (some (starred C' x.2 i E, k)), lost, group, links, log⟩)
      (kept' := update kept i (some (E, k))) N ⟨h.group, h.links, h.log, .inr ⟨x, img, rfl, rfl, c, fun j => ?_⟩⟩ true
      (fun _ => congrArg PMF.pure ((if_pos q').trans (if_pos ⟨(images c i E).2 p, fun _ _ => rfl⟩))) rfl fun y =>
      congrArg (fun r => PMF.pure (r, _)) (if_pos ⟨q.1, q.2, p⟩)
    by_cases e : j = i
    · subst e; simp only [update_self]; exact ⟨rfl, fun a ha => by cases ha; exact ⟨q.1, p⟩⟩
    · simp only [update_of_ne e]; exact d j
  · refine avg_drawing fun X' _ => le_of_eq_of_le ?_ zero_le
    exact (congrArg (fun r => avg (PMF.pure r) _) ((if_pos q').trans (if_neg fun a => p ((images c i E).1 a.1)))).trans
      ((avg_pure ..).trans (N.lost _ _ _ rfl))
theorem pre_request (i l free x) {F F'} (N : Next C' Tie g F F') (h : Pre C' s kept) :
    Bounded C' g (.request i l free x) s X kept F F' := by
  refine pre_still N h (none, []) (fun _ => by simp only [Dealt.answer, h.group]; rfl) rfl fun y => ?_
  cases x with
  | offer => exact run_idle .offer (.inl rfl)
  | commit v salt => exact run_idle (.commit v salt) (.inl rfl)
  | reveal v S cms sealed ctx m => exact run_idle (.reveal v S cms sealed ctx m) (.inl rfl)
  | sign v sd => exact run_idle (.sign v sd) (.inl rfl)
  | answer v want => exact run_unheld rfl
end Rime.Estimates.Repair.Shown
