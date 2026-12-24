import Graupel.Proof.TwoUpHeldMoreAsk
import Graupel.Proof.UpHeldMoreAsk
import Graupel.Proof.UpMoreFive
open Common.Hop
namespace Graupel.Proof.Two.Up.Held
export Graupel.Proof.Up.Held (Ends added more_h4 swap val_le_lost val_zero)
end Graupel.Proof.Two.Up.Held
namespace Graupel.Proof.Two.Up
export Graupel.Proof.Up (Keys Moment Ready compare fin_on first_on fixed_still host_on reads_still serve_refused serve_unclosed serve_untold still total val_close val_moment val_more val_ora val_tell val_yields yields_mask yields_mult)
export Graupel (Party ZQ)
end Graupel.Proof.Two.Up
noncomputable section
namespace Graupel.Proof.Two.Up.Held
open Classical Finset Function Common
open Graupel.Proof.Games
open Common.Hop (val)
open Graupel.Proof.Hops.Tool
open Graupel.Proof.Hops.Tool.Hyb (val_bind val_map val_sample val_pure)
open Graupel.Proof.Sign (Top Caps Yields)
open Graupel.Proof.Two.Sign (Engine)
open Graupel.Proof.Up.Sums (val_draws top_countable)
open scoped ENNReal
variable {α : Type} {E : Engine} (C : Caps) {S : Setup E} (R : Rosters S) (H : ℕ) (g : (z : Sign.Top) → z.Ans E) (v : Ends E α)

theorem held_host (x κ s F) : avg (((held R C H v).fix g).host x (κ, s)) F = Hop.val (still g) (fun r _ => F (r.1, κ, r.2))
    (serve R C H κ.table (holding R (S.whole κ) call fun c => sample c.dist)
      (fun T ρ => ((R.weights T ρ).at (S.whole κ) + ·) <$> sample blind) x s) () :=
  (congrArg (avg · _) (host_on ..)).trans ((fixed_still ..).trans (val_map ..))
theorem held_first (F) : avg ((held R C H v).fix g).first F = avg (fixed g (start E)) fun κ => F (κ.table.toPublic, κ, State.start) :=
  (congrArg (avg · _) ((first_on ..).trans (fixed_map ..))).trans (Hyb.avg_map ..)
theorem held_fin (a κ s) : ((held R C H v).fix g).fin a (κ, s) = avg (fixed g (v a κ.table.pk s.t.mus)) fun b =>
    PMF.pure (b && decide (R.Short κ (added κ.table s.e))) true :=
  (fin_on ..).trans ((congrArg (fun p : PMF Bool => p true) (fixed_map ..)).trans (bind_true ..))
theorem val_total {T : ℕ} {x : Moment} {k} {n : ℕ} {w : Party → Fin n → ZQ} {K y} (fin) :
    Hop.val (still g) fin (total S (fun c => sample c.dist) x k w) () =
      avg ((ask S T x.set k w K y).real.map fun y i => (y i).2) (fin · ()) :=
  (val_map ..).trans ((val_draws ..).trans ((real_law (fin · ())).symm.trans (Hyb.avg_map _ _ (fin · ())).symm))
variable {C R}
theorem held_le (fit : Fitted) (small : Listed) (fits : R.Fits) (cap : C.tries ≤ 2 ^ 60) {κ : Keys E} (ex : R.Exact κ) (p) :
    Hop.val ((held R C H v).fix g).host ((held R C H v).fix g).fin p (κ, State.start) ≤ Hop.val (flooded C R H SumRequest.real g v).host
      (flooded C R H SumRequest.real g v).fin p ((κ, State.start), (0 : SmudgeStep → ℕ)) := by
  refine val_le_lost (fun s t => ∃ u c, s = (κ, u) ∧ t = ((κ, u), c) ∧ Good C R κ u c) (fun s => Long R s.1 s.2) ?_ ?_ ?_ ?_ p _ _
    ⟨_, _, rfl, rfl, .start⟩
  · rintro a ⟨κ, s⟩ d
    exact (held_fin ..).trans (by simp [d.2, avg])
  · rintro x ⟨κ, s⟩ F d zero
    exact (held_host ..).trans (val_zero (serve_fixed R H _ _ x d.1) (fun y _ h => zero _ _ ⟨h.2, h.1 ▸ d.2⟩) _)
  · rintro a _ _ ⟨s, c, rfl, rfl, -⟩
    refine (held_fin ..).trans_le (le_of_le_of_eq (le_of_eq ?_) (flooded_fin ..).symm)
    simp only [ex, and_true]
  rintro x _ _ F F' ⟨s, c, rfl, rfl, h⟩ next zero
  have go {r u c} (h : Good C R κ u c) : F (r, κ, u) ≤ F' (r, (κ, u), c) := next _ _ _ ⟨u, c, rfl, rfl, h⟩
  have rd := reads_up R.most g H SumRequest.real
  refine (held_host ..).trans_le (le_of_le_of_eq ?_ (flooded_host ..).symm)
  rcases x with e | ⟨x, r, off⟩ | ρ
  · rw [serve, serve, val_pure, val_pure]; exact go (h.add e)
  swap
  · rw [serve, serve]
    split_ifs with ok
    swap
    · rw [val_pure, val_pure]; exact go h
    by_cases short : R.Short κ (added κ.table s.e)
    swap
    · refine ((val_map ..).trans (val_zero (leaves_true _) (fun _ _ _ => zero _ _ ?_) _)).trans_le zero_le
      exact ⟨rfl, short⟩
    have small := small E S R κ _ ρ ex short ok.1
    refine ((val_map ..).trans ((val_map ..).trans (val_sample ..))).trans_le (le_of_le_of_eq ?_ ((val_map ..).trans
      (val_listing g H _ small (h.lists ▸ ok.2) _)).symm)
    refine le_of_le_of_eq ?_ (blinded_real small fun y => F' (some y, (κ, _), Up.Sums.more c .reshare)).symm
    exact Hyb.avg_mono _ fun y => go h.listed
  refine (val_sum ..).trans_le (le_of_le_of_eq ?_ (val_sum ..).symm)
  by_cases live : x.isOra ∨ R.Short κ (added κ.table s.e)
  swap
  · refine (val_zero (leaves_true _) (fun _ _ _ => zero _ _ ?_) _).trans_le zero_le
    exact ⟨by simp [(not_or.1 live).1], (not_or.1 live).2⟩
  rcases x with z | x | x | τ | ⟨τ, l'⟩
  · rw [val_ora reads_still, val_ora rd]; exact go h.same
  all_goals have ex' := ex.table _ h.spare (live.resolve_left Bool.false_ne_true)
  · rw [val_more reads_still, val_more rd]
    split_ifs
    · refine (val_sample ..).trans_le (le_of_le_of_eq ?_ (val_sample ..).symm)
      exact Hyb.avg_mono _ fun u => go (h.next (h.sound.grown x u) rfl)
    · exact go (h.next h.sound rfl)
  · by_cases a : ∃ b, Ready C (R.at r) (added κ.table s.e) x s.t b
    · obtain ⟨b, a⟩ := a
      rw [val_moment reads_still () a, asks_moment H _ g fits fit ex' cap h.sound a]
      exact ((val_map ..).trans ((val_map ..).trans (val_total ..))).trans_le (Hyb.avg_mono _ fun y =>
        go (h.next (h.sound.after a _ fun _ c => ⟨a.2.2.2.2.1, a.2.2.2.2.2, c⟩).2 (more_h4 nofun)))
    · rw [serve_refused (not_exists.1 a), serve_refused (not_exists.1 a), val_pure, val_pure]; exact go (h.next h.sound rfl)
  · by_cases e : ∃ k, s.t.stage τ = .picked k
    · obtain ⟨k, e⟩ := e
      rw [val_tell () e, asks_tell H _ g fits fit ex' cap h.sound e]
      exact ((val_map ..).trans (val_total ..)).trans_le (Hyb.avg_mono _ fun y => go (h.next (h.sound.told e).2 (more_h4 nofun)))
    · rw [serve_untold (not_exists.1 e), serve_untold (not_exists.1 e), val_pure, val_pure]; exact go (h.next h.sound rfl)
  · by_cases e : ∃ k, s.t.stage τ = .picked k ∨ s.t.stage τ = .told k
    · obtain ⟨k, e⟩ := e
      rw [val_close () l' e, asks_close H _ g fits fit ex' cap h.sound l' e]
      refine ((yields_mult (reads_still.yields _ _) _ _ _ _).trans ((val_bind ..).trans (val_draws ..))).trans_le ?_
      refine Hyb.avg_mono _ fun sd => ((val_bind ..).trans (val_total ..)).trans_le (Hyb.avg_mono _ fun f => ?_)
      refine ((val_bind ..).trans (val_total ..)).trans_le (Hyb.avg_mono _ fun z => ?_)
      refine le_of_eq_of_le ?_ (go (h.next (h.sound.closed e).2.2 ((more_h4 (k := .response) nofun).trans (more_h4 nofun))))
      exact val_yields ((Yields.each fun i => yields_mask (reads_still.yields _ _) _ _ _).bind (.pure _))
    · rw [serve_unclosed (not_exists.1 e), serve_unclosed (not_exists.1 e), val_pure, val_pure]; exact go (h.next h.sound rfl)
theorem hop5 : Hop5 := fun fit small C H E S R eK a r α v B => by
  have := @top_countable E
  refine (compare (ν := Top.dist E) (.self (held R C H v)) (floodedPart C R H SumRequest.real v) B B
    ((fun κ => decide (¬ R.Exact κ)) <$> start E) fun g => ?_).trans (add_le_add (chance_comp ..).le ?_)
  · rw [flooded_eq, fixed_map, map_true]
    refine (held_first ..).trans_le (le_of_le_of_eq ?_ (congrArg (· + _) (flooded_first ..).symm))
    rw [← Hyb.avg_add]
    refine Hyb.avg_mono _ fun κ => ?_
    by_cases ex : R.Exact κ
    · exact (held_le H g v fit small r.fits r.tries ex _).trans le_self_add
    · refine (Hyb.val_le_one _ _ (fun _ _ => PMF.coe_le_one _ _) _ _).trans ?_
      simp [ex, indB]
  · refine ENNReal.toReal_le_of_le_ofReal r.pos (le_of_eq_of_le ?_ r.rare)
    rw [lazy_map, chance, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
    congr 1; ext κ; simp
end Graupel.Proof.Two.Up.Held
