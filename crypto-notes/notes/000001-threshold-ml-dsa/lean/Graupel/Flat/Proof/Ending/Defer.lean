import Graupel.Flat.Proof.Ending.Fill
/-! # Flat Graupel: attempts that were rejected ahead draw at the opening -/
noncomputable section
namespace Graupel.Flat.Signer.End
open Classical Function Common Common.Hop
open Common.Hop.Redraw (write)
open Graupel.Proof.Sign (Caps Cover Held values Yields Valid ballsOf short yields_balls yields_digest put_ne)
open Graupel.Proof.Sign.Table (via_digest)
open Graupel.Proof.Signer.W.Chain.Dither (writes_at writes_off sorted_injective)
open Graupel.Proof.Hops.Core (muOf length_muOf support_fixed avg_bind' avg_mul)
open Graupel.Proof.Hops.Core.Anew (fixed_sample)
open Graupel.Proof.Hops.Keygen (leaves_fmap leaves_mono)
open Graupel.Rejection (Outcome Answer idealBlock valueDistribution acceptRate)
open Graupel.LastMessage (most erase)
open Graupel.LastMessage.End (Won tested vis yields_tested)
open Graupel.Lock (with_bind with_map with_pure with_sample with_call)
open scoped ENNReal
open Graupel.LastMessage.End (moved vis_moved)
attribute [local irreducible] offsetPoint firstGood bestOffset
variable (C : Caps) (g : Tables) (k : Plain) (D : Name → Secret)

/-- The game with all draws at fix, with a note on the coin of the last writer of each input. -/
abbrev noted := ghost C (merged g) k fun _ b => b
/-- Steps that draw nothing for an attempt that is rejected ahead. -/
theorem step_eq (fine : Fine k) {t x} (calm : Calm t x) (nofix : ∀ y b, x = .use (.fix y) → ¬ Ready C y t b) (s n T) :
    noted C g k x (sooner D ((t, s), n, T)) = (late C g true k x ((t, s), n, T)).map fun r => (r.1, sooner D r.2) := by
  rw [late_calm C g true k calm, PMF.map_comp, noted, ghost, answers, answers]
  dsimp only [sooner]
  cases view C t x with
  | ora z =>
    rw [serve_ora, serve_ora, show (marked C k).ora z (vis (s, T)) = (·, vis (s, T)) <$> reading call z (vis (s, T)) from rfl,
      show (forger C k).ora z s = (·, s) <$> reading call z s from rfl,
      (((yields_reading (Yields.call _) _ z).map _).map _).fixed, (((yields_reading (Yields.call _) _ z).map _).map _).fixed,
      look_look, PMF.pure_map, PMF.pure_map]
    rfl
  | more nb =>
    rw [serve_more, serve_more]
    show (fixed _ (_ <$> fresh C (fun _ => idealBlock) nb t.blocks.length (vis (s, T)))).map _ =
      (fixed _ (_ <$> fresh C (fun _ => idealBlock) nb t.blocks.length s)).map _
    unfold fresh; split_ifs
    · simp only [fixed_map, fixed_bind, fixed_sample, PMF.map_comp, PMF.map_bind]; rfl
    · simp only [fixed_map, fixed_pure, PMF.pure_map]; rfl
  | fix y b e => exact (nofix y b rfl e).elim
  | opens τ msg W d e =>
    have w := calm τ msg W d rfl e
    have e' : (fill D t).stage τ = .fixed d := (fill_stage D e).trans (congrArg Stage.fixed (if_pos w))
    rw [serve_opens _ _ _ _ e, serve_opens _ _ _ _ e', yields_digest (hash := (forger C k).hash s) (yields_seen _ s),
      yields_digest (hash := (marked C k).hash _) (yields_seen _ _), forger_opens, if_pos w, seen_look]
    refine (PMF.pure_map ..).trans (Eq.trans ?_ (PMF.pure_map ..).symm)
    simp only [comp, stamped, e', w, fill_put, fillStage, marks_put (points_injective fine.1.2 _ _ _)]
    rw [show ∀ y o, vis (s.put y o, T) = (vis (s, T)).put y o from vis_moved true (s, T)]
  | tell τ y μ d e f =>
    rw [serve_tell _ _ _ _ e f, serve_tell _ _ _ _ (fill_stage D e) f, fixed_map, fixed_map, tells_look C, PMF.map_comp,
      PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun r => ?_)
    simp only [comp, stamped, fill_put]
    cases r <;> rfl
  | close y μ d e =>
    rw [serve_close _ _ _ _ e, serve_close _ _ _ _ (fill_stage D e), fixed_map, fixed_map, PMF.map_comp, PMF.map_comp]
    have a := closes_look C (merged g) (merged g) k.1.zMatrix (unif _) y d () (vis (s, T))
    have b := closes_look C (look (merged g) T) (merged g) k.1.zMatrix (unif _) y d () s
    rw [show fixed (merged g) ((marked C k).closes y d (vis (s, T))) = _ from a,
      show fixed (look (merged g) T) ((forger C k).closes y d s) = _ from b, PMF.map_comp, PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun r => ?_)
    simp only [comp, stamped, fill_closed]; rfl
  | refused u e =>
    rw [serve_refused _ _ _ _ e, serve_refused _ _ _ _ (fill_refused C D e), fixed_pure, fixed_pure, PMF.pure_map, PMF.pure_map]
    refine congrArg (fun w => PMF.pure (none, (fill D t, vis (s, T)), w)) ?_
    rcases u with _ | ⟨τ, msg, W⟩ | _ | _ <;> try rfl
    simp only [stamped]; split
    · next d c => exact (fill_refused C D e d c).elim
    · rfl
variable {p : PMF (Name → Secret)}
  (again : ∀ j F, avg p F = avg (secret (merged g)) fun e => avg p fun D => F (update D j e))
include again
theorem step_fix {t y b} (e : Ready C y t b) {s n T} (h : Tidy C ((t, s), n, T)) (F) :
    avg p (fun D => avg (noted C g k (.use (.fix y)) (sooner D ((t, s), n, T))) F) =
      avg (late C g true k (.use (.fix y)) ((t, s), n, T)) fun r => avg p fun D => F (r.1, sooner D r.2) := by
  rw [late_calm C g true k (t := t) (x := .use (.fix y)) fun _ _ _ _ c => by cases c]
  simp only [noted, ghost, answers, sooner, serve_fix _ _ _ _ e, fun D => serve_fix (marked C k) C k.1.pk (vis (s, T))
    (fill_ready C D e), fixed_map, Proof.Hops.Core.avg_map, marked_fixes, forger_fixes, avg_bind', stamped, fill_fixed]
  rw [avg_swap]
  refine congrArg _ (funext fun d => ?_)
  cases d
  · rw [if_neg Bool.false_ne_true, Proof.Hops.Core.avg_map, avg_swap (unif _), again y.τ (fun D => avg (unif _) _)]
    simp only [fixed_fixes, avg_bind', Proof.Hops.Core.avg_map, after_rejecting, pick_shaped _ (h.2.1.vis h.2.2), secret, update_self,
      fixed_update]
    rw [avg_swap]
    refine congrArg _ (funext fun gk => (avg_swap ..).trans (congrArg _ (funext fun o => ?_)))
    exact (congrArg _ (funext fun D => avg_swap ..)).trans (avg_swap ..)
  · rw [if_pos rfl, avg_swap]
    simp only [fixed_fixes, avg_bind', Proof.Hops.Core.avg_map, seen_look]
    rfl
theorem step_opens (spread : Spread) (fine : Fine k) {t τ d} (e : t.stage τ = .fixed d) (w : d.written = false) (msg W) {s n T}
    (h : Tidy C ((t, s), n, T)) (F) :
    avg p (fun D => avg (noted C g k (.use (.opens τ msg W)) (sooner D ((t, s), n, T))) F) =
      avg (late C g true k (.use (.opens τ msg W)) ((t, s), n, T)) fun r => avg p fun D => F (r.1, sooner D r.2) := by
  have l (D : Name → Secret) : avg (noted C g k (.use (.opens τ msg W)) (sooner D ((t, s), n, T))) F =
      let μ := muOf (seen (merged g) (vis (s, T))) k.1.pk msg; let y := points k.1 μ W (D τ).1
      F (some (D τ).1, ((fill D t).put τ (.opened μ
        { d with gk := (D τ).1, values := (D τ).2.1, μ := μ, W := W, held := (D τ).2.2 }), (vis (s, T)).put y (D τ).2.1),
        stamp (fun z => (s z).isSome) y false) := by
    have e' : (fill D t).stage τ = .fixed { d with gk := (D τ).1, values := (D τ).2.1, held := (D τ).2.2 } :=
      (fill_stage D e).trans (congrArg Stage.fixed (if_neg (by simp [w])))
    rw [noted, ghost, answers, Proof.Hops.Core.avg_map]
    dsimp only [sooner]
    rw [serve_opens _ _ _ _ e', yields_digest (hash := (marked C k).hash _) (yields_seen _ _)]
    refine (avg_pure ..).trans ?_
    simp only [stamped, e', w]
  rw [late_opens C g true k spread fine.2.1 e w msg W s (h.1.lt C e).1, funext l, again τ]
  simp only [update_self, fill_update, secret, avg_bind', Proof.Hops.Core.avg_map, fixed_unmarked, if_true, sooner, fill_put, fillStage,
    marks_erase]
  refine congrArg _ (funext fun gk => congrArg _ (funext fun o => ?_))
  generalize m : muOf (seen (merged g) (vis (s, T))) k.1.pk msg = μ
  have len : μ.length = 64 := m ▸ length_muOf ..
  have a : (fun j => truth (look (merged g) (T.put (points k.1 μ W gk) o)) (points k.1 μ W gk j)) = o := funext fun j => by
    rw [shaped_look, seen, put_at (points_injective fine.1.2 _ _ _)]; rfl
  rw [a, seen_look, pick_shaped _ (h.2.1.vis (h.2.2.put k.1 len W gk o)),
    show vis (erase s (points k.1 μ W gk), T.put (points k.1 μ W gk) o) = _ from vis_moved false (s, T) _ o]
omit again in
theorem defer : Defer := fun spread C g k q fine => by
  obtain ⟨p, again⟩ := exists_draws Name (secret (merged g))
  refine le_trans (le_of_eq ?_) (val_le_kernel (h := noted C g k) (fin := unwritten (merged g) k) p sooner (Tidy C)
    (fun o s _ => ?_) (late_tidy C g true k spread fine.2.1) (fun x s F h => ?_) q onset (tidy_onset C))
  · exact (avg_const p _).symm
  · rw [ends, if_pos fine]
    refine (avg_le_avg fun D _ => le_of_eq ?_).trans (avg_const p _).le
    exact congrArg (event _ k _ · o) (funext fun z => propext (Option.isSome_eq_false_iff.trans Option.isNone_iff_eq_none))
  · obtain ⟨⟨t, s⟩, n, T⟩ := s
    rcases calm_or t x with c | ⟨τ, msg, W, d, rfl, e, w⟩
    · by_cases f : ∃ y b, x = .use (.fix y) ∧ Ready C y t b
      · obtain ⟨y, b, rfl, e⟩ := f; exact (step_fix C g k again e h F).le
      · simp only [step_eq C g k _ fine c fun y b a e => f ⟨y, b, a, e⟩, Proof.Hops.Core.avg_map]
        exact (avg_swap ..).le
    · exact (step_opens C g k again spread fine e w msg W h F).le
end Graupel.Flat.Signer.End
