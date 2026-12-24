import Graupel.Proof.Strong.Release.EndAll
import Graupel.Proof.Tamper.Release.Ending
open Common Common.Hop Graupel.Proof Graupel.Proof.Hops Graupel.Proof.Sign
/-! # Graupel after a steered key generation: the simulator at the moved r is the game with two tables and one write -/
noncomputable section
namespace Graupel.Tamper.Strong.Ends
open Classical Function Graupel.Proof.Hops.Tool Graupel.Proof.Games Graupel.LastMessage Graupel.LastMessage.End
open Common.Hop (val)
open Graupel.Proof.Hops.Core (avg_bind')
open Graupel.Release.Marks (fixed_serving)
open Graupel.Release.Marks.End (answering spot tracked tracked_le)
open Graupel.Tamper.Release.End (Tilts)
open scoped ENNReal
attribute [local irreducible] Signer.least offsetPoint firstGood
variable (C : Caps) (E : Engine) (G : (z : Sign.Inner) → z.Ans) {k : Sign.Plain} (tilt : Tilts E k) (good : SetAt.Good k.pk.A)
include tilt good
theorem opens_split (x mu b) (s : Covers) : fixed G ((Sign.simulated C E call k).opens x mu b (vis s)) =
    (fixed G ((Once.twin C E true k).opens x mu b s)).map fun r => (r.1, r.2.1, vis r.2.2) := by
  rw [Tamper.Release.End.opens_split C E G tilt, LastMessage.End.fixed_twin, Once.fixed_twin]
  refine Once.pmf_ext fun F => ?_
  rw [Core.avg_map, Core.avg_map, avg_bind', avg_bind']
  refine congrArg _ (funext fun d => ?_)
  have inj := Once.cells_inj good.2 x mu
  cases d
  · rw [(Once.avg_opening E G good.2 x mu b s _).2]
    simp only [LastMessage.End.opening, avg_bind', Core.avg_map]; rfl
  · rw [(Once.avg_opening E G good.2 x mu b s _).1]
    simp only [LastMessage.End.opening, avg_bind', Core.avg_map, vis_moved, Once.vis_first _ _ (inj _)]
    exact (Once.avg_swap _ fun f => avg (Sign.after k.pk.A k.T f (ballsOf (seen G (vis s)) f) (outcome E k x b true)) fun r =>
      F (r.1, r.2, (vis s).put (x.cells k.pk.A mu r.1) f)).symm
theorem serve_split' (x) (s : Board E) : fixed G ((Sign.simulated C E call k).serve C k.pk x (s.1, vis s.2)) =
    (Once.answers C E G k true x s).map fun r => (r.1, r.2.1, vis r.2.2) := by
  obtain ⟨t, s⟩ := s
  unfold Once.answers
  rcases x with z | nb | x | x
  · rw [serve_ora, serve_ora, fixed_map, fixed_map, PMF.map_comp]; rfl
  · rw [serve_more, serve_more]
    show fixed G (_ <$> fresh C E nb _ (vis s)) = (fixed _ (_ <$> fresh C E nb _ s)).map _
    unfold fresh; split_ifs
    · simp only [fixed_map, Core.Anew.fixed_sample, PMF.map_comp]; rfl
    · simp only [fixed_map, fixed_pure, PMF.pure_map]; rfl
  · by_cases h : ∃ b, Ready C x t b
    swap; · rw [serve_refused _ C _ _ (not_exists.1 h), serve_refused _ C _ _ (not_exists.1 h), fixed_pure, fixed_pure, PMF.pure_map]
    obtain ⟨b, h⟩ := h
    cases e : x.m with
    | none => rw [serve_split _ C _ _ h e, serve_split _ C _ _ h e, fixed_map, fixed_map, PMF.map_comp]; rfl
    | some m =>
      rw [serve_opens _ C _ _ h e, serve_opens _ C _ _ h e, yields_digest (hash := (Once.twin C E true k).hash s) (yields_vis _ _),
        yields_digest (hash := (Sign.simulated C E call k).hash (vis s)) (yields_vis _ _), fixed_bind, fixed_bind,
        opens_split C E G tilt good, PMF.bind_map, PMF.map_bind]
      exact congrArg _ (funext fun r => by simp only [comp, fixed_pure, PMF.pure_map])
  · by_cases h : ∃ n a z, t.stage x.τ = .ready n a z
    swap
    · have h' (n a z) : t.stage x.τ ≠ .ready n a z := fun e => h ⟨n, a, z, e⟩
      rw [serve_locked _ C _ _ h', serve_locked _ C _ _ h', fixed_pure, fixed_pure, PMF.pure_map]
    obtain ⟨n, a, z, h⟩ := h
    rw [serve_lock _ C _ _ h, serve_lock _ C _ _ h, fixed_map, fixed_map, PMF.map_comp]; rfl
theorem listing_le (g : (z : Bytes ⊕ Sign.Inner) → Both z) (luck : Once.Lucky (inside g))
    (p : Prog (Sign.Call Sign.Inner (Fin 8)) InReply Sign.Output) :
    val (Graupel.Release.Marks.End.simulating C E g k) (Graupel.Release.Marks.End.listing E g k) p ((.start, fun _ => none), .start) ≤
      .ofReal unseen * val (answering C E k (inside g) true) (spot E k (inside g)) p
        ((.start, fun _ => none, fun _ => none), .start) := by
  have a := val_proj (h := Graupel.Release.Marks.End.simulating C E g k) (h' := tracked C E (inside g) k)
    (fun s => ((s.1.1.1, vis s.1.1.2), s.2)) (fun x s => by
      rw [Graupel.Release.Marks.End.simulating, fixed_serving, serve_split' C E _ tilt good x s.1.1, tracked, Once.watched,
        PMF.map_comp, PMF.map_comp, PMF.map_comp]; rfl) (Graupel.Release.Marks.End.listing E g k) p (Once.outset E, .start)
  have b := val_proj (h := answering C E k (inside g) true) (h' := tracked C E (inside g) k) (fun s => (s.1.1, s.2))
    (fun x s => by
      rw [Graupel.Release.Marks.End.answering, fixed_serving, tracked, Once.watched, PMF.map_comp, PMF.map_comp]; rfl)
    (spot E k (inside g)) p (Once.outset E, .start)
  refine a.trans_le ((tracked_le C E _ k good luck p).trans_eq (congrArg _ (Eq.trans ?_ b.symm)))
  refine congrArg (val _ · _ _) (funext fun o => funext fun s => ?_)
  simp only [spot, good, and_true]; rfl
end Graupel.Tamper.Strong.Ends
