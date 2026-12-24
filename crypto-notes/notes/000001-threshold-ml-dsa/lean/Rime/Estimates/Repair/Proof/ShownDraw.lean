import Common.Hops.Proof.On
import Rime.Estimates.Proof.ShownDraw
import Rime.Estimates.Repair.Proof.ShownDrawRoute
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Shown
open Rime.Estimates.Shown
namespace Late
open Rime.Estimates.Shown Rime.Estimates.Shown.Late
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Tool
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} (C' : PieceSet (Gs ρ W))
abbrev State (ρ : Row) (W : World ρ.n) := Dealt.State (Up ρ W) × Draw ρ
def fetch : Dealt.Call (Up ρ W) → State ρ W → Prog (Ora ρ W ⊕ Dig) (Both ρ W) (Draw ρ)
  | .name _ sid _, s => if Fires s.1 then .ask (.inl (.inl sid)) fun lab => .ask (.inr lab) .ret
    else if s.1.group = none then sample (unif (Draw ρ)) else pure s.2
  | _, s => pure s.2
def answered (x : Dealt.Call (Up ρ W)) (s : Dealt.State (Up ρ W)) (X : Draw ρ) : Prog (Ora ρ W) (Ans ρ W) (x.Reply × State ρ W) :=
  (fun r => (r.1, r.2, X)) <$> (Dealt.answer C' x s).via (route X)
def reading (x : Dealt.Call (Up ρ W)) (s : State ρ W) : Prog (Ora ρ W ⊕ Dig) (Both ρ W) (x.Reply × State ρ W) :=
  fetch x s >>= fun X => lift (answered C' x s.1 X)
def middle (c : Win) : Game (Dealt.Input (Gs ρ W)) (Dealt.Call.Reply (T := Up ρ W)) Dealt.Output :=
  .on (laws law fun _ => unif (Draw ρ)) (lift ((fun r => (r.1, r.2, 0)) <$> start)) (reading C')
    fun o s => lift ((finish c o s.1).via (route s.2))
theorem avg_answered (g : (z : Ora ρ W) → Ans ρ W z) (x s X) (F : _ → ℝ≥0∞) : avg (fixed g (answered C' x s X)) F =
    avg (fixed (fun z => Hop.eval g (route X z)) (Dealt.answer C' x s)) fun r => F (r.1, r.2, X) := by
  rw [answered, fixed_map, Hyb.avg_map, fixed_via (noDraw_route X)]

section
variable (g : (z : Ora ρ W ⊕ Dig) → Both ρ W z)
export Rime.Estimates.Shown.Late (cell)
theorem answer_eq (x s) {X : Draw ρ} (h : ∀ γ ∈ s.group, X = cell g γ.sid) (h' : ∀ sid, Names x s sid → X = cell g sid) :
    fixed g ((Dealt.answer C' x s).via wide) = fixed (fun z => Hop.eval (fun z => g (.inl z)) (route X z)) (Dealt.answer C' x s) := by
  rw [fixed_via noDraw_wide]
  by_cases n : ∃ sid, Names x s sid
  · obtain ⟨sid, ⟨gid, vs, rfl⟩, n⟩ := n
    refine fixed_answer (close g (o := some (g (.inl (.inl sid)))) fun l e => ?_) C' _ s (fun γ e => ?_) fun _ _ _ e _ => ?_
    · cases e; exact (h' sid ⟨⟨gid, vs, rfl⟩, n⟩).symm
    · rw [n.2.1] at e; cases e
    · cases e; rfl
  · refine fixed_answer (close g (o := s.group.map fun γ => g (.inl (.inl γ.sid))) fun l e => ?_) C' x s (fun γ e => ?_)
      fun gid sid vs e f => (n ⟨sid, ⟨gid, vs, e⟩, f⟩).elim
    · obtain ⟨γ, e', rfl⟩ := Option.map_eq_some_iff.1 e; exact (h γ e').symm
    · rw [show s.group = some γ from e]; rfl
theorem le_fetch (x) (s : State ρ W) (h : ∀ γ ∈ s.1.group, s.2 = cell g γ.sid) {a : ℝ≥0∞} {Φ : Draw ρ → ℝ≥0∞}
    (le : ∀ X, (∀ γ ∈ s.1.group, X = cell g γ.sid) → (∀ sid, Names x s.1 sid → X = cell g sid) → a ≤ Φ X) :
    a ≤ avg (fixed g (fetch x s)) Φ := by
  cases x
  case name gid sid vs =>
    simp only [fetch]
    split_ifs with c c'
    · refine (le _ (fun γ e => ?_) fun _ e => ?_).trans (Eq.ge (avg_pure _ _))
      · rw [c.2.1] at e; cases e
      · obtain ⟨⟨_, _, e⟩, -⟩ := e; cases e; rfl
    · refine (avg_const _ a).ge.trans (Hyb.avg_mono _ fun X => le X (fun γ e => ?_) fun _ e => (c e.2).elim)
      rw [c'] at e; cases e
    · exact (le _ h fun _ e => (c e.2).elim).trans (Eq.ge (avg_pure _ _))
  all_goals exact (le _ h fun _ => nofun).trans (Eq.ge (avg_pure _ _))
end
theorem dealt_le (c : Win) (B : Player ρ W) : (dealtGame (Up ρ W) c C').chance B ≤ (middle C' c).chance B := by
  rw [show dealtGame (Up ρ W) c C' = Game.on Dealt.Ora.law start (Dealt.answer C') (finish c) from rfl, ← on_via wide lazy_wide]
  refine on_le _ (fun g s t => s = t.1 ∧ ∀ γ ∈ s.group, t.2 = cell g γ.sid) (fun g F F' le => ?_) (fun g x s t F F' h le => ?_)
    (fun g a s t h => ?_) B
  · rw [fixed_via noDraw_wide, fixed_lift, fixed_map, Hyb.avg_map, avg_start, avg_start]
    exact Hyb.avg_mono _ fun _ => Hyb.avg_mono _ fun _ => Hyb.avg_mono _ fun _ => le _ _ _ ⟨rfl, nofun⟩
  · obtain ⟨rfl, h⟩ := h
    rw [reading, fixed_bind, Hyb.avg_bind']
    refine le_fetch g x t h fun X a b => ?_
    rw [answer_eq C' g x t.1 a b, fixed_lift, avg_answered]
    refine avg_le_avg fun r hr => le _ _ _ ⟨rfl, fun γ e => ?_⟩
    rcases group_answer _ C' x t.1 r hr with ⟨e', -⟩ | ⟨γ', e', n⟩
    · exact a γ (e' ▸ e)
    · cases Option.mem_unique e e'; exact b _ n
  · obtain ⟨rfl, h⟩ := h
    rw [fixed_via noDraw_wide, fixed_lift, fixed_via (noDraw_route _), fixed_finish (close g (o := none) (X := t.2) nofun)]

def redraw : Dealt.Call (Up ρ W) → State ρ W → Prog (Ora ρ W) (Ans ρ W) (Draw ρ)
  | .name .., s => if s.1.group = none then sample (unif (Draw ρ)) else pure s.2
  | _, s => pure s.2
theorem drawing_eq (x) (s : State ρ W) : drawing C' x s = redraw x s >>= answered C' x s.1 := by
  cases x
  case name gid sid vs => simp only [drawing, redraw, true_and]; split_ifs <;> rfl
  all_goals unfold drawing; exact if_neg fun h => Bool.noConfusion h.1
theorem fetch_le (g : (z : Ora ρ W) → Ans ρ W z) (x) (s : State ρ W) (T : Tab fun _ : Dig => Draw ρ)
    (h : s.1.group = none → T = fun _ => none) {Φ : Draw ρ × Tab (fun _ : Dig => Draw ρ) → ℝ≥0∞} {Φ' : Draw ρ → ℝ≥0∞}
    (le : ∀ X T', T' = T ∨ (∃ sid, Names x s.1 sid) → Φ (X, T') ≤ Φ' X) :
    avg (fixed g ((fetch x s).serve (keeps fun _ => unif (Draw ρ)) T)) Φ ≤
      avg (fixed g (redraw x s)) Φ' := by
  have e (p : PMF (Draw ρ)) : fixed g (sample p) = p := PMF.bind_pure p
  cases x
  case name gid sid vs =>
    simp only [fetch, redraw]
    split_ifs with c c' c'
    · rw [h c', e]
      refine (Hyb.avg_bind' ..).trans_le (Hyb.avg_mono _ fun X => (avg_pure _ _).trans_le (le _ _ (.inr ⟨sid, ⟨gid, vs, rfl⟩, c⟩)))
    · exact (c' c.2.1).elim
    · rw [e]
      exact (Hyb.avg_bind' ..).trans_le (Hyb.avg_mono _ fun X => (avg_pure _ _).trans_le (le _ _ (.inl rfl)))
    · exact (avg_pure _ _).trans_le ((le _ _ (.inl rfl)).trans (Eq.ge (avg_pure _ _)))
  all_goals exact (avg_pure _ _).trans_le ((le _ _ (.inl rfl)).trans (Eq.ge (avg_pure _ _)))
theorem middle_le (c : Win) (B : Player ρ W) : (middle C' c).chance B ≤ (drawn C' c).chance B := by
  rw [middle, on_aside]
  refine on_le _ (fun _ s t => s.1 = t ∧ (t.1.group = none → s.2 = fun _ => none)) (fun g F F' le => ?_)
    (fun g x s t F F' h le => ?_) (fun g a s t h => ?_) B
  · rw [serve_lift, fixed_map, fixed_map, Hyb.avg_map, Hyb.avg_map]
    exact Hyb.avg_mono _ fun _ => le _ _ _ ⟨rfl, fun _ => rfl⟩
  · obtain ⟨s, T⟩ := s
    obtain ⟨rfl, h⟩ := h
    rw [Law.nest, reading, serve_bind, fixed_map, Hyb.avg_map, fixed_bind, Hyb.avg_bind']
    refine le_trans (fetch_le g x s T h (Φ' := fun X => avg (fixed g (answered C' x s.1 X)) F') fun X T' o => ?_) (le_of_eq ?_)
    · rw [serve_lift, fixed_map, Hyb.avg_map, avg_answered, avg_answered]
      refine avg_le_avg fun r hr => le _ _ _ ⟨rfl, fun e => ?_⟩
      rcases group_answer _ C' x s.1 r hr with ⟨e', n⟩ | ⟨γ, e', -⟩
      · exact o.elim (fun o => o.trans (h (e' ▸ e))) fun ⟨sid, o⟩ => (n sid o).elim
      · rw [show r.2.group = none from e] at e'; cases e'
    · rw [← Hyb.avg_bind', ← fixed_bind, drawing_eq]
  · obtain ⟨rfl, -⟩ := h
    rw [serve_lift, Functor.map_map]; exact le_of_eq (congrArg (fixed g · true) (id_map _))
end Late
theorem draws : Draws := fun _ _ C' c B => (Late.dealt_le C' c B).trans (Late.middle_le C' c B)
end Rime.Estimates.Repair.Shown
