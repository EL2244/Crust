import Rime.Estimates.Repair.Proof.Guarded.GuardBase
import Rime.Estimates.Repair.Proof.Guarded.GuardStep
import Rime.Estimates.Repair.Proof.Via
open Common.Hop Rime.Estimates.Recorded
noncomputable section
namespace Rime.Estimates.Repair.Strict
open Rime.Estimates.Strict
open Classical Function Shared.Games Shared.GamesRime Common Rime.Tool
open scoped ENNReal
variable {G : Setting} {T : Signer G} {L : Type} {e : L} {st} {w : Watch T} {C' : PieceSet G}
  {R : Asks T → Dig → Party G → L → T.Link → w.M → Prop}
def start (T : Signer G) : Prog (Dealt.Ora T) Dealt.Ora.Ans (Dealt.Input G × Dealt.State T) := do
  let rho ← sample (unif Key); let A ← sample (unif Mat); let ks ← sample (unif (Party G → Key))
  pure ((rho, A, fun i => (G.W.identity.gen (ks i)).1), ⟨rho, A, ks, none, none, fun _ => none, false, none, fun _ => T.empty, []⟩)
def finish (c : Win) (o : Dealt.Output) (s : Dealt.State T) : Prog (Dealt.Ora T) Dealt.Ora.Ans Bool :=
  if s.lost then pure false else s.group.elim (pure false) fun g =>
    verdict T c (fun y => call (Dealt.Ora.f y)) g.pk s.log o.1 o.2.1 o.2.2.1 o.2.2.2
theorem dealt_on (T : Signer G) (c C') : dealtGame T c C' = Game.on Dealt.Ora.law (start T) (Dealt.answer C') (finish c) := rfl
theorem avg_start (g : Table T) (Φ : Dealt.Input G × Dealt.State T → ℝ≥0∞) : avg (fixed g (start T)) Φ =
    avg (unif Key) fun rho => avg (unif Mat) fun A => avg (unif (Party G → Key)) fun ks => Φ ((rho, A, fun i => (G.W.identity.gen (ks i)).1),
      ⟨rho, A, ks, none, none, fun _ => none, false, none, fun _ => T.empty, []⟩) := by
  simp only [start, bind, Prog.bind, sample, fixed, Hyb.avg_bind', pure, avg_pure]
def route (z : Dealt.Ora (T.redo L e st)) : Prog (Dealt.Ora T) Dealt.Ora.Ans z.Ans := read z <$> call (spot z)
theorem lazy_route {α : Type} (p : Prog (Dealt.Ora (T.redo L e st)) Dealt.Ora.Ans α) :
    lazy Dealt.Ora.law (p.via route) (fun _ => none) = lazy Dealt.Ora.law p fun _ => none := by
  refine tools.tables.1 _ _ _ _ _ _ _ spot read p (fun a b h => ?_) fun z => by cases z <;> exact PMF.map_id _
  cases a <;> cases b <;> cases h <;> rfl
theorem fixed_route {α : Type} (g : Table T) (p : Prog (Dealt.Ora (T.redo L e st)) Dealt.Ora.Ans α) :
    fixed g (p.via route) = fixed (pulled g) p := fixed_via (fun _ => noDraw_map _ (noDraw_call _)) p
theorem finish_eq (g : Table T) (c o) (s : Dealt.State (T.redo L e st)) (k) :
    fixed (pulled g) (finish c o s) = fixed g (finish c o (relink s k)) := by
  obtain ⟨_, _, _, _, _, _, _ | _, _ | γ, _, _⟩ := s
  · rfl
  · refine (congrArg _ (Sess.verdict_via ..)).trans (.trans ?_ (congrArg _ (Sess.verdict_via ..)).symm)
    refine (fixed_via (fun _ => noDraw_call _) _).trans (.trans ?_ (fixed_via (fun _ => noDraw_call _) _).symm)
    rfl
  all_goals rfl
def met (E : Fire T → Prop) (t : State w) : ℝ≥0∞ := indB (decide (∃ y ∈ t.fire, E y.2))
def fired (t : State w) : ℝ≥0∞ := met (fun _ => True) t
variable (g : Table T) (fin : Dealt.Output → Dealt.State T → ℝ≥0∞)
theorem val_fired (p : Prog (Dealt.Call T) Dealt.Call.Reply Dealt.Output) : ∀ t : State w, t.fire.isSome →
    1 ≤ val (fun x t => fixed g (w.answer C' x t)) (fun a t => fin a t.s + fired t) p t := by
  induction p with
  | ret a => exact fun t h => (val_ret ..).symm ▸ le_add_left (by obtain ⟨⟨a, b⟩, u⟩ := Option.isSome_iff_exists.1 h; simp [fired, met, indB, u])
  | draw q k ih => exact fun t h => (val_draw ..).symm ▸ (avg_const q 1).ge.trans (avg_le_avg fun b _ => ih b t h)
  | ask x k ih => exact fun t h => (val_ask ..).symm ▸ (avg_const _ 1).ge.trans (avg_le_avg fun r hr => ih _ _ (fire_stays g x h r hr))
theorem val_strict (H : w.Mirrors e st R) (c : Win) (p : Prog (Dealt.Call (T.redo L e st)) Dealt.Call.Reply Dealt.Output) :
    ∀ s (t : State w), t.fire.isSome ∨ Agree R g s t →
      val (fun x s => fixed (pulled g) (Dealt.answer C' x s)) (fun a s => fixed (pulled g) (finish c a s) true) p s ≤
      val (fun x t => fixed g (w.answer C' x t)) (fun a t => fixed g (finish c a t.s) true + fired t) (p.via pass) t := by
  have done (p s) (t : State w) (h : t.fire.isSome) := (Hyb.val_le_one (fun x s => fixed (pulled (e := e) (st := st) g) (Dealt.answer C' x s)) _
    (fun a s => PMF.coe_le_one (fixed (pulled g) (finish c a s)) true) p s).trans
      (val_fired (C' := C') g (fun a s => fixed g (finish c a s) true) (p.via pass) t h)
  induction p with
  | ret a =>
    refine fun s t h => h.elim (done _ s t) fun h => (val_ret ..).trans_le (le_trans ?_ (Eq.ge (val_ret ..)))
    rw [h.1, ← finish_eq]; exact le_self_add
  | draw q k ih => exact fun s t h => (val_draw ..).trans_le ((avg_le_avg fun b _ => ih b s t h).trans (val_draw ..).ge)
  | ask x k ih =>
    refine fun s t h => h.elim (done _ s t) fun h => (val_ask ..).trans_le (le_trans ?_ (val_ask ..).ge)
    refine step_le H h x _ _ fun r s' r' t' o => o.elim (fun o => ?_) fun o => o.1 ▸ ih _ s' t' (.inr o.2)
    exact (Hyb.val_le_one _ _ (fun a s => PMF.coe_le_one _ _) _ _).trans (val_fired g (fun a s => fixed g (finish c a s) true) _ t' o)
theorem val_split (H : w.Mirrors e st R) (p : Prog (Dealt.Call T) Dealt.Call.Reply Dealt.Output) (t : State w) :
    val (fun x t => fixed g (w.answer C' x t)) (fun a t => fin a t.s + fired t) p t ≤
      val (fun x s => fixed g (Dealt.answer C' x s)) fin p t.s + val (fun x t => fixed g (w.answer C' x t)) (fun _ t => fired t) p t := by
  refine (Hyb.avg_add ..).trans_le (add_le_add ?_ le_rfl)
  refine val_le_rel (fin := fun a t => fin a t.s) (fun t s => t.s = s) (fun _ _ _ h => by rw [h]) (fun x t s F F' h le => ?_) p t _ rfl
  rw [← h, ← avg_lax H]
  exact Hyb.avg_mono _ fun r => le _ _ _ rfl
theorem guards : Guards := fun G T w L e st R c C' B hc H => by
  have := ora_countable hc
  rw [dealt_on, dealt_on, Watch.game, chance_on, chance_on, chance_on, ← lazy_route]
  refine ((fixes _ _ _ _ _ _ _ Dealt.Ora.law (start T) (Dealt.answer C') (finish c) ((toLax T L e st).run B)).2.2 _ _ _ 1 0
    ENNReal.one_ne_top ENNReal.zero_ne_top fun g => ?_).trans_eq (by rw [ENNReal.toReal_one, one_mul, ENNReal.toReal_zero, add_zero])
  rw [fixed_route, fixed_play, fixed_play, fixed_play, avg_start, avg_start, avg_first, one_mul, add_zero]
  simp only [← Hyb.avg_add, fixed_ind, run_lax]
  refine Hyb.avg_mono _ fun _ => Hyb.avg_mono _ fun _ => Hyb.avg_mono _ fun _ => ?_
  refine le_trans (val_strict g H c _ _ _ (.inr ?_)) (val_split g (fun a s => fixed g (finish c a s) true) H _ ⟨_, fun _ => w.empty, none⟩)
  exact ⟨rfl, fun _ => .inr ⟨rfl, rfl, rfl⟩⟩
end Rime.Estimates.Repair.Strict
