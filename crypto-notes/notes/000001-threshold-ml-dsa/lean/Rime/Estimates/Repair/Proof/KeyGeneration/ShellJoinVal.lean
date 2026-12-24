import Common.Hops.Proof.LawVal
import Rime.Estimates.Repair.Proof.KeyGeneration.ShellPlainBase
import Rime.Estimates.Repair.Proof.KeyGeneration.ShellText
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Still.Keygen.Shell
open Classical Finset Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
variable {G : Setting} {T : Signer G} {α : Type}
def leftLast (c : Win) (r : ℕ) (f : Forgery G) (S : Kept T) : Low T Bool :=
  (fun y => decide (Event r y.1 S.1 ∧ Apart mark y.2)) <$> (ending c f S.1).serve (logger watch) S.2
def upLast (f : Forgery G) (u : Up T) : Mid T (Option Dealt.Output) := OptionT.run do
  let p ← OptionT.mk (pure u.params); let x ← text G.W.h 0 (check p f.recoveryData)
  discard (OptionT.mk (pure (← claim u f.recoveryData x))); pure (f.ctx, f.msg, f.first, f.second)
def rightLast (c : Win) (C' : PieceSet G) (ld : Party G) (f : Forgery G) (t : Right T) : Low T Bool :=
  (upLast f t.1).serve (answer C' ld 0) t.2 >>= fun o => raise ((boxed C' ld 0 T c).last o.1 o.2)
def Fines : Prop := ∀ G (T : Signer G) c C' ld w g r f (S : Kept T), Fit T C' ld w → Inv g S → fixed g (leftLast c r f S) true ≠ 0 → ¬ Dead g r S
def Opens : Prop := ∀ G (T : Signer G) c C' ld w g r (F : _ × Kept T → ℝ≥0∞) (F' : _ × Right T → ℝ≥0∞), Fit T C' ld w →
  (∀ i S t, Inv g S → Corr g C' ld r S t → F (i, S) ≤ F' (i, t)) →
  avg (fixed g ((fun y => (y.1.1, y.1.2, y.2)) <$> (opening T).serve (logger watch) [])) F ≤
  avg (fixed g (raise ((boxed C' ld 0 T c).first ()) >>= fun y => (fun z => (z.1.1, z.1.2, z.2)) <$>
    Prog.serve (answer C' ld 0) (do
      let xi ← each G.n fun i => if Honest i then (text (T := T) i 0 (H (.identity 0))).run else pure none
      let vk := fun i => (xi i).map fun x => (G.W.identity.gen x).1
      pure (vk, (⟨vk, none, [], [], [], none, none, [], fun _ => T.empty, []⟩ : Up T))) y.2)) F'
variable (C' : PieceSet G) (ld : Party G) (g : (z : Ora T ⊕ Cell G) → Below T z)
theorem answer_won (x : Op T) {b : Box' T} (h : b.won) : Leaves (·.2 = b) (answer C' ld 0 x b) := by
  have r : Leaves (·.2 = b) (refuse C' ld 0 b x) := by unfold refuse; rw [if_pos (.inr h)]; rfl
  cases x <;> first | exact r | exact leaves_map _ fun _ => rfl
theorem serve_won (p : Mid T α) {b : Box' T} (h : b.won) : Leaves (·.2 = b) (p.serve (answer C' ld 0) b) := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact ih
  | ask x k ih => exact leaves_bind (answer_won C' ld x h) fun y e => by rw [e]; exact ih _
theorem mem_fixed {Z : Type} {V : Z → Type} (o : (z : Z) → V z) {P : α → Prop} {p : Prog Z V α} (h : Leaves P p) :
    ∀ a ∈ (fixed o p).support, P a := by
  induction p with
  | ret a => intro b hb; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hb; exact h
  | draw p k ih => intro a ha; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 ha; exact ih b (h b) a hb
  | ask z k ih => exact ih _ (h _)
theorem val_won (c r) {β} (p : Prog (Call T) Call.Reply (Forgery G)) (t : Right T) (h : t.2.won) (_ : β) :
    1 ≤ Hop.val (fun x s => fixed g (right C' ld r x s)) (fun a s => fixed g (rightLast c C' ld a s) true) p t := by
  induction p generalizing t with
  | ret a =>
    rw [val_ret, rightLast, fixed_bind, bind_true, ← avg_const (fixed g ((upLast a t.1).serve (answer C' ld 0) t.2)) 1]
    refine avg_le_avg fun y hy => ?_
    have e : y.2 = t.2 := mem_fixed g (serve_won C' ld _ h) y hy
    have : raise ((boxed C' ld 0 T c).last y.1 y.2) = pure true := by
      simp only [boxed, Game.on, e, h, if_true]; rfl
    exact le_of_eq ((congrArg (fun p => fixed g p true) this).trans (PMF.pure_apply_self true)).symm
  | draw q k ih => rw [val_draw, ← avg_const q 1]; exact avg_le_avg fun b _ => ih b t h
  | ask x k ih =>
    rw [val_ask, ← avg_const (fixed g (right C' ld r x t)) 1]
    refine avg_le_avg fun y hy => ih y.1 y.2 ?_
    have l : Leaves (fun y : x.Reply × Right T => y.2.2 = t.2) (right C' ld r x t) := by
      refine leaves_bind (serve_won C' ld (Keygen.serve C' ld r x t.1) h) fun _ e => ?_
      exact e
    have : y.2.2 = t.2 := mem_fixed g l y hy
    rw [this]; exact h
variable {C' ld} {w : ℕ} (fit : Fit T C' ld w)
include fit
theorem val_dead (k : Keeps) (e : Fines) (c r) (p : Prog (Call T) Call.Reply (Forgery G)) (S : Kept T) (i : Inv g S) (d : Dead g r S) :
    Hop.val (fun x s => fixed g (left x s)) (fun a s => fixed g (leftLast c r a s) true) p S = 0 := by
  induction p generalizing S with
  | ret a => rw [val_ret]; by_contra n; exact e G T c C' ld w g r a S fit i n d
  | draw q f ih => rw [val_draw]; simp [ih _ S i d, avg]
  | ask x f ih =>
    rw [val_ask]
    refine le_antisymm ((avg_le_avg fun y hy => ?_).trans (avg_const _ 0).le) zero_le
    have := (k G T C' ld w g fit).2.1 x S i y hy
    exact (ih y.1 y.2 this.1 (Pl.dead_mono d this.2)).le
theorem val_tie (k : Keeps) (e : Fines) (s : Steps fun _ _ _ => True) (l : Lasts) (c r) (hr : r ≤ G.W.qG)
    (p : Prog (Call T) Call.Reply (Forgery G)) (S : Kept T) (t : Right T) (i : Inv g S) (d : Dead g r S ∨ t.2.won ∨ Corr g C' ld r S t) :
    Hop.val (fun x s => fixed g (left x s)) (fun a s => fixed g (leftLast c r a s) true) p S ≤
    Hop.val (fun x s => fixed g (right C' ld r x s)) (fun a s => fixed g (rightLast c C' ld a s) true) p t := by
  have one (p S) : Hop.val (fun x s => fixed g (left x s)) (fun a s => fixed g (leftLast c r a s) true) p S ≤ 1 :=
    (avg_le_avg fun _ _ => PMF.coe_le_one ..).trans (avg_const _ 1).le
  induction p generalizing S t with
  | ret a =>
    rcases d with d | d | d
    · rw [val_dead g fit k e c r _ S i d]; exact zero_le
    · exact (one ..).trans (val_won C' ld g c r _ t d ())
    · rw [val_ret, val_ret]; exact l G T c C' ld w g r a S t fit hr i d
  | draw q f ih => rw [val_draw, val_draw]; exact avg_le_avg fun b _ => ih b S t i d
  | ask x f ih =>
    rcases d with d | d | d
    · rw [val_dead g fit k e c r _ S i d]; exact zero_le
    · exact (one ..).trans (val_won C' ld g c r _ t d ())
    rw [val_ask, val_ask]
    refine s G T C' ld w g r x S t fit hr trivial i d _ _ fun y y' i' tie => ?_
    rcases tie with d | d | ⟨q, d⟩
    · rw [val_dead g fit k e c r _ _ i' d]; exact zero_le
    · exact (one ..).trans (val_won C' ld g c r _ _ d ())
    · rw [← q]; exact ih _ _ _ i' (.inr (.inr d))
end Rime.Estimates.Repair.Still.Keygen.Shell
