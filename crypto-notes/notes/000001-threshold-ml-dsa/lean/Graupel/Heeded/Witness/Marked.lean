import Graupel.Heeded.Witness.Won
import Graupel.Witness.Strong.Release.Claims
import Graupel.Witness.Strong.Release.Points
/-! # Proof that the stricter games with commitment hashes are won after a refused command -/
noncomputable section
namespace Graupel.Heeded
namespace Marked
open Classical Finset Function Common Common.Threshold Common.Threshold.Refused.Proof Release.Marks
variable {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party} {i : Party} {msg : Bytes} {α : Type}
theorem via_map' {Q Q' β γ : Type} {R : Q → Type} {R' : Q' → Type} (h : (x : Q) → Prog Q' R' (R x)) (p : Prog Q R β) (f : β → γ) :
    (f <$> p).via h = f <$> p.via h := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg _ (funext ih)
  | ask x k ih =>
    show (h x >>= fun r => (f <$> k r).via h) = f <$> (h x >>= fun r => (k r).via h)
    rw [_root_.map_bind]; exact congrArg _ (funext ih)
/-- One refused command, then the control's forgery, mapped by f. -/
def spoil (F : Primitives E) (T N : ℕ) (f : Forgery types → α) (i : Party) (msg : Bytes) : Threshold.Adversary (scheme F T N) α :=
  fun y => f <$> spoiler F T N i msg y
theorem gone (f : Forgery types → α) :
    behind F T N C (spoil F T N f i msg) = fun y => f <$> Control.breaker F T N y.1.pk msg := by
  funext y
  have e (w) : Prod.fst <$> (f <$> Control.breaker F T N y.1.pk msg).serve (host (model F T N) (refusal F T N)) w =
      f <$> Control.breaker F T N y.1.pk msg := by
    rw [Control.breaker, Control.asks, ← via_map', serve_asks, Functor.map_map]
    exact id_map _
  rw [behind, run_eq, spoil, spoiler, _root_.map_bind, serve_seq, serve_call]
  simp only [host, Model.sieve]
  split_ifs with a b
  · exact e _
  · exact (b trivial).elim
  · exact e _
theorem base (few : #C < T) : Release.forge F T N C (fun y => Control.breaker F T N y.1.pk msg) = 1 := by
  have b := Control.won E F T N C msg few
  have l : Graupel.forge F T N .answered C (fun y => Control.breaker F T N y.1.pk msg) = 1 :=
    le_antisymm (Env.pr_le_one ..) (b.2 ▸ Control.later E F T N C _)
  exact le_antisymm (Env.pr_le_one ..) (l ▸ Control.laterStill E F T N C _)
abbrev one : Forgery types → Many := fun f => (f.origin, f.msg, List.replicate 1 f.sig)
theorem points_one (few : #C < T) : successMarked F T N C (pointGoal F T N) (spoil F T N one i msg) = 1 := by
  rw [marked_transfer, gone]
  exact le_antisymm (Env.pr_le_one ..) (base (F := F) (N := N) (msg := msg) few ▸ Control.plainWins E F T N C _)
theorem points_zero (most : #C + 1 = T) (hi : i ∉ C) (inside : ∀ j ∈ insert i C, j.val < N) :
    Release.Marks.success F T N (pointGoal F T N) C (spoil F T N one i msg) = 0 := by
  refine Witness.Idle.pr_zero _ _ ?_
  refine Leaves.bind (P := fun r => ¬ (model F T N).Protects r.2.1.log true r.1.1) ?_ fun r h => ?_
  · refine Leaves.bind (Leaves.of_forall (fun _ => trivial) _) fun d _ => ?_
    refine Leaves.bind (P := fun r => Spoilt C i d.1 r.2.1.log) (Leaves.map _ (Spoilt.first hi d.1 d.2.1 d.2.2)) fun r b => ?_
    exact (Witness.Idle.lv_serve (fun s => Spoilt C i d.1 s.1.log) (Release.Marks.answer F T N (Release.entries F T N))
      (fun x s h => Leaves.map _ (h.stays x s.1)) _ r.2 (Leaves.map (P := fun a : Many => a.1 = ⟨d.1.pk, committee T N⟩) _ (origin d.1.pk)) b).mono
      fun r ⟨o, s⟩ => o ▸ s.lost hi most inside
  · obtain ⟨⟨h', m, L⟩, g, l⟩ := r
    exact Leaves.bind (Leaves.of_forall (fun _ => trivial) _) fun _ _ => Leaves.bind (Leaves.of_forall (fun _ => trivial) _) fun _ _ a => h a.1
theorem more_one (few : #C < T) : successMarked F T N C (moreGoal F T N) (spoil F T N one i msg) = 1 := by
  rw [marked_transfer, gone]
  exact ((Control.oneIsPlain E F T N C _).1).trans (base few)
theorem list_one (few : #C < T) : successMarked F T N C (listGoal F T N) (spoil F T N one i msg) = 1 := by
  have a := more_one (F := F) (N := N) (i := i) (msg := msg) few
  rw [marked_transfer] at a ⊢
  exact le_antisymm (Env.pr_le_one ..) (a ▸ (Control.listForms E F T N C).2 _)
theorem strong_one (few : #C < T) : successMarked F T N C (strongGoal F T N) (spoil F T N (fun f => (f, f.sig)) i msg) = 1 := by
  rw [marked_transfer, gone]
  exact le_antisymm (Env.pr_le_one ..) (base (F := F) (N := N) (msg := msg) few ▸ (Control.oneIsPlain E F T N C _).2)
theorem clear_of (few : #C < T) (ε) (p : 0 ≤ ε) (r : E.Correct ε) (win) (A : Threshold.Adversary (scheme F T N) α)
    (a : successMarked F T N C win A = 1) : 1 - ε ≤ Heeded.successClear F T N C win A := by
  rw [marked_transfer] at a
  rw [marked_clear_transfer]
  have := (abs_le.1 ((strong_release_in_clear E F T N C _ win (behind F T N C A)).2 ε (by omega) p r)).1
  linarith
end Marked
open Marked in
theorem won_marked : WonMarked := fun E F T N C i msg few => by
  refine ⟨fun win m => ?_, ⟨strong_one few, fun ε p r => clear_of few ε p r _ _ (strong_one few)⟩, points_zero⟩
  have : successMarked F T N C win (spoil F T N one i msg) = 1 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl
    exacts [more_one few, list_one few, points_one few]
  exact ⟨this, fun ε p r => clear_of few ε p r _ _ this⟩
end Graupel.Heeded
