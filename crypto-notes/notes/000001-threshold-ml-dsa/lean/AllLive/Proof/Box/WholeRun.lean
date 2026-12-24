import AllLive.Proof.Box.Whole
import Common.Tools.Prog
/-! # The box of nonces with the table drawn whole -/
noncomputable section
namespace AllLive.Proof.Steps
open Classical Common Common.Hop Function
open Finset hiding image
open Inner (Call look)
variable {β : Type} {r : Row} (C : Finset r.Party) (qs : ℕ) (g : Option Table)

def _root_.AllLive.Proof.Held.State.on (s : Held.State r) (g : Option Table) : Held.State r := { s with g := g }
theorem via_base (y : Bytes) : (base none y).via (base g) = base g y := Common.via_call _ _
theorem via_look (c : Inner.Cover) (y : Bytes) : (look (base none) c y).via (base g) = look (base g) c y := by
  unfold look; cases c y <;> simp only [Option.elim, via_base, Common.via_pure]
theorem via_challenges (o : Fin 8 → Out) : (Inner.challenges (base none) o).via (base g) = Inner.challenges (base g) o := by
  simp only [Inner.challenges, Common.via_each, Common.via_map, via_base]
theorem answer_on (fresh : Bool) (x : Call r) (k : Start r) (contents : List (Held.Content r)) (set : Inner.Cover) :
    Held.answer C qs fresh x ⟨k, g, contents, set⟩ =
      (fun y => (y.1, y.2.on g)) <$> (Held.answer C qs fresh x ⟨k, none, contents, set⟩).via (base g) := by
  cases x with
  | f y => simp only [Held.answer, Common.via_map, via_look, Functor.map_map]; rfl
  | start mu => rfl
  | bind m i off =>
    cases fresh <;>
    · simp only [Held.answer, Bool.false_eq_true, if_true, if_false]
      rcases contents[m]? with _ | c
      · rfl
      · dsimp only
        simp only [Common.via_ite, apply_ite (Functor.map _)]
        split_ifs with h1
        · rw [Common.via_bind, Common.via_sample, _root_.map_bind]
          refine congrArg (Prog.bind _) (funext fun y => ?_)
          simp only [Common.via_ite, apply_ite (Functor.map _)]
          split_ifs with h3
          · simp only [Common.via_bind, Common.via_sample, Common.via_each, via_base, Common.via_map, via_challenges,
              Common.via_pure, _root_.map_bind, map_pure, Held.State.on]
          · simp only [Common.via_pure, map_pure, Held.State.on]
        · simp only [Common.via_pure, map_pure, Held.State.on]
  | flag m i streams =>
    simp only [Held.answer]
    cases contents[m]? with
    | none => rfl
    | some c =>
      dsimp only
      cases c.y i <;> cases c.flags i <;> first | rfl | (simp only [Common.via_bind, Common.via_sample, Common.via_pure, _root_.map_bind, map_pure, Held.State.on]; rfl)
  | respond m i want =>
    simp only [Held.answer]
    cases contents[m]? with
    | none => rfl
    | some c => dsimp only; split_ifs <;> rfl
theorem via_self (p : P β) : p.via (base none) = p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask y k ih => exact congrArg (Prog.ask y) (funext ih)
theorem ending_on (o : Bytes × Sig) (k : Start r) (contents : List (Held.Content r)) (set : Inner.Cover) :
    Held.ending o ⟨k, g, contents, set⟩ = (Held.ending o ⟨k, none, contents, set⟩).via (base g) := by
  simp only [Held.ending, accepts, verify, recompute, digest, Common.via_bind, Common.via_pure, Common.via_map, via_look]
/-- The run of a caller from a state. -/
def heldRun (fresh : Bool) (p : Prog (Call r) Call.Reply (Bytes × Sig)) (s : Held.State r) : P Bool :=
  p.serve (Held.answer C qs fresh) s >>= fun y => Held.ending y.1 y.2
theorem run_on (fresh : Bool) (p : Prog (Call r) Call.Reply (Bytes × Sig)) (s : Held.State r) :
    heldRun C qs fresh p (s.on g) = (heldRun C qs fresh p (s.on none)).via (base g) := by
  induction p generalizing s with
  | ret a => exact ending_on g a s.k s.contents s.set
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b s)
  | ask x k ih =>
    have e (s : Held.State r) : heldRun C qs fresh (.ask x k) s =
        Held.answer C qs fresh x s >>= fun y => heldRun C qs fresh (k y.1) y.2 := Law.bind_assoc ..
    have h0 := answer_on C qs none fresh x s.k s.contents s.set
    rw [via_self] at h0
    rw [e, e, show s.on g = ⟨s.k, g, s.contents, s.set⟩ from rfl, answer_on, show s.on none = ⟨s.k, none, s.contents, s.set⟩ from rfl]
    conv_rhs => rw [h0, bind_map_left, Common.via_bind]
    rw [bind_map_left]
    exact congrArg _ (funext fun y => ih y.1 y.2)
theorem held_eq (σ : PMF (Start r)) (table : Bool) (B : Inner.Caller r) : (held C qs σ table false).chance B =
    ((σ.bind fun k => (if table then (unif Table).map some else PMF.pure none).bind fun g =>
      lazy (fun _ => unif Out) (heldRun C qs false (B (k.shown C)) ⟨k, g, [], fun _ => none⟩) fun _ => none) true).toReal := by
  rw [held, chance_on]
  refine congrArg (fun p : PMF Bool => (p true).toReal) ?_
  cases table
  · simp only [Bool.false_eq_true, if_false, PMF.pure_bind]
    rfl
  · simp only [if_true, PMF.bind_map]
    rfl
theorem wholes' (σ : PMF (Start r)) (B : Inner.Caller r) :
    (held C qs σ false false).chance B = (held C qs σ true false).chance B := by
  rw [held_eq, held_eq]
  refine congrArg (fun p : PMF Bool => (p true).toReal) (congrArg _ (funext fun k => ?_))
  simp only [Bool.false_eq_true, if_false, if_true, PMF.pure_bind, PMF.bind_map]
  rw [whole]
  refine congrArg _ (funext fun g => ?_)
  exact congrArg (lazy _ · _) (run_on C qs (some g) false (B (k.shown C)) ⟨k, none, [], fun _ => none⟩).symm
theorem _root_.AllLive.Proof.wholes : Wholes := fun _ C _ qs B _ _ _ _ σ => (wholes' C qs σ B).le
end AllLive.Proof.Steps
