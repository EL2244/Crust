import Graupel.Resets.Keys.Proof.WholeLink
import Graupel.Resets.Keys.Witness.Claims
import Graupel.Resets.Keys.Witness.WholeSpec
/-! # The runs in the game on both forms -/
noncomputable section
namespace Graupel.Resets.After.Whole.Control
open Classical Finset Function Common Graupel.Control
open Graupel.Resets.After.Control (around passes Counted world opening_eq sure_keys sure_goal breaks)
open Graupel.Resets.Control (breaker unsigned)
open Graupel.Tamper (mm mb bm)
open Graupel.Tamper.Control (pr_first)
variable {S : Source} {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party} {α : Type}
attribute [local irreducible] Tamper.Short

theorem serve_around (c : S.Choice) (d : Change) (p : Table → Resets.Control.Player α) (t κ w) :
    (around S c d p t).serve (both S F T N C) (⟨false, false, κ, w⟩, ()) = sample (S.draw c κ) >>= fun z =>
      (fun r => (r.1, ⟨true, true, d.moved (withParts κ z), r.2.1⟩, ())) <$> (p (d.table (fill z.1 t))).serve (Resets.Control.host F C)
        (changed F T N C (resolve C d ⟨true, false, withParts κ z, w⟩) (withParts κ z) w, ()) := by
  refine congrArg (Prog.draw _) (funext fun z => ?_)
  refine (serve_via ..).trans (serve_abs (fun s : World E × Unit => ((⟨true, true, d.moved (withParts κ z), s.1⟩ : Play E), ()))
    (fun x s => ?_) _ (_, ())).symm
  exact Eq.symm ((serve_call ..).trans rfl)
/-- The chance in the game with the last step last. -/
theorem chance_eq (last : α → Play E → Prog Oracle Oracle.Ans Prop) (A : Given E → Prog (Call S) (Reply S) α) :
    (Game.on Oracle.dist ((fun y => (y.1, y.2, ())) <$> opening F T N C call) (both S F T N C)
      fun a g => (fun b => decide b) <$> last a g.1).chance A = (Env.random Oracle.dist).Pr (opening F T N C call >>= fun y =>
        (A y.1).serve (both S F T N C) (y.2, ()) >>= fun u => last u.1 u.2.1) := by
  rw [Hop.chance_on, Falls.Mirror.pr_eq]
  simp only [Hop.play, bm, mb]
theorem reach_eq (P : α → Play E → Prop) (A) : reach S F T N C P A = (Env.random Oracle.dist).Pr (opening F T N C call >>= fun y =>
    (A y.1).serve (both S F T N C) (y.2, ()) >>= fun u => pure (P u.1 u.2.1)) :=
  Eq.trans (congrArg (Game.chance · A) rfl) (chance_eq (fun a s => pure (P a s)) A)
theorem held : Held := fun S E F T N C c d x whole out m room most => by
  refine (reach_eq ..).trans (chance_one _ fun g => ?_)
  rw [opening_eq]
  refine sure_bind.2 (sure_skip fun κ => sure_skip fun a => sure_skip fun K => sure_pure.2 (sure_bind.2 ?_))
  refine (congrArg (Sure g · _) (serve_around c d ..)).mpr fun z _ => sure_map.2 ?_
  rw [serve_call]
  simp only [hosting, if_neg out, begin]
  erw [if_pos ⟨m, room, most⟩]
  refine ⟨⟨_, rfl⟩, _, congrArg World.procs (if_neg (by nofun)), rfl, (add_sub_cancel ..).trans ?_⟩
  exact congrArg (· + _) (if_pos whole)
/-- In a world with no process the forger wins exactly if the keys pass the test. -/
theorem wins {g msg} {r : Rule E} (k : Counted F C r) (κ) (w : World E) (empty : w.procs = []) (t) (e : w.table = t)
    (o : ∃ s, Opens t.pk s) : Sure g ((breaker t.pk msg).serve (Resets.Control.host F C) (w, ()) >>= fun u =>
      (True ∧ Short κ ∧ ·) <$> After.Control.goal C r κ u.1 u.2.1) (· ↔ Short κ) := by
  subst e
  refine sure_bind.2 ((breaks 0 0).mono ?_)
  rintro _ rfl
  refine sure_map.2 ((sure_goal (P := True) o (fun u => unsigned (fun _ m => (List.not_mem_nil (empty ▸ m)).elim) (k.opened u))
    (iff_true_intro ⟨fun t L j => ?_, by simp [World.blocks, empty], by simp [World.attempts, empty]⟩)).mono fun _ e => by simp [e])
  obtain ⟨i, m⟩ := j.1
  obtain ⟨_, _, n, -⟩ := j.2 i m
  exact (List.not_mem_nil (empty ▸ n)).elim
theorem won : Won := fun S E F T N C c d msg => by
  refine ⟨(After.Control.won S E F T N C c d msg).1, fun r k => ?_⟩
  let prep := keyGen >>= fun κ => sample (unif (Fin (T - 1) → RQ)) >>= fun a => sample (unif (Party × Party → Key)) >>= fun K =>
    (κ, a, K, ·) <$> sample (S.draw c κ)
  have law : ((Env.random Oracle.dist).law prep).map (fun y => withParts y.1 y.2.2.2) =
      keyGenDist.bind fun κ => (S.draw c κ).map (withParts κ) := by
    rw [Out.law_random, lazy_bind, keyGenDist, lazy_eq_map keyGen, PMF.bind_map, PMF.map_bind]
    refine congrArg _ (funext fun r => ?_)
    simp only [lazy_sample, lazy_map, PMF.map_bind, PMF.map_comp, comp_def, PMF.bind_const]
    exact congrArg _ (PMF.bind_pure _)
  have ends (f) (s : Play E) : verdict C call r f s =
      (fun b => decide b) <$> (s.changed ∧ Short s.κ ∧ ·) <$> After.Control.goal C r s.κ f s.world := by
    simp only [verdict, After.Control.goal, mm]
    exact congrArg (· <$> _) (funext fun _ => decide_eq_decide.2 .rfl)
  rw [forge_eq]
  simp only [ends]
  rw [chance_eq fun f s => (s.changed ∧ Short s.κ ∧ ·) <$> After.Control.goal C r s.κ f s.world]
  refine Eq.trans (congrArg _ ?_) ((pr_first Oracle.dist prep (fun y =>
      let κ := withParts y.1 y.2.2.2; let w := world E T N (Tamper.Control.dealt F T N y.1 y.2.1 y.2.2.1)
      (breaker (d.table κ.table).pk msg).serve (Resets.Control.host F C)
        (changed F T N C (resolve C d ⟨true, false, κ, w⟩) κ w, ()) >>= fun u =>
        (True ∧ Short (d.moved κ) ∧ ·) <$> After.Control.goal C r (d.moved κ) u.1 u.2.1)
      (fun y => Short (d.moved (withParts y.1 y.2.2.2))) fun g => ?_).trans ?_)
  · simp only [opening_eq, prep, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, serve_around, bm]
    rfl
  · refine sure_bind.2 (sure_keys.mono fun κ o a _ K _ z _ => (sure_pure (g := g)).2 ((sure_pure (g := g)).2 ?_))
    let w := world E T N (Tamper.Control.dealt F T N κ a K)
    have key := wins (g := g) (msg := msg) k (d.moved (withParts κ z))
      (changed F T N C (resolve C d ⟨true, false, withParts κ z, w⟩) (withParts κ z) w) rfl
      (d.table (withParts κ z).table) (by dsimp only [changed, resolve, Tamper.Change.table]) o
    exact key
  · rw [passes, ← law, PMF.toOuterMeasure_map_apply]; rfl
theorem claims : Claims := ⟨held, won⟩
end Graupel.Resets.After.Whole.Control
