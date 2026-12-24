import Graupel.Adaptive.Keys.Witness.Controls
import Graupel.Resets.Keys.Witness.Small
import Graupel.Resets.Witness.Run
/-! # Graupel under copies, after influenced keys: the limit on corruptions and the order of counts, proved -/
noncomputable section
namespace Graupel.Resets.After.More
open Classical Finset Function Common Graupel.Control
open Graupel.Tamper (mm mb bm)
open Common.Hop Graupel.Falls Graupel.Proof
open Graupel.Tamper.Control (pr_first)
open Graupel.Adaptive.After.Control (readKey read_short Keyed)
attribute [local irreducible] Tamper.Short
variable {S : Source} {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)
abbrev host := answering S F T N C call fun p x (u : Unit) => (·, u) <$> primitives F p.keys x
theorem serve_asking (a κ w) (p : Prog Oracle Oracle.Ans Sig) : (asking p).serve (host (S := S) F T N C) (⟨a, true, κ, w⟩, ()) =
    (·, ⟨a, true, κ, w⟩, ()) <$> p := by
  induction p with
  | ret a => rfl
  | draw q f ih => exact congrArg _ (funext ih)
  | ask x f ih => exact congrArg (Prog.ask x) (funext ih)
/-- With T corrupt parties the thief wins whenever the keys pass the test. -/
theorem steals (one : 1 ≤ T) (many : T ≤ #C) (c : S.Choice) (d : Change) (msg) :
    forge S F T N C (opened F C) (thief C c d msg) = Adaptive.After.Control.passes S c d := by
  let prep : Prog Oracle Oracle.Ans _ := keyGen >>= fun κ => sample (unif (Fin (T - 1) → RQ)) >>= fun a => sample (unif (Party × Party → Key)) >>= fun K =>
    (κ, a, K, ·) <$> sample (S.draw c κ)
  have law : ((Env.random Oracle.dist).law prep).map (fun y => withParts y.1 y.2.2.2) =
      keyGenDist.bind fun κ => (S.draw c κ).map (withParts κ) := by
    rw [Out.law_random, lazy_bind, show keyGenDist = lazy Oracle.dist keyGen (fun _ => none) from rfl, lazy_eq_map keyGen, PMF.bind_map, PMF.map_bind]
    refine congrArg _ (funext fun r => ?_)
    simp only [lazy_sample, lazy_map, PMF.map_bind, PMF.map_comp, comp_def, PMF.bind_const]
    exact congrArg _ (PMF.bind_pure _)
  let D (y : Keys × (Fin (T - 1) → RQ) × (Party × Party → Key) × (Bodies × Gamma × (Fin 3 → Parts))) := Tamper.Control.dealt F T N y.1 y.2.1 y.2.2.1
  let W (y : Keys × (Fin (T - 1) → RQ) × (Party × Party → Key) × (Bodies × Gamma × (Fin 3 → Parts))) : Play E :=
    ⟨true, true, d.moved (withParts y.1 y.2.2.2), changed F T N C d (withParts y.1 y.2.2.2) ⟨(D y).table, (D y).state E T N, []⟩⟩
  let q (y) : Prog Oracle Oracle.Ans Prop := (((msg, ·) <$> asking (S := S) (Reuse.signZero (W y).κ.table.pk msg (readKey (W y).κ.table
      (∑ j ∈ C, lagrange C j • (if j ∈ C then some (bare ((D y).state E T N j)) else none).elim 0 (·.secrets.share))))).serve
    (host F T N C) (W y, ())) >>= fun u => (· = true) <$> verdict C call (opened F C) u.1 u.2.1
  have first : forge S F T N C (opened F C) (thief C c d msg) = (Env.random Oracle.dist).Pr (prep >>= q) := by
    rw [forge, game, Hop.chance_on, Falls.Mirror.pr_eq]
    refine congrArg (fun p => (lazy Oracle.dist p (fun _ => none) true).toReal) ?_
    unfold Hop.play opening
    erw [via_self]
    simp only [Tamper.dealer, prep, mb, bm, mm, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
    refine bind_congr fun κ => bind_congr fun a => bind_congr fun K => ?_
    refine congrArg (Prog.draw (S.draw c κ)) (funext fun z => ?_)
    simp only [q, mb, mm, Bool.decide_eq_true]
    rfl
  rw [first, pr_first Oracle.dist prep q (fun y => Short (d.moved (withParts y.1 y.2.2.2))) fun g => ?_]
  · unfold Adaptive.After.Control.passes
    rw [← law, PMF.toOuterMeasure_map_apply]; rfl
  · have keys : Sure g keyGen Keyed := fun _ _ _ _ _ hs _ _ _ _ _ _ _ _ _ _ _ _ => ⟨hs, rfl⟩
    refine keys.bind fun κ o a _ K _ z _ => sure_pure.2 ?_
    let y := W (κ, a, K, z)
    by_cases ok : Short y.κ
    swap
    · exact sure_bind.2 (sure_serve_bind.2 (by
        rw [serve_asking]; exact sure_map.2 (sure_all _ fun σ => sure_pure.2 (sure_map.2 (sure_map.2 (sure_all _ fun v => by
          simp only [decide_eq_true_eq]; exact iff_of_false (fun h => ok h.2.1) ok))))))
    have joined : (∑ j ∈ C, lagrange C j • (if j ∈ C then some (bare ((D (κ, a, K, z)).state E T N j)) else none).elim 0 (·.secrets.share)) = ringElement κ.ok :=
      (sum_congr rfl fun j m => by rw [if_pos m]; rfl).trans (Adaptive.lagrange_shares one (ringElement κ.ok) a many)
    have key : Keyed y.κ := o
    refine sure_bind.2 (sure_serve_bind.2 ?_)
    rw [serve_asking, joined, show readKey y.κ.table (ringElement κ.ok) = modq y.κ.s.1 from read_short key.1 (by unfold Tamper.Short at ok ⊢; exact ok)]
    refine sure_map.2 ((Reuse.sure_signZero _).mono fun σ e => sure_pure.2 (sure_map.2 (sure_map.2 ?_)))
    subst e
    refine (Reuse.signedZero_accepted key.opens).mono fun v (h : v) => ?_
    have no : ¬ opened F C y.κ y.world msg := Resets.Control.unsigned (F := F) (C := C) (w := y.world) fun _ m => (List.not_mem_nil m).elim
    have within : y.world.Within C := by
      refine ⟨fun t L j => ?_, by simp [World.blocks, y, W, changed], by simp [World.attempts, y, W, changed]⟩
      obtain ⟨k, m⟩ := j.1
      obtain ⟨_, _, n, -⟩ := j.2 k m
      cases n
    simp only [decide_eq_true_eq]
    exact iff_of_true ⟨trivial, ok, h, no, within⟩ ok
theorem order : Order := fun _ F C test κ w m => by
  refine ⟨?_, ?_, ?_⟩ <;> rintro ⟨q, y, e, n, all⟩ <;> refine ⟨q, y, e, n, fun j h => ?_⟩ <;> obtain ⟨p, a, b, r, c⟩ := all j h
  · obtain ⟨c, e, m, u, v, t, rid, view, live, x, k, l, h1, h2, h3, -, h5⟩ := c
    exact ⟨p, a, b, r, c, e, m, u, v, t, rid, view, live, x, k, l, h1, h2, h3, trivial, h5⟩
  · exact ⟨p, a, b, r, c.1⟩
  · exact ⟨p, a, b, r, c.1⟩
theorem claims : Claims := ⟨small, fun _ _ F T N C c d msg one many => steals F T N C one many c d msg, order⟩
end Graupel.Resets.After.More
