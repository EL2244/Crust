import Graupel.Adaptive.Whole.Proof.MirrorOuterReal
import Graupel.Resets.Keys.Witness.Spec
import Graupel.Resets.Witness.RunCounts
import Graupel.Witness.Tamper.Game
/-! # The game in three stages, for a program that makes its choice and its change in a row -/
noncomputable section
namespace Graupel.Resets.After.Control
open Classical Finset Function Common Graupel.Control
open Graupel.Tamper (mm mb bm)
open Graupel.Tamper.Control (pr_first)
variable {S : Source} {E : Evaluator} {F : Primitives E} {T N : ℕ} {C : Finset Party} {α : Type} {g : (z : Oracle) → z.Ans}
attribute [local irreducible] Tamper.Short

variable (S F T N C) in
abbrev host := answering S F T N C call fun p x (u : Unit) => (·, u) <$> primitives F p.keys x
variable (E T N) in
/-- The world with the dealt values D and no process. -/
abbrev world (D : Dealt) : World E := ⟨D.table, D.state E T N, []⟩
variable (F T N C) in
/-- The dealt values after the change. -/
def after (d : Change) (κ : Keys) (D : Dealt) : Dealt :=
  ⟨d.table κ.table, handle F T N d (d.table κ.table), D.share + d.shares, picked C d D.K⟩
theorem changed_world (d κ D) : changed F T N C d κ (world E T N D) = world E T N (after F T N C d κ D) := by
  refine congrArg (fun s => (⟨_, s, []⟩ : World E)) (funext fun i => congrArg (fun k => (⟨⟨_, _, _, _, _, _, k⟩, _, _⟩ : State E))
    (funext fun j => if_congr ?_ rfl rfl))
  rcases le_total i j with h | h <;> simp [h, iff_comm]
variable (E T N C) in
/-- What the opening shows of the dealt values D. -/
def shown (D : Dealt) : Given E := (fill 0 D.table, fun i => if i ∈ C then some (bare (D.state E T N i)) else none)
theorem opening_eq : opening F T N C call = keyGen >>= fun κ => sample (unif _) >>= fun a => sample (unif _) >>= fun K =>
    pure (shown E T N C (Tamper.Control.dealt F T N κ a K), ⟨false, false, κ, world E T N (Tamper.Control.dealt F T N κ a K)⟩) := by
  simp only [opening, via_self, Tamper.dealer, mb]; rfl
theorem sure_keys : Sure g keyGen fun κ => ∃ s, Opens κ.table.pk s := fun _ _ _ _ _ hs _ _ _ _ _ _ _ _ _ _ _ _ => ⟨_, opens_key _ _ hs⟩
variable (c : S.Choice) (d : Change) (p : Table → Resets.Control.Player α)
theorem serve_around (t κ w) : (around S c d p t).serve (host S F T N C) (⟨false, false, κ, w⟩, ()) =
    sample (S.draw c κ) >>= fun z => (fun r => (r.1, ⟨true, true, d.moved (withParts κ z), r.2.1⟩, ())) <$>
      (p (d.table (fill z.1 t))).serve (Resets.Control.host F C) (changed F T N C d (withParts κ z) w, ()) := by
  refine congrArg (Prog.draw _) (funext fun z => ?_)
  refine (serve_via ..).trans (serve_abs (fun s : World E × Unit => ((⟨true, true, d.moved (withParts κ z), s.1⟩ : Play E), ()))
    (fun x s => ?_) _ (_, ())).symm
  exact Eq.symm ((serve_call ..).trans rfl)
/-- On each path, after the choice and the change. -/
theorem sure_around {win : Play E → α → Play E → Prog Oracle Oracle.Ans Prop} {P : Keys → Prop → Prop}
    (h : ∀ (D : Dealt) first κ, (∃ s, Opens D.table.pk s) → Sure g ((p D.table).serve (Resets.Control.host F C) (world E T N D, ()))
      fun r => Sure g (win first r.1 ⟨true, true, κ, r.2.1⟩) (P κ)) :
    Sure g keyGen fun κ => ∀ a K, ∀ z, let D := Tamper.Control.dealt F T N κ a K
      Sure g ((p (d.table (fill z.1 (fill 0 κ.table)))).serve (Resets.Control.host F C) (changed F T N C d (withParts κ z) (world E T N D), ()))
        fun r => Sure g (win ⟨false, false, κ, world E T N D⟩ r.1 ⟨true, true, d.moved (withParts κ z), r.2.1⟩) (P (d.moved (withParts κ z))) :=
  sure_keys.mono fun κ o a K z => by
    intro D
    rw [changed_world]
    exact h (after F T N C d (withParts κ z) D) _ _ o
theorem reach_around {P : World E → Prop} (h : ∀ g (D : Dealt), Sure g ((p D.table).serve (Resets.Control.host F C) (world E T N D, ()))
    fun r => P r.2.1) : reach S F T N C (fun _ _ last => P last.world) (fun y => around S c d p y.1) = 1 :=
  chance_one _ fun g => by
    rw [opening_eq]
    refine sure_bind.2 (sure_bind.2 ((sure_around (C := C) d p (win := fun _ _ s => pure (P s.world)) (P := fun _ => id)
      fun D _ _ _ => h g D).mono fun κ u a _ K _ => ?_))
    refine (sure_pure (g := g)).2 (sure_bind.2 ?_)
    exact (congrArg (Sure g · _) (serve_around c d p ..)).mpr fun z _ => sure_map.2 (u a K z)
variable (C) in
/-- The verdict without the tests on the change. -/
def goal (r : Rule E) (κ : Keys) (f : Bytes × Sig) (w : World E) : Prog Oracle Oracle.Ans Prop :=
  (fun ok => ok ∧ ¬ r κ w f.1 ∧ w.Within C) <$> accepts (fun x => call (Oracle.H x)) 55 w.table.pk f.1 f.2
theorem forge_eq (r : Rule E) (A : Adversary S E) : forge S F T N C r A = (Env.random Oracle.dist).Pr (opening F T N C call >>= fun y =>
    (A y.1).serve (host S F T N C) (y.2, ()) >>= fun u => (u.2.1.changed ∧ Short u.2.1.κ ∧ ·) <$> goal C r u.2.1.κ u.1 u.2.1.world) := by
  rw [forge, game, Hop.chance_on, Falls.Mirror.pr_eq]
  simp only [Hop.play, verdict, goal, bm, mb, mm]
  exact congrArg (fun p => (lazy Oracle.dist p (fun _ => none) true).toReal) (bind_congr fun _ => bind_congr fun _ =>
    congrArg (· <$> _) (funext fun _ => decide_eq_decide.2 .rfl))
/-- If the keys decide the result, the chance is that of the keys. -/
theorem forge_around (p : Table → Resets.Control.Player (Bytes × Sig)) (r : Rule E) (P : Prop)
    (h : ∀ g (D : Dealt) κ, (∃ s, Opens D.table.pk s) → Sure g ((p D.table).serve (Resets.Control.host F C) (world E T N D, ()))
      fun u => Sure g (goal C r κ u.1 u.2.1) (· ↔ P)) :
    forge S F T N C r (fun y => around S c d p y.1) = if P then passes S c d else 0 := by
  let prep := keyGen >>= fun κ => sample (unif (Fin (T - 1) → RQ)) >>= fun a => sample (unif (Party × Party → Key)) >>= fun K =>
    (κ, a, K, ·) <$> sample (S.draw c κ)
  have law : ((Env.random Oracle.dist).law prep).map (fun y => withParts y.1 y.2.2.2) =
      keyGenDist.bind fun κ => (S.draw c κ).map (withParts κ) := by
    rw [Out.law_random, lazy_bind, keyGenDist, lazy_eq_map keyGen, PMF.bind_map, PMF.map_bind]
    refine congrArg _ (funext fun r => ?_)
    simp only [lazy_sample, lazy_map, PMF.map_bind, PMF.map_comp, comp_def, PMF.bind_const]
    exact congrArg _ (PMF.bind_pure _)
  rw [forge_eq]
  refine Eq.trans (congrArg _ ?_) ((pr_first Oracle.dist prep (fun y => let κ := withParts y.1 y.2.2.2
      (p (d.table (fill y.2.2.2.1 (fill 0 y.1.table)))).serve (Resets.Control.host F C)
        (changed F T N C d κ (world E T N (Tamper.Control.dealt F T N y.1 y.2.1 y.2.2.1)), ()) >>= fun u =>
        (True ∧ Short (d.moved κ) ∧ ·) <$> goal C r (d.moved κ) u.1 u.2.1)
      (fun y => Short (d.moved (withParts y.1 y.2.2.2)) ∧ P) fun g => ?_).trans ?_)
  · simp only [opening_eq, prep, LawfulMonad.bind_assoc, LawfulMonad.pure_bind, serve_around, bm]
    rfl
  · refine sure_bind.2 ((sure_around (C := C) d p (win := fun _ f s => (True ∧ Short s.κ ∧ ·) <$> goal C r s.κ f s.world)
      (P := fun κ x => x ↔ Short κ ∧ P) fun D _ κ o => (h g D κ o).mono fun _ v => sure_map.2 (v.mono fun _ e => ?_)).mono
        fun κ u a _ K _ z _ => (sure_pure (g := g)).2 ((sure_pure (g := g)).2 (sure_bind.2 (u a K z))))
    rw [true_and, e]
  · rw [passes, ← law, PMF.toOuterMeasure_map_apply]
    split_ifs with u <;> simp [u, Set.preimage]
theorem few_around {q m : ℕ} (h : ∀ t, Law.Calls Move.isOracle (p t) q ∧ Law.Calls (!Move.isOracle ·) (p t) m) (t) :
    Law.Calls isOracle (around S c d p t) q ∧ Law.Calls (!isOracle ·) (around S c d p t) (m + 2) := by
  have via {o : Move → Bool} {o' : Call S → Bool} (e : ∀ x, o' (.inl (.inl x)) = o x) (u : Resets.Control.Player α) :
      ∀ n, Law.Calls o u n → Law.Calls o' (u.via fun x => call (R := Reply S) (Sum.inl (Sum.inl x))) n := by
    induction u with
    | ret _ => exact fun _ _ => trivial
    | draw _ k ih => exact fun n a y u => ih y n (a y u)
    | ask x k ih => exact fun n a => ⟨e x ▸ a.1, fun r => ih r _ (e x ▸ a.2 r)⟩
  exact ⟨⟨Nat.zero_le _, fun _ => ⟨Nat.zero_le _, fun _ => via (fun _ => rfl) _ _ (h _).1⟩⟩,
    ⟨by simp, fun _ => ⟨by simp, fun _ => via (fun _ => rfl) _ _ (h _).2⟩⟩⟩
end Graupel.Resets.After.Control
