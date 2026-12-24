import Graupel.Adaptive.Whole.Main
import Graupel.Adaptive.Whole.Statement.Corollaries
import Graupel.KeySeed.Proof
import Graupel.Proof.StandardSolvers
import Graupel.Proof.StrongCorollaries
/-! # Graupel under adaptive corruption: standard problems in the bounds -/
noncomputable section
namespace Graupel.Adaptive
open Classical Finset Common Common.Threshold
set_option exponentiation.threshold 600
attribute [local irreducible] Law.Calls
theorem unforgeableWith {x : Generator.Blocks.Teller → ℝ} {y : Ladder.KeyOnly .rom → ℝ} (u : x ∈ generatorTerms)
    (f : ∀ B, World.rom.nma65 true B ≤ y B) : UnforgeableWith x y := fun E F T N A ε qH M t tn n e ok b => by
  beta_reduce
  intro limit
  have rises (rel : Bool) : Adaptive.limit F T N A rel ε qH M ≤ limit rel := by
    obtain ⟨m, k⟩ := solvers_named E F T N rel A
    have asks : Asks ((Solver.generator F T N rel).run A ()) (2 ^ 64) := by
      rw [Solver.run_generator]; exact (solver_costs E F T N A qH M rel t tn n b).2.2.1
    have c : (0 : ℝ) ≤ if rel then 2 ^ (1.21 : ℝ) else 1 := by split_ifs <;> positivity
    unfold Adaptive.limit
    rw [m, k]
    exact (Graupel.Sizes.claims.2.1 _ _ _ _ _ _ _ _ _ _ (by unfold calls; positivity) e
      (add_nonneg (add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)) (abs_nonneg _)) (sum_nonneg fun _ _ => abs_nonneg _))
      (mul_nonneg c ENNReal.toReal_nonneg) le_rfl le_rfl le_rfl
      (add_le_add (add_le_add le_rfl (Top.generator_term u _ asks)) le_rfl) (mul_le_mul_of_nonneg_left (f _) c)).1
  exact ⟨(unforgeable E F T N A ε qH M t tn n e ok b).trans (rises false),
    (unforgeable_at_last_message E F T N A ε qH M t tn n e ok b).trans (rises true),
    (unforgeable_at_release E F T N A ε qH M t tn n e ok b).trans (rises true)⟩
theorem from_standard : FromStandard := fun _ u => ⟨fun _ v => unforgeableWith u (Top.key_term v),
  fun passes pre S low high => unforgeableWith u fun B => Graupel.Ending.toStock B passes pre S low high⟩
open Standard in
theorem few {I Q α : Type} {R : Q → Type} {f : Layer I R α Instance Hash (Bytes × Sig)} {A : I → Prog Q R α} {k : ℕ}
    {g : Layer I R α Unit (fun _ : Unit => Streams × PlainBlock) Bool} (hashes : ∀ i, Asks (f.run A i) k)
    (blocks : Asks (g.run A ()) (2 ^ 64)) : Few f g A (k + 4) := by
  have once {β : Type} {l : Bytes × Sig → Instance → Common.P β} (few : ∀ f i, (l f i).Calls (fun _ => true) 4) (i) :
      Asks ((f.comp (simple (fun i => pure (i, i)) (fun _ => call) l)).run A i) (k + 4) := by
    rw [Hop.composes, run_simple, pure_bind, via_self]
    exact Hop.calls_add (hashes i) fun a => (few a i).law
  refine ⟨fun i => ⟨once few_mlwe i, once few_stmsis i⟩, asks_row blocks, fun pre S i =>
    ⟨(Nat.zero_add (2 ^ 38) ▸ LowBits.asks .rom pre S _ _ 0 (fun i => LowBits.calls_up _) i :).law,
      stock_hashes (fun i => Law.calls_mono (hashes i) (Nat.le_add_right ..)) ..⟩, ?_⟩
  refine Eq.trans_le (congrArg _ (funext₂ fun a t => ?_)) (Ladder.pruned (fun a t => (f.comp toStmsis).run A (a, t)) _
    fun a t => once few_stmsis (a, t)).1
  exact ((congrFun (Hop.composes _ _ _ _ _ _ _ _ _ _ _ _ f toStmsis A) _).trans (Standard.layers.1 _ a t).2).symm
theorem standard_solvers : StandardSolvers := fun E F T N A _ qH M t tn n _ _ b rel =>
  have blocks : Asks ((Solver.generator F T N rel).run A ()) (2 ^ 64) := by
    rw [Solver.run_generator]; exact (solver_costs E F T N A qH M rel t tn n b).2.2.1
  few (fun k => by rw [Solver.run_forger]; exact (solver_costs E F T N A qH M rel t tn n b).2.2.2.2 k) blocks
theorem seeded : Seeded := fun E F T N => by
  obtain ⟨rest, starts, same⟩ := (KeySeed.models.1 E F T N).2.2
  refine ⟨rest, starts, fun A ε qH qS M D t tn n e ok b c => ?_⟩
  have step (m : Moment) : (KeySeed.ofModel (model F T N) Query.law (fun z => call (R := Query.Ans) (.inl z)) rest ∅
      ((model F T N).forged 4 (Unsigned F T N m))).seeded D A ≤ forge F T N m (KeySeed.unseeded A) + KeySeed.loss qS D :=
    ((KeySeed.transfer _ _ _ _ _ _ _ A).1 qS D c).trans_eq (congrArg (· + _) (same _ ∅ _ _))
  exact ⟨(step _).trans (add_le_add (unforgeable E F T N _ ε qH M t tn n e ok b) le_rfl),
    (step _).trans (add_le_add (unforgeable_at_last_message E F T N _ ε qH M t tn n e ok b) le_rfl)⟩
end Graupel.Adaptive
