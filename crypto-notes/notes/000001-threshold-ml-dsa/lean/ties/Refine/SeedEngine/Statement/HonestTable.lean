import Refine.SeedEngine.Statement.HonestRun
/-! # Tables exist

This claim reads no code. It shows that one table meets Ruled, Filled and, at the preparers, Takes, for all choices of the callers that meet Filled. It does not
give Sound, Wired, Backs or Covers. -/
noncomputable section
namespace Refine.SeedEngine.Batch
open Aeneas Aeneas.Std Rust seed_engine Classical
open seed_engine.program hiding Ring Unit

/-- Values for wires, public vectors and places, each in the ring and count of the plan. -/
def Filled (P : Plan) (values publics handed : ℕ → Vec) : Prop :=
  (∀ w < P.nodes.val.length, (values w).Fills (deg P) 1 (node P w).ring (node P w).count.val) ∧
  (∀ u < P.publics.val.length, (publics u).Fills (deg P) 1 (shown P u).ring (shown P u).count.val) ∧
  ∀ p < P.steps.val.length, (handed p).Fills (deg P) 1 (step P p).ring (step P p).count.val
/-- An input, kept, open or loose place. -/
def Showing (s : Step) : Prop := Weighted s ∨ ∃ j, s.kind = .Input j
/-- **A true table exists.** It follows the rules, takes the chosen points and values at given wires, the values of sets and of inputs,
what is handed in, and the public vectors of other places. A kept wire holds the value of its form, and each input, kept, open or loose
place gives the wire and the public vector that its value calls for. -/
def TableExists : Prop := ∀ aes P setup seed k rid (points : ℕ → ℕ → Vec) (values publics handed : ℕ → Vec), OnFields P → Placed P →
  Agree P.terms setup seed k → Filled P values publics handed → ∃ T : Table,
    T.Ruled aes P setup seed k rid ∧ Filled P T.values T.publics T.handed ∧ T.handed = handed ∧
    (∀ w < P.nodes.val.length, ((node P w).op = .Given → T.values w = values w ∧ ∀ j, T.points j w = points j w) ∧
      ∀ U, (node P w).op = .OfSet U → T.values w = values w) ∧
    (∀ p < P.steps.val.length, let s := step P p
      (∀ o ∈ s.out, T.values o.val = if s.kind = .Kept then s.form.elim (handed p) (evaluate T.values s.ring s.count.val) else values o.val) ∧
      (Showing s → ∀ j ∈ members (preparers P), T.Takes P j p (T.shown P p, .none))) ∧
    ∀ u, (∀ p < P.steps.val.length, Showing (step P p) → (step P p).public.map (·.val) ≠ some u) → T.publics u = publics u

end Refine.SeedEngine.Batch
