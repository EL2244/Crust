import Ml87.Glaze.Centred.Game.Proof.Sessions.PlainMid
-- A copy of `Glaze.Centred.Game.Proof.Sessions.Plain` at the constants of ML-DSA-87.
/-! # Sessions: the middle layer on plain draws is the simulator over the game on attempts -/
noncomputable section
namespace Glaze.Game.Sess
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} (U : PieceSet Γ.ρ) (Z : ℝ) (j : Party Γ.ρ)

theorem given_map {α β : Type} (p : PMF α) (f : α → β) (test : β → Prop) :
    given (p.map f) test = (given p fun x => test (f x)).map f := by
  have e : (p.map f).toOuterMeasure {x | test x} = p.toOuterMeasure {x | test (f x)} := PMF.toOuterMeasure_map_apply ..
  by_cases h : p.toOuterMeasure {x | test (f x)} = 0
  · rw [given_of_null h, given_of_null (e.trans h)]
  refine ext_mean fun φ => (ENNReal.mul_right_inj h (event_ne_top _ _)).1 ?_
  rw [mean_map, mul_mean_given, ← e, mul_mean_given, mean_map]
theorem given_keyed : given (keyed Γ.ρ) (Passed Γ) = (dealing Γ).map fun d => (d, d.secret) := given_map ..

/-- The simulator of the statement, as a host of the control layer. -/
def pretending (o : Deal Γ.ρ) (K : Keys Γ) : (y : Inner Γ) → Sim Γ → OnCore U Z (y.Ans × Sim Γ)
  | .hash x, s => (·, s) <$> call (R := Two (fun _ => Out) (Γ.test U Z).Reply) (.inl x)
  | .ora z, s => Sim.ora z s
  | .ask c x, s => s.check U Z j c x
  | .act i x, s => pretend U Z j o K i x s
theorem bare_lower (o : Deal Γ.ρ) (K : Keys Γ) (y : Inner Γ) (s : Sim Γ) :
    ((midBare U Z j o K y s).via (lower U Z)).Same (pretending U Z j o K y s) := by
  cases y with
  | hash x => exact .refl _
  | ora z => exact .of_eq (via_ora ..)
  | ask c x => exact .of_eq (check_lower ..)
  | act i x => exact op_lower U Z j o K i x s
theorem ruling_pretending (Qa Qs : ℕ) (k : Public) (o : Deal Γ.ρ) (K : Keys Γ) (x : Move (scheme Γ)) (t : Top Γ) (s : Sim Γ) :
    (fun r => (r.1.1, r.1.2.1, r.1.2.2, r.2)) <$> (ruling U Qa Qs k x t).serve (pretending U Z j o K) s =
      simulating U Z j Qa Qs k o K x (t.1, t.2, s) := by
  rcases x with (x | z) | i | ⟨c, x⟩ | ⟨i, run, x⟩
  all_goals simp only [ruling, simulating, serve_map, serve_call, serve_pure, serve_ite, serve_via, pretending, Functor.map_map, map_pure,
    apply_ite (Functor.map _)]
theorem outer_pretending {α : Type} (Qa Qs : ℕ) (k : Public) (B : Adversary (scheme Γ) α) (o : Deal Γ.ρ) (K : Keys Γ) :
    (·.1.1) <$> (outer U Qa Qs k B o K).serve (pretending U Z j o K) {} = (·.1) <$> (B (given₀ U k o K)).serve
      (simulating U Z j Qa Qs k o K) (⟨(k, o.estimate ∅), U.1.toList.map .corrupt⟩, fun _ => {}, {}) := by
  have := serve_abs (fun u : Top Γ × Sim Γ => (u.1.1, u.1.2, u.2)) (h' := simulating U Z j Qa Qs k o K)
    (h := fun x u => (fun r => (r.1.1, r.1.2, r.2)) <$> (ruling U Qa Qs k x u.1).serve (pretending U Z j o K) u.2)
    (fun x u => by rw [Functor.map_map]; exact ruling_pretending ..) (B (given₀ U k o K)) (top₀ U k (o.estimate ∅), {})
  rw [outer, serve_serve_pair, Functor.map_map]
  exact Eq.trans (by rw [Functor.map_map]) (congrArg ((·.1) <$> ·) this)

variable (g : Bytes → Out)
theorem host_plain (N : Test.Counts) (d : Deal Γ.ρ) (a : Rho × Mat) (K : Keys Γ) (y : Inner Γ) (u : PlainSt U Z) :
    (plainHost U Z g N d a j K y u).map (fun r => (r.1, r.2.1.1, r.2.2.1)) =
      Common.under (coreAt U Z g N d a) (pretending U Z j ((Γ.test U Z).seen d) K) y (u.1.1, u.2.1) := by
  rw [Common.under, ← bare_lower, ← law_plain, plainHost, Common.under, mid, lawWith_map]
  simp only [PMF.map_comp]; rfl
variable (n : Numbers) (B : Adversary (scheme Γ) (Forgery (types Γ)))
theorem play_plain : fixed (V := fun _ => Out) g ((Γ.test U n.Z).play n.counts (given (keyed Γ.ρ) (Passed Γ))
    (simulate U n.Z j n.Qa n.Qs B)) = (Common.unif (Rho × Mat)).bind fun a => (dealing Γ).bind fun d =>
      (Common.unif (Keys Γ)).bind fun K => (plainRun n U B g j d a K).map fun r =>
        ((r.1.1.msg, r.1.1.sig), keyOf d a, r.2.2.1) := by
  simp only [Test.play, fixed_bind, fixed_sample, fixed_pure, given_keyed, PMF.bind_map, comp_def, fixed_lawWith]
  refine congrArg _ (funext fun a => congrArg _ (funext fun d => ?_))
  show (lawWith (coreAt U n.Z g n.counts d a) (simulate U n.Z j n.Qa n.Qs B ((Γ.test U n.Z).seen d)) (core₀ U n.Z)).bind _ = _
  have key : coreAt U n.Z g n.counts d a (.inr (.inl ())) (core₀ U n.Z) = .pure ((keyOf d a).pub, core₀ U n.Z) := by
    rw [coreAt, Proof.under_call]; exact PMF.pure_map _ _
  rw [simulate, lawWith_call_seq, key, PMF.pure_bind, lawWith_sample_seq, PMF.bind_bind]
  refine congrArg _ (funext fun K => ?_)
  have run := lawWith_abs (fun u : PlainSt U n.Z => (u.1.1, u.2.1)) (host_plain U n.Z j g n.counts d a K)
    (outer U n.Qa n.Qs (keyOf d a).pub B ((Γ.test U n.Z).seen d) K) (plain₀ U n.Z)
  have top := congrArg (lawWith (coreAt U n.Z g n.counts d a) · (core₀ U n.Z))
    (outer_pretending U n.Z j n.Qa n.Qs (keyOf d a).pub B ((Γ.test U n.Z).seen d) K)
  simp only [lawWith_map] at top
  rw [lawWith_serve, PMF.map_comp] at top
  have := congrArg (PMF.map fun r => ((r.1.msg, r.1.sig), keyOf d a, r.2)) (top.symm.trans (congrArg (PMF.map _) run.symm))
  simp only [PMF.map_comp] at this
  refine Eq.trans ?_ this
  rw [lawWith_seq, PMF.bind_bind]
  exact congrArg _ (funext fun r => PMF.pure_bind _ _)

theorem plain_holds : Plain := by
  intro Γ n U B _ g j
  constructor
  · rw [forging, fixed_bind, play_plain, ← mean_ind_true]
    simp only [overKeys, mean_bind, mean_map, fixed_bind, fixed_accepts (fixed_call g), fixed_pure, mean_pure, CoreWin]
  · rw [failing, fixed_bind, play_plain, ← mean_ind_true]
    simp only [overKeys, mean_bind, mean_map, fixed_pure, mean_pure, Failed]

end Glaze.Game.Sess
