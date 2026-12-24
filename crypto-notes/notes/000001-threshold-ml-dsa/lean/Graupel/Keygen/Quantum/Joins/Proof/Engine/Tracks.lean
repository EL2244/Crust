import Graupel.Keygen.Quantum.Proof.Early.Top
import Graupel.Keygen.Quantum.Proof.Late.HopTools
/-! # Two later games whose lazily drawn steps follow each other -/
noncomputable section
namespace Graupel.Keygen.Quantum.Joins
open Classical Function Common MoulinUnaided MoulinUnaided.EngineWire
open Moulin.Engine (Setup Face After Rules Crs Top Mode World draws)
open Program.Fixed (prims)
open scoped ENNReal
variable {G : Setup} {α β ι : Type} {F : Face G} {Γ : Suite G}

/-- A map of states and tables takes the steps of K' to those of K. -/
structure Tracks (K K' : After F α) (f : K'.σ × Tab K'.V → K.σ × Tab K.V) : Prop where
  init : (lawWith (ro K'.ν) K'.init fun _ => none).map (fun r => (r.1.1, f (r.1.2, r.2))) =
    (lawWith (ro K.ν) K.init fun _ => none).map fun r => (r.1.1, r.1.2, r.2)
  around : ∀ x u, (under (ro K'.ν) K'.around x u).map (fun r => (r.1, f r.2)) = under (ro K.ν) K.around x (f u)
  last : ∀ a u, (lawWith (ro K'.ν) (K'.last a u.1) u.2).map Prod.fst = (lawWith (ro K.ν) (K.last a (f u).1) (f u).2).map Prod.fst
theorem inside_same {A B σ σ' : Type} {RA : A → Type} {RB : B → Type} {h : (x : A) → σ → PMF (RA x × σ)} {h' : (x : A) → σ' → PMF (RA x × σ')}
    {fin : α → σ → PMF Prop} {fin' : α → σ' → PMF Prop} (f : σ' → σ) (e : ∀ x a, (h' x a).map (fun r => (r.1, f r.2)) = h x (f a))
    (e' : ∀ x a, fin' x a = fin x (f a)) (p : Prog (A ⊕ B) (Two RA RB) α) (a : σ') : (inside h' fin' p a).Same (inside h fin p (f a)) := by
  induction p generalizing a with
  | ret x => exact .of_eq (congrArg sample (e' x a))
  | draw l k ih => exact .right (sample l) fun b => ih b a
  | ask x k ih =>
    rcases x with x | y
    · rw [inside, inside, ← e]
      exact (Prog.Same.right (sample (h' x a)) fun r => ih r.1 r.2).trans
        (Prog.Same.sample_map (h' x a) (fun r => (r.1, f r.2)) fun r => inside h fin (k r.1) r.2).symm
    · exact .right (call y) fun r => ih r a
namespace Tracks
variable {K K' : After F α} {f : K'.σ × Tab K'.V → K.σ × Tab K.V} (t : Tracks K K' f)
include t
theorem served (p : Prog (Top F) (Top.Reply F) β) (u) (φ : β × K.σ × Tab K.V → ℝ≥0∞) :
    mean (lawWith (ro K'.ν) (p.serve K'.around u.1) u.2) (fun r => φ (r.1.1, f (r.1.2, r.2))) =
      mean (lawWith (ro K.ν) (p.serve K.around (f u).1) (f u).2) fun r => φ (r.1.1, r.1.2, r.2) := by
  rw [mean_lawWith_serve, mean_lawWith_serve, ← lawWith_abs f t.around p u, mean_map]
theorem prims_same (ρ : Rules G) (C : F.I × Crs G → MoulinUnaided.EngineWire.Code F Γ α) : (prims ρ K' C).Same (prims ρ K C) := by
  refine Prog.Same.right (sample _) fun s => ?_
  let go (y : F.I × K.σ × Tab K.V) := inside (ops ρ K s) (MoulinUnaided.EngineWire.verdict K) (C (y.1, s)) ((⟨[], [], 0⟩, y.2.1), y.2.2)
  refine .trans ?_ (Prog.Same.sample_map _ (fun r : (F.I × K.σ) × Tab K.V => (r.1.1, r.1.2, r.2)) go)
  rw [← t.init]
  refine .trans (Prog.Same.right (sample _) fun y => ?_) (Prog.Same.sample_map _ _ go).symm
  refine inside_same (fun u : (Parties G × K'.σ) × Tab K'.V => ((u.1.1, (f (u.1.2, u.2)).1), (f (u.1.2, u.2)).2)) (fun x a => ?_) (fun x a => ?_) _ _
  · refine ext_mean fun φ => ?_
    simp only [ops, mean_map]
    exact t.served (ofCoins (parties ρ s x a.1.1)) (a.1.2, a.2) fun r => φ (r.1.1, (r.1.2, r.2.1), r.2.2)
  · have := congrArg (PMF.map (· = true)) (t.last x (a.1.2, a.2))
    simp only [MoulinUnaided.EngineWire.verdict, lawWith_map, PMF.map_comp] at this ⊢
    exact this
theorem caller_same (ρ : Rules G) (C : F.I × Crs G → MoulinUnaided.EngineWire.Code F Γ α) : (Early.caller ρ K' C).Same (Early.caller ρ K C) :=
  ((t.prims_same ρ C).serve _ _).map _
end Tracks

/-! ## The engine's layers -/
section
variable (ν : Engine.Shared.Naming G) (ρ : Rules G) (K : After F α) (pre : ι → Moulin.Engine.M β) (post : β → Moulin.Engine.Mid F (Crs ν.N × Mode F))
  (accept : World G → Prop) (A : F.I × Crs ν.N → Prog (Moulin.Engine.Move F) Moulin.Engine.Move.Reply α)
def step (x : Moulin.Engine.Move F) (t : (Crs ν.N × Mode F) × World G × K.σ) : Prog K.Z K.V (x.Reply × (Crs ν.N × Mode F) × World G × K.σ) :=
  (fun r : (x.Reply × World G) × K.σ => (r.1.1, t.1, r.1.2, r.2)) <$>
    (ofCoins (Engine.Shared.answer ρ (ν.str t.1.1) t.1.2 x t.2.1)).serve K.around t.2.2
/-- The run of the layer, as a program on the oracles of the later game. -/
def whole (i : ι) : Prog K.Z K.V Bool := draws (pre i) >>= fun b => K.init >>= fun y => (ofCoins (post b)).serve K.around y.2 >>= fun r =>
  (A (y.1, r.1.1)).serve (step ν ρ K) (r.1, ⟨[], [], [], []⟩, r.2) >>= fun z => (· && decide (accept z.2.2.1)) <$> K.last z.1 z.2.2.2
theorem run_whole (i : ι) : ((Engine.Shared.under ν ρ K pre post accept).run A i).Same
    (sample ((lawWith (ro K.ν) (whole ν ρ K pre post accept A i) fun _ => none).map Prod.fst)) := by
  have e : (Engine.Shared.under ν ρ K pre post accept).run A i = aside K.ν (Hop.lower (whole ν ρ K pre post accept A i)) := by
    simp only [Layer.run, Engine.Shared.under, whole, Hop.lower, via_bind, via_serve, via_pure]
    refine congrArg _ ((LawfulMonad.bind_assoc ..).trans (congrArg _ (funext fun _ => (LawfulMonad.bind_assoc ..).trans
      (congrArg _ (funext fun _ => (LawfulMonad.bind_assoc ..).trans rfl)))))
  rw [e, aside]
  refine ((Late.keeps_side K.ν _ _).map _).trans ?_
  exact (Prog.Same.sample_map _ Prod.fst .ret).symm
variable {K} {K' : After F α} {f : K'.σ × Tab K'.V → K.σ × Tab K.V}
theorem Tracks.under_same (t : Tracks K K' f) (i : ι) :
    ((Engine.Shared.under ν ρ K' pre post accept).run A i).Same ((Engine.Shared.under ν ρ K pre post accept).run A i) := by
  refine (run_whole ν ρ K' pre post accept A i).trans ((Prog.Same.of_eq (congrArg sample (ext_mean fun φ => ?_))).trans
    (run_whole ν ρ K pre post accept A i).symm)
  rw [mean_map, mean_map, whole, whole, mean_lawWith_seq, mean_lawWith_seq, lawWith_draws, lawWith_draws, mean_map, mean_map]
  refine mean_congr _ fun b _ => ?_
  let rest (K : After F α) (y : F.I) (r : (Crs ν.N × Mode F) × K.σ × Tab K.V) : ℝ≥0∞ := mean (lawWith (ro K.ν)
    ((A (y, r.1.1)).serve (step ν ρ K) (r.1, ⟨[], [], [], []⟩, r.2.1) >>= fun z => (· && decide (accept z.2.2.1)) <$> K.last z.1 z.2.2.2) r.2.2)
    fun a => φ a.1
  let g (u : ((Crs ν.N × Mode F) × World G × K'.σ) × Tab K'.V) : ((Crs ν.N × Mode F) × World G × K.σ) × Tab K.V :=
    ((u.1.1, u.1.2.1, (f (u.1.2.2, u.2)).1), (f (u.1.2.2, u.2)).2)
  have tail (y r) : rest K' y r = rest K y (r.1, f r.2) := by
    have := lawWith_abs (h := under (ro K'.ν) (step ν ρ K')) (h' := under (ro K.ν) (step ν ρ K)) g (fun x u => ext_mean fun ψ => by
      simp only [under, step, lawWith_map, mean_map]
      exact t.served (ofCoins (Engine.Shared.answer ρ (ν.str u.1.1.1) u.1.1.2 x u.1.2.1)) (u.1.2.2, u.2) fun r => ψ (r.1.1, (u.1.1, r.1.2, r.2.1), r.2.2)) (A (y, r.1.1)) ((r.1, ⟨[], [], [], []⟩, r.2.1), r.2.2)
    dsimp only [rest]
    rw [mean_lawWith_seq, mean_lawWith_seq, mean_lawWith_serve, mean_lawWith_serve]
    refine Eq.trans ?_ (congrArg (mean · _) this)
    rw [mean_map]
    refine mean_congr _ fun z _ => ?_
    have := congrArg (mean · fun a => φ (a && decide (accept z.2.1.2.1))) (t.last z.1 (z.2.1.2.2, z.2.2))
    simp only [mean_map] at this
    rw [mean_lawWith_map, mean_lawWith_map]
    exact this
  have := congrArg (mean · fun y => mean (lawWith (ro K.ν) ((ofCoins (post b)).serve K.around y.2.1) y.2.2)
    fun r => rest K y.1 (r.1.1, r.1.2, r.2)) t.init
  simp only [mean_map] at this
  rw [mean_lawWith_seq, mean_lawWith_seq]
  refine Eq.trans (mean_congr _ fun y _ => ?_) (this.trans (mean_congr _ fun y _ => by rw [mean_lawWith_seq]))
  refine (mean_lawWith_seq ..).trans (Eq.trans (mean_congr _ fun r _ => tail y.1.1 (r.1.1, r.1.2, r.2)) ?_)
  exact t.served _ (y.1.2, y.2) (rest K y.1.1)
theorem Tracks.terms (t : Tracks K K' f) : Engine.Shared.trapdoorTerms ν ρ K' A = Engine.Shared.trapdoorTerms ν ρ K A ∧
    Engine.Shared.hidingTerms ν ρ K' A = Engine.Shared.hidingTerms ν ρ K A := by
  simp only [Engine.Shared.trapdoorTerms, Engine.Shared.hidingTerms, Engine.Shared.forTrapdoor, Engine.Shared.solving,
    learning_same (t.under_same ν ρ _ _ _ A), and_self]
end
end Graupel.Keygen.Quantum.Joins
