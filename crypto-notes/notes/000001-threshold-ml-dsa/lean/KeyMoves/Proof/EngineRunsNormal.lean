import KeyMoves.Proof.EngineOne
import MoulinTables.Proof.Engine.Normal
import MoulinTables.Proof.Engine.Kernel

/-! # The games on the functionality and on ideal batches, as programs on one family of oracles in which the hash is filled -/
noncomputable section
namespace KeyMoves.OnEngine
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting
open MoulinTables MoulinTables.Run MoulinTables.Run.Frame MoulinTables.Run.Over MoulinTables.Wire
open MoulinTables.Run.Normal
open scoped ENNReal
attribute [local instance] exactDraws

theorem fixed_lazy {Z α : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (g : (z : Z) → V z) (x : Prog Z V α) : fixed g x = lazy ν x fun z => some (g z) := by
  induction x with
  | ret a => rfl
  | draw l k ih => simp only [fixed, lazy, ih]
  | ask z k ih => simp only [fixed, lazy, ih]
theorem mean_filled {Y τ α : Type} {A : Y → Type} (G : (y : Y) → τ → PMF (A y × τ)) (g : Bytes → Out) (x : Prog (Y ⊕ Bytes) (Two A fun _ => Out) α) (u : τ)
    (ψ : α → ℝ≥0∞) {k : (z : Y ⊕ Bytes) → Prog Y A (Two A (fun _ => Out) z)} (a : ∀ z, k (.inl z) = call z) (b : ∀ z, k (.inr z) = pure (g z)) :
    mean (lawWith G (x.via k) u) (fun r => ψ r.1) =
      mean (lawWith (Common.under G (keeps fun _ => unif Out)) x (fun z => some (g z), u)) fun r => ψ r.1 := by
  rw [lawWith_via, ← lawWith_abs (fun u : τ => ((fun z => some (g z) : Common.Tab fun _ : Bytes => Out), u)) (fun z u => ?_) x u, mean_map]
  rcases z with z | z
  · rw [keeps_inl, a, lawWith_call]
  · rw [keeps_inr, ro_some _ (v := g z) rfl, b, lawWith_pure, PMF.pure_map, PMF.pure_map]

namespace Team
variable (t : Team) (Q : ℕ) (key : KeyOnly.Key) (g : Bytes → Out) {α : Type}
/-- The table in which the hash is filled. -/
def filledHash : Common.Tab (ZV t.F t.C t.C') := J (fun _ => none) (fun z => some (g z)) fun _ => none
/-- A call on the functionality. -/
def onFunc (up : Bool) (υ : t.F.Dg → t.F.Rounds) (c : Bytes ⊕ Move' t.F t.C t.C') (s : t.F.Home × t.G.Func) :
    O t.F t.C t.C' (Two (fun _ => Out) (Turn.Reply ℕ (Adv.Ans _)) c × t.F.Home × t.G.Func) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (t.host Q key (t.F.runPorts t.C t.C') up υ c s.1).serve (runsCode t.X) s.2
theorem runs_normal (up : Bool) (P : t.F.RunPlayer t.C t.C' α) (φ : α → List Bytes → Prop) : t.onRuns Q key g up P φ =
    mean (unif (t.F.Dg → t.F.Rounds)) fun υ => mean (unif (t.F.Dg → t.F.Sources × t.F.Values)) fun h =>
      mean (lawWith (ro ν) (P.serve (t.onFunc Q key up υ) ({}, first h)) (t.filledHash g)) fun r => ind (φ r.1.1 r.1.2.1.desk.book.signed) := by
  have e : t.onRuns Q key g up P φ = mean (unif (t.F.Dg → t.F.Sources × t.F.Values)) fun h =>
      mean (lawWith (Common.under (ro (Setting.Hash.law _)) (bothCode t.X)) (t.play Q key g (t.F.runPorts t.C t.C') up P φ) (first h, fun _ => none)) fun r => ind r.1 := by
    rw [onRuns, Env.law_true, func_answer]
    exact (mean_bind _ _ _).trans (congrArg _ (funext fun h => (mean_map _ _ _).trans (mean_pure _ _)))
  rw [e, mean_comm]
  refine congrArg _ (funext fun h => ?_)
  rw [play, mean_filled _ g _ _ ind (fun _ => rfl) (fun _ => rfl), mean_aside]
  refine ((mean_map _ _ fun r => ind r.1).symm.trans (congrArg (mean · _) (runs_abs t.X _ _ _ _ _))).trans ?_
  refine (mean_lawWith_serve (ro ν) (runsCode t.X) _ _ _ fun r => ind r.1.1).symm.trans ?_
  rw [serve_seq, serve_sample, bind_map_left, mean_lawWith_sample_seq]
  refine congrArg _ (funext fun υ => ?_)
  rw [serve_seq, serve_serve_pair, bind_map_left, mean_lawWith_seq]
  simp only [serve_pure, mean_lawWith_pure]
  rfl
theorem wire_normal (P : t.F.RunPlayer t.C t.C' α) (φ : α → List Bytes → Prop) : t.onWire Q key g (translate t.X P) φ =
    mean (lawWith (ro ν) (P.serve (Over.host (right Q t.X key)) firstRight) (t.filledHash g)) fun r => ind (φ r.1.1 r.1.2.2.1.book.signed) := by
  have e : t.onWire Q key g (translate t.X P) φ = fixed (V := fun _ => Out) g (do
      let r ← aside Table.law ((translate t.X P).serve (gameCode (C := t.C) (C' := t.C') Q key) ({}, {})); pure (φ r.1 r.2.1.book.signed)) True := by
    rw [onWire]
    congr 5
    funext x s; rcases x with x | x
    exacts [rfl, (congrFun₂ (move_exact ..) x s).symm]
  rw [e, fixed_lazy (fun _ => unif Out), ← mean_ind_true, MoulinCores.Blur.lazy_ro, mean_map, mean_lawWith_seq, mean_aside, mean_lawWith_serve,
    Frame.translate, mean_lawWith_map, mean_aside]
  let ψ (r : (α × t.F.Copy t.C t.C') × (Desk t.F.R × Vault t.p) × Common.Tab (ZV t.F t.C t.C')) : ℝ≥0∞ := ind (φ r.1.1 r.2.1.1.book.signed)
  refine Eq.trans (congrArg _ (funext fun r => ?_)) (((mean_map _ _ ψ).symm.trans (congrArg (mean · ψ) (wire_abs Q _ _ _ key _ _))).trans ?_)
  · simp only [ψ, mean_lawWith_pure]
  refine (mean_lawWith_serve (ro ν) (wireCode Q key) _ _ _ fun r => ψ (r.1.1, r.1.2, r.2)).symm.trans ?_
  rw [serve_serve_pair, mean_lawWith_map]
  congr 2
  congr 1; funext x s
  rcases x with z | x
  · simp only [serve_map, Frame.relay, serve_call, wireCode, Over.host, Functor.map_map]
  · rfl
end Team

end KeyMoves.OnEngine
