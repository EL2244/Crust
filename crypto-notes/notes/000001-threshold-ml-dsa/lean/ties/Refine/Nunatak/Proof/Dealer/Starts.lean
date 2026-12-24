import Refine.Nunatak.Proof.Dealer.Chain
import Refine.Nunatak.Statement.Check
/-! # The dealer's run of its own proof, before its first level -/
noncomputable section
namespace Refine.Nunatak.Engine
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Engine _root_.Nunatak.Protocol Classical
open _root_.Nunatak.Adder (Bit bit Slot Local carryAt)

theorem vec_deref {α : Type} (v : alloc.vec.Vec α) : v.deref.val = v.val := by simp [alloc.vec.Vec.deref]
theorem place_gf (f : ℕ → Fin 256) (p : ℕ) : Check.place Check.gfReading f 0 p = 32 * p := by
  induction p with
  | zero => rfl
  | succ p ih => show Check.place Check.gfReading f 0 p + 32 = _; rw [ih]; omega
theorem drawn_gf (f : ℕ → Fin 256) (p : ℕ) : Check.drawn Check.gfReading f 0 p = elemAt f (32 * p) := by
  rw [← place_gf f p]; rfl
theorem held_weights {w : Weights gfField} {n : ℕ} {l : List nunatak.field.Gf256} (h : Weighs w n l) (hn : n ≤ 2 ^ 24) :
    Check.Held Check.gfReading l n (weightsFrom w) := by
  refine ⟨h.1, fun _ _ => trivial, fun j hj => ?_⟩
  have e := List.getElem?_eq_getElem (h.1 ▸ hj : j < l.length)
  have lt : j < relCap := hj.trans_le hn
  show (l[j]?).elim 0 gf = weightsFrom w j
  rw [e]
  exact (h.2 ⟨j, lt⟩ _ e).trans (Eq.symm (dif_pos lt : weightsFrom w j = w ⟨j, lt⟩))
variable [nunatak.Ext] {rq : Request} {s : Sid} {A : Mat} {seedA seedB : Seeds}
abbrev gfInst := nunatak.field.Gf256.Insts.NunatakFieldFieldU8
/-- The dealer's run of its own proof before its first level, on the tables u and v of the model. -/
structure Starts (run : nunatak.engine.DealerRun) (g₀ : B64) : Prop where
  prover : ∃ u v : List U8, (∀ C, Check.ProverAt run.prover (dealerTable A rq s seedA seedB 0).1 u v C 0 (R := Check.gfReading)) ∧
    Check.tab Check.gfReading u = (dealerTable A rq s seedA seedB 0).2.1 ∧
    Check.tab Check.gfReading v = (dealerTable A rq s seedA seedB 1).2.1
  first : ∃ f, Mldsa.Gives run.with_v1 f 0 ∧ Draws (seedA s).proofDealer f
  second : ∃ f, Mldsa.Gives run.with_v2 f 0 ∧ Draws (seedB s).proofDealer f
  levels : run.levels.val = []
  chain : Chained run.chain (seedB s).salt s [g₀]

end Refine.Nunatak.Engine
