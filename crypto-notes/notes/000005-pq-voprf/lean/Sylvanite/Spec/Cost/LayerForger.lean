import Sylvanite.Spec.Cost.Layer
import Sylvanite.TCB.Traces.SeqReduce
/-! The forger built from a POPRF adversary: code/reduce/src/forger.rs as a layer. -/
open Aeneas Aeneas.Std sylvanite_core sylvanite_reduce

namespace Sylvanite.Cost
open Final Leak Scheme

/-- `forger::step` with the constants `cx`, for at most `u` keys. -/
noncomputable def forgerProgram (cx : params_ctx.Ctx) (u : U128) : Program where
  σ := forger.ForgerPhase
  init := .Fresh
  step O := @forger.step (Hasher.oracle O) cx u
  stepTr O := @Of.sylvanite_reduce.forger.step.tr (Hasher.oracle O) oracleTr cx u
  route := layer.not_coins
  routeTr := Of.sylvanite_reduce.layer.not_coins.tr
  seq := Seq.of.sylvanite_reduce.forger.step cx u

/-- A key number and a tag, then pairs. -/
def readForgery (ms : List (List Bytes)) : Forgery :=
  (unnum ((ms.headD []).getD 0 []), (ms.headD []).getD 1 [],
    ms.tail.map fun m => (m.getD 0 [], m.getD 1 []))

theorem not_coins_returns (s) : (Option.ofResult (layer.not_coins s)).isSome := by
  have : layer.not_coins s ⦃ _ => True ⦄ := by
    unfold layer.not_coins params.DIGEST_BYTES
    repeat' first | step | split | simp
  obtain ⟨_, e, -⟩ := WP.spec_imp_exists this
  simp [e, Option.ofResult]

/-- The forger. It drops the adversary's output and reads the forgery from the machine. -/
noncomputable def forgerLayer (cx : params_ctx.Ctx) (u : U128) (α : Type) :
    Layer Srv (Srv.Ans ℕ) Srv (Srv.Ans ℕ) Unit Unit α Forgery where
  P := forgerProgram cx u
  routes := not_coins_returns
  C := srvCodec false
  D := srvBelow
  start _ := []
  give _ := ()
  out _ := []
  result := readForgery

end Sylvanite.Cost
