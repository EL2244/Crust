import Sylvanite.TCB.Traces.SeqReduce
import Sylvanite.Spec.Lemmas.Code.ReduceLayer
/-! From many keys to one: code/reduce/src/guess.rs as a layer. -/
open Aeneas Aeneas.Std sylvanite_core sylvanite_reduce

namespace Sylvanite.Cost
open Final Leak Scheme

/-- `guess::step` for the suite `id`, with key number `col` as the challenge. -/
@[reducible] noncomputable def guessProgram (id : U8) (col : U128) : Program where
  σ := guess.GuessPhase
  init := .Fresh
  step O := @guess.step (Hasher.oracle O) id col
  stepTr O := @Of.sylvanite_reduce.guess.step.tr (Hasher.oracle O) oracleTr id col
  route := layer.not_coins
  routeTr := Of.sylvanite_reduce.layer.not_coins.tr
  seq := Seq.of.sylvanite_reduce.guess.step id col

/-- The machine is given the challenge key. The forgery passes through it without its key number. -/
@[reducible] noncomputable def guessLayer (id : U8) (col : U128) : Layer Srv (Srv.Ans ℕ) One (fun q => q.srv.Ans ℕ)
    Unit (List ℕ × Option (Bytes × Bytes)) Forgery (Bytes × List (Bytes × Bytes)) where
  P := guessProgram id col
  routes s := by
    obtain ⟨r, e, -⟩ := WP.spec_imp_exists (Impl.Layer.not_coins_spec s)
    exact (congrArg (Option.ofResult · |>.isSome) e).trans (by simp [Option.ofResult])
  C := srvCodec true
  D := oneBelow
  start k := clip (Reply.of (.key none) k).enc
  give _ := ()
  out f := (11#u8, [f.2.1]) :: f.2.2.map fun io => (12#u8, [io.1, io.2])
  result l := ((l.headD []).headD [], l.tail.map fun m => (m.getD 0 [], m.getD 1 []))

end Sylvanite.Cost
