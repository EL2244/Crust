import Sylvanite.Spec.Sponge.Keccak
import Sylvanite.Spec.Sponge.Emul
import Sylvanite.Spec.Final.Play
import Sylvanite.Spec.Cost.Code
import Sylvanite.TCB.Traces.ReduceSponge
/-! Running time in the permutation model, and the simulator as the code of code/reduce/src/sponge.rs. -/
open Aeneas Aeneas.Std sylvanite_reduce

namespace Sylvanite.Cost
open Final Leak Impl Model

/-- The model `M` for adversaries that also announce their steps. -/
noncomputable def ticking {Q R} (M : Model Q R) : Model Q R :=
  { M with
    E := ℕ ⊕ M.E
    RE := SumR (fun _ => Unit) M.RE
    step
      | .inl (.inl _), s => .pure ((), s)
      | .inl (.inr e), s => M.step (.inl e) s
      | .inr q, s => M.step (.inr q) s
    cost := Sum.elim (fun _ => 0) M.cost }

/-- Drops the ticks. -/
noncomputable def dropTicks {Q R} (M : Model Q R) : Emul (ticking M) M where
  τ := Unit
  init := ()
  step
    | .inl _, u => pure ((), u)
    | .inr e, u => (·, u) <$> Comp.ask (Q := M.E ⊕ Q) (R := SumR M.RE R) (.inl e)

/-- The random-permutation model with ticks. -/
noncomputable abbrev timedP : Model Bytes fun _ => Block := ticking Shake.sponge.rpm

namespace Sim
open _root_.Sylvanite.Shake (State lanes)

abbrev Arr := Array U64 25#usize
def ofArr (a : Arr) : State := lanes.symm (stateV a)
def toArr (s : State) : Arr := arrayOf _ fun i => ⟨lanes s i⟩

noncomputable def tick (n : ℕ) : timed.Prog Unit :=
  Comp.ask (Q := ℕ ⊕ Bytes) (R := SumR (fun _ => Unit) fun _ => Block) (.inl n)

/-- The call `m`, which has the trace `t`. A call that does not return costs `2 ^ 256` steps, so that
no smaller bound on the time holds, and gives `d`. -/
noncomputable def exec {α} (m : Result α) (t : Trace) (d : α) : timed.Prog α :=
  (fun _ => (Option.ofResult m).getD d) <$> tick ((Option.ofResult m).elim (2 ^ 256) fun _ => t.length)

/-- `n` uniform words, at one step each. -/
noncomputable def draw : (n : ℕ) → timed.Prog (Fin n → Word)
  | 0 => pure Fin.elim0
  | n + 1 => do
    tick 1
    let w ← Comp.coin (PMF.uniformOfFintype Word)
    Fin.cons w <$> draw n

noncomputable def record (s : sponge.Sim) (x y : State) : timed.Prog sponge.Sim :=
  exec (sponge.record s (toArr x) (toArr y)) (Of.sylvanite_reduce.sponge.record.tr s (toArr x) (toArr y)) s

/-- One call. Passing a state costs 25 steps; a hash call costs one step per byte and 17 for the answer. -/
noncomputable def answer : PermQ State → sponge.Sim → timed.Prog (State × sponge.Sim)
  | .fwd x, s => do
    tick 50
    match ← exec (sponge.probe s (toArr x)) (Of.sylvanite_reduce.sponge.probe.tr s (toArr x)) .Loose with
    | .Known y => pure (ofArr y, s)
    | .Loose => do
      let y := lanes.symm (← draw 25)
      (y, ·) <$> record s x y
    | .Extend p m => do
      let a ← m.elim (draw 17) fun m => do tick (m.length + 17); hon (Comp.ask (bytesV m.val))
      let y : State := (a, ← draw 8)
      (y, ·) <$> exec (sponge.extend s (toArr x) (toArr y) p)
        (Of.sylvanite_reduce.sponge.extend.tr s (toArr x) (toArr y) p) s
  | .inv y, s => do
    tick 50
    match ← exec (sponge.back s (toArr y)) (Of.sylvanite_reduce.sponge.back.tr s (toArr y)) none with
    | some x => pure (ofArr x, s)
    | none => do
      let x := lanes.symm (← draw 25)
      (x, ·) <$> record s x y

/-- The simulator for paths of at most `l` blocks. It starts at the first call. Ticks are passed on. -/
noncomputable def emul (l : Usize) : Emul timedP timed where
  τ := Option sponge.Sim
  init := none
  step
    | .inl n, s => (·, s) <$> tick n
    | .inr q, s => do
      let s ← s.elim (exec (sponge.start l) (Of.sylvanite_reduce.sponge.start.tr l)
        ⟨.Empty, .Empty, .Empty, l⟩) pure
      Prod.map id some <$> answer q s

end Sim
end Sylvanite.Cost
