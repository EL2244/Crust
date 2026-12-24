import Processor.JoinTr
import Lang.Cost
import Runs.Program
import Runs.Carry
/-! Programs that show their lengths first, and one call of the machine against one call of such a program. -/
namespace MlDsa.Processor
open Skel Lang

theorem trace_opened (O : Oracle) (p : Proc) (a b c d : Bytes) (h : p.head.fits 0 ([a, b, c, d].map (·.length)) = true) :
    trace O (opened p) [a, b, c, d] =
      [.leak [], .leak [a.length], .leak [], .leak [b.length], .leak [], .leak [c.length], .leak [], .leak [d.length]] ++ trace O p [a, b, c, d] := by
  have k : ∀ (j : Nat) (s : Lang.St) (rest : Stmt) (tr : Events), full O (.seq (.ite (.len j) .skip .skip) rest) s tr =
      full O rest s (tr ++ [.leak []] ++ [.leak [(s.arr j).size]]) := fun j s rest tr => by
    have e : exec (askO O) keepAll (.ite (.len j) .skip .skip) s = (do let _ ← shown keepAll s (.len j); pure s) := by
      simp only [exec, ite_self]
    unfold full
    rw [exec, e]; rfl
  rw [trace_of_fits O (opened p) _ h, trace_of_fits O p _ h]
  have z : ∀ (rest : Stmt) (s : Lang.St) (tr : Events), full O (.seq .skip rest) s tr = full O rest s tr := fun _ _ _ => rfl
  have r : ∀ (x y w : Stmt) (s : Lang.St) (tr : Events), full O (.seq (.seq x y) w) s tr = full O (.seq x (.seq y w)) s tr :=
    fun x y w s tr => by unfold full; simp only [exec, bind_assoc]
  simp only [opened, showLens, r, k, z]
  rw [full_append]; rfl
theorem marks_opened (O : Oracle) (p : Proc) (a b c d : Bytes) :
    marks O (opened p) [a, b, c, d] = marks O p [a, b, c, d] := by
  cases h : p.head.fits 0 ([a, b, c, d].map (·.length))
  · rw [marks, marks, trace_of_not_fits O p _ h, trace_of_not_fits O (opened p) _ h]
  · rw [marks, trace_opened O p a b c d h, noLeak_append]; rfl
theorem checked_opened {p : Proc} (h : p.entryChecked = true) : (opened p).entryChecked = true := by
  simpa [Proc.entryChecked, Proc.checked, opened, showLens, Stmt.ok, Expr.pub, Expr.ok, Expr.hi] using h
theorem cost_opened (p : Proc) : (opened p).cost = p.cost := by
  simp [Proc.cost, opened, showLens, Lang.cost]


/-- Bytes, at most 2^32 of them. -/
def Small (b : Bytes) : Prop := b.length ≤ 2 ^ 32 ∧ IsBytes b
variable {ε : Type} {B : Binary ε} {code : ε → Proc} {tr : Trs ε} {H : Shell ε}
/-- One call, if the program does not fault: its first event is leakage, and the transducer of the entry follows it. -/
theorem Ends.Implements.call (h : Ends.Implements B code tr) (hH : H.Ok B code) (O : Oracle) (e : ε) {a b c d : Bytes}
    (hs : ∀ v ∈ [a, b, c, d], Small v) (hn : Ev.fault ∉ trace O (opened (code e)) [a, b, c, d]) :
    ∃ u t, (H.call B code e [a, b, c, d]).Runs O (H.start e [a, b, c, d]) u ∧
      trace O (opened (code e)) [a, b, c, d] = .leak [] :: t ∧ Tracks (first tr H e) (.leak [] :: t) u := by
  cases hf : (code e).head.fits 0 ([a, b, c, d].map (·.length))
  · exact absurd (by rw [trace_of_not_fits O (opened (code e)) _ hf]; exact List.mem_cons_self) hn
  · rw [trace_opened O _ _ _ _ _ hf] at hn ⊢
    obtain ⟨u, r, k1, k2⟩ := h e _ _ _ _ O (hH e _ hs hf) fun m => hn (List.mem_append_right _ m)
    exact ⟨u, _, r, rfl, k2.symm, k1⟩

end MlDsa.Processor
