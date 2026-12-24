import MoulinBinary.Red
import Processor.TrFacts
import Processor.Finite
import Moulin.JStepLen
/-! Programs that show their lengths first, and one call of the machine against one call of such a program. -/
namespace Threshold.Moulin.On
open Skel Lang Processor

theorem trace_opened (O : Oracle) (p : Lang.Proc) (a b c d e f : Bytes) (h : p.head.fits 0 ([a, b, c, d, e, f].map (·.length)) = true) :
    trace O (opened p) [a, b, c, d, e, f] =
      [.leak [], .leak [a.length], .leak [], .leak [b.length], .leak [], .leak [c.length], .leak [], .leak [d.length],
        .leak [], .leak [e.length], .leak [], .leak [f.length]] ++ trace O p [a, b, c, d, e, f] := by
  have k : ∀ (j : Nat) (s : Lang.St) (rest : Stmt) (tr : Events), full O (.seq (.ite (.len j) .skip .skip) rest) s tr =
      full O rest s (tr ++ [.leak []] ++ [.leak [(s.arr j).size]]) := fun j s rest tr => by
    have e : exec (askO O) keepAll (.ite (.len j) .skip .skip) s = (do let _ ← Lang.shown keepAll s (.len j); pure s) := by
      simp only [exec, ite_self]
    unfold full
    rw [exec, e]; rfl
  rw [trace_of_fits O (opened p) _ h, trace_of_fits O p _ h]
  have z : ∀ (rest : Stmt) (s : Lang.St) (tr : Events), full O (.seq .skip rest) s tr = full O rest s tr := fun _ _ _ => rfl
  have r : ∀ (x y w : Stmt) (s : Lang.St) (tr : Events), full O (.seq (.seq x y) w) s tr = full O (.seq x (.seq y w)) s tr :=
    fun x y w s tr => by unfold full; simp only [exec, bind_assoc]
  simp only [opened, showLens, r, k, z]
  rw [full_append]; rfl
theorem marks_opened (O : Oracle) (p : Lang.Proc) (a b c d e f : Bytes) :
    marks O (opened p) [a, b, c, d, e, f] = marks O p [a, b, c, d, e, f] := by
  cases h : p.head.fits 0 ([a, b, c, d, e, f].map (·.length))
  · rw [marks, marks, trace_of_not_fits O p _ h, trace_of_not_fits O (opened p) _ h]
  · rw [marks, trace_opened O p a b c d e f h, noLeak_append]; rfl
theorem mem_opened {O : Oracle} {p : Lang.Proc} {a b c d e f : Bytes} {v : Ev Store} (hv : v.isLeak = false)
    (h : v ∈ trace O (opened p) [a, b, c, d, e, f]) : v ∈ trace O p [a, b, c, d, e, f] := by
  have : v ∈ marks O (opened p) [a, b, c, d, e, f] := List.mem_filter.2 ⟨h, by rw [hv]; rfl⟩
  rw [marks_opened] at this
  exact (List.mem_filter.1 this).1
theorem refines_opened {code : Entry → Lang.Proc} {room Rep} (h : Refines code room Rep) : Refines (fun e => opened (code e)) room Rep where
  make O coins hc := by have k := h.make O coins hc; rw [← marks_opened] at k; exact k
  start W g O o t d d' i e seed hedge ek ek' file x a b inp coins h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 := by
    have k := h.start W g O o t d d' i e seed hedge ek ek' file x a b inp coins h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    rw [← marks_opened] at k; exact k
  call W g O o t e he inp msg s h1 h2 := by have k := h.call W g O o t e he inp msg s h1 h2; rw [← marks_opened] at k; exact k
  hear W O o g t d i x inp h1 h2 h3 h4 := by have k := h.hear W O o g t d i x inp h1 h2 h3 h4; rw [← marks_opened] at k; exact k
  checked e := by
    obtain ⟨a, b, c⟩ := h.checked e
    exact ⟨by simpa [Lang.Proc.entryChecked, Lang.Proc.checked, opened, showLens, Stmt.ok, Expr.pub, Expr.ok, Expr.hi] using a,
      by simpa [opened, showLens, noPatch] using b, c⟩
  cost e := by simpa [Lang.Proc.cost, opened, showLens, Lang.cost] using h.cost e

variable {ε : Type} {B : Binary ε} {code : ε → Lang.Proc} {bare : ε → Prop} {tr : ε → Processor.Place → List Nat → Tr} {H : Caller ε}
/-- One call, if the program does not fault: the transducer of the entry gives the events of the machine. -/
theorem holds_call (h : InPlace B code bare tr) (hH : H.Ok B code) (O : Oracle) (e : ε) {s : Store} {c d x y : Bytes}
    (hs : ∀ v ∈ [s.1, s.2, c, d, x, y], v.length ≤ 2 ^ 32 ∧ ∀ z ∈ v, z < 256) (hb : bare e → s.1 = [] ∧ s.2 = [])
    (hn : Ev.fault ∉ trace O (opened (code e)) [s.1, s.2, c, d, x, y]) :
    ∃ l, Gives O (H.events B code e [s.1, s.2, c, d, x, y]) l ∧
      ((lengths (fun n => tr e (H.place e n) n) 6 []).feed (trace O (opened (code e)) [s.1, s.2, c, d, x, y])).1 = settle s l ∧
      noLeak (settle s l) = noLeak (trace O (opened (code e)) [s.1, s.2, c, d, x, y]) := by
  cases hf : (code e).head.fits 0 ([s.1, s.2, c, d, x, y].map (·.length))
  · exact absurd (by rw [trace_of_not_fits O (opened (code e)) _ hf]; exact List.mem_cons_self) hn
  · rw [trace_opened O _ _ _ _ _ _ _ hf] at hn ⊢
    obtain ⟨G, h⟩ := h
    obtain ⟨k1, k2⟩ := (h e _ _ _ _ O (hH e _ hs hf) fun z => by rw [(hb z).1, (hb z).2]; rfl).1 fun m => hn (List.mem_append_right _ m)
    have g := call_events_gives B code H O e [s.1, s.2, c, d, x, y]
    unfold Caller.call at g
    unfold Binary.kept at k1 k2
    generalize Processor.Call.events _ O _ = u at g k1 k2
    exact ⟨u, g, k2.symm, k1⟩

end Threshold.Moulin.On
