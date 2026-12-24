import NistP.Kernel.For.Small
/-! # Steps of a flow with many results: they are looked up in a tree -/
namespace NistP.Kernel.Small
open Isa.Kernel
open NistP.Small Isa Isa.Sym NistP.SmallBase.Trace

def results (s : FlowSt) : Trie Node := Trie.ofList ((s.1.headD default).1.outs.drop 1)

def flowStepAt (A : Atoms) (le : Nat → Nat → Bool) (tag : Nat → Nat → Nat) (carry : List Small.Arg) (means : Nat → List Lane) (t : Trie Node) : FlowSt → Option FlowSt
  | ([], _) => none
  | (a :: r, j, gs, needs, out) =>
    (Net.through A.look A.back le means (tag j) gs needs a.1).bind fun s =>
      (each (s.arg le (tag j) fun i => (t.get i).getD (.c 0)) a.2).bind fun vs => (each (asData A.look) vs).bind fun ds =>
        some (r, j + 1, carry.filterMap fun c => (s.arg le (tag j) (fun i => (t.get i).getD (.c 0)) c).bind (carried c), s.needs, out ++ ds)

@[kernel_rule] theorem flowStep_rule {A le tag carry means s t r} (h : results s = t) (k : flowStepAt A le tag carry means t s = r) : flowStep A le tag carry means s = r := by
  subst h k
  obtain ⟨_ | ⟨a, r⟩, j, gs, needs, out⟩ := s
  · rfl
  · simp only [flowStep, flowStepAt, results, List.headD_cons, Trie.get_ofList, ← List.getD_eq_getElem?_getD]; rfl

/-- A flow takes the kernel ten times as long as its effort says: a plan cuts it finer. -/
initialize handlers.modify (·.insert ``flowCheck fun prove g _ => do
  let some (whole, leave) := (← planning.get).filter (·.1 > 1000000) | return false
  planning.set (some (1000000, fun t c => leave t (10 * c)))
  try prove g finally planning.set (some (whole, leave))
  return true)

end NistP.Kernel.Small
