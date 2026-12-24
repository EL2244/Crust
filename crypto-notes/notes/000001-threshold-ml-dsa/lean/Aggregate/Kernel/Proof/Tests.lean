import Aggregate.Kernel.Proof.Bytes
import Aggregate.Kernel.Proof.Join
import Aggregate.Kernel.Proof.Run
/-! # The three tests, from tests that the kernel can run

This folder serves the built two-layer forms and the tree. `run/aggregate-kernel.sh` writes modules into a temporary folder that hold the bytes of the lists, packed data and runs of the circuits cut into pieces. For the module form it
proves `Passed` in them by the lemmas that `passed_of_tests` joins. Dump and Lists transfer it to the files as od prints them; run/kernel/Show.lean states the result. The record of a pass is run/aggregate-kernel.last. RingJoin with
ShowRing.lean, AnyJoin with ShowAny.lean and TreeJoin with ShowTree.lean do the same for the other forms. A reader needs the premises, the folder Statement and the form's Show file; the definitions of this folder can be skipped.
`Passed` says that the recording stands in each list. It does not say that a list holds nothing else, which a compiled test shows. That the lists are those of the code, and that a system's key is the digest of its list, is outside Lean. -/
open Aggregate.Iop.Mod.Fidelity

namespace Aggregate.Iop.Fidelity.Kernel

/-- The tests for the system `b`: the data are well formed, the fast run on them ends with no flag and no open form and
gives short inputs, and the chunks of the file pass their tests against the same data. -/
structure Checked (S : StackData) (D : Dat) (src : Src) (b : ℕ) : Prop where
  ok : D.ok = true
  layout : Mod.Fidelity.Tie.lays.lookup b = some D.ly
  run : ∃ x a nP nG nL w u n A sd M, Mod.Fidelity.All.circuitOf b = some x ∧
    Ev (@Fast.Mod.All.whole Q iA iM (D.chkK nmul).ck fops flimb x) (stt [] 0 0 0 0 0 0) a (stt [] nP nG nL w u n) ∧
    (Built.shortLog a.2 && Nat.ble a.1.length 4) = true ∧ (∀ i < 4, okAt a.1 i = true) ∧
    Tested src A sd D.ly x.c.n M ∧ (sd 0).D = D ∧ ([8, 9, 10, 11, 12, 13].map fun k => (sd k).D) = S.codes x.c.n

/-- If all tests pass, the three tests pass on the files that the chunks spell, at the data's placement. -/
theorem passed_of_tests {S : StackData} {D : ℕ → Dat} {src : ℕ → Src} (hS : S.Tested)
    (h : ∀ b ∈ End.bytes, Checked S (D b) (src b) b) :
    End.Passed (fun b => (src b).bytes) fun b => (D b).cert := passed_of hS fun b hb => by
  obtain ⟨ok, hl, x, a, _, _, _, _, _, _, A, sd, M, hx, e, f, o, t, d, s⟩ := h b hb
  obtain ⟨L, r, g, k⟩ := read_agrees (src b) A sd x.c.n M (d ▸ t)
  rw [d] at g k; rw [s] at k
  exact ⟨tied_of_run ok hl (run_end hx e), small_of_run hx e f (o 0 (by omega)) (o 1 (by omega)) (o 2 (by omega))
    (o 3 (by omega)), x, L, hx, hl, r, g, k⟩

end Aggregate.Iop.Fidelity.Kernel
