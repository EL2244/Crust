import NistP.Word.NormSound
/-! # Functions that only call another one -/
namespace NistP.Word
open Isa

def nodeAtoms (i k : Nat) : List Atom := (List.range k).map fun j => .n (i + j)

/-- Calls `g` on the `n` inputs and returns its `k` results. -/
def plainWrapper (n g k : Nat) : Fn := ⟨n, [.app g (nodeAtoms 0 n) k], nodeAtoms n k⟩

/-- The same with `k + 1` results, the last one cut to 32 bits. -/
def intWrapper (n g k : Nat) : Fn :=
  ⟨n, [.app g (nodeAtoms 0 n) (k + 1), .cat [⟨.n (n + k), 0, 32⟩]], nodeAtoms n k ++ [.n (n + k + 1)]⟩

theorem eval_inputs (F : Calls) (b : Fn) (x : List W) : b.eval F ((List.range b.nIn).map (x.getD · 0)) = b.eval F x := by
  have : (List.range b.nIn).map (((List.range b.nIn).map (x.getD · 0)).getD · 0) = (List.range b.nIn).map (x.getD · 0) := by
    apply List.map_congr_left
    intro i hi
    have hi : i < b.nIn := by simpa using hi
    simp [List.getD, hi]
  simp only [Fn.eval, Fn.nodes, this]

theorem wrapper_app {F : Calls} {w b : Fn} {g k : Nat} {rest} (hw : w.body = .app g (nodeAtoms 0 w.nIn) k :: rest)
    (wf : wfBody w.nIn w.body = true) (hb : ∀ x, F.fn g x = b.eval F x) (hn : b.nIn = w.nIn) (x : List W) :
    ∀ j, j < k → w.nodes F.fn x (w.nIn + j) = (b.eval F x).getD j 0 := by
  have s := w.nodes_sat F x wf
  rw [hw] at s
  intro j hj
  rw [s.1 j hj, hb, ← eval_inputs F b x, hn]
  congr 2
  simp only [nodeAtoms, List.map_map]
  apply List.map_congr_left
  intro i hi
  simpa [Atom.eval] using w.nodes_in F x i (by simpa using hi)

theorem wf_args (n : Nat) : (nodeAtoms 0 n).all (·.lt n) = true := by simp [nodeAtoms, Atom.lt]

theorem plainWrapper_eval {F : Calls} {b : Fn} {g : Nat} (hb : ∀ x, F.fn g x = b.eval F x) (x : List W) :
    (plainWrapper b.nIn g b.outs.length).eval F x = b.eval F x := by
  have h := wrapper_app (F := F) (w := plainWrapper b.nIn g b.outs.length) rfl
    (by simp [plainWrapper, wfBody, Stmt.atoms, wf_args]) hb rfl x
  apply List.ext_getElem (by simp [Fn.eval, plainWrapper, nodeAtoms])
  intro j h1 h2
  have hj : j < b.outs.length := by simpa [Fn.eval] using h2
  have := h j hj
  simpa [Fn.eval, plainWrapper, nodeAtoms, Atom.eval, List.getD, hj] using this

theorem intWrapper_eval {F : Calls} {b : Fn} {g k : Nat} (hb : ∀ x, F.fn g x = b.eval F x) (hk : b.outs.length = k + 1)
    (x : List W) (small : ((b.eval F x).getD k 0).toNat < 2 ^ 32) : (intWrapper b.nIn g k).eval F x = b.eval F x := by
  have wf : wfBody b.nIn (intWrapper b.nIn g k).body = true := by
    simp only [intWrapper, wfBody, Stmt.atoms, wf_args, Stmt.width]
    simp [Atom.lt]
  have h := wrapper_app (F := F) (w := intWrapper b.nIn g k) rfl wf hb rfl x
  have s := ((intWrapper b.nIn g k).nodes_sat F x wf).2.1
  have last : (intWrapper b.nIn g k).nodes F.fn x (b.nIn + k + 1) = (b.eval F x).getD k 0 := by
    have e : (intWrapper b.nIn g k).nodes F.fn x (b.nIn + k) = _ := h k (Nat.lt_succ_self k)
    refine Eq.trans s ?_
    simp only [catEval, catNat, Atom.eval, e, Nat.shiftRight_zero, Nat.mod_eq_of_lt small, Nat.mul_zero, Nat.add_zero,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
  apply List.ext_getElem (by simp [Fn.eval, intWrapper, nodeAtoms, hk])
  intro j h1 h2
  have hl : (b.eval F x).length = k + 1 := by simp [Fn.eval, hk]
  rw [show (b.eval F x)[j] = (b.eval F x).getD j 0 by simp [List.getD, h2]]
  by_cases hj : j < k
  · rw [← h j (by omega)]
    simp [Fn.eval, intWrapper, nodeAtoms, Atom.eval, hj]
  · obtain rfl : j = k := by omega
    rw [← last]
    simp [Fn.eval, intWrapper, nodeAtoms, Atom.eval]

end NistP.Word
