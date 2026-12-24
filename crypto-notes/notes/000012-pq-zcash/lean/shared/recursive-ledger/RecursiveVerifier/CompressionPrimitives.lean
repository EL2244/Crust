import RecursiveVerifier.PlainHashLayer
import RecursiveGate.WholeMessages
/-! The hash primitives as calls of the compression function. -/
namespace RecursiveVerifier.NodeText.WideChildren
open CompiledCircuits TowerField Leaf List
/-- o owns the calls; tw = tweak word of BLAKE3's key-derivation mode; a root message is held as its chaining values -/
@[reducible] def hpC (o : Nat) (tw : Tm) : RecursiveGate.Hp where
  Hd := Hd
  Tp := List (D Tm)
  h0 := (q4 [] 0, q4 [] 0, q4 [] 0, 0, 0)
  t0 := []
  keys ky := do let t ← startP o tw ky; pure (kx t.km, kx t.key)
  kh := khS o
  xo h j hi := call o (c64 j) h.2.2.2.1 h.2.2.2.2 hi h.1 h.2.1 h.2.2.1
  lf := khP o
  nd := node o (cs 0) 27
  tp k j t s u b := do let y ← node o (c64 (j / 16)) (lfk j (8 * t)).2 (if j % 16 = 0 then k else s.getD (j - 1) k) u b; pure (s ++ [y])
  te k t s := parP o k (fun a => s.getD (min (16 * a + 15) (t - 1)) k) 4 0 ((t + 15) / 16) true
end RecursiveVerifier.NodeText.WideChildren
