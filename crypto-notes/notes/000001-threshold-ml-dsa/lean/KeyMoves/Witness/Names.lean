import KeyMoves.Witness.Code

/-! # A small instance: the name of a word -/
namespace KeyMoves.Witness
open Function

/-- The parts of a word as one number, and the number of its kind. -/
def parts : Word T₀ → ℕ × ℕ
  | .none => (0, 0)
  | .half v nc i j ct => (code (v, ct, nc, i, j), 1)
  | .tagKey v nc i j ct => (code (v, ct, nc, i, j), 2)
  | .leaf v nc x => (code (x, v, nc), 3)
  | .dispute v nc x => (code (x, v, nc), 4)
  | .heard v l => (code (v, l), 5)
  | .rid t h => (code (h, t), 6)
  | .pair i j r ct => (code (r, ct, i, j), 7)
  | .tag s i j th ct x => (code (th, x, ct, s, i, j), 8)
  | .setup r j l => (code (r, j, l), 9)
  | .last r j l => (code (r, j, l), 10)
  | .top r X => (code (r, X), 11)
  | .down r X => (code (r, X), 12)
  | .send r g x => (code (r, g, x), 13)
  | .entry r j l m p => (code (m, p, r, j, l), 14)
  | .su r l => (code (l, r), 15)
  | .claim K s t b => (code (b, K, s, t), 16)
  | .coef a b => (code (a, b), 17)
  | .low a => (code a, 18)
  | .coin a => (code a, 19)
  | .deal r i j h => (code (r, i, j, h), 20)
  | .coinPad r i j => (code (r, i, j), 21)
  | .salt r K u => (code (r, K, u), 22)
  | .seeds th x => (code (th, x), 23)
  | .seals th x => (code (x, th), 24)
  | .coins th x => (code (th, x), 25)
  | .combs th x r => (code (th, x, r), 26)
  | .sheet s => (code s, 27)
  | .cellPad q h R ct => (code (q, R, ct, h), 28)
  | .saltPad q h R ct => (code (q, R, ct, h), 29)
  | .answer q t a => (code (a, q, t), 30)
  | .first g su => (code (su, g), 31)
  | .genesis G => (code G, 32)
  | .bare g K R su s r => (code (R, su, g, K, s, r), 33)
  | .rest x => (code x, 34)
  | .order o => (code o, 35)
  | .chain n e => (code (n, e), 36)
  | .weights g => (code g, 37)
  | .padded g => (code g, 38)
  | .seed su U u => (code (u, su, U), 39)
  | .link su j l u => (code (u, su, j, l), 40)
/-- The name of a word. -/
abbrev name (w : Word T₀) : ℕ := Nat.add (Nat.shiftLeft (parts w).1 6) (parts w).2
theorem name_inj : Injective name := fun a b h => by
  have small (w : Word T₀) : (parts w).2 < 2 ^ 6 := by cases w <;> simp [parts]
  have h : parts a = parts b := Prod.ext_iff.2 (glue_inj (small a) (small b) (by simpa [name, Nat.shiftLeft_eq] using h))
  cases a <;> cases b <;> first | rfl | (have e := congrArg Prod.snd h; cases e; done) | simp_all [parts]

end KeyMoves.Witness
