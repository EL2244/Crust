import Moulin.Locked
/-! The seventh statement: unless a session has no good party, the first values of parts 1 and 2 in replies to last calls, if they open under the named
key, lie on polynomials of degree f. -/
namespace Threshold.Moulin
open Skel E2E MM Fields Classical

variable {σ : Type} (W : Num → Com)
/-- The number of whole encrypted shares of responses that the third byte of a call asks for. -/
def wholes (inp : Bytes) : Nat := ((List.range 6).filter (inp.getD 2 0).testBit).length
/-- If a reply to step 2 is long enough for j + 1 parts (all but the first after 64 bytes) and their encrypted responses (64 bytes or whole), and part j
opens to zeros under the given key, its first value is a point on a polynomial of degree f. -/
def Parts (l : List (Proc σ × Try × List (Bytes × Bytes) × Bytes)) (r : Run) (ns : Bytes) (p j : Nat) : Prop :=
  let a := lenP (1 + 10 * (3 * (holders r.2.2.2).length - 3 * (W r.2.1).f - 2))
  ∃ (fam : Place → FP) (x : FP), Fit ptP (W r.2.1).f (good W r) fam x ∧
    ∀ y ∈ l, y.1.In W y.1.who r ns → y.2.1.2.2.2.1 = j → y.2.1.2.2.2.2.length = 10 → y.2.1.2.1.nat.take 2 = [p, 2] → ∀ z ∈ y.2.2.1,
      (j + 1) * (a + 192) + 3840 * wholes y.2.1.2.1.nat ≤ z.1.length + 64 →
      let t := List.zipWith (· ^^^ ·) (z.1.drop (j * (a + 64) - 64)) y.2.2.2
      t.take 64 = .replicate 64 0 → y.1.who.2 ∈ holders r.2.2.2 ∧ ∃ u, (t.drop 64).take 9 = encP [fam (Fin.ofNat 256 y.1.who.2), u]
/-- As Aligned, with a term for answers of SHAKE256 that start alike. -/
def Parted (code : Entry → Lang.Proc) (red : (Num → Com) → Prog (Cmd XQ) Threshold.Ans (List Try) → (n k r g : Nat) → KemAdv) : Prop :=
  ∀ (W : Num → Com) (A : Prog (Cmd XQ) Threshold.Ans (List Try)) (q n k r g : Nat) (γ : Rat), (∀ d, (W d).Fit) → Spread γ →
    q ≤ 2 ^ 252 → n ≤ 2 ^ 59 → A.Budget Cmd.isXof q → A.Budget Cmd.isCall n → A.Budget Cmd.isMake k → A.Budget Cmd.isKeyRun r →
    A.Budget Cmd.isKeygen g → let all := q + 2 ^ 33 * (n + 129)
    (((A.via (step (codeMachine code) W) (start _)).bind fun s => (tries (codeMachine code) s.2 .phase (fun j x => [partPt j x 0, partPt j x 1]) (s.1.take 128)).map fun l =>
      decide (s.2.flag = true ∨ (∃ y ∈ l, y.2.2.1 = []) ∨
        ¬ s.2.NoGood W ∧ ((s.1.take 128).map (·.1)).Nodup ∧ ∃ r ns p, ¬ Parts W l r ns p 1 ∨ ¬ Parts W l r ns p 2)).run (lazy (MM.univ Y)) []).Pr (·.1) ≤
      21 / 20 * (advKem k r (red W A n k r g) + delta γ all (n + 128) (k * r) + (all : Rat) ^ 2 / 2 ^ 512) ∧
    Prog.Budget (fun | .ek _ => 0 | _ => 1) (red W A n k r g) (2 ^ 9 * n)
end Threshold.Moulin
