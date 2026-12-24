import Coordinator.Stmt
import Lang.Eval
/-! Some names must come: for false lengths, and for values of messages 2 and 3 off their lists. -/
namespace Threshold.Moulin.Out
open E2E Fields Terms Classical
noncomputable section

/-- Position, call and answer. -/
abbrev Log := List (Nat × Bytes × Bytes)
/-- An answer (some k, a) is noted with the last call for k that has none yet. A wave (none, hint) before the end takes all notes into the second list. -/
def noted (R : Coordinator) (w : Nat) (x : Stage Unit × Log × Log) (m : Option Nat × Octets) : Orc (Stage Unit × Log × Log) :=
  (move R (fun _ _ _ => .ret ([], (), false)) w (fun _ => False) x.1 (m.1.elim (.next m.2) (.hand · m.2))).map fun r => match m.1 with
    | some k => ({ r.2 with queue := upd r.2.queue k [] }, (x.1.queue k).getLast?.toList.map (k, ·, m.2.nat) ++ x.2.1, x.2.2)
    | none => (r.2, x.2.1, if x.1.told.getD 2 0 = 0 then x.2.1 else x.2.2)
/-- The lengths of the answers to the call a, for g + 1 holders, degree f and n nonces. -/
def Sized (g f n : Nat) (a : Bytes) (l : Nat) : Prop := let p := lenP (11 + 30 * (g - f)); match a with
  | 7 :: _ => l = 96 * g + 109 | 8 :: _ :: 0 :: _ => l = 16 ∨ l = 80 | 8 :: _ :: 1 :: _ => l = 9 * n + 32 * g | 8 :: _ :: 3 :: _ => l = 32 * g
  | 8 :: _ :: 2 :: lk :: _ => l = p + (64 + p) * (n - 1) + ((List.range (2 * n)).map fun u => if lk.testBit u then 3904 else 64).sum
  | 11 :: _ :: _ :: 1 :: _ => l = 3904 | _ => True
/-- For each oracle and all inputs, answers and waves: each report but [] and [0, 0, 1] is whole, names each sender of a false length,
and counts an empty answer to the request as late or named. If it has the gate, the messages 2 and the first values of the messages 3 of the holders
that it does not name lie on polynomials of degree f. -/
def Marks (R : Coordinator) : Prop := ∀ O (c : Docket) (l : List (Option Nat × Octets)),
  let w := min c.S.length 128; let n := (nonces c.I).length; let f := c.seen.nat.getD 1961 0 - 192
  ∃ x, Gives O ((Stage.run ⟨(.replicate (2 ^ 20) 0, .replicate (2 ^ 25) 0), (), fun k => if k < w then [7 :: c.req.nat] else [], [], false, [], 0, 0⟩
    R.open c.req.nat c.M.nat c.seen.nat (encQ (tab 3840 c.yp))).bind fun r => l.foldlM (noted R w) (r.2, [], [])) x ∧ (x.1.told ∉ [[], [0, 0, 1]] →
  516 ≤ x.1.told.length ∧ ∃ F : Nat → FP → FP, (∀ t, MM.IsPoly (f + 1) (F t)) ∧ ∀ y ∈ x.2.2, ¬ x.1.Names y.1 → let z : FP := MM.nat ((c.who y.1).2 + 1)
    if y.2.2 = [] then y.2.1.head? = some 7 → x.1.Late y.1 else Sized (w - 1) f n y.2.1 y.2.2.length ∧ (x.1.told.headD 0 ≤ 6 → y.2.1.head? = some 8 →
      (y.2.1[2]? = some 1 → y.2.2.take (9 * n) = encP (tab (2 * n) (F · z))) ∧ (y.2.1[2]? = some 2 → ∃ v, y.2.2.take 9 = encP [F 6 z, v])))
end
end Threshold.Moulin.Out
