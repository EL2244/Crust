import Common.Hops.Statement.Boxes
import ShortLived.Statement.Veiled
/-! # A box of commitments, one for each label, whose digests are not met before they open -/
noncomputable section
namespace HelpedWhiteout
open Common Common.Hop Classical Function

namespace Sealed
variable {St Sd D W P : Type}
/-- `ask` calls the oracle, and `look` is the same call as a message. Each label commits once and is shown once. -/
inductive Call (St Sd W P : Type) | ask (x : St) (n : Sd) | look (x : St) (n : Sd) | commit (x : St) (p : PMF W) (f : W → P) | «show» (x : St)
abbrev Call.Reply (D : Type) : Call St Sd W P → Type
  | ask .. => D × P | look .. => D × P | commit .. => Option (D × P) | .show _ => Option (Sd × W)
def Call.isAsk : Call St Sd W P → Bool | ask .. => true | _ => false
def Call.isLook : Call St Sd W P → Bool | look .. => true | _ => false
def Call.isCommit : Call St Sd W P → Bool | commit .. => true | _ => false
/-- The used labels; the commitments that are not shown; the digest and pad of those that are; the digests that looks found; the written
cells; and whether the game is lost. -/
structure Late (St Sd D W P : Type) where
  (used : List St) (made : St → Option (D × P × PMF W × (W → P))) (known : St → Option (D × P)) (seen : List (St × D))
  (cells : St × Sd → Option (D × P)) (lost : Prop)
/-- A look that finds `v` at the label `x` loses on the digest of a commitment that is not shown, or on that of a shown one with another pad. -/
def Late.looked (s : Late St Sd D W P) (x : St) (v : D × P) : Late St Sd D W P := { s with
  seen := (x, v.1) :: s.seen, lost := s.lost ∨ (∃ e ∈ s.made x, e.1 = v.1) ∨ ∃ e ∈ s.known x, e.1 = v.1 ∧ e.2 ≠ v.2 }
variable [Fintype Sd] [Nonempty Sd] [Fintype D] [Nonempty D] [Fintype P] [AddCommGroup P]
abbrev Cell (D P : Type) : St × Sd ⊕ St × D → Type | .inl _ => D | .inr _ => P
def Cell.law : (z : St × Sd ⊕ St × D) → PMF (Cell D P z) | .inl _ => unif D | .inr _ => unif P
def Late.read (s : Late St Sd D W P) (x : St) (n : Sd) : Prog (St × Sd ⊕ St × D) (Cell D P) (D × P) :=
  (s.cells (x, n)).elim (do let d : D ← call (Sum.inl (x, n)); pure (d, ← call (Sum.inr (x, d)))) pure
def lateHost : (c : Call St Sd W P) → Late St Sd D W P → Prog (St × Sd ⊕ St × D) (Cell D P) (c.Reply D × Late St Sd D W P)
  | .ask x n, s => (·, s) <$> s.read x n
  | .look x n, s => (fun v => (v, s.looked x v)) <$> s.read x n
  | .commit x p f, s => if x ∈ s.used then pure (none, s) else (fun v : D × P => (some v,
      { s with used := x :: s.used, made := update s.made x (some (v.1, v.2, p, f)), lost := s.lost ∨ (x, v.1) ∈ s.seen })) <$> sample (unif _)
  | .show x, s => (s.made x).elim (pure (none, s)) fun e => do
      let w ← sample e.2.2.1; let n ← sample (unif Sd); let v := (e.1, e.2.1 - e.2.2.2 w)
      pure (some (n, w), { s with made := update s.made x none, known := update s.known x (some v), cells := update s.cells (x, n) (some v) })
def earlyHost : (c : Call St Sd W P) → List St × (St → Option (Sd × W)) →
    Prog (St × Sd) (fun _ => D × P) (c.Reply D × List St × (St → Option (Sd × W)))
  | .ask x n, s => (·, s) <$> call (x, n)
  | .look x n, s => (·, s) <$> call (x, n)
  | .commit x p f, s => if x ∈ s.1 then pure (none, s) else do
      let w ← sample p; let n ← sample (unif Sd); let v ← call (x, n)
      pure (some (v.1, f w + v.2), x :: s.1, update s.2 x (some (n, w)))
  | .show x, s => pure (s.2 x, s.1, update s.2 x none)
variable (St Sd D W P)
def early : Game Unit (Call.Reply (St := St) (Sd := Sd) (W := W) (P := P) D) Bool :=
  box (fun _ => unif _) ([], fun _ => none) earlyHost fun _ => True
def late : Game Unit (Call.Reply (St := St) (Sd := Sd) (W := W) (P := P) D) Bool :=
  box Cell.law ⟨[], fun _ => none, fun _ => none, [], fun _ => none, False⟩ lateHost fun s => ¬ s.lost
end Sealed
/-- The bound of `ShortLived.Veiled.Veiling` for `n` commitments and `l` looks, and the chance that the table's pad of a new digest is the
commitment's own. -/
def Sealing : Prop := ∀ (St Sd D W P : Type) [Fintype Sd] [Nonempty Sd] [Fintype D] [Nonempty D] [Fintype P] [AddCommGroup P]
  [Countable W] (M n l k : ℕ) (B : Caller (Sealed.Call.Reply (St := St) (Sd := Sd) (W := W) (P := P) D)) (v : Gains),
  0 < M → M ≤ Fintype.card D → Law.Calls Sealed.Call.isCommit (B ()) n → Law.Calls Sealed.Call.isLook (B ()) l →
  2 * (2 * l + n + 2) ≤ k → v.Bounds Sealed.Call.isAsk B → let μ : ℝ := n / Fintype.card Sd
  let root := √((Sealed.late St Sd D W P).chance B + v.hideE 1 k μ + v.factor 1 k M + k * n / M + n / Fintype.card P) + v.hideX 1 k μ
  (Sealed.early St Sd D W P).chance B ≤ v.collide 1 k (1 / M) + n ^ 2 / (2 * Fintype.card Sd) + root ^ 2 ∧ 0 ≤ root
end HelpedWhiteout
