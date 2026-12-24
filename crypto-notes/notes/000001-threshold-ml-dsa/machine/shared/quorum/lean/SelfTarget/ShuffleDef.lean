import Model.Skel.First
import Model.Types
/-! An explicit map of keys into slots, from uniform tables and one table of sizes, with its inverse. -/
namespace Threshold.Target
open Skel Classical
open E2E (unifT)
open MM (FinT univ card)

/-- A round of swap-or-not on the numbers modulo n: a key K, and a bit for each pair x, K - x. -/
abbrev Round (n : Nat) := Fin n × (Fin n → Bool)
def swapOr {n : Nat} (x : Fin n) (ρ : Round n) : Fin n := if ρ.2 (if x ≤ ρ.1 - x then ρ.1 - x else x) then ρ.1 - x else x
/-- The rounds in turn. The reversed list gives the inverse. -/
def shuffle {n : Nat} (l : List (Round n)) (x : Fin n) : Fin n := l.foldl swapOr x
/-- Apply π until a live point comes, at most w + 1 times. -/
def walk {V : Type} (live : V → Bool) (π : V → V) : Nat → V → V
  | 0, x => π x
  | w + 1, x => if live (π x) then π x else walk live π w (π x)
/-- The number of successes in L trials, each with chance a / L. -/
def binomial (L a : Nat) : Dist Nat := (iid ((Dist.unif (List.range L)).map fun x => decide (x < a)) L).map (·.count true)
/-- A size from P bits u: lo, and one more for each of the thresholds τ 1, ..., τ n that is at most u. -/
def fromTable (τ : Nat → Nat) (lo n P : Nat) : Dist Nat :=
  (Dist.unif (List.range (2 ^ P))).map fun u => lo + (List.range n).countP fun i => τ (i + 1) ≤ u
/-- The steps of the thresholds are at least the chances of d, times 2^P, less 2. -/
structure Steps (d : Dist Nat) (τ : Nat → Nat) (lo n P : Nat) : Prop where
  zero : τ 0 = 0
  mono : ∀ i, τ i ≤ τ (i + 1)
  top : τ n ≤ 2 ^ P
  step : ∀ i < n, 2 ^ P * d.Pr (· == lo + i) + τ i ≤ τ (i + 1) + 2

variable {T C : Type} [FinT T] [FinT C] [Nonempty C] {r : Nat} [NeZero r]
instance : NeZero (card C * r) := ⟨Nat.mul_ne_zero (Nat.ne_of_gt MM.card_pos) (NeZero.ne r)⟩
/-- Places are numbers: place p is the slot with the challenge number p modulo |C| in row p / |C|. Key number i starts at place i. -/
noncomputable def slotOf (p : Fin (card C * r)) : C × Fin r :=
  ((univ C).getD (p % card C) Classical.ofNonempty, ⟨p / card C, Nat.div_lt_of_lt_mul p.isLt⟩)
noncomputable def place (v : C × Fin r) : Fin (card C * r) := .ofNat _ ((univ C).idxOf v.1 + card C * v.2)
/-- The first size c slots of the challenge c are live. -/
noncomputable def live (size : C → Nat) (p : Fin (card C * r)) : Bool := (slotOf p).2 < size (slotOf p).1
noncomputable def forth (w : Nat) (l : List (Round (card C * r))) (size : C → Nat) (k : T) : C × Fin r :=
  slotOf (walk (live size) (shuffle l) w (.ofNat _ ((univ T).idxOf k)))
noncomputable def back (w : Nat) (l : List (Round (card C * r))) (size : C → Nat) (v : C × Fin r) : Option T :=
  if v.2 < size v.1 then (univ T)[(walk (live size) (shuffle l.reverse) w (place v)).val]? else none
noncomputable def sizes (C : Type) [FinT C] (L a : Nat) : Dist (C → Nat) := prodF (fun _ => binomial L a) (fun _ => 0) (univ C)
/-- R rounds, w + 1 steps, and independent sizes with the law d. -/
noncomputable def drawn (R w : Nat) (d : Dist Nat) : Dist ((T → C × Fin r) × (C × Fin r → Option T)) :=
  (iid (unifT (Round (card C * r))) R).bind fun l =>
    (prodF (fun _ => d) (fun _ => 0) (univ C)).map fun size => (forth w l size, back w l size)
noncomputable def explicit (R w L a : Nat) : Dist ((T → C × Fin r) × (C × Fin r → Option T)) := drawn R w (binomial L a)
/-- Cells: a slot of the cell (c, i) is a slot of the challenge c. -/
def regroup {T A I J : Type} (m : (T → (A × I) × J) × ((A × I) × J → Option T)) : (T → A × I × J) × (A × I × J → Option T) :=
  (fun k => ((m.1 k).1.1, (m.1 k).1.2, (m.1 k).2), fun v => m.2 ((v.1, v.2.1), v.2.2))
end Threshold.Target
