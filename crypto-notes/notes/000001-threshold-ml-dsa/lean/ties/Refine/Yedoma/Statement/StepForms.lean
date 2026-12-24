import Refine.Yedoma.Statement.BatchForms
/-! # What the steps of a preparer give to which wire

The claims hold for every engine. A value is read on the run as it stands at that turn, and lists are read as values. -/
noncomputable section
namespace Refine.Yedoma
open Aeneas Aeneas.Std Rust yedoma Classical
open Refine.SeedEngine (phi pointQ)
open _root_.ExactSeeds (Fp)
open Common (q Fq)
open Points Play Deal
open Pieces (number opened)
open Sign (vector)

/-- The items of a list act in turn on a state, each as P says. -/
inductive Turns {α σ : Type} (P : α → σ → σ → Prop) : List α → σ → σ → Prop
  | nil s : Turns P [] s s
  | cons {a l s t u} : P a s t → Turns P l t u → Turns P (a :: l) s u
/-- x is a + c b on the lanes of a, modulo q. -/
def Adds (x a : List ℕ) (c : Fq) (b : List ℕ) : Prop := x.length = a.length ∧ ∀ l < a.length, (x[l]! : Fq) = a[l]! + c * b[l]!

variable [X : Engine]
/-- Entry i absorbs here. A party that knows its residues notes them plus here, and the side of its ties gets the points plus here. -/
def Shifted (D : Dealing) (me i : ℕ) (here : List ℕ) (x y : List (List ℕ) × X.Run) : Prop := ∃ e ∈ D.entries[i]?,
  e.source.elim (y = x) fun w =>
    (if e.Knows me then ∃ ξ n, knownResidues q w x.2 = some (ξ, x.2) ∧ Adds n ξ 1 here ∧ y.1 = x.1.set i n else y.1 = x.1) ∧
    e.side.elim (y.2 = x.2) fun s => ∃ ξ v, residues q w x.2 = some (ξ, x.2) ∧ Adds v ξ 1 here ∧ giveResidues s v x.2 = some ((), y.2)
/-- The entries under x₁, or under the word of the set, absorb their runs of lanes of d, one after another. -/
def Absorbed (D : Dealing) (me : ℕ) (L : Lines) (d : List ℕ) (x y : List (List ℕ) × X.Run) : Prop := ∃ runs ∈ L.words[D.code.leadersOf]?, ∃ k,
  Turns (fun (z : Lanes) (s t : ℕ × List (List ℕ) × X.Run) => t.1 = s.1 + z.2.2 ∧ Shifted D me z.1 ((d.drop s.1).take z.2.2) s.2 t.2)
    runs (0, x) (k, y)

namespace Mind
variable (A : Matrix) (b : Mind)
/-- Place n of attempt a is -16 A v at n, for the vector v that f takes from the two parts of this attempt. -/
def Image (a : ℕ) (f : Held → Option (List ℕ)) (x : Fin (6 * 256) → Fq) : Prop := ∃ K ∈ b.part a 0, ∃ F ∈ b.part a 1, ∃ u ∈ f K, ∃ v ∈ f F,
  x = -16 • (Fips204.toMat A).app (vector q 5 (u ++ v))
def Images (first count : ℕ) (f : Held → Option (List ℕ)) (l : List ℕ) : Prop :=
  l.length = count * 1536 ∧ ∀ a < count, b.Image A (first + a) f fun n => l[a * 1536 + n]!
/-- The forms of D' in one slot: 4190208 - 16 A y - ξ on the lane of each place, and ξ on the other lanes. They go to the pieces. -/
def Differs (l : Slot) (r r' : X.Run) : Prop := l.rounding.elim (r' = r) fun ρ => ∃ low ∈ l.lots.getLast?, ∃ ξ t form,
  b.d.mixed ρ.lines r = some (ξ, t) ∧ Pieces.give ρ.opened form r = some ((), r') ∧ form.length = ξ.length ∧
  (∀ a < low.count, ∃ x, b.Image A (low.first + a) (some ·.y) x ∧ ∀ n : Fin (6 * 256),
    (form[rounded b.p low.count a n]! : Fq) = 4190208 + x n - ξ[rounded b.p low.count a n]!) ∧
  ∀ i, (∀ a < low.count, ∀ n < 1536, rounded b.p low.count a n ≠ i) → form[i]! = ξ[i]!
/-- The late numbers, the sides of leaders that are still to be given, and the run. -/
abbrev Noted := (List (List ℕ) × List (ℕ × List ℕ)) × X.Run
/-- Entry e under word w of a run of attempts with f leaders. A leader has the side -16 A ξ_w and, where it is known, the number
-16 A ξ_w. The set has no side, and the number 4190208 - 16 A y₀ less the offset, with 8191 more for one leader. -/
def Led (run : ℕ × ℕ × List ℕ) (z : ℕ × ℕ) (x y : Noted) : Prop := ∃ points own, let (f, k) := (run.2.2.length - 1, b.p.codeOf)
  y = ((x.1.1.set z.1 own, x.1.2 ++ [(z.1, points)]), x.2) ∧
  (if z.2 < f then b.Images A run.1 run.2.1 (·.summands[z.2]?) points else points = []) ∧ ∃ e ∈ b.d.entries[z.1]?,
    if e.Knows b.me then ∃ v, b.Images A run.1 run.2.1 (some ·.own) v ∧
      if z.2 = f then own.length = v.length ∧ ∀ i < v.length, ∃ s < q,
        own[i]! = (if k = .leaders 1 then s + 8191 else s) ∧ (s : Fq) + k.offset 23 = 4190208 + v[i]!
      else own = v
    else own = []
/-- The late work of one slot. If D' has opened, the lines absorb it less the offset, and 0 on the lanes past it. -/
def LateIn (l : Slot) (x y : Noted) : Prop := l.rounding.elim (y = x) fun ρ => ∃ z,
  Turns (fun run => Turns (b.Led A run) run.2.2.zipIdx) ρ.runs x z ∧ ∃ D' ∈ opened (replies z.2) ρ.opened,
    if D' = [] then y = z else ∃ d : List ℕ, d.length = ρ.lines.count ∧
      (∀ i < ρ.lines.count, (d[i]! : Fq) = if i < D'.length then (D'[i]! : Fq) - b.p.codeOf.offset 23 else 0) ∧
      y.1.2 = z.1.2 ∧ Absorbed b.d b.me ρ.lines d (z.1.1, z.2) (y.1.1, y.2)
/-- The side of the ties of a run of gates gets μ plus the reply S. The points of its gates are μ + S, plus the summand of the set
times φ at a holder outside the set. -/
def Gated (g : GateRun) (x y : List ℕ × X.Run) : Prop := ∃ mu side points, ∃ S ∈ (replies x.2).residues q g.sum.2,
  residues q g.mu x.2 = some (mu, x.2) ∧ Adds side mu 1 S ∧ giveResidues g.side side x.2 = some ((), y.2) ∧ y.1 = x.1 ++ points ∧
    if g.set.val.testBit b.me then points = side
    else ∃ V, gateNumbers g b.p.f x.2 = some (V, x.2) ∧ Adds points side (phi pointQ 0 g.set.val b.me) V
/-- A lane that got a line has its digit v at this place of vector k: the sum of the line plus k_p less the opened part of the fold. -/
def Digit (r : X.Run) (k place v : ℕ) : Prop := ∃ l ∈ b.layout.slots, ∃ picked ∈ l.2.picked b.p b.o (replies r), ∃ sums t,
  b.d.mixed l.2.digits r = some (sums, t) ∧ ∃ (g i lane : ℕ), ∃ x ∈ l.2.lots[g]?, i < 2 ∧ ∃ z ∈ x.digits[i]?, ∃ row ∈ picked[g]?.bind (·[i]?),
    ∃ line ∈ row[lane]?, line ≠ noLane ∧ k = b.vectorOf x z lane ∧ z.place[lane]? = some place ∧
      ∃ top ∈ number (replies r) l.2.digitTop line, ∃ rest ∈ number (replies r) z.rest lane, v < 1021 ∧
        (v : Fp) = sums[line]! + b.p.codeOf.offset 10 + 3 - (64 * top + 2 ^ z.bits * rest : ℕ)
end Mind

/-- **The steps give these forms.** differences gives D', late gives the sides and then enters the numbers, gateSides gives the sides
and keeps the gates, and digits gives each first power: the digit of a lane at its place, and 0 where no lane with a line has it. -/
def StepForms : Prop := ∀ [Engine] (A : Matrix) (b : Mind) r r',
  (b.p.Valid → b.differences A r = some ((), r') → Turns (b.Differs A ·.2) b.layout.slots r r') ∧
  (b.late A r = some ((), r') → ∃ y s, Turns (b.LateIn A ·.2) b.layout.slots ((b.d.blank, []), r) y ∧
    Turns (fun g s t => ∃ e ∈ b.d.entries[g.1]?, e.side.elim (t = s) fun w => giveResidues w g.2 s = some ((), t)) y.1.2.reverse y.2 s ∧
    b.d.enter b.me true y.1.1 s = some ((), r')) ∧
  (∀ all, b.gateSides r = some (all, r') → Turns b.Gated b.layout.gates ([], r) (all, r')) ∧
  (b.digits r = some ((), r') → ∃ all : List (List ℕ), all.length = 3 * b.p.slots ∧
    (∀ k < all.length, (∃ powers, b.powersAt k r = some ((powers, all[k]!.length), r)) ∧ ∀ place < all[k]!.length,
      b.Digit r k place (all[k]!)[place]! ∨ (all[k]!)[place]! = 0 ∧ ∀ v, ¬ b.Digit r k place v) ∧
    Turns (fun g s t => if g.1 = [] then t = s else ∃ w ∈ (b.layout.powers[g.2 / 3]?.bind (·[g.2 % 3]?)).bind (·[0]?),
      giveResidues w g.1 s = some ((), t)) all.zipIdx.reverse r r')

end Refine.Yedoma
