import Aggregate.Inner.Statement.ProductTrees
import Aggregate.Outer.Statement.WordReading

/-! # The last two levels of a product tree

The rounds take a claim on the products of four leaves to a claim on the committed bits and a claim on the table of
leaves. The field is finite, and the definitions have their meaning in characteristic 2 alone. -/

noncomputable section
/-- The first `a` coordinates of `p`, then `p'`. -/
def Aggregate.Flat.cat {A : Type} (a : ℕ) (p p' : ℕ → A) : ℕ → A := fun k => if k < a then p k else p' (k - a)

namespace Aggregate.Bottom
open Classical Finset Aggregate.Circuit.Rounds.Prot Aggregate.Iop Aggregate.Iop.WordReading Aggregate.Iop.Inner Aggregate.Iop.Inner.Trees
open Aggregate.Circuit.Rounds (Prot)
open Aggregate.Flat (cat)
variable {E : Type} [Field E] [Fintype E]

/-- The rounds for `nr ≥ 3` row coordinates and `w ≥ 2` word coordinates. The claim `st` gives the value of the products
of four leaves at a point of `nr` row, 4 nibble and `w` word coordinates. This is `Trees.bot`, with its step 2 and the first
round of its step 4 in one message. The table claim reads the first four of the draws `r`. -/
def bottom (nr w : ℕ) (st : E × (ℕ → E)) : Prot (BotOut E) :=
  (plainRounds (w + 8) (st.1 + 1)).bind fun o =>
  let r := o.2
  let nib : ℕ → E := fun k => if k < 3 then r (w + 5 + k) else r 4
  let word : ℕ → E := fun k => r (5 + k)
  let pt := st.2
  let g := nr - 3
  let m := nr + w - 5
  let p : ℕ → E := fun i => if i < g then pt (3 + i) else if i < m then word (2 + (i - g))
    else if i < m + 4 then nib (i - m) else if i < m + 6 then word (i - (m + 4)) else pt (i - (m + 6))
  send ((E × E) × E × E) fun d => check (d.1.2 * d.1.1 = o.1) <| draw E fun y₀ =>
  (overCoords eqRoundDiff (List.range' 1 (nr + w + 3)) (d.1.2 + ∏ b ∈ range 4, (1 + r b) + p 0 * d.2.1 +
    y₀ * (d.2.1 + d.2.2 + y₀ * d.2.2), Function.update p 0 y₀)).bind fun a =>
  (layerEnd2 a.1).bind fun e =>
  (overCoords eqRoundDiff (List.range (nr + w + 4)) (e.1, a.2)).bind fun c =>
  send (Fin 4 → E) fun x =>
  let f : Fin 4 → E := fun b => 1 + r b + r b * x b
  check (e.2 * (f 0 * f 1 + f 2 * f 3) = c.1 + f 0 * f 1) <| draw (Fin 2 → E) fun ν =>
  let q := c.2
  ret ⟨fun t => if t < 3 then q (m + 6 + t) else q (t - 3), fun t => if t < 2 then q (m + 4 + t) else q (g + (t - 2)),
    fun t => if t < 2 then point ν t else q (m + (t - 2)), ∑ b : Fin 4, eqv 2 (point ν) b * x b,
    r, drop nr pt, cat 4 nib word, d.1.1⟩

/-- **Soundness.** A false claim leaves a false claim on the bits or on the leaves, with 2 over the size of the field in
each round. The callers check both claims. -/
def Sound : Prop := ∀ (E : Type) [Field E] [Fintype E] [CharP E 2] (nr w : ℕ) (κ : ℚ) (data : ℕ → ℕ → ℕ → Bool) (H : ℕ → E)
  (st : E × (ℕ → E)), 3 ≤ nr → 2 ≤ w → 2 / (Fintype.card E : ℚ) ≤ κ → st.1 ≠ ext2 nr (w + 4) (nibbles data H) st.2 →
  Doomed (ENNReal.ofReal κ) (fun o => o.BitHolds nr w data ∧ o.TableHolds w H) (bottom nr w st)
/-- A control: a true claim passes, and leaves true claims at points with no pole. -/
def Live : Prop := ∀ (E : Type) [Field E] [Fintype E] [CharP E 2] (nr w : ℕ) (δ : ℚ) (data : ℕ → ℕ → ℕ → Bool) (H : ℕ → E)
  (st : E × (ℕ → E)), 3 ≤ nr → 2 ≤ w → 0 ≤ δ → δ < 1 - 1 / (Fintype.card E : ℚ) →
  st.1 = ext2 nr (w + 4) (nibbles data H) st.2 → ¬ Doomed (ENNReal.ofReal δ)
    (fun o => o.BitHolds nr w data ∧ o.TableHolds w H ∧ ∀ k < w + 4, 1 + o.tp k + o.rt k ≠ 0) (bottom nr w st)

variable (el : Decode E)
/-- `c` rounds with one message `d` and one draw each. -/
def many {M : Type} (c : ℕ) (d : Decode M) : List Step := (List.range c).flatMap fun _ => [.msg d, .draw el]
/-- The steps of layers, of four leaves, and of the last two levels. -/
def denseSteps (nr : ℕ) : List ℕ → ℕ → List Step
  | [], _ => []
  | a :: as, np => many el (nr + np) (Decode.pi (2 ^ a) el) ++
      (if a = 1 then [.msg (el.pair el), .draw el] else [.msg (Decode.pi 4 el), .draw (Decode.pi 2 el)]) ++ denseSteps nr as (np + a)
@[inherit_doc denseSteps]
def fourSteps : List Step := [.msg (Decode.pi 4 el), .draw (Decode.pi 2 el)]
@[inherit_doc denseSteps]
def bottomSteps (nr w : ℕ) : List Step :=
  let two := el.pair el
  many el (w + 8) two ++ (many el 1 (two.pair two) ++ (many el (nr + w + 3) two ++ (many el 1 two ++
    (many el (nr + w + 4) two ++ fourSteps el))))

end Aggregate.Bottom
