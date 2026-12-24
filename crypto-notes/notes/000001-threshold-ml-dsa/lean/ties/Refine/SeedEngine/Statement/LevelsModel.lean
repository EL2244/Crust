import Refine.SeedEngine.Statement.Levels
import SeedEngine.Statement.Rows
/-! # The levels of the check are those of the model

The engine lays its blocks anew at each level, while Triple.levels folds one vector whose length is the product of the block counts.
These claims read no code. They give one layout, fixed by the counts alone, under which the two agree at all levels. -/
noncomputable section
namespace Refine.SeedEngine.Batch.Check
open Aeneas Aeneas.Std Rust seed_engine _root_.SeedEngine Classical
open seed_engine.program hiding Ring Unit

section Ring
variable {R : Type} [CommRing R] (C : Checks R) (P : Plan) (f : Folds)
/-- The list l with entry i at place e i, and zeros at the other places. -/
def spread (e : ℕ → ℕ) (l : List R) (k : ℕ) : R := ∑ i ∈ Finset.range l.length with e i = k, l.getD i 0
/-- The claim of the model in the layout e. The lanes of groups are counted first, and then the other entries. -/
def Parts.placed (p : Parts R) (e : ℕ → ℕ) : Triple Unit R :=
  ⟨fun _ => spread e (p.xs ++ p.xw), fun _ => spread e (p.ys ++ p.yw), fun _ => p.z⟩
/-- The parts after l of the levels bs, where step l holds the kept values and the coin of level l. -/
def Parts.after (p : Parts R) (bs : List ℕ) (apart : ℕ → Bool) (step : ℕ → List R × R) : ℕ → Parts R
  | 0 => p
  | l + 1 => (p.after bs apart step l).next C bs[l]! (apart l) (step l).1 (step l).2
/-- The kept values by their nodes, as the model reads them. -/
def byNode (step : ℕ → List R × R) (l : ℕ) : (ℕ → R) × R := (fun m => (step l).1.getD (m - 1) 0, (step l).2)
/-- The claim of the model after l of the levels bs. -/
def modelAfter (ν : ℕ → R) (c : Triple Unit R) (bs : List ℕ) (step : ℕ → (ℕ → R) × R) : ℕ → Triple Unit R
  | 0 => c
  | l + 1 => (modelAfter ν c bs step l).next ν bs[l]! (bs.drop (l + 1)).prod () (step l).1 (step l).2
/-- In the layout e each entry has a place of its own under the product of the counts. The first errors agree, each level has the
polynomial G of the model, the values that are handed in are the true ones of the model, and the last entries agree. -/
structure Mirrors (p : Parts R) (bs : List ℕ) (apart : ℕ → Bool) (step : ℕ → List R × R) (e : ℕ → ℕ) : Prop where
  once : Set.InjOn e (Set.Iio (p.xs ++ p.xw).length) ∧ ∀ i < (p.xs ++ p.xw).length, e i < bs.prod
  error : (p.placed e).error bs.prod = p.error C
  part : ∀ l < bs.length, ∀ z, let a := p.after C bs apart step l
    (a.laid C bs[l]!).part C.nodes bs[l]! (a.size C bs[l]!) z () =
      (modelAfter C.nodes (p.placed e) bs (byNode step) l).part C.nodes bs[l]! (bs.drop (l + 1)).prod z ()
  kept : (p.placed e).Kept C.nodes () bs (byNode step) ↔ ∀ l < bs.length, ∀ m < 2 * bs[l]! - 2,
    (step l).1.getD m 0 = ((p.after C bs apart step l).values C bs[l]!).getD m 0
  levels : modelAfter C.nodes (p.placed e) bs (byNode step) bs.length = Triple.levels C.nodes () bs (p.placed e) (byNode step)
  last : let a := (p.after C bs apart step bs.length).laid C 1
    let c := Triple.levels C.nodes () bs (p.placed e) (byNode step)
    a.X () 0 = c.X () 0 ∧ a.Y () 0 = c.Y () 0 ∧ a.Z () = c.Z ()
/-- One layout serves all runs of batch and fold in a ring with levels, on memories x and streams t. The factors of groups keep their
points while the groups wait. The last mask is the last entry of X, and Y has zero there. -/
def MirrorsIn : Prop := f.blocks.val ≠ [] → ∃ e, ∀ (x : ℕ → Mem) (t : ℕ → Tape) (i j : ℕ → ℕ) (σ : ℕ → Side R),
  Side.batch C P f (x 0) (t 0) (i 0) = some (σ 0, j 0) →
  (∀ l < f.blocks.val.length, (σ l).fold C P f (x (l + 1)) l (t (l + 1)) (i (l + 1)) = some (some (σ (l + 1)), j (l + 1))) →
  let Still (l : ℕ) (now : ℕ → Vec) := Waits f l → ∀ w, Factor P f w → now w = (x 0).points w
  (∀ l, Still l (x (l + 1)).points) →
  let p := (σ 0).main (x 0).points
  let apart (l : ℕ) := f.split && l == 0
  let step (l : ℕ) := (C.values (keptAt P (x (l + 1)) (nats f.levels.val)[l]!), (C.draw (t (l + 1)) 1 (i (l + 1))).elim 0 (·.1.getD 0 0))
  let n := C.pack * groups C P f + singles C P f
  Mirrors C p (nats f.blocks.val) apart step e ∧
  (∀ l ≤ f.blocks.val.length, ∀ now, Still l now → (σ l).main now = p.after C (nats f.blocks.val) apart step l) ∧
  (p.xs ++ p.xw).length = n + 1 ∧
  ∀ a ∈ f.last, (p.placed e).X () (e n) = (C.values ((x 0).points a.1.val)).getD 0 0 ∧ (p.placed e).Y () (e n) = 0
end Ring

/-- **One layout.** For g groups and w other entries, the counts fix a layout that serves all entries, kept values and coins, if the
levels end on one entry. -/
def OneLayout : Prop := ∀ (R : Type) [CommRing R] (C : Checks R), 0 < C.pack → ∀ bs : List ℕ, (∀ b ∈ bs, 0 < b) →
  ∀ (apart : ℕ → Bool) (g w : ℕ), ∃ e, ∀ (p : Parts R) step, p.xs.length = C.pack * g → p.ys.length = C.pack * g → p.xw.length = w →
    p.yw.length = w → (p.after C bs apart step bs.length).size C 1 ≤ 1 → Mirrors C p bs apart step e
/-- **The steps of the check run the levels of the model**, on plans on fields alone. -/
def LevelsModel : Prop := ∀ P, OnFields P → CheckOk P → ∀ f ∈ P.folds.val, if f.ring = .K then MirrorsIn checkK P f else MirrorsIn checkF P f

end Refine.SeedEngine.Batch.Check
