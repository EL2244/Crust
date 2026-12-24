import Refine.Glaze.Statement.Bytes
/-! # A point with its streams -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number
variable {Y : Setup}

def prefixes (z : Y.Point) (h : Spot → Flow) : List (Fin Y.L → Fin 256) := (spots z).map fun y => string Y.L (h y) 0
/-- The point is one of prover and verifier. -/
def Point.Argues {Y : Setup} (z : Y.Point) : Prop := ∃ a, Argument.Formed a ∧ z = .inl (.inr (.inr a))
/-- A value at the point z is read from its streams. What the streams leave open is taken from a value w of the oracle. -/
structure Cell (z : Y.Point) where
  rd : (Spot → Flow) → Streams.Hashes₅ Y.N z → Streams.Hashes₅ Y.N z
  near : ∀ h h' w, (∀ y ∈ spots z, h y = h' y) → rd h w = rd h' w
  meas : ∀ w v, MeasurableSet {h | rd h w = v}
  gives : ∀ᵐ h ∂streams, ∀ w ∈ (Streams.oracles Y.N z).support, rd h w ∈ (Streams.oracles Y.N z).support ∧
    ∀ (X : Outer) B, Gives (X.over h) B z (rd h w)
  own : ∀ h (g : Y.Tables), Point.Argues z → rd h (g z) = reread h g z
  law : ∀ v x, ∑' w, Streams.oracles Y.N z w * streams {h | rd h w = v ∧ prefixes z h = x} = biased z v * behind z v x
def Point.Weighs {Y : Setup} (z : Y.Point) : Prop := z matches .inl (.inr (.inl (.inr (.weights ..))))
/-- No stream serves two places, and none has the typed label. -/
def Apart₆ (Y : Setup) : Prop := (∀ (c c' : Place Y) y, y ∈ c.spots → y ∈ c'.spots → c = c') ∧ ∀ z : Y.Point, ∀ y ∈ spots z, y.1 ≠ "glaze/pool"
theorem Place.spots_inl {z : Y.Point} (h : ¬ Point.Weighs z) : Place.spots (.inl z) = Play.spots z := by
  unfold Place.spots
  split
  · rename_i e; cases e; exact (h rfl).elim
  · rename_i _ e; cases e; rfl
  · rename_i e; cases e
theorem Place.mem_inl {z : Y.Point} {y} (h : y ∈ Place.spots (.inl z)) : ¬ Point.Weighs z ∧ y ∈ Play.spots z := by
  have n : ¬ Point.Weighs z := fun c => by
    unfold Point.Weighs at c
    split at c
    · cases h
    · cases c
  exact ⟨n, Place.spots_inl n ▸ h⟩
/-- The stream of the coefficients at a seed. -/
def weighing (seed : Dig) : Spot := ("glaze/check-coefficients", Glaze.strings [str seed])
theorem Place.spots_inr (seed : Dig) : Place.spots (Y := Y) (.inr seed) = [weighing seed] := if_pos (by norm_num : 0 < 2 ^ 16)
theorem spots_weight {seed : Dig} {n : ℕ} (h : n < 2 ^ 16) : spots (Y := Y) (weightAt seed n) = [weighing seed] := if_pos h
def Point.Turns {Y : Setup} (z : Y.Point) : Prop := z matches .inl (.inr (.inl (.inr (.tossOut ..))))
abbrev argAt (a : Ora₃ Y.G) : Y.Point := .inl (.inr (.inr a))
theorem spots_arg {a : Ora₃ Y.G} (f : Argument.Formed a) : spots (argAt a) = Argument.streamsOf (naming Y) a := by
  cases a <;> first | exact f.elim | exact if_pos f
theorem spots_formed {a : Ora₃ Y.G} (f : Argument.Formed a) : spots (argAt a) ≠ [] := by
  rw [spots_arg f]
  cases a <;> first | exact f.elim | exact List.cons_ne_nil _ _
theorem reread_off (h : Spot → Flow) (g : Y.Tables) {a : Ora₃ Y.G} (f : ¬ Argument.Formed a) : reread h g (argAt a) = g (argAt a) := by
  simp only [reread, f, false_and, anyOf, exists_false, dif_neg, not_false_eq_true, Option.getD_none]
theorem reread_same (h : Spot → Flow) (g : Y.Tables) {z : Y.Point} (e : spots z = []) : reread h g z = g z := by
  rcases z with (_ | _ | a) | _ <;> first | rfl | exact reread_off h g fun f => spots_formed f e

end Refine.Glaze.Play
