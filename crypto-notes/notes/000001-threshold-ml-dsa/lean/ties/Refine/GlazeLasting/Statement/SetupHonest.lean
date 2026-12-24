import Refine.GlazeLasting.Statement.SetupRuns
/-! # An honest pair in the transfers of a set-up (section 5.1 of specs/glaze-lasting.md) -/
noncomputable section
namespace Refine.GlazeLasting.Setup
open Common (Bytes)
open Glaze (F)
open glaze_lasting (error.Abort)

/-- Both ends take the eight turns, under their keys of draws. Each reads what the other sent in the turn before. -/
def exchange (k k' : Bytes) (p p' : End) : Except error.Abort (End × End) :=
  (fun x => (x.1, x.2.1)) <$> (List.range 8).foldlM (fun (x : End × End × Bytes × Bytes) t => do
    let a := x.1.turn Trees.grown k t x.2.2.2; let b := x.2.1.turn Trees.grown k' t x.2.2.1
    pure (a.2, b.2, ← a.1, ← b.1)) (p, p', [], [])
/-- In n transfers, the receiver's string is the sender's string at its choice. -/
def Agree (n : ℕ) (s : Bytes) (x : Picked) : Prop := x.choices.length = n ∧ ∀ ν < n, x.choices[ν]!.val ≤ 1 ∧
  (x.strings.drop (32 * ν)).take 32 = (s.drop (64 * ν + 32 * x.choices[ν]!.val)).take 32
/-- **An honest pair passes.** On handed values with z = K + a D, grower and holder pass all turns, and the 341 transfers agree in each direction. -/
def Honest : Prop := ∀ sid i j k k' (K D z a : List F), Grows i j → ¬ Grows j i → K.length = 1080 → D.length = 270 → z.length = 1080 → a.length = 216 →
  (∀ t < 216, ∀ c < 5, z[5 * t + c]! = K[5 * t + c]! + a[t]! * D[5 * (t / 4) + c]!) →
  ∃ g h, exchange k k' (.start sid i j K D) (.start sid j i z a) = .ok (g, h) ∧
    (∃ s ∈ g.sending, ∃ x ∈ h.receiving, Agree 341 s x) ∧ ∃ s ∈ h.sending, ∃ x ∈ g.receiving, Agree 341 s x
end Refine.GlazeLasting.Setup
