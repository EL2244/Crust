import KeyMoves.Bytes.Witness.Life

/-! # Courses that fail, on the chosen oracles

* `robbed_real`: with forged tags the first committee erases on false claims, and the key is lost. `robbed_voided`: two more blocks void the premises.
* `zeros_fail`: with steps on keys of zeros and no functionality the reads do not give the key.
* `requests_stop`: requests that nobody has signed use up the cap of a place.

Each is one run on one choice of keys, coins and tables. -/
noncomputable section
namespace KeyMoves.Bytes.Witness
open Common
open KeyMoves.Witness (T₀ rings)

theorem robbed_real : ∃ r ∈ realEnd rings (robbed P₀).go 4096, ∃ G ∈ r.2.1.gens ⟨0, false⟩,
    Standing F₀ P₀ r.2.1 ⟨0, false⟩ G ∧ Gone F₀ P₀ r.2.1 ⟨0, false⟩ G := by decide +kernel
/-- After the loss two blocks name voters of another setting. -/
theorem robbed_voided : let K : Com (On T₀) := ⟨⟨1, false⟩, 0, []⟩
    ∃ r ∈ realEnd rings (do robbed P₀; each (rogue P₀) [some (K, K), none] (.grow ⟨0, false⟩)).go 4096, r.1 = some (some ()) ∧ ∃ G ∈ r.2.1.gens ⟨0, false⟩,
      ¬ Standing F₀ P₀ r.2.1 ⟨0, false⟩ G := by decide +kernel
theorem zeros_fail : (runWith (fast rings false) ((clip 7 (born P₀ >>= firstLoad P₀).go 4096).serve (world' fun _ => step' P₀ (picks F₀ P₀) 0) ({}, 0))
    ([], [])).map (·.1.1) = some (some (some false)) := by decide +kernel
/-- Place 4 takes its list and genesis, answers `n` requests, and is then invited. -/
def flooded (n : ℕ) : Net T₀ Bool := do
  let ρ := rogue P₀; let K := com P₀ 1; let _ ← born P₀
  each ρ ([.enter 4 K 1, .takeGenesis 4] ++ .replicate n (.answer 4 ⟨K, 0, [], (0, 0), ⟨0, .own 0⟩⟩)) id
  (do let _ ← pass ρ (.invite 4 (.setup K .whole K.all) false); pure true) <|> pure false
theorem requests_stop : [15, 16].map (fun n => (realEnd rings (flooded n).go 4096).map (·.1)) = [some (some (some true)), some (some (some false))] := by
  decide +kernel

end KeyMoves.Bytes.Witness
