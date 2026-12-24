import SeedEngine.Witness.GamePackedHonest
import SeedEngine.Witness.ProgramBundled
/-! # Control: a bundle that carries nothing

The rules ask nothing of the ways into a bundle. With the zero way the program of `GamePackedHonest` keeps all rules, and no plan
fits it, so the claims on honest batches say nothing of it. -/
noncomputable section
namespace SeedEngine.Witness
open Common Finset Function Classical Setting

/-- With the zero way at all places, joined values do not read back. -/
theorem no_plan {G : Setting} [G.Chosen] {X : G.Profile} {p : G.Plan} {x : G.Place} {b : G.Bundle} (hb : p.prog.bundle x = some b)
    (hp : p.prog.pack = fun _ _ => default) [Nontrivial (G.kind (G.sort x)).V] : ¬ p.Fits X := fun k => by
  have z (τ : G.Replies) : p.prog.joined b (fun x' => (G.kind _).up (τ x')) (p.prog.maskSlot x) = 0 := by
    rw [Program.joined, hp]
    exact sum_eq_zero fun _ _ => rfl
  obtain ⟨v, hv⟩ := exists_ne (0 : (G.kind (G.sort x)).V)
  have a := k.back x b hb 0
  have c := k.back x b hb (update 0 x v)
  rw [z] at a c
  exact hv (by simpa [a] using c.symm)

namespace Bundle

/-- The two kept products, with the zero way into their bundle. -/
def emptied : G.Program := bundled products products.bundle fun _ _ => default

/-- **The rules do not make a bundle useful.** The program meets them with both products packed, and no plan fits it. -/
theorem zero_way : emptied.Good masks (profile products) ∧ (∀ s, emptied.Bundled (.prog (none, s))) ∧
    ∀ (X : G.Profile) (p : G.Plan), p.prog = emptied → ¬ p.Fits X :=
  ⟨good_bundled good good.shape.packs, premises.2.2.1, fun _ _ e =>
    no_plan (x := (none, false)) (b := ()) (by rw [e]; rfl) (by rw [e]; rfl)⟩

end Bundle
end SeedEngine.Witness
