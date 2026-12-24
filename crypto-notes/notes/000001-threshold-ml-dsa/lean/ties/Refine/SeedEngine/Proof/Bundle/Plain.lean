import Refine.SeedEngine.Proof.Plan.Vecs
/-! # Forms on bits and residues have no star -/
namespace Refine.SeedEngine.Batch.Proof
open Aeneas Aeneas.Std Rust seed_engine
open seed_engine.program hiding Ring Unit
variable {P : Plan} {f : Form} {ring : Ring} {c : ℕ}

theorem star_none (h : FormOk P f ring c) (hr : ring = .Bit ∨ ring = .Residue) : f.star = none :=
  Option.eq_none_iff_forall_ne_some.2 fun s e => by
    obtain ⟨_, -, ⟨⟨_, a⟩, -⟩ | ⟨a | a, -⟩⟩ := h.1 s e <;> rcases hr with rfl | rfl <;> cases a
theorem evaluate_starless (x : ℕ → Vec) (h : f.star = none) : evaluate x ring c f =
    f.products.val.foldl (fun sum p => sum.add ((x p.1.val).mul (x p.2.val))) (f.linear.elim (.zero ring c) fun a => x a.val) := by
  simp only [evaluate, h, Option.elim_none]

end Refine.SeedEngine.Batch.Proof
