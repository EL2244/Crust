import LowerBounds.Trapdoor.Fold.Statement
import Common.Laws
/-! # The theorem on folding -/
namespace LowerBounds.Trapdoor
open Common
variable {Γ : Scheme} {u : ℕ}

theorem fold : FoldClaim (Γ := Γ) (u := u) := fun S F B => by
  refine ⟨?_, fun j E => ?_⟩
  · simp only [Merge.accept, Phase.lift, bind_assoc, pure_bind]
  · simp only [Extractor.extract, Phase.extractor, Phase.lift, bind_eq, Law.serve_bind, Law.bind_assoc]
    rfl
theorem transfer : TransferClaim (Γ := Γ) (u := u) := fun S F _ _ E _ _ _ hcl he hl hf hc hx hs =>
  { closed := hcl
    efficient := he
    complete := by rw [(fold S F _).1]; exact hc
    extracts := fun j B hB => by rw [(fold S F B).1, (fold S F B).2 j (E j)]; exact hx j _ (hl B hB)
    strong := fun B hB => hs B (hf B hB) }

end LowerBounds.Trapdoor
