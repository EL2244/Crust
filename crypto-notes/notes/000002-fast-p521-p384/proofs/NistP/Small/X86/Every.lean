import NistP.Small.Check.X86Call
/-! # The values of PACE for digests, sixteen at a time -/
namespace NistP.Small.X86

theorem Field.every_all {F : Field} {l} {q : List Nat × Nat → Bool} (e : F.ifma = true) (h : ∀ k ∈ [0, 16, 128, 144], (l.map (List.range' k 16, ·)).all q) : (F.every l).all q := by
  simp only [Field.every, e, if_true, List.all_flatMap]
  exact List.all_eq_true.2 fun _ hv => let ⟨k, hk, e⟩ := List.mem_map.1 hv; e ▸ h k hk

end NistP.Small.X86
