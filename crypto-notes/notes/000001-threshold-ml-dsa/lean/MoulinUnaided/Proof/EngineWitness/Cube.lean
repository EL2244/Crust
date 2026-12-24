import MoulinUnaided.Proof.Names.Rows
noncomputable section
namespace MoulinUnaided.Proof.Names
open Classical MoulinUnaided.Box MoulinUnaided.Layout
variable {Ω : Type} {Z : States Ω} {V : View} {ω : Ω}
theorem cube_eq (hω : ω ∈ Aux Z V) (hk : V.k = .keygen) (i : Trit) : Z.φ V.k ω (V.cube i) = Z.val ω (.source i) ^ 3 := by
  have e := tied_eq hω (m := .tw i) (shows_other hk nofun nofun)
  have e' := φ_prod Z (k := V.k) (p := .tw i) ⟨hk, hk⟩ ω
  have e'' := φ_prod Z (k := V.k) (p := .sq i) ⟨hk, hk⟩ ω
  have a := φ_name Z (k := V.k) (x := .source i) hk ω
  change Z.φ V.k ω (prod (.sq i)) = _ at e
  change _ = Z.φ V.k ω (cell (.tw i)) * Z.φ V.k ω (atom (.cell (.source i))) at e'
  change _ = Z.φ V.k ω (atom (.cell (.source i))) * Z.φ V.k ω (atom (.cell (.source i))) at e''
  rw [View.cube, map_add, map_smul, smul_eq_mul, e', ← a]
  linear_combination Z.φ V.k ω (atom (.cell (.source i))) * (e'' - e)
theorem cubes_of (hω : ω ∈ Aux Z V) (h : ∀ x, V.Shows x → V.sh x = Z.φ V.k ω (V.told x))
    (h0 : V.k = .keygen → ∀ i, Z.val ω (.source i) ≠ 0) : V.Cubes := fun hk i => by
  rw [h (.cube i) hk, View.told, cube_eq hω hk]
  exact ⟨⟨_, rfl⟩, pow_ne_zero _ (h0 hk i)⟩
end MoulinUnaided.Proof.Names
