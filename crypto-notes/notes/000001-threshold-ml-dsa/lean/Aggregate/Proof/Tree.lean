import Aggregate.Statement.Tree
import Aggregate.Proof.Bounds
/-! Proofs for trees. -/
noncomputable section
namespace Aggregate.Tree.Proof
open Classical Common Finset Form

theorem decodes {ι κ : Type} {P : ℕ} (T : Descent.Trapdoor ι κ) (t : Descent.Tuple ι κ P) : Decodes T t := by
  rintro ⟨h1, h2, h3⟩ ⟨-, -, -, X, ν, hX, -, hν⟩
  convert hX h1
  funext k
  obtain ⟨a, b, c⟩ := hν k
  obtain ⟨d, e⟩ := h3 X (hX h1) k
  have w := h2 k
  unfold most least at w
  have lo : 0 ≤ ν k - least T t k := sub_nonneg.2 a
  have hi : ν k - least T t k < T.Λ := by unfold least; linarith
  have hP : NeZero P := ⟨fun h => by subst h; push_cast at e; nlinarith⟩
  rw [divide, c, ← Int.cast_sub, ZMod.val_intCast, Int.emod_eq_of_lt (by nlinarith) (by nlinarith), add_sub_assoc,
    add_comm, Int.add_mul_ediv_left _ _ (by linarith), Int.ediv_eq_zero_of_lt lo hi, zero_add]

theorem top {ι κ : Type} {P : ℕ} {Γ : Scheme} {Place : Type} {D : DigestScheme Place} (F : Form Γ D)
    (S : Descent.Shape) (J : ℕ) : Top (ι := ι) (κ := κ) (P := P) F S J := by
  intro read trap tuple narrow h Z
  refine (wins_le_add Z fun k y ⟨T₀, hz, hT⟩ ⟨h1, h2, h3⟩ => ?_).trans (add_le_add_left (wins_wide Z narrow) _)
  by_cases hn : narrow k.trapdoor T₀
  · obtain ⟨⟨a, b, c, d, e⟩, r, g, f⟩ := h k y T₀ hz hT hn h1 h2
    exact .inr ⟨a, b, c, d, e, f fun hd => h3 (g hd (decodes _ _ (r hd) hd))⟩
  · exact .inl (by rwa [hT, Equiv.symm_apply_apply])

theorem layersAlone {S Pf X Y M : Type} [Fintype X] [Nonempty X] (true' : S → Prop) (V : S → Pf → Prop) (φ : X → Y)
    (out : S → M) : LayersAlone true' V φ out := by
  refine ⟨fun P => ?_, fun x m => ⟨fun ⟨s, _, h, _⟩ => ⟨s, h⟩, fun ⟨s, h⟩ => ⟨s, .inr x, h, rfl⟩⟩⟩
  simp only [chance_eq]
  rw [← ENNReal.toReal_add (wp_ind_ne_top _) (wp_ind_ne_top _)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨wp_ind_ne_top _, wp_ind_ne_top _⟩) ?_
  simp only [bind_eq, pure_eq, sample_bind, wp_draw, wp_bind, wp_ret, ← ENNReal.tsum_add, ← mul_add, ← wp_add]
  refine ENNReal.tsum_le_tsum fun x => mul_le_mul_right (wp_mono _ ?_) _
  rintro ⟨s, π | x'⟩
  · exact (ind_mono fun h => ⟨π, rfl, h⟩).trans le_self_add
  · exact (ind_mono fun h => ⟨x', rfl, h.1⟩).trans le_add_self
end Aggregate.Tree.Proof
