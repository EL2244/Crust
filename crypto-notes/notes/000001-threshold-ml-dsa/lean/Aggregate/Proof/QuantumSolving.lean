import Aggregate.Proof.QuantumPseudo
import Aggregate.Proof.QuantumKeys
/-! Hiding on families of functions. -/
noncomputable section
namespace Aggregate.Quantum.Tables
open Classical Common _root_.Quantum Digest.Family
variable {p : Params} {Place : Type} [Fintype Place] {t e m : ℕ}

theorem exact (Z V : Type) [Fintype Z] [Fintype V] [Nonempty V] (N : ℕ) : ∃ k : Keyed fun _ : Z => V, ∀ n ≤ N, k.Wise n :=
  ⟨_, fun _ h T hT => (keys.2.1 Z V N).2.1 T (hT.trans h)⟩
set_option maxHeartbeats 1000000 in
theorem family_term (k) {A : Test Place (KeyMatrix p)} (hA : A.Caps (fun _ => true) 1 t e m) :
    Lazy.gap (Lazy.family p Place).make (A.shadow ()) ≤ familyTerm p k A := by
  obtain ⟨k₀, hk⟩ := exact Place (Own p) (2 * (1 + p.width) * t + (1 + p.width) * m)
  refine (familyHides A k₀ hA (hk _ (by nlinarith [Nat.zero_le (p.width * t), Nat.zero_le (p.width * m)]))).1.trans
    (Finset.sum_le_sum fun r _ => ?_)
  have y := (exchange k₀ k (1 + p.width) t e ((1 + p.width) * m) (hk _ le_rfl)).2.1 (Place × Fin p.width) (Secret p)
    ((Fin p.rank → RP p) × Coins p p.ηE) (Sample p) (fun s c => (c.1, Digest.Family.lwe p s c.1 c.2))
    (A.inside (mixing p r)) (mixing_caps hA r)
  unfold qlwe mixer Lazy.lwe
  convert y using 6
theorem stream_term {X : Type} [Fintype X] [Nonempty X] (write : X → KeyMatrix p → X) (k k') {A : Test Place X}
    (hA : A.Caps (fun _ => true) 1 t e m) {g : ℝ} (h : ∀ k₀ : Keyed fun _ : Place => X, k₀.Wise (2 * t + m) →
      g ≤ Lazy.gap (Lazy.family p Place).make ((writer write k₀ A).shadow ())) : g ≤ streamTerm p write k k' A := by
  obtain ⟨k₀, hk⟩ := exact Place X (2 * 2 * t + 2 * m)
  exact (h k₀ (hk _ (by omega))).trans (((exchange k₀ k' 2 t e (2 * m) (hk _ le_rfl)).2.1 Place _ _ _ _ _
    (writing_caps write hA)).trans (add_le_add_left (family_term k (writer_caps write hA k')) _))
attribute [local irreducible] Digest.plant in
theorem solving : Solving p Place := fun _ _ _ k => ⟨fun _ hA => family_term k hA,
  fun S k' _ hA => stream_term _ k k' hA fun _ hk => ((Streams.Proof.gap_written S _).trans
    (gap_congr _ fun G => ((writer_eq S.write hA hk).1 G).symm)).le,
  fun k k' _ hA => stream_term _ k k' hA fun _ hk => ((Lazy.Proof.streams_gap _).trans
    (gap_congr _ fun G => ((writer_eq (E := KeyMatrix module) Digest.plant hA hk).1 G).symm)).le⟩
end Aggregate.Quantum.Tables
