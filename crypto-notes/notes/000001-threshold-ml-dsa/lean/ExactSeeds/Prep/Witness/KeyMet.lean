import ExactSeeds.Prep.Witness.KeyNine
/-! # Witnesses for key generation: the premises can be met, and both tests can fail -/
namespace ExactSeeds.Prep.Witness
open Classical Finset Key.Design Key.Nine

/-- **The premises can be met.** -/
theorem keyMet : Key.Design.Met := fun expandA => by
  obtain ⟨D, π, X, y, p, h, a, c, g, nine, f, bad, -, deep, few⟩ := tabled expandA (c := 6308) (g := 630) le_rfl le_rfl
  refine ⟨D, π, X, h.ok, h.serves, a, c, g, nine, f, bad, h.paired, h.rings, SeedEngine.Proof.least_paired h.paired h.rings,
    h.parses, fun x z e => h.only x z e ▸ h.last.trans_lt few, ?_, le_rfl, le_rfl, le_rfl, h.width.trans_le (by decide)⟩
  change _ + (2 + (Fintype.card D.base.H + 1) * SeedEngine.parts D.base.deep) * _ ≤ _
  rw [nine, deep]
  decide
/-- **Too few groups.** A design with 563 groups of coefficients meets all premises, and its programs have dealers. The public test
of some round refuses all values. -/
theorem keyFewGroups : ∃ (D : Key.Design) (π : D.Picker) (X : D.setting.Profile),
    Premises D π X ∧ D.c = 6308 ∧ D.g = 563 ∧ D.base.corrupt.Nonempty ∧
    ∀ x z, X.parse x = some z → z.prog.Linked ∧ ∃ ρ, 1 ≤ ρ ∧ ρ ≤ z.prog.depth ∧ ∀ e, ¬ z.prog.test ρ e := by
  obtain ⟨D, π, X, y, _, p, -, c, g, -, -, bad, n, -⟩ := tabled 0 (c := 6308) (g := 563) le_rfl (by decide)
  refine ⟨D, π, X, p.toPremises, c, g, card_pos.1 (bad ▸ by decide), fun x z e => p.only x z e ▸ ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := p.ok.times
  have := h1 .wide
  exact ⟨⟨_, mem_filter.2 ⟨mem_univ _, (.wide, ⟨0, n⟩, D.takes 0), show 0 < D.g by omega, rfl⟩⟩, D.times.high, by omega,
    show _ ≤ D.times.depth by omega, Key.Tests.few_refused (by omega) y⟩
/-- **A false bit.** In a design with 630 groups that meets all premises, some replies pass all public tests, and each holder in `C⁺`
deals a column of each family. After the round of its inputs, some replies meet the test of ties, and a change of exactly one entered
bit of this column makes the test fail. -/
theorem keyFalseBit : ∃ (D : Key.Design) (π : D.Picker) (X : D.setting.Profile),
    Premises D π X ∧ D.c = 6308 ∧ D.g = 630 ∧ D.base.corrupt.Nonempty ∧ ∀ x z, X.parse x = some z →
      (∃ e, ∀ ρ, z.prog.test ρ (z.prog.pub (z.prog.before (ρ + 1) e))) ∧
      ∀ j ∈ D.base.plus.1, ∀ F, ∃ a ∈ z.prog.numbers j, a.1 = F ∧ ∀ t r o, D.times.enter F ≤ r →
        (∃ e, π.link.Ties z.prog t e r o) ∧ ∀ i : Fin 23, i.val < Key.width F → ∀ e e', π.link.Ties z.prog t e r o →
          e' (.enter (a, i)) ≠ e (.enter (a, i)) → (∀ k, k ≠ i → e' (.enter (a, k)) = e (.enter (a, k))) →
          ¬ π.link.Ties z.prog t e' r o := by
  obtain ⟨D, π, X, y, _, p, -, c, g, -, -, bad, n, -⟩ := tabled 0 (c := 6308) (g := 630) le_rfl le_rfl
  refine ⟨D, π, X, p.toPremises, c, g, card_pos.1 (bad ▸ by decide), fun x z e => p.only x z e ▸
    ⟨Key.Tests.enough_passed p.ok.times (by omega) (by omega) y, fun j hj F => ?_⟩⟩
  obtain ⟨d, rfl⟩ := p.onto j
  have used : D.Used (F, ⟨0, n⟩, d) := by
    cases F
    exacts [show 0 < D.g by omega, show 0 < D.g * 5 by omega]
  exact ⟨(F, ⟨0, n⟩, d), mem_filter.2 ⟨mem_univ _, used, rfl⟩, rfl, fun t r o late => ⟨Key.Tests.true_bits π t r o,
    fun i hi e e' tie ne eq => Key.Tests.false_bit π p.get late used hj hi ne eq tie⟩⟩
end ExactSeeds.Prep.Witness
