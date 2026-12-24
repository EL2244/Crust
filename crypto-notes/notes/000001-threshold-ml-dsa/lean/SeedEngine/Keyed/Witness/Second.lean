import SeedEngine.Keyed.Proof.Second
import SeedEngine.Keyed.Witness.Reads
import SeedEngine.Witness.ProgramGroup
/-! # From keys to streams: two sets for the proof can be chosen -/
noncomputable section
namespace SeedEngine.Keyed.Witness
open Common Finset Function Classical Setting SeedEngine.Witness

/-- **Each set that includes the corrupt holders is a choice.** For 3 to 255 holders and a program that keeps eleven products,
the premises on a set hold for each set of `f` holders that includes `C`. The program has no input, tie or tag. -/
theorem choices (Z : SeedEngine.Witness.Sizes) (U : (Group.G Z).Sets) (h : Z.corrupt ⊆ U.1) :
    ∃ c : Choice (SeedEngine.Witness.Sizes.profile (n := Group.names Z.N) (Group.parse Z) Z.N),
      c.chosen.plus = U := by
  letI c : (Group.G Z).Chosen := ⟨U⟩
  refine ⟨⟨c, fun _ => (Group.core Z).natural (Group.layout Z) 0, { Z.setting_ok _ with within := h },
    ⟨fun x y hy => ?_, by have := Z.one; have := Z.many; show 2 ≤ Z.N; omega, ⟨.two, mem_univ _⟩, Subset.rfl⟩⟩, rfl⟩
  cases hy
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := SeedEngine.Proof.Plain.plainRules _ _ _ _ 0 (Group.shape Z Z.N) (Group.plain Z)
  refine ⟨good_relaid ⟨Group.shape Z _, (Group.framed Z).separates, fun _ _ _ c => c.elim, h₁, h₂, h₃, h₄, h₅,
    fun h => absurd h not_nonempty_empty⟩ rfl rfl (.inl rfl) (SeedEngine.Proof.Plain.basesSeparate _ _ (Group.grouped Z)), ?_⟩
  exact (Exact.fields_le (G := Group.G Z) _ fun _ c => Empty.elim c).trans_eq (Fintype.card_fin _)

/-- **Two distinct choices.** If fewer than `f` holders are corrupt, there are two distinct choices whose sets meet in `C` only. -/
theorem two_choices (Z : SeedEngine.Witness.Sizes) (hf : #Z.corrupt < Z.f) :
    ∃ c c' : Choice (SeedEngine.Witness.Sizes.profile (n := Group.names Z.N) (Group.parse Z) Z.N),
      c.chosen.plus ≠ c'.chosen.plus ∧ c'.chosen.plus.1 ∩ c.chosen.plus.1 = Z.corrupt := by
  obtain ⟨U, hU, -⟩ := Proof.furtherSet (Group.G Z) Z.within (by simpa using Z.many)
  obtain ⟨c, hc⟩ := choices Z Z.plus Z.within
  obtain ⟨c', hc'⟩ := choices Z U (by have : Z.corrupt = U.1 ∩ Z.plus.1 := hU.symm; rw [this]; exact inter_subset_left)
  refine ⟨c, c', ?_, by rw [hc, hc']; exact hU⟩
  rw [hc, hc']
  rintro rfl
  have : Z.plus.1 ∩ Z.plus.1 = Z.corrupt := hU
  rw [inter_self] at this
  have h2 : #Z.plus.1 = Z.f := Z.plus.2
  rw [this] at h2
  omega

/-- **The premises of `TwoSetsAtSize` on setting, profile and keys can be met** with two distinct sets, if fewer than `f` holders are corrupt. -/
theorem atSize_met (Z : SeedEngine.Witness.Sizes) (hf : #Z.corrupt < Z.f) :
    let X := SeedEngine.Witness.Sizes.profile (n := Group.names Z.N) (Group.parse Z) Z.N
    ∃ c c' : Choice X, c.chosen.plus ≠ c'.chosen.plus ∧ (∀ v ∉ Z.corrupt, v ∉ c.chosen.plus.1 ∨ v ∉ c'.chosen.plus.1) ∧
      (Group.G Z).Sized 256 ∧ (Group.G Z).Rings 256 X.used ∧ (bitKeying _).Reads X (1 / 2 ^ 300) 1 ∧
      Fintype.card (bitKeying (Group.G Z)).Key = 2 ^ 256 := by
  intro X
  obtain ⟨c, hc⟩ := choices Z Z.plus Z.within
  obtain ⟨c', out, -⟩ := Proof.secondChoice (Group.G Z) X (by simpa using Z.many) (choices Z) c
  refine ⟨c, c', fun e => ?_, out, ⟨residues_galoisField 2 256, ⟨(), ⟨rfl, residues_galoisField q 11⟩, fun _ => rfl⟩, rfl,
    (Z.setting_sizes _).2.2.2.1, (Z.setting_sizes _).2.2.2.2.1⟩, ⟨.inl rfl, fun _ _ => ⟨large.residues_eq, fun _ _ => rfl⟩⟩, bits_meet _ _⟩
  have sub : c.chosen.plus.1 ⊆ Z.corrupt := fun v hv => by
    by_contra n
    rcases out v n with a | a
    exacts [a hv, a (e ▸ hv)]
  have := card_le_card sub
  rw [c.chosen.plus.2] at this
  exact absurd hf (not_lt.2 this)

end SeedEngine.Keyed.Witness
