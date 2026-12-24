import MoulinTables.Witness.Two.Wire.Rings
import MoulinTables.Witness.Two.Wire.Run.Opens
import MoulinTables.Witness.Two.Rows

/-! # The premises of the claims and of the honest run on messages hold together on two rows -/
noncomputable section
namespace MoulinTables.Two.Wire.Witness
open Clerk
open Common Common.KeyOnly SeedEngine Finset Function Classical
open MoulinTables.Two.Witness (large middle rows_ok row)
open MoulinTables.Witness (someKey key_passes)
variable {p : Profile} {R : Rings p} {C C' : Finset p.Party} {ε : ℝ}

/-- **On the rows 17 of 25 beside 8 and 7 of 10 beside 3** the profile is in bounds, rings and roles as in proofs/frazil.md meet the premises at `2^-256`, and a set
of `f` parties exists. -/
theorem premises_met : ∀ x ∈ [(large, 1), (large, 9), (middle, 1), (middle, 4)], x.1.Ok ∧
    (∃ R : Rings x.1, R.Ok (MoulinCores.bits 256) ∧ AsInText R 256 x.2) ∧ ∃ C' : Finset x.1.Party, #C' = x.1.f := by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  have some (p : Profile) (h : p.f ≤ p.N) : ∃ C' : Finset p.Party, #C' = p.f :=
    (exists_subset_card_eq (s := univ) (by simpa using h)).imp fun _ h => h.2
  have a (κ) (h : κ ≤ 8) := rings_exist large 8 256 κ (by decide) le_rfl (by decide) (by decide) (by decide) (by decide) (by norm_num [large, row])
    (by simp only [large, row]; omega)
  have b (κ) (h : κ ≤ 8) := rings_exist middle 8 256 κ (by decide) le_rfl (by decide) (by decide) (by decide) (by decide) (by norm_num [middle, row])
    (by simp only [middle, row]; omega)
  rcases hx with rfl | rfl | rfl | rfl
  exacts [⟨rows_ok.1, a 0 (by norm_num), some _ (by decide)⟩, ⟨rows_ok.1, a 8 le_rfl, some _ (by decide)⟩,
    ⟨rows_ok.2.1, b 0 (by norm_num), some _ (by decide)⟩, ⟨rows_ok.2.1, b 3 (by norm_num), some _ (by decide)⟩]

/-- **Some oracles meet `Wide` on all books.** -/
theorem wide_met (hR : R.Ok ε) (hC : C ⊆ C') (hf : #C' = p.f) : ∃ g : (z : Table R) → z.Val, ∀ B, Wide C C' g B := by
  let s : Hidden R := (fun _ => ((0, 1), 0, 0, 0), 0)
  refine ⟨fun
    | .hash (.lock v i j k) => if k = Named.bunch C C' {} s (attemptAt v i) j true then response (R := R) C' {} {} 0 (fun _ => 2 ^ 21) 0 j else 0
    | .hash (.bundle _ _ _ k) => fun _ => k | .keys _ => s.1 | .deltas _ => s.2
    | .hash (.body ..) => 0 | .hash (.first ..) => 0 | .hash (.last ..) => 0 | .hash (.row ..) => 0 | .pads _ => 0 | .coinKeys _ => 0
    | .rows .. => 0 | .tables .. => 0, fun _ _ v _ i _ hS => ?_⟩
  obtain ⟨k, k₁, k₂⟩ : ∃ k ∈ R.garblers (attemptAt v i), k ∉ C' :=
    not_subset.1 fun h => by have := card_le_card h; have := (hR.roles (attemptAt v i)).1; omega
  dsimp only
  rw [decode_congr (Z' := response (R := R) C' {} {} 0 (fun _ => 2 ^ 21) 0) fun j _ => ?_, decode_response hR hC hf hS, scale_zero, add_zero]
  · exact le_trans (by decide +kernel) (natAbs_le_size _ 0)
  · rw [if_pos (by rfl), if_neg fun e => ?_, sub_zero]
    have := congrFun e k
    simp only [wrong, Named.bunch, hiddenAt, if_pos k₁, if_pos (mem_sdiff.2 ⟨k₁, fun h => k₂ (hC h)⟩), Named.seedAt, Named.seeds, if_neg k₂, s] at this
    simp at this
/-- The named points give units that sum to 1. -/
theorem split_sums (hp : p.Ok) (hR : R.Ok ε) (hC : C ⊆ C') (hf : #C' = p.f) (m : Named R) (a : Name) : (m.split C' a).Sums C a := by
  have one {A V : Type} [CommRing A] [AddCommGroup V] (π : Points p.Party A) {s : A} (hs : π.Slot s) (pr : A →+ V) {S : Finset p.Party} (hS : #C' < #S) :
      ∑ j ∈ S \ C, pr (π.weight s S j * π.phi s C' (π.x j)) = pr 1 := by
    rw [← Points.phi_slot hs C', ← (Points.Shares.phi π s s S C').interpolate subset_rfl hS, map_sum]
    exact sum_subset sdiff_subset fun j hj n => by rw [π.phi_mem s (hC (by_contra fun c => n (mem_sdiff.2 ⟨hj, c⟩))), mul_zero, map_zero]
  obtain ⟨-, -, t₁, t₂⟩ := hp.sizes
  exact ⟨fun i => (one _ (hR.slots _).2.1 R.pr₁ (by rw [(hp.panels a).1]; omega)).trans hR.linear.2.1,
    fun i => (one _ (hR.slots _).2.2 R.pr₂ (by rw [(hp.panels a).2]; omega)).trans hR.linear.2.2.2⟩

/-- **The premises of the honest run on messages are met on both rows,** for all rings and roles in bounds, each corrupt set inside a set of `f` holders, each
two signer sets, each stock of 1 to 16 attempts and each matrix, with a key that has entries up to 4 in both parts. -/
theorem wired_met : ∀ p ∈ [large, middle], ∀ (R : Rings p) (ε : ℝ), R.Ok ε → ∀ (C C' S S' : Finset p.Party) (k r : ℕ) (A : Rho × Mat),
    C ⊆ C' → #C' = p.f → #S = p.T → #S' = p.T → 1 ≤ k → k ≤ 16 → ∃ (v : Choices p) (s : Pair) (g : (z : Table R) → z.Val),
      v.stock = k ∧ v.digits = r ∧ v.signers = S ∧ v.signers' = S' ∧ Runs C k v (A, s) ∧ Wired (R := R) C C' ε v (A, s) ∧ (∀ B, Wide C C' g B) ∧
        size s.1 = 4 ∧ size s.2 = 4 := by
  intro p hp R ε hR C C' S S' k r A hC hf hS hS' k1 k2
  have ⟨ok, u⟩ : p.Ok ∧ p.preparers = univ := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    exacts [⟨rows_ok.1, rfl⟩, ⟨rows_ok.2.1, rfl⟩]
  have := ok.sizes.2.2.2
  obtain ⟨g, wide⟩ := wide_met hR hC hf
  exact ⟨⟨k, r, S, S', [k], 0, Named.split (R := R) C' {}, 0, fun _ => List.replicate (p.T₂ - 1) 0⟩, someKey, g, rfl, rfl, rfl, rfl,
    ⟨ok, (card_le_card hC).trans hf.le, by simp [u, hS, hS'], k1, k2, le_rfl, by simp,
      fun a => ⟨split_sums ok hR hC hf _ a, by simp; omega⟩, key_passes.2.2⟩,
    ⟨hR, hC, hf, fun a => ⟨fun _ => u ▸ subset_univ _, fun _ => u ▸ subset_univ _, u ▸ subset_univ _, rfl⟩, key_passes.1.le⟩, wide,
    key_passes.1, key_passes.2.1⟩

end MoulinTables.Two.Wire.Witness
