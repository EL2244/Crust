import ExactSeeds.Robust.Statement.Standard
/-! The size of the bound at the sizes of the design. -/
noncomputable section
namespace ExactSeeds.Robust.Proof
open Classical Finset Function Common Engine

theorem perCall_le {Γ : Profile} {G : Engine Γ} (h : G.Sized) : G.perCall ≤ 14 / 2 ^ 256 + 14 / 1021 ^ 26 + 2 / 8380417 ^ 11 := by
  have two : (2 : ℝ) ^ 256 ≤ Fintype.card (G.K .two) := by exact_mod_cast h.two
  unfold perCall
  rw [h.short, h.long, q]
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  gcongr
theorem le_least {Γ : Profile} {G : Engine Γ} (h : G.Sized) : 2 ^ 252 ≤ G.least := (le_inf'_iff _ _).2 fun c _ => by
  cases c
  · exact le_trans (by norm_num) h.two
  · rw [h.short]; norm_num
  · rw [h.long, q]; norm_num
set_option exponentiation.threshold 600 in
theorem boundSize : BoundSize := by
  intro Γ G n valid h ⟨chains, leaves, tops, summaries, steps, offers, roots, lists, accounts, answers⟩
  have N := valid.small
  have most := h.most
  have calls : n.calls ≤ 2 ^ 128 + 2 ^ 100 := add_le_add chains steps
  have tried : tries (Γ := Γ) n ≤ 2 ^ 128 + 255 * 2 ^ 100 := by unfold tries; gcongr
  have all : G.all n ≤ 2 ^ 146 := by
    refine le_trans (b := (11 + 2 * 2 ^ 16) * (2 ^ 128 + 2 ^ 100) + 2 ^ 140 +
      (2 ^ 128 + 255 * 2 ^ 100 + 2 ^ 100 + (255 + 1) * (2 ^ 128 + 2 ^ 100) + 2 ^ 100) + (2 ^ 128 + 2 ^ 100 + 2 ^ 100)) ?_ (by norm_num)
    unfold Engine.all
    gcongr
  have all' : (G.all n : ℝ) ≤ 2 ^ 146 := by exact_mod_cast all
  have calls' : (n.calls : ℝ) ≤ 2 ^ 128 + 2 ^ 100 := by exact_mod_cast calls
  have tried' : (tries (Γ := Γ) n : ℝ) ≤ 2 ^ 128 + 255 * 2 ^ 100 := by exact_mod_cast tried
  have roots' : (n.roots : ℝ) ≤ 2 ^ 100 := by exact_mod_cast roots
  have least' : (2 : ℝ) ^ 252 ≤ G.least := by exact_mod_cast le_least h
  have per := perCall_le h
  have pos : 0 ≤ G.perCall := by unfold Engine.perCall; positivity
  have : G.bound n ≤ 3 * (2 ^ 146) ^ 2 / 2 ^ 512 + 2 ^ 100 / 2 ^ 252 +
      (2 ^ 128 + 2 ^ 100) * (14 / 2 ^ 256 + 14 / 1021 ^ 26 + 2 / 8380417 ^ 11) + (2 ^ 128 + 255 * 2 ^ 100) / 2 ^ 256 := by
    unfold bound
    rw [h.dg, h.salt]
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    gcongr
  exact this.trans_lt (by norm_num)
end ExactSeeds.Robust.Proof
