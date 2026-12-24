import Rime.Proof.Lemmas.Sampler.Bound
import Rime.Proof.Lemmas.Sampler.WAllP
import Rime.Proof.Lemmas.Sampler.WAllQ
import Rime.Proof.Lemmas.Sampler.WAllS

namespace Rime.Lemmas.Sampler.WAll
open Rime.Lemmas.Sampler

theorem dList_nil : dList [] = one :: List.replicate 10 0 := by decide +kernel

theorem sHerm_nil (w : ℤ) (g : ℕ) : sHerm w (dList []) g = one := by
  rw [sHerm_eq, dList_nil]
  have key := foldl_range'_inv (hStep w (one :: List.replicate 10 0) g) (fun _ st => st.2.2 = one) 19 1
    (one, (g : ℤ) * w, one) rfl ?_
  · exact key
  · intro n st hn1 _ hs
    simp only [hStep]
    split_ifs
    · have hk : (one :: List.replicate 10 (0 : ℤ)).getD ((n + 1) / 2) 0 = 0 := by
        obtain ⟨k, hk⟩ : ∃ k, (n + 1) / 2 = k + 1 := ⟨(n + 1) / 2 - 1, by omega⟩
        rw [hk, List.getD_cons_succ, List.getD_eq_getElem?_getD, List.getElem?_replicate]
        split_ifs <;> simp
      rw [hk, hs]
      simp [mulF]
    · exact hs

theorem wrange : WRange := by
  intro num den hden hlo hhi
  rcases Nat.eq_zero_or_pos (ladderJ num den) with hj | hj
  · exact w_j0 hden hlo hj
  · have hw0 := (w_j1 hden hhi hj).1
    obtain ⟨h19, -⟩ := w_consts hden hhi hj
    refine ⟨hw0, ?_⟩
    have hone : (0 : ℝ) < one := by exact_mod_cast one_pos'
    have : (wInv num den (ladder num den) : ℝ) ≤ ((4 * one : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this

theorem spos : SPos := by
  intro num den hden hlo hhi g _ hcut
  rcases Nat.eq_zero_or_pos (ladderJ num den) with hj | hj
  · have hm : ladder num den = [] := List.eq_nil_of_length_eq_zero (by rw [ladder_length, hj])
    rw [hm, sHerm_nil]; exact one_pos'
  · obtain ⟨h19, hgw⟩ := w_consts hden hhi hj
    have hcut' : g ^ 2 * 4 ^ ladderJ num den * den ≤ 144 * num := by
      simpa [inCut, ladder_length] using hcut
    have hw0 := (w_j1 hden hhi hj).1
    obtain ⟨-, hd⟩ := dList_bounds (ladder num den) (ladder_le num den)
    exact sHerm_pos hw0 (hgw g hcut') h19 hd

theorem weightsOK_all (num den : ℕ) (hden : 0 < den) (hlo : den ≤ 4 * num)
    (hhi : num ≤ 496 * 4 ^ 12 * den) : WeightsOK (weights num den) := by
  obtain ⟨hw0, hw4⟩ := wrange num den hden hlo hhi
  exact pgood num den (ladder num den) (qpos _ hw0 hw4) (spos num den hden hlo hhi)

theorem exact_all (num den : ℕ) (hden : 0 < den) (hlo : den ≤ 4 * num) (hhi : num ≤ 496 * 4 ^ 12 * den) :
    AliasExact (weights num den) ∧ BoundHolds num den :=
  ⟨alias_exact _ (weightsOK_all num den hden hlo hhi),
    bound_holds num den hden (alias_exact _ (weightsOK_all num den hden hlo hhi))⟩

end Rime.Lemmas.Sampler.WAll
