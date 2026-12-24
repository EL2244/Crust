import Shared.Games.Signatures.FormatZRime
open Common

noncomputable section
namespace Shared.Games.Strong
open Classical Finset Function

theorem Format.of_hints
    (hint : ∀ h : Vec 6 Bool, #{i | h i} ≤ 55 → ∃ y : Bytes, y.length = 61 ∧ unpackH true true y = some h) :
    Format := by
  intro s
  constructor
  · rintro ⟨y, hy⟩
    (rewrite [sigDecode_fun] at hy; beta_reduce at hy)
    split at hy
    · rename_i l
      obtain ⟨h, eh, rfl⟩ := Option.map_eq_some_iff.1 hy
      rw [GamesRime.Strong.unpackH_eq] at eh
      split at eh
      · rename_i t
        obtain rfl := Option.some.inj eh
        exact ⟨by rw [List.length_take, l]; rfl, Format.unpackZ_range _, Format.marks_card t⟩
      · cases eh
    · cases hy
  · rintro ⟨hc, hz, hh⟩
    obtain ⟨v, lv, ev⟩ := Format.z_bytes s.z hz
    obtain ⟨y, ly, ey⟩ := hint s.h hh
    have l : (s.ct ++ (v ++ y)).length = 3309 := by rw [List.length_append, List.length_append, hc, lv, ly]
    have d : (s.ct ++ (v ++ y)).drop 3248 = y := by
      rw [← List.append_assoc]
      exact List.drop_left' (by rw [List.length_append, hc, lv])
    refine ⟨s.ct ++ (v ++ y), ?_⟩
    (rewrite [sigDecode_fun]; beta_reduce)
    rw [if_pos l, d, ey, List.take_left' hc, List.drop_left' hc, List.take_left' lv, ev]
    rfl

end Shared.Games.Strong
