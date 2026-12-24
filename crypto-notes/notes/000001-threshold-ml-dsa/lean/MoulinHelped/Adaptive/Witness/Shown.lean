import MoulinHelped.Adaptive.Witness.Three
/-! # What a shown share is worth -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common

theorem shown_share_is_no_win : ShownShareIsNoWin := ⟨three, three_fit, fun g s rng hb => by
  obtain ⟨xs, z, key, c, hp, h0, hk, home, calm, -⟩ := key_three g s rng hb
  refine ⟨xs, z, key, c, hp, h0, hk, ⟨0, by rw [home, three_members]; exact mem_univ _⟩, fun j hj => ?_⟩
  obtain ⟨no, hno⟩ := List.getElem?_of_mem ((hk.2.2 j hj _).2 rfl)
  refine ⟨no, _, hno, Path.fall (may_three h0 j), fun o ho onMu => ⟨?_, ?_⟩⟩
  · have cn : z.Counts o := ⟨calm.capped, fun y hy => calm.stored y (List.mem_of_getElem? hy)⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl <;> simp [stock, Stand.wins, if_pos cn, adversaryWins, hno, Win.Stock] <;> rfl
  · rw [stock, Up.fixed_map, (signed_is_no_win three (z.without j) g no _ hno).2 (by simp [without_fallen]) onMu o
      (by simp only [List.mem_cons, List.not_mem_nil, or_false] at ho; rcases ho with rfl | rfl <;> rfl), PMF.pure_map]
    rfl⟩
end MoulinHelped.Adaptive.Witness
