import MoulinMajority.Adaptive.Static.Proof.AlgZero
import MoulinMajority.Adaptive.Witness.Three
/-! # What a shown share is worth -/
noncomputable section
namespace MoulinMajority.Adaptive.Witness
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
theorem lookup_kept {α β γ : Type} [BEq α] [LawfulBEq α] (p : α → Prop) [DecidablePred p] (f : β → γ) {a : α} (h : p a) : ∀ l : List (α × β),
    ((l.filter fun y => p y.1).map fun y => (y.1, f y.2)).lookup a = (l.lookup a).map f
  | [] => rfl
  | (b, v) :: l => by
    by_cases e : a = b
    · subst e; simp [h]
    · by_cases u : p b <;> simp [u, List.lookup_cons, beq_false_of_ne e, lookup_kept p f h l]
theorem shows_all : ShowsAll := by
  intro G z a ha hp
  refine ⟨List.mem_map_of_mem (List.mem_filter.2 ⟨ha, by simp⟩), ?_⟩
  simp only [World.own, heldFrom, corrupt_at, Stand.history, Transcript.sid]
  cases a.transcript.past.getLast? with
  | none => rfl
  | some r =>
    simp only [Option.map_some, Option.bind_some]
    rw [lookup_kept (fun I : SessionId G => a.party ∈ I.1.parties ∪ I.1.receivers) (fun (T : Table G) i => (T a.party i, T i a.party)) (by exact hp)]
    cases z.w.tables.lookup _ <;> rfl
theorem few_points_fit_all : FewPointsFitAll := by
  intro G F ρ c v fit hb
  let _ := Bad.of F
  have ok : G.Ok := ⟨fit.1, fun r => ⟨(fit.2 r).1, by rw [corrupt_at]; exact hb r, (fit.2 r).2.2⟩⟩
  obtain ⟨z, hz⟩ := zAt_deg ok ρ
  have z0 : z 0 = 1 := by rw [← zAt_zero (G := G) ρ, hz]; simp [curve, sum_range_succ']
  refine ⟨fun k => c k + z k • (v - c 0), by simp [z0], fun j hj => ?_⟩
  have : curve (G.f ρ) z (G.point j) = 0 := (hz _).symm.trans (Z_corrupt ok (by rwa [corrupt_at]))
  simp only [curve, smul_add, sum_add_distrib, smul_smul, ← sum_smul] at this ⊢
  simp only [smul_eq_mul] at this
  rw [this, zero_smul, add_zero]
end MoulinMajority.Adaptive.Witness
