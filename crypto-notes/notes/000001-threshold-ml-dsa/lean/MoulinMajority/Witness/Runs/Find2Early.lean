import MoulinMajority.Witness.Runs.CorruptQuad
import MoulinMajority.Witness.Runs.Find2Calm
import MoulinMajority.Witness.Runs.WalkFirst
noncomputable section
namespace MoulinMajority.Witness
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common

theorem quad_make_ok : (Task.keygen 0 : Task quad).Ok := by
  refine ⟨subset_rfl, ?_, ?_, trivial⟩
  · show (quad.members 0).Nonempty; rw [quad_on0]; exact univ_nonempty_iff.2 ⟨⟨0, by decide⟩⟩
  · show quad.threshold 0 ≤ #(quad.members 0); rw [quad_on0]; show 3 ≤ #(univ : Finset (Fin 4)); simp

theorem key_earlyC_of (planned : Planned) (t : Task quad) (htm : t = .keygen 0) (T : Table quad) (δ : Row → ℕ → Pair)
    (r : ℕ → Broadcast quad) (hT : ∀ j c, c ∈ quad.corrupt → T j c = 0 ∧ T c j = 0)
    (hδ : ∀ row : Row, δ row ∈ (Moulin.Engine.nth <$> each 64 fun _ => dither row).support)
    (hnonce : ∀ j ∈ hon (Task.keygen 0 : Task quad), (r 0).nonces j = .inl (numberedC (.keygen 0) 0 j) ∧
      ∀ j' i, (r 0).nonces j' = .inl i → i < 3)
    (haud : (r 2).audited = ∅) (hb : ¬ Find.Bad t (Find.totals t (own' t T δ))) (hgood : ProgramSure t (own' t T δ)) :
    ∃ N κ, KeyEarlyC T δ r N fun _ => κ := by
  have ht : t.Ok := htm ▸ quad_make_ok
  have hn : t.receivers = ∅ := by rw [htm]; rfl
  have htr : t.attempts = 0 := by rw [htm]; rfl
  have hk : t.slots = 0 := by rw [htm]; rfl
  obtain ⟨N, κ, h1, -, hd, hmin⟩ := first_new planned quad_ok t ht hn T δ r
    (by rw [haud, htr]; exact ⟨rfl, empty_subset _⟩) hb hgood
  have hcalm := calm_of_firstC t T δ r hT hn (fun _ => κ) (fun j hj => hd j (mem_sdiff.1 hj).1)
    (fun n hn' j hj => hmin n hn' j (mem_sdiff.1 hj).1)
  subst htm
  exact ⟨N, κ, ⟨hδ, h1, hcalm, fun j hj => hd j (mem_sdiff.1 hj).1, hnonce⟩⟩
end MoulinMajority.Witness
