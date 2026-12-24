import MoulinHelped.OneBatch.Statement
import MoulinHelped.Witness.Runs.Open
/-! # A batch that ends in blame -/
noncomputable section
namespace MoulinHelped.OneBatch
open Classical Finset Shared.Games Moulin.Proof Common MoulinHelped.Further MoulinHelped.Witness
open Moulin.Base Moulin.Base.Four.Wit.Walk

theorem blames : Blames := by
  obtain ⟨g, T, δ, r, N, κ, wd, M, key, hg, he, hl⟩ := quad_values_of planned (quadAlgebra_of (quadAlgebra2_of quad_algebra3))
  obtain ⟨xs, w, s, hp, hlen, hruns, hst, hrep⟩ := keys_stateX' pins he hl
  have hcap : w.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = (tq key).cap.1) = 0 := by
    rw [List.countP_eq_zero]; intro a ha; simp [hruns a ha, Task.cap]
  have hC : quad.corrupt = {⟨0, by decide⟩} := rfl
  have hok : (tq key).Ok := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · show (tq key).parties ⊆ quad.members key.committee; rw [hl.home, quad_on0]; exact subset_univ _
    · rw [tq_old]; exact ⟨_, mem_insert_self _ _⟩
    · refine ⟨?_, ?_, ?_⟩
      · show quad.minBatch key.committee ≤ #(tq key).parties; rw [tq_old, hl.home]; rfl
      · show #({1, 2, 3} : Finset ℕ) = quad.threshold key.committee; rfl
      · show ({1, 2, 3} : Finset ℕ) ⊆ (tq key).parties.image quad.point; rw [tq_old]; decide
    · show 4 ≤ 4 ∧ 4 ≤ 32 ∧ 4 ∣ 4 ∧ (0 = 0 ∧ 0 = 0 ∨ _); exact ⟨le_rfl, by norm_num, dvd_rfl, .inl ⟨rfl, rfl⟩⟩
  have htk : ∀ j : Party quad, j ∈ (tq key).parties → j ∉ quad.corrupt → (later quad g).takes (tq key) j (s, false) = true := by
    intro j hj hjC
    obtain ⟨v, hv⟩ := hst j (mem_sdiff.2 ⟨by rw [quad_on0]; exact mem_univ _, hjC⟩)
    simp only [later]
    show ((s.share (tq key) j).isSome = true)
    unfold State.share
    simp only [if_pos hj, Option.isSome_map]
    exact List.find?_isSome.2 ⟨_, hv, by simp⟩
  have hs1 := htk ⟨1, by decide⟩ (by rw [tq_old]; simp [Fin.ext_iff]) (by rw [hC]; simp [Fin.ext_iff])
  have hs2 := htk ⟨2, by decide⟩ (by rw [tq_old]; simp [Fin.ext_iff]) (by rw [hC]; simp [Fin.ext_iff])
  obtain ⟨-, hwalk⟩ := path_walk g hp rfl
  let c : CorruptReply quad → List (Party quad) × Party quad × Size :=
    fun _ => ([⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩], ⟨0, by decide⟩, 4)
  refine ⟨quad, misLiars xs key, c, quad_ok, fun a => ⟨⟨⟨1, by decide⟩, by simp [c], by rw [hC]; simp [Fin.ext_iff]⟩,
    List.mem_toFinset.2 List.mem_cons_self, fun _ _ => (Nat.zero_mul _).trans_le (Nat.zero_le _)⟩, fun n => ?_⟩
  obtain ⟨y, m', z', hU, p1, p2, p3, p4, p5⟩ := batch_walk pins (T := T) he.dith xs key w s hlen hcap hok hs1 hs2 n
  have hW : Four.Wit.Walk.Under g (Law.nest (hubH (misLiars xs key)) (host (μR (G := quad))))
      ((do let a ← askCorrupt {}; (a, ·) <$> batch (c a).1 (c a).2.1 a.key (c a).2.2 n : Coordinator quad _).run {})
      ((false : (misLiars xs key).σ), GameState.init) ((misAct key, some y, false), m') ((true : (misLiars xs key).σ), z') := by
    apply hub_bind (hub_hear0 g xs key {} {} ⟨rfl, rfl⟩ GameState.init (w, s) hwalk)
    rw [← bind_pure_comp]
    exact hub_bind hU (.ret _)
  have ha := walk_nest (misLiars xs key) g _ _ _ _ _ _ hW
  refine chance_pos_walk _ _ g hg (a := ⟨key, c (misAct key), some y, m'.missed⟩) (z' := z') ?_ ?_
  · unfold told
    exact Four.Wit.Walk.Under.map (fun y : ((CorruptReply quad × Option (Finding quad) × Bool) × CoordRuns quad) × Bool =>
      Told.mk y.1.1.1.key (c y.1.1.1) y.1.1.2.1 y.1.2.missed) ha
  convert Walk.pure (O := g) true using 2
  simp only [decide_eq_true_eq]
  refine ⟨⟨(tq_eq key).subst (motive := Task.Ok) hok, y, rfl, p1, p4, p2, p3⟩, ⟨1, by decide⟩, p5 ▸ hrep _ (mem_sdiff.2 ⟨by rw [quad_old]; exact mem_univ _, ?_⟩)⟩
  rw [hC]; simp [Fin.ext_iff]
end MoulinHelped.OneBatch
