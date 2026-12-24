import MoulinMajority.Witness.PackedControls.GameCoverGuess
import MoulinMajority.Witness.PackedControls.GameCoverRealLaw
import MoulinMajority.Witness.PackedControls.GameCoverTrue
import MoulinMajority.Witness.PackedControls.GameCoverValue
import MoulinMajority.Witness.PackedControls.WalkOwn
open MoulinMajority.Witness
noncomputable section
namespace MoulinMajority.Packed.Ablation.Game.Cover
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinMajority.Packed.Ablation.Walk (hon num runC γC pC oC ridC histK hubBuild buildS saidC WorldAt)

variable {T : Table Gc} {δ : Party Gc → ℕ → Pair}

theorem ysOf_congr {γ γ' : ℕ → Broadcast Gc} (h : γ 11 = γ' 11) : ysOf tc γ = ysOf tc γ' := by
  simp only [ysOf, got, h]

theorem three_cases : ∀ j : Party Gc, j ∈ three → j = s0 ∨ j = s1 ∨ j = s2 := by decide

theorem ownT_heard (a : PrepRun Gc) (r : Broadcast Gc) (p : Private Gc) (κ : PrepResult Gc) (ht : a.transcript.task = tc)
    (hl : a.transcript.past.length = 17) : ownT T { Witness.heard a r p a.own.2 with result := some κ } = ownT T a := by
  have hk : tc.slots ≠ 0 := tcPack.packed
  have hh : a.transcript.task.receives 17 a.own.1.received p.received = a.own.1.received := by
    rw [ht]
    funext b i x
    refine hands_keep hk ?_ _ _ i
    rcases Nat.lt_or_ge x (place tc b (17 + 1)) with h | h
    · exact .inl h
    · exact .inr (by rw [← place_high (show 11 ≤ 18 by omega)]; exact h)
  simp only [ownT, Witness.heard, hl, show (17 : ℕ) ≠ 0 by decide, if_false, hh]

theorem ownT_kept (j : Party Gc) : ownT T (keptT T δ j) = ownT T (runT T δ 17 j) :=
  ownT_heard _ _ _ _ (by rw [Walk.runC_dg]) (by rw [Walk.runC_dg_len])

theorem true17 (hun : ¬ Unlucky tc (values tc (pointsOf tc (oT bareCopy T δ)))) :
    TrueUpTo tc (γT T δ) (oT bareCopy T δ) 17 ∧ Shaped tc (γT T δ) ∧ Goes tc (γT T δ) 17 := by
  have ht := tcPack
  have hs := sizes Gc tc ht
  have go := goesB_all (r := rc) (T := T) (K := Kc) (δ := dRound δ) ht hu_tc kc_swap hs rc3 hun
  have T2 : TrueUpTo tc (γB tc rc T Kc (dRound δ)) (oB tc rc T Kc (dRound δ)) 2 :=
    trueB_succ ht hu_tc kc_swap hs rc3 (N := 1) (by omega) (go 1 (by omega)) (fun h => absurd h (by omega))
  have S : Shaped tc (γB tc rc T Kc (dRound δ)) := shapes Gc tc ht _ (go 3 (by omega) 3 le_rfl)
  exact ⟨trueB_succ ht hu_tc kc_swap hs rc3 (N := 16) (by omega) (go 16 (by omega)) (fun _ => ⟨T2, S⟩), S, go 17 le_rfl⟩

theorem guess_true (hun : ¬ Unlucky tc (values tc (pointsOf tc (oT bareCopy T δ))))
    (h0 : ∀ e < Packed.roots tc, (pointsOf tc (oT bareCopy T δ) false bad (rest tc false + e)).1 ≠ 0) :
    guessC bareCopy (histT T δ) = (firstTold (ysOf tc (γT T δ)), (outs tc (γT T δ)).shared (.noise (firstTold (ysOf tc (γT T δ)))) 0
      (values tc (pointsOf tc (oT bareCopy T δ)))) := by
  obtain ⟨T17, S, hgo⟩ := true17 hun
  have HB := Walk.hub_build (C := bareCopy) tcPack hgo (gvAlike_bare tc) (bad_round δ) (hb := histT T δ)
    (N := 18) le_rfl (fun e h1 he j hj => by simp [histK, hj, h1, he]) 17 (by omega)
  have hγ : (buildS tc rc T Kc (dRound δ) 0 (saidC tc bareCopy) (bareGives tc) 17).1 11 = γT T δ 11 :=
    (Walk.buildS_fst_le tc rc T Kc (dRound δ) 0 _ _ (show 11 ≤ 17 by omega) (show 17 ≤ 18 by omega)).symm
  have ho : (buildS tc rc T Kc (dRound δ) 0 (saidC tc bareCopy) (bareGives tc) 17).2 bad = oT bareCopy T δ bad := by
    rw [oT, Walk.oC_eq]
  have e1 : (guessC bareCopy (histT T δ)).1 = firstTold (ysOf tc (γT T δ)) := by
    unfold guessC; dsimp only
    rw [HB.1, ysOf_congr hγ]
  have e2 : (guessC bareCopy (histT T δ)).2 = guessOf tc.row tc.attempts (ysOf tc (γT T δ))
      (signsRead (histT T δ) (oT bareCopy T δ bad)) (firstTold (ysOf tc (γT T δ))) := by
    unfold guessC; dsimp only
    rw [HB.1, HB.2 bad (Finset.mem_singleton_self _), ho, ysOf_congr hγ]
  refine Prod.ext e1 ?_
  rw [e2, coin_true T17 hun]
  unfold guessOf
  rw [Prog.batchFirst_local tc.row (ysOf tc (γT T δ)) (by decide) (by decide) (E := signsRead (histT T δ) (oT bareCopy T δ bad))
    (E' := signsOf tc (values tc (pointsOf tc (oT bareCopy T δ)))) (fun n hn => signsRead_true T17 S (histT T δ)
      (fun j hj => by
        have hjo : j ∈ tc.parties \ Gc.corrupt := mem_sdiff.2 ⟨hu_tc j, fun h => hj (Finset.mem_singleton.1 h)⟩
        simp [histK, hjo, Walk.histC]; rfl) h0 hn) 0]
end MoulinMajority.Packed.Ablation.Game.Cover
