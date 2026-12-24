import MoulinHelped.Witness.PackedCoordinator.ShowBuildTwo
import MoulinHelped.Witness.Runs.HandNfM
open Common MoulinMajority MoulinHelped.Witness
noncomputable section
namespace MoulinHelped.Packed.CoordinatorWitness.Show
open Classical Finset MoulinHelped Moulin.Proof Shared.Games
variable {G : Setup} {t : Task G} {r : ℕ → Broadcast G} {T : Table G} {δ : Party G → ℕ → Pair} {i : Party G} {Δ : Vals}

theorem said_low (hk : t.slots ≠ 0) {k : ℕ} (hk10 : k ≤ 10) :
    said t (γM t r T δ i Δ) (oM t r T δ i Δ) k = said t (Wit.γOf t r T δ) (Wit.oOf t r T δ) k := by
  funext j
  unfold said
  rw [sentAt_congr j fun e he => γM_low (by omega), oM_eq hk]

theorem past_low (hk : t.slots ≠ 0) : past t (γM t r T δ i Δ) (oM t r T δ i Δ) = past t (Wit.γOf t r T δ) (Wit.oOf t r T δ) :=
  past_congr (fun k h1 h3 => said_low hk (by omega)) fun e h1 h3 => γM_low (by omega)

theorem squared_moved (hk : t.slots ≠ 0) (h : (past t (Wit.γOf t r T δ) (Wit.oOf t r T δ)).SquaresOk t
    (said t (Wit.γOf t r T δ) (Wit.oOf t r T δ) 3)) :
    (pastM t (γM t r T δ i Δ) (oM t r T δ i Δ) i 11 Δ).SquaresOk t (saidM t (γM t r T δ i Δ) (oM t r T δ i Δ) i 11 Δ 3) := by
  rw [pastM_eq, saidM_off (by decide), past_low hk, said_low hk (by omega)]
  exact h

theorem said4_told {γ : ℕ → Broadcast G} {o : Party G → PartyState G} (hr : (γ 3).rows = fun _ _ => false) (j : Party G) :
    (said t γ o 4 j).toCoordinator = 0 := by
  simp only [said, sentAt_show (show 4 ≤ 4 from le_rfl) (by norm_num), if_true]
  funext n
  simp [Plan.audit, hr, cut]

theorem audit_moved (hG : G.Ok) (ht : Ok t) (hs : Sized t) {γ : ℕ → Broadcast G} {o : Party G → PartyState G}
    (hr : (γ 3).rows = fun _ _ => false) : ((pastM t γ o i 11 Δ).audit t (γ 3) (saidM t γ o i 11 Δ 4)).2 := by
  rw [saidM_off (by decide)]
  have h0 : (fun j => (said t γ o 4 j).toCoordinator) = fun _ => 0 := funext (said4_told hr)
  have hcard : t.f + 1 ≤ #t.holders := by have := hs.sizes.2.2.2.2.2.1; omega
  have hsub : t.holders ⊆ G.members t.committee := fun a ha => ht.task.1 (hs.sizes.2.2.2.2.2.2.1 ha)
  obtain ⟨c, hc⟩ := fit_zero_some G.point t.holders t.f
  have hc0 : c 0 = 0 := fit_zero_at _ _ (((hG.2 t.committee).1.injOn).mono fun a ha => hsub ha) (fun a _ => (hG.1 a).2) _
    hcard (fun _ _ => rfl) hc
  refine ⟨c, by rw [h0]; exact hc, fun g _ => ?_⟩
  simp [hr, hc0]
  positivity
theorem test_lists (hk : t.slots ≠ 0) {e : ℕ} (he : e = 12 ∨ e = 14 ∨ e = 16) :
    Test t (γM t r T δ i Δ) e ↔ Test t (Wit.γOf t r T δ) e := by
  have hl := γM_list (r := r) (T := T) (δ := δ) (i := i) (Δ := Δ) hk he
  rcases he with rfl | rfl | rfl
  · simp only [test_twelve, course, listed, hl]
  · simp only [test_fourteen, hl]
  · simp only [test_sixteen, course, listed, hl]

theorem goes_moved_of (hk : t.slots ≠ 0) (hg : Goes t (Wit.γOf t r T δ) 16) (h11 : Test t (γM t r T δ i Δ) 11) :
    Goes t (γM t r T δ i Δ) 16 := fun e he => by
  by_cases h10 : e ≤ 10
  · exact (test_congr fun e' he' => γM_low (by omega)).2 (hg e he)
  by_cases e11 : e = 11
  · subst e11; exact h11
  by_cases hl : e = 12 ∨ e = 14 ∨ e = 16
  · exact (test_lists hk hl).2 (hg e he)
  · exact test_other (by omega)
end MoulinHelped.Packed.CoordinatorWitness.Show
