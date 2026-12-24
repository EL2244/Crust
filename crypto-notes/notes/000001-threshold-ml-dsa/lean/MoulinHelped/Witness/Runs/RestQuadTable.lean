import MoulinHelped.Witness.Runs.HandNfZ
import MoulinHelped.Witness.Runs.KeyVal
open MoulinMajority
noncomputable section
namespace MoulinHelped.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
variable {G : Setup}

theorem exists_totalsC (hS : Shifts) (hG : G.Ok) (t : Task G) (ht : t.Ok) (hn : t.receivers = ∅) (hF : t.plan.Fits t)
    (δ : Row → ℕ → Pair) (d : ℕ → Moulin.Fp) :
    ∃ T : Table G, (∀ j c, c ∈ G.corrupt → T j c = 0 ∧ T c j = 0) ∧ (∀ i j, T i j .online = 0) ∧
      ∀ n < (t.plan.count t false).1, Find.totals t (own' t T δ) false n = d n := by
  obtain ⟨shift, hu, hmove⟩ := hS G t false hG ht
  let v : Vals := fun n => (d n, 0)
  let S : SessionView G := ⟨t, t.plan, fun j => (⟨fun _ => none, 0, ∅⟩, dithOf t δ j)⟩
  obtain ⟨hpts, -⟩ := hmove S rfl hF (fun i _ j _ _ => ⟨rfl, rfl⟩) 0 v
  refine ⟨honestPart (0 + shift v), fun j c hc => by simp [honestPart, hc], fun i j => ?_, fun n hlt => ?_⟩
  · unfold honestPart
    split_ifs
    · rfl
    · show (0 : Fin (2 ^ 21) → Twin) + shift v i j .online = 0
      rw [hu v i j .online (by intro h; cases h) (by intro h; cases h), add_zero]
  have hhon : ∀ j ∉ G.corrupt, (own' t (honestPart (0 + shift v)) δ j).streams = (S.holds (0 + shift v) j).streams := by
    intro j hj; funext i
    by_cases hi : i ∈ G.corrupt <;> simp [SessionView.holds, own', ownOf, honestPart, S, hi, hj]
  have hcor : ∀ j ∈ G.corrupt, (own' t (honestPart (0 + shift v)) δ j).streams = fun _ => (0, 0) := by
    intro j hj; funext i; simp [own', ownOf, honestPart, hj]
  have hzero : ∀ j, (S.holds 0 j).streams = fun _ => (0, 0) := by
    intro j; funext i
    by_cases hi : i ∈ G.corrupt
    · simp only [SessionView.holds, S, hi, if_true]; rfl
    · simp [SessionView.holds, S, hi]
  have hhand : ∀ j, (own' t (honestPart (0 + shift v)) δ j).received false = 0 := by
    intro j; funext i
    have h2 : (own' t (honestPart (0 + shift v)) δ j).received false i =
        t.plan.entry t i (own' t (honestPart (0 + shift v)) δ i) false j := rfl
    rw [h2]
    by_cases hi : i ∈ G.corrupt
    · exact entry_zeroK t t.plan i j _ (hcor i hi) false
    · rw [entry_congr t t.plan i (hhon i hi), (hpts i hi).1]
      exact entry_zeroK t t.plan i j _ (hzero i) false
  have hland : t.land false = t.committee := by cases t <;> rfl
  have hpt : ∀ j ∈ t.core false, t.plan.points t j (own' t (honestPart (0 + shift v)) δ j) false =
      vanishing t.committee j • cut (t.plan.count t false) v := by
    intro j hj
    have hjs : j ∈ t.dealtTo false := List.mem_toFinset.1 (core_sub t false hj)
    have hjC : j ∉ G.corrupt := by
      simp only [Task.core, List.mem_toFinset] at hj
      simpa using (List.mem_filter.1 (List.mem_of_mem_take hj)).2
    rw [points_congr t t.plan j (hhon j hjC) (hhand j), (hpts j hjC).2 hjs,
      points_zeroK t t.plan j _ (hzero j) (fun _ _ => rfl) false, zero_add, hland]
  have hsub : t.core false ⊆ G.members t.committee := fun j hj =>
    ht.1 (((Find.seats_facts hG ht hn).2.2.2.2 false).2.2.2.1 j (List.mem_toFinset.1 (core_sub t false hj)))
  simp only [Find.totals]
  rw [through_congr' G.point hpt, through_Z_smul hG hsub (Find.core_card hG ht hn false).ge]
  simp [cut, hlt, v]
end MoulinHelped.Witness
