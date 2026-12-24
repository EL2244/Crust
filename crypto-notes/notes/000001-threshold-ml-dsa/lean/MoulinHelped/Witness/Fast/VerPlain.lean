import MoulinHelped.Proof.Simulation.ShapeDigest
import MoulinHelped.Witness.Runs.Find2Calm
import MoulinHelped.Witness.Runs.MoreSigEarly
open MoulinMajority MoulinHelped.Witness.More
noncomputable section
namespace MoulinHelped.Fast.Witness
open Classical Finset Function MoulinHelped MoulinHelped.Witness MoulinHelped.Witness.More Shared.Games Moulin.Proof Common
variable {G : Setup}

theorem exists_plainC (hS : Shifts) (hG : G.Ok) (t : Task G) (ht : t.Ok) (hn : t.receivers = ∅) (hF : t.plan.Fits t)
    (δ : Row → ℕ → Pair) (d : ℕ → Moulin.Fp) : ∃ T : Table G, More.Plain T ∧ (∀ j c, c ∈ G.corrupt → T j c = 0 ∧ T c j = 0) ∧
      ∀ n < (t.plan.count t false).1, Find.totals t (own' t T δ) false n = d n := by
  obtain ⟨shift, hu, hmove⟩ := hS G t false hG ht
  let v : Vals := fun n => (d n, 0)
  let S : SessionView G := ⟨t, t.plan, fun j => (⟨fun _ => none, 0, ∅⟩, dithOf t δ j)⟩
  obtain ⟨hpts, -⟩ := hmove S rfl hF (fun i _ j _ _ => ⟨rfl, rfl⟩) 0 v
  refine ⟨honestPart (0 + shift v), fun i j u h1 h2 => ?_, fun j c hc => by simp [honestPart, hc], fun n hlt => ?_⟩
  · unfold honestPart
    split_ifs
    · rfl
    · show (0 : Fin (2 ^ 21) → Twin) + shift v i j u = 0
      rw [hu v i j u h1 h2, add_zero]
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

variable {t : Task G} {T : Table G} {δ : Row → ℕ → Pair} {r : ℕ → Broadcast G} {N : ℕ} {w : World G}
theorem told_runAtC (hC : ∀ j c, c ∈ G.corrupt → T j c = 0 ∧ T c j = 0) (hn : t.receivers = ∅) (hw : w.Sane Task.plan) (hN : 3 ≤ N)
    {j : Party G} (hj : runAt t T δ r N j ∈ w.runs) (hT : w.tables.lookup (rid₀ t T δ r) = some T) (hk : t.slots = 0) :
    ∀ y ∈ (runAt t T δ r N j).log.reverse[2]?, y.2.toCoordinator = t.plan.roundingMessage t j (own' t T δ j) := by
  intro y hy
  obtain ⟨c, hc⟩ := List.mem_iff_getElem?.1 hj
  have hs := (hw.runs c _ hc).sent
  have hlen : 2 ≤ (runAt t T δ r N j).transcript.gots.length := by
    simp only [runAt_dg, Transcript.gots, D, List.length_map, List.length_reverse, L_length]; omega
  obtain ⟨a, b, γ, e⟩ : ∃ a b γ, (runAt t T δ r N j).transcript.gots = a :: b :: γ := by
    match (runAt t T δ r N j).transcript.gots, hlen with
    | a :: b :: γ, _ => exact ⟨a, b, γ, rfl⟩
  obtain ⟨s, h2, hb⟩ := third_told hn j a b γ
  rw [e, steps, runAt_seat, runAt_dg, show (D t T δ r N).task = t from rfl] at hs
  rw [← hs, List.getElem?_map, Option.mem_def.1 hy] at h2
  obtain rfl : y.1 = s := Option.some.inj h2
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have ho : w.own (runAt t T δ r (n + 1) j) = own' t T δ j := by
    rw [← own_ge_twoC t T δ r hC (n := n + 1) (by omega) j hk]
    simp only [World.own, ownT, runAt_dg, D_rid, Option.bind_some, hT, Option.getD_some]
  rw [hw.seen _ hj y (List.mem_reverse.1 (List.mem_of_getElem? hy)), ho, hb]

theorem dy_zeroC (hC : ∀ j c, c ∈ G.corrupt → T j c = 0 ∧ T c j = 0) (hn : t.receivers = ∅) (hP : More.Plain T) (hw : w.Sane Task.plan)
    (hN : 3 ≤ N) (hj : ∀ j ∉ G.corrupt, runAt t T (fun _ => 0) r N j ∈ w.runs)
    (hT : w.tables.lookup (rid₀ t T (fun _ => 0) r) = some T) {d : Transcript G} (ht : d.task = t)
    (hs : (D t T (fun _ => 0) r N).past <:+ d.past) (n : ℕ) (hk : t.slots = 0) : dy w d n = 0 := by
  refine sum_eq_zero fun i _ => ?_
  by_cases hi : i ∈ G.corrupt
  · cases h : w.peerRun d i with
    | none => rfl
    | some a =>
      obtain ⟨ha, e, -⟩ := mate_spec h
      obtain ⟨c, hc⟩ := List.mem_iff_getElem?.1 ha
      exact absurd (e ▸ hi) (mem_sdiff.1 (hw.runs c a hc).task.2).2
  rw [mate_runAt hw hN (hj i hi) ht hs, Option.elim_some]
  cases h : (runAt t T (fun _ => 0) r N i).log.reverse[2]? with
  | none => rfl
  | some y => rw [Option.elim_some, told_runAtC hC hn hw hN (hj i hi) hT hk y h, hP.field (t := t) i hk]; rfl
end MoulinHelped.Fast.Witness
