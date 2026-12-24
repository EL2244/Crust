import MoulinMajority.Proof.FlowMove
import MoulinMajority.Proof.KeyConsistency.AboveFam
noncomputable section
namespace MoulinMajority.Key.SW
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {g : Oracles}

def PassedBy (z : Upst G) (y : Upst G) : Prop := y.1.committed = z.1.committed ∨
  ∃ (w2 : World G) (a : PrepRun G) (κ : PrepResult G) (I : SessionId G) (v : Party G → OutputShares),
    y.1 = { w2 with committed := w2.committed ++ [(I, v)] } ∧ w2.committed = z.1.committed ∧ a ∈ w2.runs ∧ a.result = some κ ∧
    a.transcript.sid = some I ∧ w2.committed.lookup I = none ∧
    (y.2.2 = true ∨ (w2.Sound Task.plan a.transcript ∧ ∃ aim ∈ (w2.ideal0 a κ).support, ∃ π, v = w2.added a κ aim π) ∨
      (v = 0 ∧ ¬ ∃ n ∈ w2.index a.transcript, n < G.maxRuns))

theorem pmf_pure_eq {α : Type} (a : α) : (pure a : PMF α) = PMF.pure a := rfl
theorem pmf_bind_eq {α β : Type} (p : PMF α) (f : α → PMF β) : p >>= f = p.bind f := rfl

abbrev μ0 (G : Setup) (g : Oracles) := mode' Task.plan (later G g) true World.ideal0 G.maxRuns
theorem drawn_support {w : World G} {d : Transcript G} {s : (later G g).σ} {y : World G × (later G g).σ}
    (h : y ∈ ((w.drawn (μ0 G g) d).run s).support) : y.1.committed = w.committed ∧ y.1.runs = w.runs := by
  unfold World.drawn at h
  split at h
  · split_ifs at h
    · simp only [StateT.run_pure, pmf_pure_eq, PMF.mem_support_pure_iff] at h; subst h; exact ⟨rfl, rfl⟩
    · simp only [StateT.run_map, PMF.monad_map_eq_map, PMF.mem_support_map_iff] at h
      obtain ⟨_, -, rfl⟩ := h; exact ⟨rfl, rfl⟩
  · simp only [StateT.run_pure, pmf_pure_eq, PMF.mem_support_pure_iff] at h; subst h; exact ⟨rfl, rfl⟩

theorem world_step (x : Move G) (z : Upst G) : ∀ r ∈ (upStep0 g x z).support, PassedBy z r.2 := by
  intro r hr
  simp only [upStep0, step] at hr
  obtain ⟨r', hr', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  cases x with
  | online y =>
    rw [answer_after] at hr'
    simp only [StateT.run_bind, StateT.run_map, StateT.run_pure, pmf_pure_eq, pmf_bind_eq, PMF.monad_map_eq_map, PMF.mem_support_bind_iff, PMF.mem_support_map_iff, PMF.mem_support_pure_iff] at hr'
    obtain ⟨_, -, rfl⟩ := hr'
    exact .inl rfl
  | look =>
    rw [answer_look] at hr'
    simp only [StateT.run_bind, StateT.run_map, StateT.run_pure, pmf_pure_eq, pmf_bind_eq, PMF.monad_map_eq_map, PMF.mem_support_bind_iff, PMF.mem_support_map_iff, PMF.mem_support_pure_iff] at hr'
    subst hr'; exact .inl rfl
  | abort c =>
    rw [answer_stop] at hr'
    simp only [StateT.run_bind, StateT.run_map, StateT.run_pure, pmf_pure_eq, pmf_bind_eq, PMF.monad_map_eq_map, PMF.mem_support_bind_iff, PMF.mem_support_map_iff, PMF.mem_support_pure_iff] at hr'
    subst hr'; left; cases z.1.runs[c]? <;> rfl
  | start j t =>
    rw [answer_start] at hr'
    simp only [StateT.run_bind, StateT.run_map, StateT.run_pure, pmf_pure_eq, pmf_bind_eq, PMF.monad_map_eq_map, PMF.mem_support_bind_iff, PMF.mem_support_map_iff, PMF.mem_support_pure_iff] at hr'
    obtain ⟨_, -, rfl⟩ := hr'
    left; split_ifs <;> rfl
  | reply c rr p =>
    rcases hh : z.1.hears c rr p with _ | y
    · rw [answer_reply_none _ _ _ hh] at hr'
      simp only [StateT.run_pure, pmf_pure_eq, PMF.mem_support_pure_iff] at hr'
      subst hr'; exact .inl rfl
    cases ha : z.1.runs[c]? with
    | none => simp [World.hears, ha] at hh
    | some a =>
    rcases y with x | k
    · rw [answer_reply_word _ _ _ ha hh] at hr'
      simp only [StateT.run_pure, pmf_pure_eq, PMF.mem_support_pure_iff] at hr'
      subst hr'; exact .inl rfl
    rw [answer_reply _ _ _ ha hh] at hr'
    simp only [StateT.run_bind, pmf_bind_eq, PMF.mem_support_bind_iff] at hr'
    obtain ⟨⟨w1, s1⟩, h1, ⟨v, s2⟩, h2, hr'⟩ := hr'
    obtain ⟨hp1, hr1⟩ := drawn_support h1
    cases k with
    | ask e _ => exact e.elim
    | fail =>
      rw [settle_fail] at hr'
      simp only [StateT.run_pure, pmf_pure_eq, PMF.mem_support_pure_iff] at hr'
      subst hr'; exact .inl hp1
    | send s k2 =>
      rw [settle_fly] at hr'
      simp only [StateT.run_pure, pmf_pure_eq, PMF.mem_support_pure_iff] at hr'
      subst hr'; exact .inl hp1
    | done κ =>
      rw [settle_done] at hr'
      set a2 : PrepRun G := { heard a rr p v with result := some κ }
      set w2 : World G := { w1 with runs := w1.runs.set c a2 }
      cases hrid : a2.transcript.sid with
      | none =>
        rw [pass_none _ _ hrid] at hr'
        simp only [StateT.run_pure, pmf_pure_eq, PMF.mem_support_pure_iff] at hr'
        subst hr'; exact .inl hp1
      | some I =>
        rw [pass_eq _ _ hrid] at hr'
        simp only [StateT.run_bind, StateT.run_map, pmf_bind_eq, PMF.monad_map_eq_map, PMF.mem_support_bind_iff,
          PMF.mem_support_map_iff] at hr'
        obtain ⟨⟨w3, s3⟩, h3, ⟨e3, s4⟩, h4, rfl⟩ := hr'
        have hs4 : s4.2 = s3.2 := by
          change (e3, s4) ∈ ((fixed g (State.enter realHooks _ s3.1)).map fun r => (r.1, r.2, s3.2)).support at h4
          obtain ⟨_, -, e⟩ := (PMF.mem_support_map_iff _ _ _).1 h4
          cases e; rfl
        have hc : c < z.1.runs.length := (List.getElem?_eq_some_iff.1 ha).1
        have hmem : a2 ∈ w2.runs := List.mem_of_getElem? (List.getElem?_set_self (by rw [hr1]; exact hc))
        unfold World.firstAt at h3
        split_ifs at h3 with hl
        · simp only [StateT.run_pure, pmf_pure_eq, PMF.mem_support_pure_iff, Prod.mk.injEq] at h3
          obtain ⟨rfl, rfl⟩ := h3
          exact .inl hp1
        · simp only [StateT.run_map, PMF.monad_map_eq_map, PMF.mem_support_map_iff] at h3
          obtain ⟨⟨v', s'⟩, h5, e5⟩ := h3
          simp only [Prod.mk.injEq] at e5
          obtain ⟨rfl, rfl⟩ := e5
          refine .inr ⟨w2, a2, κ, I, v', rfl, hp1, hmem, rfl, hrid, Option.not_isSome_iff_eq_none.1 hl, ?_⟩
          change s4.2 = true ∨ _
          rw [hs4]
          dsimp only [mode'] at h5
          split_ifs at h5 with hs hi
          · left
            change (v', s') ∈ (pure (0, (later G g).lose s2) : PMF _).support at h5
            rw [pmf_pure_eq, PMF.mem_support_pure_iff] at h5
            cases h5; rfl
          · right; left
            refine ⟨by simpa using hs, ?_⟩
            change (v', s') ∈ (PMF.map (·, s2) _).support at h5
            obtain ⟨v'', hv, e⟩ := (PMF.mem_support_map_iff _ _ _).1 h5
            cases e
            simp only [pmf_bind_eq, pmf_pure_eq, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hv
            obtain ⟨aim, haim, π, -, rfl⟩ := hv
            exact ⟨aim, haim, π, rfl⟩
          · right; right
            simp only [StateT.run_pure, pmf_pure_eq, PMF.mem_support_pure_iff, Prod.mk.injEq] at h5
            exact ⟨h5.1, hi⟩
end MoulinMajority.Key.SW
