import MoulinHelped.Witness.Controls.Spec
noncomputable section
namespace MoulinHelped.Ablation
open Classical Finset Function Shared.Games Moulin.Proof

theorem answer_stop {G : Setup} (ρ : Task G → Plan) (μ : Mode G Id) (w : World G) (c : ℕ) :
    (Id.run (answer ρ μ (.abort c) w)).1 = stopped true w c := by
  unfold stopped
  rcases h : w.runs[c]? with _ | a
  · simp [answer, h]
  · simp only [answer, h]
    rcases hlog : a.log.head? with _ | ⟨s, b⟩
    · simp only [Option.mem_def, reduceCtorEq, false_implies, implies_true, and_true]; rfl
    · rcases hs : s.step <;> simp [hs]

theorem stopped_locked {G : Setup} (w : World G) (c : ℕ) (a : PrepRun G) (h : w.runs[c]? = some a)
    (h1 : a.wait.isSome) (h2 : a.transcript.task.attempts ≠ 0) (h3 : a.transcript.past ≠ []) (hl : ∃ y ∈ a.log.head?, y.1.step matches .commit) :
    stopped true w c = .quiet ∧ stopped false w c = .disclosed (w.own a).streams a.own.2 := by
  obtain ⟨y, hy, hs⟩ := hl
  constructor
  · simp only [stopped, h]
    rw [if_neg]
    rintro ⟨-, -, -, h4⟩
    exact h4 trivial y hy hs
  · simp only [stopped, h]
    rw [if_pos ⟨h1, h2, h3, fun h => absurd h Bool.false_ne_true⟩]

theorem keys_agree {G : Setup} (S : SessionView G) {i j : Party G} (hij : i ≠ j) (hC : ∀ k ∉ G.corrupt, k = i ∨ k = j)
    {T T' : Table G} (hA : Agree j T T') {k : Party G} (hk : k ≠ i) : (S.holds T' i).streams k = (S.holds T i).streams k := by
  simp only [SessionView.holds]
  by_cases h : k ∈ G.corrupt
  · simp only [if_pos h]
  · simp only [if_neg h]
    obtain rfl : k = j := (hC k h).resolve_left hk
    obtain ⟨e1, e2⟩ := hA i hij
    rw [e1, e2]

theorem learns : Learns := by
  intro G S i j b hij hC hs T T' hA
  unfold Plan.points
  split_ifs with hi
  · congr 1
    funext k
    by_cases hk : k = i
    · simp only [if_pos hk]
      unfold PartyState.curve MoulinMajority.through
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm' : m ≠ i := fun e => hs (by rw [List.mem_toFinset] at hm; rwa [e] at hm)
      dsimp only
      rw [keys_agree S hij hC hA hm']
    · simp only [if_neg hk]
      rw [keys_agree S hij hC hA hk]
      rfl
  · rfl

theorem showAfterLock : ShowAfterLock :=
  ⟨fun _ ρ μ w c => answer_stop ρ μ w c, fun _ w c a h h1 h2 h3 hl => stopped_locked w c a h h1 h2 h3 hl, learns⟩

theorem ownRid : OwnRid := by
  intro G w w' c a h h' hT
  simp only [stopped, h, h', World.own, hT]
end MoulinHelped.Ablation
