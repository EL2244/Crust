import MoulinHelped.Witness.PackedControls.WalkRounds
open MoulinHelped.Witness
noncomputable section
namespace MoulinHelped.Packed.Ablation.Walk
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinHelped.Ablation.Game (Member answerC stepC)
variable {G : Setup} {U : Above G}

theorem start_eqC (mem : Member) (lock : Bool) (ρ : Task G → Plan) (μ : Mode G (Laws U)) (w : World G) (s : U.σ) (j : Party G)
    (t : Task G) (ht : t.Ok) (hj : j ∈ (t.parties ∪ t.receivers) \ G.corrupt) (hn : w.runs.length < G.maxRuns)
    (hs : (μ.takes t j).run s = PMF.pure (true, s))
    (hc : t.IsLeader j → w.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = t.cap.1) < t.cap.2)
    {k : Broadcast G → (Party G → MoulinMajority.Vals) → PreCommit G (PrepResult G)} (hk : mem (ρ t) t j = .send {} k) :
    stepC mem lock ρ μ (.start j t) (w, s) = PMF.pure (.sent {}, { w with runs := w.runs ++ [fresh t j k] }, s) := by
  simp only [stepC, answerC, StateT.run_bind]
  rw [show StateT.run (μ.takes t j) s = (pure (true, s) : PMF _) from hs, pure_bind]
  dsimp only
  rw [if_pos ⟨ht, hj, hn, rfl, hc⟩, hk]
  simp only [World.settle, Run.send, StateT.run_pure]
  refine (PMF.pure_map _ _).trans ?_
  congr
  simp [fresh, List.set_append_right]

section Starts
variable {C : Copy} {ρ : Task G → Plan} {t : Task G} {T : Table G} {γ : ℕ → Broadcast G} {p : ℕ → Party G → Private G}
  {v : Party G → ℕ → Pair}

theorem mem_first (ok : Ok t) (j : Party G) : ∃ k, C.mem (ρ t) t j = .send {} k ∧ runC C ρ t T γ p v 0 j = fresh t j k := by
  have hd := (C.stages G t ok (ρ t) j ⟨t, []⟩ rfl).1
  obtain ⟨⟨k, hk⟩, -⟩ := hd (by simp) fun e he => test_other (by simp at he; omega)
  simp only [Transcript.gots, List.reverse_nil, List.map_nil, PartySteps.after_nil, List.length_nil, zero_add, C.one] at hk
  exact ⟨k, hk, by simp only [runC, hk]⟩

theorem starts_law (μ : Mode G (Laws U)) (s : U.σ) (ok : Ok t) (hnb : (hon t).length ≤ G.maxRuns) (hcap : 0 < t.cap.2)
    (hK : ∀ j s', (μ.takes t j).run s' = PMF.pure (true, s')) {α : Type} (k : Prog (Move G) Move.Reply α) (l : List (Party G)) :
    ∀ (c : ℕ) (w : World G), (hon t).drop c = l → w.runs = ((hon t).take c).map (runC C ρ t T γ p v 0) →
      lawWith (stepC C.mem true ρ μ) (starts t k l) (w, s) =
        lawWith (stepC C.mem true ρ μ) k ({ w with runs := (hon t).map (runC C ρ t T γ p v 0) }, s) := by
  induction l with
  | nil =>
    intro c w hl hw
    have hc : (hon t).length ≤ c := List.drop_eq_nil_iff.1 hl
    rw [List.take_of_length_le hc] at hw
    simp only [starts, ← hw]
  | cons j l ih =>
    intro c w hl hw
    have hnd : (hon t).Nodup := sort_nodup _ _
    have hcl : c < (hon t).length := by
      by_contra h; rw [List.drop_eq_nil_of_le (by omega)] at hl; cases hl
    rw [List.drop_eq_getElem_cons hcl] at hl
    obtain ⟨hj_eq, hl'⟩ := List.cons.inj hl
    have hj : j ∈ hon t := hj_eq ▸ List.getElem_mem hcl
    obtain ⟨k₀, hk₀, hr₀⟩ := mem_first (C := C) (ρ := ρ) (T := T) (γ := γ) (p := p) (v := v) ok j
    have hlen : w.runs.length = c := by rw [hw]; simp; omega
    have hjs : j ∈ (t.parties ∪ t.receivers) \ G.corrupt := by
      have := (mem_hon t).1 hj; exact mem_sdiff.2 ⟨mem_union_left _ (mem_sdiff.1 this).1, (mem_sdiff.1 this).2⟩
    have hc0 : t.IsLeader j → w.runs.countP (fun a => a.transcript.task.IsLeader a.party ∧ a.transcript.task.cap.1 = t.cap.1) < t.cap.2 := by
      intro hL
      refine lt_of_le_of_lt (le_of_eq (List.countP_eq_zero.2 fun a ha h => ?_)) hcap
      rw [hw] at ha
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
      simp only [decide_eq_true_eq, runC_dg, runC_seat] at h
      have hij : i = j := by
        have h1 := h.1; unfold Task.IsLeader at h1 hL; rw [h1] at hL; exact WithTop.coe_injective hL
      subst hij
      have hdj := List.disjoint_take_drop hnd (le_refl c)
      rw [List.drop_eq_getElem_cons hcl, hj_eq] at hdj
      exact hdj hi List.mem_cons_self
    have hst := start_eqC C.mem true ρ μ w s j t ok.task hjs (by omega) (hK j s) hc0 hk₀
    rw [starts, Walk.lawWith_ask_pure _ hst]
    rw [ih (c + 1) _ hl' (by rw [List.take_add_one, List.getElem?_eq_getElem hcl, hj_eq, hw]; simp [hr₀])]
end Starts
end MoulinHelped.Packed.Ablation.Walk
