import Refine.MoulinMajorityFull.Proof.LevelPaceSession
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Level
open Classical Finset Shared.Games Moulin.Proof Common
open Refine.MoulinMajorityFull.Coordinator
variable {G : Setup} (K : Kem)

theorem mc_turn (h : Session G) (hf : SFit h) : MC h.turn (jobCost 33) fun r => SFit r.2 := by
  unfold Session.turn
  have post : ∀ r : Bool × Session G, SFit r.2 → MC (match r with | (ok, h) => pure (if ¬ ok = true then (none, h) else
      if h.round.isSome = true ∧ h.live = true then (some none, h) else (h.done.map some, { h with done := none })) :
      Mo (Option (Option Turn) × Session G)) 0 fun r => SFit r.2 := by
    rintro ⟨ok, h'⟩ ⟨hT, hJ, hO, hTa, hL, hLog, hI, hR⟩
    refine mc_pure ?_
    split_ifs
    · exact ⟨hT, hJ, hO, hTa, hL, hLog, hI, hR⟩
    · exact ⟨hT, hJ, hO, hTa, hL, hLog, hI, hR⟩
    · exact ⟨hT, hJ, hO, hTa, hL, hLog, hI, hR⟩
  dsimp only
  refine mc_ite ?_ ?_
  · exact ((mc_runOn h hf none).bind post).mono (by omega) (fun _ e => e)
  · exact ((mc_pure (c := 0) (a := (true, h)) (Q := fun r => SFit r.2) hf).bind post).mono (by omega) (fun _ e => e)
theorem mc_land (h : Session G) (hf : SFit h) (F : Round G) : MC (h.land F) (jobCost 33) fun r => SFit r.2 := by
  unfold Session.land
  split
  · exact mc_pure hf
  · obtain ⟨hT, hJ, hO, hTa, hL, hLog, hI, hR⟩ := hf
    have hf' (own : Log G → Party G → Option Bytes) : SFit { h with log := h.log.map fun L => L.landed (F.b.cargo h.t F.m) F.b.told (own L) } := by
      refine ⟨hT, hJ, hO, hTa, hL, fun L eL => ?_, hI, hR⟩
      rcases e0 : h.log with _ | L₀
      · rw [e0] at eL; simp at eL
      · rw [e0] at eL; simp only [Option.map_some, Option.some.injEq] at eL; subst eL
        exact hLog L₀ e0
    have dead : SFit { h with live := false } := ⟨hT, hJ, hO, .inl rfl, fun h => by simp at h, hLog, hI, hR⟩
    dsimp only
    split
    all_goals
      first
        | refine ((mc_runOn _ (hf' _) _).bind (c := jobCost 33) (c' := 0) (Q' := fun r => SFit r.2) (fun r hr => ?_)).mono (by omega) (fun _ e => e)
        | refine ((mc_pure (c := 0) (Q := fun r : Bool × Session G => SFit r.2) dead).bind (c' := 0) (Q' := fun r => SFit r.2)
            (fun r hr => ?_)).mono (by omega) (fun _ e => e)
      rcases r with ⟨ok, h'⟩
      obtain ⟨hT', hJ', hO', hTa', hL', hLog', hI', hR'⟩ := hr
      dsimp only
      split
      · exact mc_pure ⟨hT', hJ', hO', hTa', hL', hLog', hI', hR'⟩
      split
      · exact mc_failure
      · refine mc_pure ⟨hT', hJ', hO', hTa', hL', fun L e => by simp at e, fun I eI => ?_, hR'⟩
        simp only [Option.map_eq_some_iff] at eI
        obtain ⟨L, hL₀, rfl⟩ := eI
        rcases e0 : h'.log with _ | L₁
        · rw [e0] at hL₀; simp at hL₀
        · rw [e0] at hL₀
          simp only [Option.filter] at hL₀
          split_ifs at hL₀
          simp only [Option.some.injEq] at hL₀; subst hL₀
          exact (hLog' L₁ e0).trans hO'
theorem sfit_note (h : Session G) (hf : SFit h) (j : Party G) (d : Bytes) : ∀ r, h.note j d = some r → SFit r.2 := by
  obtain ⟨hT, hJ, hO, hTa, hL, hLog, hI, hR⟩ := hf
  intro r e
  unfold Session.note at e
  split_ifs at e
  simp only [Option.some.injEq] at e
  subst e
  split <;> (try split) <;>
    exact ⟨hT, hJ, hO, .inl rfl, fun h => by simp at h, fun L e => by simp at e, hI, fun D p e => by simp at e⟩
theorem mc_take (h : Session G) (hf : SFit h) (j : Party G) (d : Bytes) :
    MC (h.take j d) (5 + jobCost 33) fun r => SFit r.2 := by
  unfold Session.take
  split
  · exact mc_pure hf
  · split
    · exact mc_pure hf
    · refine mc_pure ?_
      rcases e : h.note j d with _ | r
      · exact hf
      · exact sfit_note h hf j d r e
    · rename_i F p F' _
      obtain ⟨hT, hJ, hO, hTa, hL, hLog, hI, hR⟩ := hf
      refine (MC.bind (c := 5) (c' := jobCost 33) (Q := fun log : Option (Log G) => ∀ L : Log G, log = some L → L.sent.length ≤ h.opened) ?_
        fun log hlog => ?_)
      · split
        swap; · exact (mc_pure (Q := fun log : Option (Log G) => ∀ L : Log G, log = some L → L.sent.length ≤ h.opened) hLog).mono (Nat.zero_le _) (fun _ e => e)
        rcases e0 : h.log with _ | L
        · exact mc_pure fun L e => by simp at e
        · simp only [Option.mapM_some, Functor.map_map]
          refine (mc_compute (cost_longHash _)).map_all _ fun x L' e => ?_
          simp only [Function.comp, Option.some.injEq] at e
          subst e
          simp only [Log.note, List.length_modify]; exact hLog L e0
      · have hf' : ∀ fl, SFit { h with log := log, round := fl } := fun fl => ⟨hT, hJ, hO, hTa, hL, hlog, hI, hR⟩
        split
        · exact mc_land _ (hf' none) _
        · exact (mc_pure (Q := fun r : Took × Session G => SFit r.2) (hf' (some F'))).mono (Nat.zero_le _) (fun _ e => e)
theorem sfit_takeShow (h : Session G) (hf : SFit h) (j : Party G) (d : Bytes) : ∀ r, h.takeDisclosure j d = some r → SFit r.2 := by
  obtain ⟨hT, hJ, hO, hTa, hL, hLog, hI, hR⟩ := hf
  intro r e
  unfold Session.takeDisclosure at e
  rcases eI : h.inquiry with _ | I
  · rw [eI] at e; simp at e
  · rw [eI] at e
    simp only [Option.bind_some, Option.map_eq_some_iff] at e
    obtain ⟨I', hI', rfl⟩ := e
    refine ⟨hT, hJ, hO, hTa, hL, hLog, fun I'' e => ?_, hR⟩
    simp only [Option.some.injEq] at e; subst e
    unfold Inquiry.take at hI'
    split_ifs at hI'
    all_goals (first | (simp only [Option.some.injEq] at hI'; subst hI'; exact hI I eI) | simp at hI')
theorem sfit_takeComplaint (h : Session G) (hf : SFit h) (j : Party G) (d : Bytes) :
    ∀ r, h.takeComplaint j d = some r → SFit r.2 := by
  unfold Session.takeComplaint
  split_ifs
  · intro r e; simp at e
  · exact sfit_takeShow h hf j d
  · intro r e; simp at e
  · intro r e; simp at e
  · exact sfit_note h hf j d
theorem sfit_takeLast (h : Session G) (hf : SFit h) (j : Party G) (d : Bytes) : ∀ r, h.takeLast j d = some r → SFit r.2 := by
  unfold Session.takeLast
  split_ifs
  · intro r e; simp at e
  · intro r e; simp at e
  · exact sfit_note h hf j d
theorem findingCost_mono {S S' : ℕ} (h : S ≤ S') : findingCost S ≤ findingCost S' := by
  have : S * ((S + 2) * roundCost + 5) ≤ S' * ((S' + 2) * roundCost + 5) :=
    Nat.mul_le_mul h (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _)
  unfold findingCost replayCost
  exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.mul_le_mul_left _ this) _) _
theorem mc_finding' (h : Session G) (hf : SFit h) (late : Bool) :
    MC (h.finding K late) (findingCost 32) fun r => SFit r.2 := by
  obtain ⟨hT, hJ, hO, hTa, hL, hLog, hI, hR⟩ := hf
  unfold Session.finding
  refine (MC.bind (c := findingCost 32) (c' := 0) (Q := fun _ => True) ?_ fun found _ => ?_).mono (by omega) (fun _ e => e)
  · rcases eI : h.inquiry with _ | I
    · exact mc_pure trivial
    · exact (mc_finding K I h.t hT).mono (findingCost_mono (hI I eI))
  · exact mc_pure ⟨hT, hJ, by simp, .inl rfl, fun h => by simp at h, fun L e => by simp at e,
      fun I e => by simp at e, fun D p e => by simp at e⟩
end Refine.MoulinMajorityFull.Level
