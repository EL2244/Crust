import Glaze.Committees.Proof.Core.Plan
import Ogive.Proof.Core.Calls
/-! # The ideal game is that of Ogive's core under the relay, which makes the same calls of the hash -/
noncomputable section
namespace Glaze.Committees
open Classical Function Common Common.Hop Ogive
open scoped ENNReal
open Ogive.Core (Start start base ro)
open Ogive.Core.Fresh (worth worth_sample sample_le)
open AllLive.Proof (Balanced)
variable {Γ : Setting} {τ : Test} (w : Start)

def memo (s : Core.Sim.State (model Γ τ)) : Memo Γ := ⟨s.key.map (·.1), s.attempts.map fun a => (a.1, a.2.1)⟩
abbrev baseRun := Core.run Balanced true (fun s : Core.Sim.State (model Γ τ) => s.key.isSome)
  (fun w => Core.Sim.answerBy w.a.2 (base w.g) (fun _ => image w.a.2 w.s) fun r k x off =>
    some <$> sample (Core.idealPlan w.a.2 w.g r (image w.a.2 w.s) k x off)) (fun w => Core.Sim.last (base w.g) w.a) w
theorem worth_bind {β : Type} (p : P β) {K K' : β → P Bool} (h : ∀ b T, worth (K b) T ≤ worth (K' b) T) (T) : worth (p >>= K) T ≤ worth (p >>= K') T := by
  simp only [worth]
  rw [lazy_bind, lazy_bind, bind_true, bind_true]
  exact mean_mono _ fun y _ => h _ _
theorem relay_run (p : Prog (Call Γ) Call.Reply (Bytes × Sig)) (s : Core.Sim.State (model Γ τ)) (T) :
    worth (planRun w (idealPlan τ w.a.2 w.g w.s) p s) T ≤ worth (baseRun w ((·.1) <$> p.serve (relay τ w.a.2) (memo s)) s) T := by
  induction p generalizing s T with
  | ret o => exact le_rfl
  | draw q k ih => exact (worth_sample q _ _).trans_le ((mean_mono _ fun b _ => ih b s T).trans_eq (worth_sample q _ _).symm)
  | ask c k ih =>
    simp only [run]
    split_ifs with fair
    swap
    · exact (worth_false T).trans_le zero_le
    have ask (c' : Core.Call (model Γ τ)) (k') (s) (f : Core.Fair Balanced w s.key.isSome c') : baseRun w (.ask c' k') s =
        Core.Sim.answerBy w.a.2 (base w.g) (fun _ => image w.a.2 w.s) (fun r k x off =>
          some <$> sample (Core.idealPlan w.a.2 w.g r (image w.a.2 w.s) k x off)) c' s >>= fun y => baseRun w (k' y.1) y.2 := by
      rw [baseRun, Core.run, if_pos fun _ => f]
    cases c with
    | hash y =>
      refine le_of_le_of_eq ?_ (congrArg (worth · T) (ask (.hash y) _ s trivial)).symm
      simp only [planAnswer, Core.Sim.answerBy, Core.Sim.answer, bind_map_left]
      exact worth_bind _ (fun b T => ih b s T) T
    | deal r =>
      refine le_of_le_of_eq ?_ (congrArg (worth · T) (ask (.deal r) _ s fair)).symm
      rcases s with ⟨_ | u, _, _, _, _⟩
      · exact ih (some (image w.a.2 w.s)) ⟨some (r, image w.a.2 w.s), _, _, _, _⟩ T
      · exact ih none _ T
    | toss x =>
      refine le_of_le_of_eq ?_ (congrArg (worth · T) (ask (.toss x) _ s trivial)).symm
      simp only [planAnswer, Core.Sim.answerBy, Core.Sim.answer]
      split_ifs
      · simp only [bind_map_left]
        refine worth_bind _ (fun b T => ?_) T
        have := ih (some b) { s with attempts := s.attempts ++ [(x, b, .tossed)] } T
        rwa [memo, List.map_append] at this
      · have := ih none s T
        rwa [memo, ← List.append_nil (List.map _ _)] at this
    | release j =>
      refine le_of_le_of_eq ?_ (congrArg (worth · T) (ask (.release j) _ s trivial)).symm
      simp only [planAnswer, Core.Sim.answerBy, Core.Sim.answer, pure_bind]
      rcases s.attempts[j]? with _ | ⟨_, _, _ | _ | _⟩ <;> exact ih _ s T
    | complete j off mu =>
      have seen : (memo s).seen[j]? = s.attempts[j]?.map fun a => (a.1, a.2.1) := List.getElem?_map
      have rest : (memo s).rest = s.key.map (·.1) := rfl
      have e : (Prog.ask (.complete j off mu) k).serve (relay τ w.a.2) (memo s) =
        relay τ w.a.2 (.complete j off mu) (memo s) >>= fun y => (k y.1).serve (relay τ w.a.2) y.2 := rfl
      rw [e]
      simp only [planAnswer, relay, seen, rest]
      rcases hr : s.key with _ | ⟨r, star⟩
      · exact ih none s T
      rcases ha : s.attempts[j]? with _ | ⟨x, b, st⟩
      · exact ih none s T
      simp only [Option.map_some]
      by_cases hmu : mu.length = 64
      swap
      · cases st <;> simp only [if_neg hmu] <;> exact ih none s T
      simp only [if_pos hmu]
      refine le_of_le_of_eq ?_ (congrArg (worth · T) (ask (.complete j off) _ s trivial)).symm
      simp only [Core.Sim.answerBy, hr, ha]
      rcases st with _ | _ | _
      rotate_left
      · exact ih none s T
      · exact ih none s T
      simp only [Functor.map_map, bind_map_left, Option.elim]
      rw [worth_sample, worth_sample, idealPlan, mean_bind']
      refine mean_mono _ fun p _ => ?_
      have lt : j < s.attempts.length := (List.getElem?_eq_some_iff.1 ha).1
      refine le_of_le_of_eq ?_ (congrArg (worth · T) (ask (.place j mu) _ _ trivial)).symm
      simp only [Core.Sim.answerBy, Core.Sim.answer, List.getElem?_set_self lt, if_pos hmu, pure_bind, List.set_set, mean_bind', mean_pure']
      refine le_of_le_of_eq (mean_mono _ fun n _ => ?_) (worth_sample _ _ _).symm
      have m : memo (settled w.a.2 s j mu x b p) = memo s := by
        obtain ⟨_, e⟩ := List.getElem?_eq_some_iff.1 ha
        simp only [memo, settled, List.map_set]
        congr 1
        exact List.ext_getElem (by simp) fun i _ _ => by
          rw [List.getElem_set]; split_ifs with c
          · subst c; simp [e]
          · rfl
      have := ih (some (p.v, p.pick, n)) (settled w.a.2 s j mu x b p) T
      rw [m] at this
      simp only [settled, hr] at this ⊢
      exact this
theorem relays (χ : PMF Pair) (B : Caller Γ) : (planned χ B fun w => idealPlan τ w.a.2 w.g w.s).toReal ≤
    (Core.ideal Balanced χ (model Γ τ)).chance (relayed τ B) := by
  refine ENNReal.toReal_le_of_le_ofReal (chance_nonneg _ _) ?_
  rw [Core.ideal, Core.planned, Core.onTable_mean]
  exact mean_mono _ fun w _ => relay_run w (B w.a) Core.Sim.start _
theorem relay_calls (A : Mat) (p : Prog (Call Γ) Call.Reply (Bytes × Sig)) : ∀ n m, Law.Calls Call.isHash p n →
    Law.Calls Core.Call.isHash ((·.1) <$> p.serve (relay τ A) m) n := by
  induction p with
  | ret o => exact fun _ _ _ => trivial
  | draw q k ih => exact fun n m h b hb => ih b n m (h b hb)
  | ask c k ih =>
    intro n m h
    cases c with
    | complete j off mu =>
      have e : (Prog.ask (.complete j off mu) k).serve (relay τ A) m = relay τ A (.complete j off mu) m >>= fun y => (k y.1).serve (relay τ A) y.2 := rfl
      rw [e]
      simp only [relay]
      split
      · split_ifs
        · refine ⟨Nat.zero_le _, fun v => ?_⟩
          cases v with
          | none => exact ih _ _ _ (h.2 _)
          | some v =>
            refine ⟨Nat.zero_le _, fun u => ?_⟩
            cases u with
            | none => exact ih _ _ _ (h.2 _)
            | some u => exact fun _ _ => ih _ _ _ (h.2 _)
        · exact ih _ _ _ (h.2 _)
      · exact ih _ _ _ (h.2 _)
    | _ => exact ⟨h.1, fun r => ih r _ _ (h.2 r)⟩
theorem hosts : Hosts := fun Γ τ B Qh h a t => by
  have := Core.calls _ _ (relayed τ B) Qh (fun a => relay_calls a.2 (B a) Qh _ (h a)) a t
  have l : Qh + (8 + 9 * 2 ^ 20) * Γ.Qa + 6 ≤ Qh + 2 ^ 24 * Γ.Qa + 6 := by gcongr; norm_num
  exact ⟨Law.calls_mono this.1 l, Law.calls_mono this.2 l⟩
end Glaze.Committees
