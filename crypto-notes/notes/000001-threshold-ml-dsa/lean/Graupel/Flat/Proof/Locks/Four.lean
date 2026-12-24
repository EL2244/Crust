import Graupel.Flat.Proof.Locks.Serve
/-! # Flat Graupel: where the pick accepts at every range, the last lock secret never leads -/
noncomputable section
namespace Graupel.Flat.Signer.Locks
open Classical Function Common Common.Hop Graupel.Lock
open scoped ENNReal
variable {S : Setting}

/-- Each pick of the setting accepts at every range. -/
def Accepts (S : Setting) : Prop := ∀ x w, Leaves (fun o => ∀ a ∈ o, a.accepts = fun _ => true) (S.select x w)
theorem outcome_four {a : Picked} (h : a.accepts = fun _ => true) (F q D) : outcome S 4 a F q D = outcome S 5 a F q D := by
  have r : a.rejected q.v' = 0 := by simp [Picked.rejected, h]
  have e (k) (hk : k ∈ lead (a.delta q.v') (a.rejected q.v')) : turn k < 4 := by
    rw [r, lead] at hk
    split_ifs at hk with d n
    · obtain rfl := Option.some.inj hk
      generalize hn : 3 - padicValInt P (a.delta q.v') = n
      have : n ≤ 3 := by omega
      interval_cases n <;> decide
    · exact (n rfl).elim
    · cases hk
  unfold outcome
  exact if_congr ⟨fun ⟨k, hk, _⟩ => ⟨k, hk, (e k hk).trans (by decide)⟩, fun ⟨k, hk, _⟩ => ⟨k, hk, e k hk⟩⟩ rfl rfl
theorem mid_four (fits : S.Fits) (acc : Accepts S) (B : Caller (Lock.Call.Reply S)) : mid B 4 = mid B 5 := by
  refine (has_middle fits _ _ B).unique fits (has_middle fits _ _ B) fun G => ?_
  rw [worth, worth, avg_push, avg_push]
  refine congrArg _ (funext fun D => val_drop id (fun s => ∀ τ c a e, s.1.stage τ = .ready c a e → a.accepts = fun _ => true)
    ?_ (fun _ _ _ => rfl) _ _ nofun)
  rintro (z | ⟨τ, x⟩ | ⟨τ, q⟩) ⟨t, s⟩ j
  · refine ⟨PMF.map_id _, fun r hr => ?_⟩
    obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    exact j
  · refine ⟨PMF.map_id _, fun r hr => ?_⟩
    by_cases o : t.Opens τ
    swap
    · rw [serve_late _ o] at hr
      obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
      exact j
    rw [Lock.serve_opens _ o] at hr
    obtain ⟨w, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    have ok := support_leaves (fun z => G (.inl z)) (acc x w.1) b (by rw [fixed_told]; exact hb)
    have put (y : Lock.Stage Family) (hy : ∀ c a e, y = .ready c a e → a.accepts = fun _ => true) (k c a e)
        (h : (t.mark τ y).stage k = .ready c a e) : a.accepts = fun _ => true := by
      by_cases i : k = τ
      · subst i; exact hy c a e (by simpa [Attempts.mark] using h)
      · exact j k c a e (by simpa [Attempts.mark, update_of_ne i] using h)
    cases b with
    | none =>
      obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
      exact put _ nofun
    | some a =>
      obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      exact put _ fun _ _ _ h => by cases h; exact ok _ rfl
  · by_cases o : t.Waits τ
    swap
    · rw [id, Lock.serve_idle _ o, Lock.serve_idle _ o]
      refine ⟨PMF.map_id _, fun r hr => ?_⟩
      obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
      exact j
    obtain ⟨c, a, e, o⟩ := o
    rw [id, serve_ready _ o, serve_ready _ o]
    refine ⟨(PMF.map_id _).trans (congrArg (PMF.map _) (outcome_four (j _ _ _ _ o) ..)), fun r hr => ?_⟩
    obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    intro k c a e h
    have i : k ≠ τ := by rintro rfl; simp [Attempts.close] at h
    exact j k c a e (by simpa [Attempts.close, update_of_ne i] using h)
theorem near_le {a b e : ℝ} (h : Near a b 0 e) (p : 0 ≤ b + e) : a ≤ b + e := by
  rwa [Near, add_zero, Real.sqrt_le_sqrt_iff p] at h
/-- The lock hides at the price of four secrets, for gains with no square-root term. -/
theorem four (fits : S.Fits) (acc : Accepts S) (B : Caller (Lock.Call.Reply S)) (v : Gains)
    (bounds : v.Bounds Lock.Call.isOracle B) (hx : v.freshX 1 S.cap S.cap mass = 0) (he : 0 ≤ v.freshE 1 S.cap S.cap mass) :
    (Lock.real S).chance B ≤ (Lock.ideal S).chance B + ∑ m : Fin 4, Lock.advantage S.N ((reduction S m.castSucc).run B ()) +
      2 * v.freshE 1 S.cap S.cap mass := by
  have set : Near ((Lock.real S).chance B) (mid B 0) (v.freshX 1 S.cap S.cap mass) (v.freshE 1 S.cap S.cap mass) :=
    real_eq fits B ▸ near secrets _ false B v bounds
  have unset : Near (mid B 5) ((Lock.ideal S).chance B) (v.freshX 1 S.cap S.cap mass) (v.freshE 1 S.cap S.cap mass) :=
    ideal_eq fits B ▸ near secrets _ true B v bounds
  rw [hx] at set unset
  have first := near_le set (add_nonneg (chance_nonneg ..) he)
  have last := near_le unset (add_nonneg (chance_nonneg ..) he)
  have a : mid B 0 ≤ mid B 1 + Lock.advantage S.N ((reduction S (Fin.castSucc 3)).run B ()) := mid_step fits B 3
  have b : mid B 1 ≤ mid B 2 + Lock.advantage S.N ((reduction S (Fin.castSucc 2)).run B ()) := mid_step fits B 2
  have c : mid B 2 ≤ mid B 3 + Lock.advantage S.N ((reduction S (Fin.castSucc 1)).run B ()) := mid_step fits B 1
  have d : mid B 3 ≤ mid B 4 + Lock.advantage S.N ((reduction S (Fin.castSucc 0)).run B ()) := mid_step fits B 0
  rw [Fin.sum_univ_four]
  linarith [mid_four fits acc B]
end Graupel.Flat.Signer.Locks
