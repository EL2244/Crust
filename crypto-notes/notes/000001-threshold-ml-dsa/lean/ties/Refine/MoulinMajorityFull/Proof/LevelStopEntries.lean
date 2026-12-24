import Refine.MoulinMajorityFull.Proof.LevelStopHalts
import MoulinMajority.Proof.PostPlan
open MoulinMajority MoulinMajority.ByteBlame MoulinMajority.OnBytes
noncomputable section
namespace Refine.MoulinMajorityFull.Level
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority.ByteMove MoulinMajority.Approvals
open Refine.MoulinMajorityFull.Coordinator
variable {G : Setup} {β σ : Type}

theorem calls_logged (c : ByteMove G ⊕ Option (Question G) → Bool) :
    ∀ (p : Coordinator.Play G β) (l : List Point) (N : ℕ), Law.Calls c (Coordinator.logged p l) N → Law.Calls c p N := by
  intro p
  induction p with
  | ret a => intro _ _ _; trivial
  | draw d g ih => intro l N h b hb; exact ih b l N (h b hb)
  | ask x g ih => intro l N h; exact ⟨h.1, fun r => ih r _ _ (h.2 r)⟩
theorem loggedV_len (ans : (x : ByteMove G ⊕ Option (ByteBlame.CoordRuns G × ByteBlame.View G)) → σ →
    PMF (Two ByteMove.Reply (Asks G) x × σ)) :
    ∀ (p : Coordinator.Play G β) (log : List Entry) (s : σ) (N : ℕ), Law.Calls coordinatorAsks p N →
      ∀ r ∈ (distOn ans (loggedV p log) s).support, r.1.2.length ≤ log.length + N := by
  intro p
  induction p with
  | ret a =>
    intro log s N _ r hr
    rw [show loggedV (.ret a) log = .ret (a, log) from rfl, distOn, PMF.support_pure, Set.mem_singleton_iff] at hr
    subst hr; exact Nat.le_add_right _ _
  | draw d g ih =>
    intro log s N h r hr
    rw [show loggedV (.draw d g) log = .draw d fun b => loggedV (g b) log from rfl, distOn, PMF.mem_support_bind_iff] at hr
    obtain ⟨b, hb, hr⟩ := hr
    exact ih b log s N (h b hb) r hr
  | ask x g ih =>
    intro log s N h r hr
    rcases x with x | x
    · rcases x with z | f | _ | _ | _ | _ | _ | _ | _ | _
      · rw [distOn.eq_def] at hr
        simp only [loggedV, PMF.mem_support_bind_iff] at hr
        obtain ⟨y, -, hr⟩ := hr
        have := ih y.1 _ _ _ (h.2 y.1) r hr
        have h1 : 1 ≤ N := h.1
        simp only [List.length_cons] at this
        simp only [coordinatorAsks, Bool.toNat_true] at this
        omega
      · rw [distOn.eq_def] at hr
        simp only [loggedV, PMF.mem_support_bind_iff] at hr
        obtain ⟨y, -, hr⟩ := hr
        have := ih y.1 _ _ _ (h.2 y.1) r hr
        have h1 : 1 ≤ N := h.1
        simp only [List.length_cons] at this
        simp only [coordinatorAsks, Bool.toNat_true] at this
        omega
      all_goals
        rw [distOn.eq_def] at hr
        simp only [loggedV, PMF.mem_support_bind_iff] at hr
        obtain ⟨y, -, hr⟩ := hr
        simpa [coordinatorAsks] using ih y.1 _ _ _ (h.2 y.1) r hr
    · rw [distOn.eq_def] at hr
      simp only [loggedV, PMF.mem_support_bind_iff] at hr
      obtain ⟨y, -, hr⟩ := hr
      simpa [coordinatorAsks] using ih y.1 _ _ _ (h.2 y.1) r hr

variable (k : Kit G) (level : ℕ) (X : Tables)
def Good (K : ℕ) (z : ((Out G) × List Entry) × List ℕ) : Prop := (∀ e ∈ z.1.2, e.2 = callPt X e.1) ∧ z.1.2.length ≤ K

theorem coordinator_good (K n : ℕ) (hK : Law.Calls coordinatorAsks (modelCoordinator k n) K) {α : Type} (root : Prog (OnBytes.Play G) Play.Reply α)
    (t : (whole k level).σ) : ∀ e ∈ (distOn (answersOn k level X root) (loggedV (modelled k n) []) (.fresh, {}, t)).support,
      Good X K (e.1, e.1.1.2.1) := by
  intro e he
  have h1 : Law.Calls coordinatorAsks (modelled k n) K := calls_logged coordinatorAsks _ [] K (Law.calls_map.1 hK)
  exact ⟨loggedV_vals X _ (answersOn_atTables k level X root) _ [] _ (by simp) e he,
    by simpa using loggedV_len (answersOn k level X root) (modelled k n) [] _ K h1 e he⟩

theorem bind_zero {δ ε : Type} (μ : PMF δ) (f : δ → PMF ε) (b : ε) (h : (μ.bind f) b = 0) : ∀ r ∈ μ.support, f r b = 0 := by
  intro r hr
  rw [PMF.bind_apply, ENNReal.tsum_eq_zero] at h
  exact (mul_eq_zero.1 (h r)).resolve_left ((PMF.mem_support_iff _ _).1 hr)

theorem meetFin_good (K n : ℕ) (hK : Law.Calls coordinatorAsks (modelCoordinator k n) K) {α : Type} (A : Prog (OnBytes.Play G) Play.Reply α)
    (t : (whole k level).σ) : ∀ r ∈ (distOn (hostAt k level X) (meetFin k A (modelCoordinatorV k n) {}) t).support,
      ∀ z, r.1.2.1 = some z → Good X K z := by
  obtain ⟨q0, f0, e0⟩ : ∃ q f, modelled k n = .ask (.inr (some q)) f := ⟨_, _, rfl⟩
  let F' : ((Out G) × List Entry) × List ℕ → PMF Bool := fun z => PMF.pure (decide (¬ Good X K z))
  have hv : modelCoordinatorV k n = (fun e : (Out G) × List Entry => (e, e.1.2.1)) <$>
      (.ask (.inr (some q0)) fun r => loggedV (f0 r) [] : Coordinator.Play G _) := by
    unfold modelCoordinatorV; rw [e0]; rfl
  have hq : loggedV (modelled k n) [] = (.ask (.inr (some q0)) fun r => loggedV (f0 r) [] : Coordinator.Play G _) := by rw [e0]; rfl
  have hl := link k level X A F' (fun e : (Out G) × List Entry => (e, e.1.2.1)) q0 (fun r => loggedV (f0 r) []) t
  rw [← hv] at hl
  have z0 : ((distOn (hostAt k level X) (meetFin k A (modelCoordinatorV k n) {}) t).bind (endF k level F')) true = 0 := by
    rw [hl]
    unfold coordinatorSide
    rw [← hq, PMF.bind_apply, ENNReal.tsum_eq_zero]
    intro e
    by_cases he : e ∈ (distOn (answersOn k level X A) (loggedV (modelled k n) []) (.fresh, {}, t)).support
    · have g := coordinator_good k level X K n hK A t e he
      simp only [F', PMF.pure_apply]
      rw [if_neg (by simpa using g)]; exact mul_zero _
    · rw [(PMF.apply_eq_zero_iff _ _).2 he, zero_mul]
  intro r hr z hz
  have := bind_zero _ _ true z0 r hr
  simp only [endF, hz, Option.elim, F', PMF.pure_apply] at this
  by_contra hg
  simp [hg] at this
end Refine.MoulinMajorityFull.Level
