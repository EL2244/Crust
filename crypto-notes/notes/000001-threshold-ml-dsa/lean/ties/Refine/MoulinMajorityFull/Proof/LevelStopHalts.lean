import Refine.MoulinMajorityFull.Proof.LevelStopCoordinator
import Refine.MoulinMajorityFull.Proof.LevelStopVal
open Refine.MoulinMajorityFull.Coordinator MoulinMajority MoulinMajority.OnBytes
noncomputable section
namespace Refine.MoulinMajorityFull.Level
open Classical Finset Function Shared.Games Moulin.Proof Common
open Refine.MoulinMajorityFull.Coordinator
variable {G : Setup} (k : Kit G) (level : ℕ) (X : Tables)

def modelCoordinatorV (n : ℕ) : CoordinatorProg G (((Out G) × List Entry) × List ℕ) :=
  (fun y => (y, y.1.2.1)) <$> loggedV (modelled k n) []
def stopF (z : ((Out G) × List Entry) × List ℕ) : PMF Bool := PMF.pure (decide (BadV z.1.2 ∨ ClashV z.1.2))

theorem answersOn_atTables {α : Type} (root : Prog (OnBytes.Play G) Play.Reply α) : AtTables X (answersOn k level X root) :=
  ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem entries_of (l : List Entry) (hl : ∀ e ∈ l, e.2 = callPt X e.1) :
    ((∃ z ∈ l.map Sigma.fst, Bad X z) ∨ Coordinator.Clash X (l.map Sigma.fst)) → BadV l ∨ ClashV l := by
  rintro (⟨z, hz, hb⟩ | ⟨y, y', ne, h⟩)
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hz
    refine .inl ⟨e, he, ?_⟩
    rw [hl e he]
    rcases e with ⟨(z | z), v⟩
    · exact (bad_iff X (.inl z)).1 hb
    · rcases z with y | ⟨a, y⟩ | ⟨a, b, y⟩
      · exact (bad_iff X (.inr (.hash y))).1 hb
      · by_cases ht : a = label "tie" ∧ ∃ x : Dig × Omega × Fin 21, y = encode [List.ofFn x.1, MoulinMajority.pack [(false, 12)] (ofP (Moulin.Engine.nth x.2.1)), le 2 x.2.2]
        · exact (hb.1 ht.1).elim
        · have e : callPt X (.inr (.g a y)) = X.fn (.g a y) := by simp only [callPt, Tables.call, dif_neg ht]
          rw [e]; exact (bad_iff X (.inr (.g a y))).1 hb
      · exact (bad_iff X (.inr (.prf a b y))).1 hb
  · right
    rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · obtain ⟨e, he, ee⟩ := List.mem_map.1 h1
      obtain ⟨e', he', ee'⟩ := List.mem_map.1 h2
      refine ⟨e, he, e', he', by rw [ee, ee']; exact fun c => ne (by cases c; rfl), ?_⟩
      rcases e with ⟨z, v⟩; rcases e' with ⟨z', v'⟩
      simp only at ee ee'; subst ee ee'
      have hv := hl _ he; have hv' := hl _ he'
      simp only at hv hv'; subst hv hv'
      show Sum.inl (0, List.ofFn (X.call (.hash y))) = Sum.inl (0, List.ofFn (X.call (.hash y')))
      rw [h3]
    · obtain ⟨e, he, ee⟩ := List.mem_map.1 h1
      obtain ⟨e', he', ee'⟩ := List.mem_map.1 h2
      refine ⟨e, he, e', he', by rw [ee, ee']; exact fun c => ne (by cases c; rfl), ?_⟩
      rcases e with ⟨z, v⟩; rcases e' with ⟨z', v'⟩
      simp only at ee ee'; subst ee ee'
      have hv := hl _ he; have hv' := hl _ he'
      simp only at hv hv'; subst hv hv'
      show Sum.inl (1, take 64 (X.ora (.h y))) = Sum.inl (1, take 64 (X.ora (.h y')))
      rw [h3]
    · obtain ⟨e, he, ee⟩ := List.mem_map.1 h1
      obtain ⟨e', he', ee'⟩ := List.mem_map.1 h2
      refine ⟨e, he, e', he', by rw [ee, ee']; exact fun c => ne (by cases c; rfl), ?_⟩
      rcases e with ⟨z, v⟩; rcases e' with ⟨z', v'⟩
      simp only at ee ee'; subst ee ee'
      have hv := hl _ he; have hv' := hl _ he'
      simp only at hv hv'; subst hv hv'
      simp only [markV, callPt, if_true, h3]

theorem halts_le (n : ℕ) (A : CombinedAdversary G) :
    haltsOn k level n A X (fun log => ∃ z ∈ log, Bad X z) ≤
      ((fixed (tabAns (tabW k level X)) ((whole k level).first ())).bind fun y =>
        (distOn (hostAt k level X) (meetFin k (A y.1) (modelCoordinatorV k n) {}) y.2).bind (endF k level stopF)) true := by
  unfold haltsOn
  rw [PMF.toOuterMeasure_bind_apply, PMF.bind_apply]
  refine ENNReal.tsum_le_tsum fun y => mul_le_mul_of_nonneg_left ?_ zero_le
  obtain ⟨q0, f0, e0⟩ : ∃ q f, modelled k n = .ask (.inr (some q)) f := ⟨_, _, rfl⟩
  have hlog : Coordinator.logged (modelled k n) [] = (fun r => (r.1, r.2.map Sigma.fst)) <$> loggedV (modelled k n) [] :=
    (loggedV_points (modelled k n) []).symm
  have hlink := link k level X (A y.1) stopF (fun e : (Out G) × List Entry => (e, e.1.2.1)) q0 (fun r => loggedV (f0 r) []) y.2
  have hv : modelCoordinatorV k n = (fun e : (Out G) × List Entry => (e, e.1.2.1)) <$>
      (.ask (.inr (some q0)) fun r => loggedV (f0 r) [] : Coordinator.Play G _) := by
    unfold modelCoordinatorV; rw [e0]; rfl
  rw [hv, hlink]
  unfold coordinatorSide
  have hq : loggedV (modelled k n) [] = (.ask (.inr (some q0)) fun r => loggedV (f0 r) [] : Coordinator.Play G _) := by rw [e0]; rfl
  rw [hlog, distOn_map', PMF.map_comp, PMF.toOuterMeasure_map_apply, ← hq]
  show _ ≤ ((distOn _ (loggedV (modelled k n) []) _).bind fun e => PMF.pure (decide (BadV e.1.2 ∨ ClashV e.1.2))) true
  rw [PMF.bind_apply, PMF.toOuterMeasure_apply]
  refine ENNReal.tsum_le_tsum fun r => ?_
  by_cases hr : r ∈ (distOn (answersOn k level X (A y.1)) (loggedV (modelled k n) []) (Wait.fresh, { }, y.2)).support
  · by_cases hs : r ∈ ((fun x => x.1) ∘ fun r : ((Out G) × List Entry) × _ => ((r.1.1, List.map Sigma.fst r.1.2), r.2)) ⁻¹'
        {e | (fun log => ∃ z ∈ log, Bad X z) e.2 ∨ Coordinator.Clash X e.2}
    · have h := entries_of X r.1.2 (loggedV_vals X _ (answersOn_atTables k level X (A y.1)) _ [] _ (by simp) r hr) hs
      rw [Set.indicator_of_mem hs, PMF.pure_apply, if_pos (by simp [h]), mul_one]
    · rw [Set.indicator_of_notMem hs]; exact zero_le
  · have h0 := (PMF.apply_eq_zero_iff _ r).2 hr
    rw [Set.indicator_apply]; split_ifs <;> simp [h0]
end Refine.MoulinMajorityFull.Level
