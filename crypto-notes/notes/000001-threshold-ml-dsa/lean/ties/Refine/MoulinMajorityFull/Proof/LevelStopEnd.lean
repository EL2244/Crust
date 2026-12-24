import Refine.MoulinMajorityFull.Proof.LevelStopEntries
import Refine.MoulinMajorityFull.Proof.LevelStopFixed
open Common.Hop Moulin.Engine MoulinMajority MoulinMajority.OnBytes
noncomputable section
namespace Refine.MoulinMajorityFull.Level
open Classical Finset Function Shared.Games Moulin.Proof _root_.Common MoulinMajority.ByteMove MoulinMajority.Approvals
open Refine.MoulinMajorityFull.Coordinator
variable {G : MoulinMajority.Setup} (k : Kit G) (level : ℕ) (X : Tables)

theorem fixed_reads {Z : Type} {V : Z → Type} (g : (z : Z) → V z) :
    ∀ l : List Z, fixed g (reads l : Prog Z V _) = PMF.pure (l.map fun z => ⟨z, g z⟩)
  | [] => rfl
  | z :: l => by
    show fixed g ((⟨z, g z⟩ :: ·) <$> reads l) = _
    rw [fixed_fmap, fixed_reads g l, PMF.pure_map]; rfl
def endReads (K : ℕ) (o : EndE G) : Hop.Seen (gameE k).V :=
  (((o.2.1.elim [] (·.1.2)).take K).map (ptE k ∘ Sigma.fst)).map fun z => ⟨z, tabG k lastE X z⟩
theorem fixed_last (K : ℕ) (o : EndE G) (s : (gameE k).σ) :
    fixed (ans1 (tabG k lastE X)) ((endGame k K).last o s) = PMF.pure (decide (finE k false (endReads k X K o))) := by
  show fixed _ ((gameE k).last o s >>= fun b => (fun l => decide (finE k b l)) <$> lower (reads ((ptsE k K o s).filter fun _ => true))) = _
  erw [fixed_bind']
  have e : ∀ b, fixed (ans1 (tabG k lastE X)) ((fun l => decide (finE k b l)) <$> lower (reads ((ptsE k K o s).filter fun _ => true))) =
      PMF.pure (decide (finE k false (endReads k X K o))) := by
    intro b
    erw [fixed_fmap, ← fixed_raise, (tools.plays.1 _ _ _).1, fixed_reads, PMF.pure_map, List.filter_true]
    rfl
  exact (congrArg (PMF.bind _) (funext e)).trans (PMF.bind_const _ _)

theorem call_fn {f : Fun} (h : ∀ l y, f = .g l y → ¬ (l = label "tie" ∧ ∃ x : Dig × Omega × Fin 21,
    y = encode [List.ofFn x.1, MoulinMajority.pack [(false, 12)] (ofP (nth x.2.1)), le 2 x.2.2])) : X.call f = X.fn f := by
  cases f with
  | hash y => rfl
  | prf a b y => rfl
  | g l y => simp only [Tables.call, dif_neg (h l y rfl)]
theorem read_rare (e : Entry) (he : e.2 = callPt X e.1) (h : e.2 ∈ rareH e.1 ∨ e.2 ∈ rareGP e.1) :
    tabG k lastE X (ptE k e.1) ∈ rareE k (ptE k e.1) := by
  rcases e with ⟨(z | f), v⟩
  · simp only [rareGP, Set.mem_empty_iff_false, or_false] at h
    simp only at he; subst he; exact h
  · simp only [rareH, Set.mem_empty_iff_false, false_or] at h
    simp only at he; subst he
    cases f with
    | hash y => exact h.elim
    | prf a b y => exact h
    | g l y =>
      change X.call (.g l y) ∈ rareGP (.inr (.g l y)) at h
      have hl : l ≠ label "tie" := h.1
      rw [call_fn X (f := .g l y) fun l' y' e => by injection e with e1 e2; subst e1 e2; exact fun c => hl c.1] at h
      exact h
theorem read_mark (e : Entry) (he : e.2 = callPt X e.1) :
    markE k (ptE k e.1) (tabG k lastE X (ptE k e.1)) = .inl (markV e.1 e.2) := by
  rcases e with ⟨(z | f), v⟩
  · simp only at he; subst he; rfl
  · simp only at he; subst he
    cases f with
    | hash y => rfl
    | prf a b y => rfl
    | g l y =>
      by_cases ht : l = label "tie" ∧ ∃ x : Dig × Omega × Fin 21,
          y = encode [List.ofFn x.1, MoulinMajority.pack [(false, 12)] (ofP (nth x.2.1)), le 2 x.2.2]
      · have hs : l ≠ label "seed" := by rw [ht.1]; decide
        show Sum.inl (markV (.inr (.g l y)) (X.fn (.g l y))) = Sum.inl (markV (.inr (.g l y)) (X.call (.g l y)))
        simp only [markV, if_neg hs]
      · show Sum.inl (markV (.inr (.g l y)) (X.fn (.g l y))) = Sum.inl (markV (.inr (.g l y)) (X.call (.g l y)))
        rw [call_fn X (f := .g l y) fun l' y' e => by injection e with e1 e2; subst e1 e2; exact ht]
theorem ptE_inj {z z' : Point} (h : ptE k z = ptE k z') : z = z' := by
  rcases z with z | f <;> rcases z' with z' | f' <;> cases h <;> rfl
theorem fin_of_entries (K : ℕ) (a : OnBytes.Aim) (z : ((Out G) × List Entry) × List ℕ) (b : Bool) (hg : Good X K z)
    (h : BadV z.1.2 ∨ ClashV z.1.2) : finE k false (endReads k X K (a, some z, b)) := by
  have ht : (z.1.2.take K) = z.1.2 := List.take_of_length_le hg.2
  have mem : ∀ e ∈ z.1.2, (⟨ptE k e.1, tabG k lastE X (ptE k e.1)⟩ : (w : (gameE k).Z) × (gameE k).V w) ∈
      endReads k X K (a, some z, b) := by
    intro e he
    show (⟨ptE k e.1, tabG k lastE X (ptE k e.1)⟩ : (w : (gameE k).Z) × (gameE k).V w) ∈
      ((z.1.2.take K).map (ptE k ∘ Sigma.fst)).map (fun w => (⟨w, tabG k lastE X w⟩ : (w : (gameE k).Z) × (gameE k).V w))
    rw [ht]
    exact List.mem_map.2 ⟨ptE k e.1, List.mem_map.2 ⟨e, he, rfl⟩, rfl⟩
  rcases h with ⟨e, he, hr⟩ | ⟨e, he, e', he', ne, hm⟩
  · exact .inl ⟨_, mem e he, read_rare k X e (hg.1 e he) hr⟩
  · refine .inr fun hA => ne (ptE_inj k (hA _ (mem e he) _ (mem e' he') ?_))
    rw [read_mark k X e (hg.1 e he), read_mark k X e' (hg.1 e' he'), hm]

theorem halts_le_end (K n : ℕ) (hK : Law.Calls coordinatorAsks (modelCoordinator k n) K) (A : CombinedAdversary G) :
    haltsOn k level n A X (fun log => ∃ z ∈ log, Bad X z) ≤
      fixed (tabG k lastE X) (Game.play (endGame k K) fun pk => meetFin k (A pk) (modelCoordinatorV k n) {}) true := by
  refine (halts_le k level X n A).trans ?_
  rw [fixed_endGame k level X K, PMF.bind_apply, PMF.bind_apply]
  refine ENNReal.tsum_le_tsum fun y => mul_le_mul_of_nonneg_left ?_ zero_le
  rw [PMF.bind_apply, PMF.bind_apply]
  refine ENNReal.tsum_le_tsum fun r => ?_
  by_cases hr : r ∈ (distOn (hostAt k level X) (meetFin k (A y.1) (modelCoordinatorV k n) {}) y.2).support
  · refine mul_le_mul_of_nonneg_left ?_ zero_le
    obtain ⟨⟨a, o, b⟩, s⟩ := r
    erw [fixed_last]
    rcases o with _ | z
    · show (PMF.pure false : PMF Bool) true ≤ _
      rw [PMF.pure_apply, if_neg (by decide)]; exact zero_le
    · have hg := meetFin_good k level X K n hK (A y.1) y.2 _ hr z rfl
      show (stopF z) true ≤ _
      by_cases hb : BadV z.1.2 ∨ ClashV z.1.2
      · have hf := fin_of_entries k X K a z b hg hb
        rw [PMF.pure_apply, if_pos (by simp [hf])]
        exact PMF.coe_le_one _ _
      · show (PMF.pure (decide (BadV z.1.2 ∨ ClashV z.1.2))) true ≤ _
        rw [PMF.pure_apply, if_neg (by simp [hb])]; exact zero_le
  · rw [(PMF.apply_eq_zero_iff _ _).2 hr, zero_mul]; exact zero_le
end Refine.MoulinMajorityFull.Level
