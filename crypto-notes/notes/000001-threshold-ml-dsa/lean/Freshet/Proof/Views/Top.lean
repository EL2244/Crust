import Freshet.Proof.Views.Win
import Freshet.Proof.Views.NotarizeFull
import Freshet.Proof.Views.Count
import Freshet.Proof.Views.Table
import Freshet.Proof.Views.InvStep
import Freshet.Proof.Views.InvKeep
import Freshet.Proof.Views.Finalize
/-! # Two locks: the step of every move, and the sum over keys

`obl_all` collects the step of each move for the follow lemma; the finalize votes come from `Finalize.lean` as premises
here. `reduces_of` sums the keys: the game's chance is at most the sum over keys of the core's chance with the reduction,
plus the mass of the flag. -/
noncomputable section
namespace Freshet.Views
open Common ShortLived Classical Finset Function
open scoped ENNReal

variable {St : Setting}

/-- The step of a move for the follow lemma. -/
def StepObl (a : Rho × Mat) (κ : ℕ) (b : Pair) (x : Move St) (j : J1 St) : Prop :=
  ∀ F : x.Reply × RAll St → ℝ≥0∞,
    mean (hostPre St a κ b x j) (fun r' => ind (¬ r'.2.2.2) * F (r'.1, absR St a κ b r'.2)) ≤
      mean (hostC St a κ x (absR St a κ b j)) F

/-- **The step of every move**, with the finalize votes as premises. -/
theorem obl_all (hV : St.Valid) (a : Rho × Mat) (κ : ℕ) (b : Pair)
    (hfinT : ∀ i v M φ listed chks (j : J1 St), v / St.L = κ → ¬ j.2.2 → Good a κ b j.1 j.2.1 →
      StepObl a κ b (.finalize i v M φ listed chks) j)
    (hfinO : ∀ i v M φ listed chks (j : J1 St), v / St.L ≠ κ → ¬ j.2.2 → Good a κ b j.1 j.2.1 →
      StepObl a κ b (.finalize i v M φ listed chks) j)
    (x : Move St) (j : J1 St) (hb : ¬ j.2.2) (hG : Good a κ b j.1 j.2.1) : StepObl a κ b x j := by
  intro F
  cases x with
  | hash y => exact obl_hash a κ b y j hb hG.settled F
  | oracle z => exact obl_oracle a κ b z j hb hG.settled F
  | key κ' r o =>
    by_cases hk : κ' = κ
    · subst hk; exact obl_key a κ' b r o j hb hG.noKey F
    · exact obl_key_other a κ b κ' hk r o j hb hG.settled F
  | table κ' g =>
    by_cases hk : κ' = κ
    · subst hk; exact obl_table a κ' b g j hb hG.noTable F
    · exact obl_table_other a κ b κ' hk g j hb hG.settled F
  | entry i κ' e ent => exact obl_entry a κ b i κ' e ent j hb hG.settled hG.stand F
  | deal v ψ => exact obl_deal a κ b v ψ j hb hG.settled hG.stand F
  | notarize i v M =>
    by_cases hv : v / St.L = κ
    · exact obl_notarize_target hV a κ b i v M hv j hb hG F
    · exact obl_notarize_other a κ b i v M hv j hb hG.settled F
  | finalize i v M φ listed chks =>
    by_cases hv : v / St.L = κ
    · exact hfinT i v M φ listed chks j hv hb hG F
    · exact hfinO i v M φ listed chks j hv hb hG F

theorem finalMass_le_one (few : State St → Bytes → Prop) (a : Rho × Mat) (f : Forgery) (s : State St) (T : PTab St) :
    finalMass few a f s T ≤ 1 := mean_le_one _ fun _ => ind_le_one _

theorem sum_finalMassK_le_one (few : State St → Bytes → Prop) (a : Rho × Mat) (f : Forgery) (s : State St) (T : PTab St) :
    ∑ κ ∈ range St.U, finalMassK few κ a f s T ≤ 1 := by
  by_cases hk : f.κ < St.U
  · rw [Finset.sum_eq_single_of_mem f.κ (mem_range.2 hk) (fun κ _ hne => by simp [finalMassK, Ne.symm hne])]
    simp only [finalMassK, if_true]; exact finalMass_le_one few a f s T
  · rw [Finset.sum_eq_zero fun κ hκ => by
      simp only [finalMassK]; split_ifs with h
      · exact absurd (h ▸ mem_range.1 hκ) hk
      · rfl]
    exact zero_le

theorem hostPre_stays (a : Rho × Mat) (κ : ℕ) (b : Pair) (x : Move St) (j : J1 St) (hb : j.2.2) :
    ∀ r ∈ (hostPre St a κ b x j).support, r.2.2.2 := by
  intro r hr
  simp only [hostPre, PMF.mem_support_map_iff] at hr
  obtain ⟨y, -, rfl⟩ := hr
  exact Or.inl hb

/-- **The sum over keys.** -/
theorem reduces_of (few : State St → Bytes → Prop) (consent : (ℕ → Option Core.Slot) → Bytes → Prop)
    (htransfer : ∀ a κ b (s : State St) T, Good a κ b s T → ∀ bad f,
      finalMassK few κ a f s T ≤ coreMass consent a f (absR St a κ b (s, T, bad)))
    (𝒜 : Adversary St)
    (hsteps : ∀ a κ b x (j : J1 St), ¬ j.2.2 → Good a κ b j.1 j.2.1 → StepObl a κ b x j)
    (hkeeps : ∀ a κ b x (j : J1 St), Inv a κ b j → ∀ r ∈ (hostPre St a κ b x j).support, Inv a κ b r.2)
    (hstart : ∀ a κ b, Inv a κ b (j1Start St)) :
    lazy Point.law (game St few 𝒜) (fun _ => none) True ≤
      ∑ κ ∈ range St.U, ENNReal.ofReal (Core.chance St.S consent (toCore κ 𝒜)) + badMass St 𝒜 := by
  rw [chance_eq]
  -- each run's test is at most the sum over keys, split by the flag
  have hsplit : ∀ a, mean (lawWith (hostJ1 St a) (𝒜 a) (j1Start St)) (fun r => finalMass few a r.1 r.2.1 r.2.2.1) ≤
      ∑ κ ∈ range St.U, mean (lawWith (hostJ1 St a) (𝒜 a) (j1Start St))
        (fun r => ind (¬ r.2.2.2) * finalMassK few κ a r.1 r.2.1 r.2.2.1) +
      mean (lawWith (hostJ1 St a) (𝒜 a) (j1Start St)) (fun r => ind r.2.2.2) := by
    intro a
    rw [← mean_sum, ← mean_add]
    refine mean_mono _ fun r _ => ?_
    refine (finalMass_le_sum few a r.1 r.2.1 r.2.2.1).trans ?_
    by_cases hb : r.2.2.2
    · have h0 : ∀ x, ind (¬ r.2.2.2) * finalMassK few x a r.1 r.2.1 r.2.2.1 = 0 := fun x => by simp [ind, hb]
      simp only [h0, Finset.sum_const_zero, zero_add, ind_pos hb]
      exact sum_finalMassK_le_one few a r.1 r.2.1 r.2.2.1
    · simp [hb]
  -- each key's part, with the flag down, is the core's chance with the reduction
  have hkey : ∀ κ, mean (unif (Rho × Mat)) (fun a => mean (lawWith (hostJ1 St a) (𝒜 a) (j1Start St))
      (fun r => ind (¬ r.2.2.2) * finalMassK few κ a r.1 r.2.1 r.2.2.1)) ≤
      ENNReal.ofReal (Core.chance St.S consent (toCore κ 𝒜)) := by
    intro κ
    rw [coreChance_eq]
    refine mean_mono _ fun a _ => ?_
    rw [hostJ1_early a κ (𝒜 a) (j1Start St) rfl, mean_bind]
    refine mean_mono _ fun b _ => ?_
    have hinv := lawWith_inv (Inv := Inv a κ b) (fun x j hj r hr => hkeeps a κ b x j hj r hr) (𝒜 a) (hstart a κ b)
    have h1 : mean (lawWith (hostPre St a κ b) (𝒜 a) (j1Start St))
        (fun r => ind (¬ r.2.2.2) * finalMassK few κ a r.1 r.2.1 r.2.2.1) ≤
        mean (lawWith (hostPre St a κ b) (𝒜 a) (j1Start St))
          (fun r => ind (¬ r.2.2.2) * coreMass consent a r.1 (absR St a κ b r.2)) :=
      mean_mono _ fun r hr => by
        by_cases hb : r.2.2.2
        · simp [hb]
        · have hG : Good a κ b r.2.1 r.2.2.1 := (hinv r hr).resolve_left hb
          simp only [hb, not_false_eq_true, ind_pos, one_mul]
          exact htransfer a κ b r.2.1 r.2.2.1 hG r.2.2.2 r.1
    refine h1.trans ?_
    · rw [← absR_start a κ b]
      exact Tools.mean_lawWith_follow_inv (absR St a κ b) (fun j => j.2.2) (Inv a κ b)
        (fun x j hj hb F => hsteps a κ b x j hb (hj.resolve_left hb) F)
        (fun x j hb r hr => hostPre_stays a κ b x j hb r hr)
        (fun x j hj r hr => hkeeps a κ b x j hj r hr) (𝒜 a) (j1Start St) (hstart a κ b)
        (fun r => coreMass consent a r.1 r.2)
  calc mean (unif (Rho × Mat)) (fun a => mean (lawWith (hostJ1 St a) (𝒜 a) (j1Start St))
        (fun r => finalMass few a r.1 r.2.1 r.2.2.1))
      ≤ mean (unif (Rho × Mat)) (fun a => ∑ κ ∈ range St.U, mean (lawWith (hostJ1 St a) (𝒜 a) (j1Start St))
          (fun r => ind (¬ r.2.2.2) * finalMassK few κ a r.1 r.2.1 r.2.2.1) +
          mean (lawWith (hostJ1 St a) (𝒜 a) (j1Start St)) (fun r => ind r.2.2.2)) := mean_mono _ fun a _ => hsplit a
    _ = ∑ κ ∈ range St.U, mean (unif (Rho × Mat)) (fun a => mean (lawWith (hostJ1 St a) (𝒜 a) (j1Start St))
          (fun r => ind (¬ r.2.2.2) * finalMassK few κ a r.1 r.2.1 r.2.2.1)) + badMass St 𝒜 := by
        rw [mean_add, mean_sum]; rfl
    _ ≤ _ := by gcongr with κ; exact hkey κ

theorem lockLoss_nonneg (St : Setting) (Q : ℕ) : 0 ≤ lockLoss St Q := by
  unfold lockLoss; positivity

/-- **Theorem A's first step from its parts**: the bound on the flag, the steps of the finalize votes, and the invariant. -/
theorem reduces_of_parts (hBad : BadBound)
    (hfinT : ∀ (St : Setting), St.Valid → ∀ a κ b i v M φ listed chks (j : J1 St), v / St.L = κ → ¬ j.2.2 →
      Good a κ b j.1 j.2.1 → StepObl a κ b (.finalize i v M φ listed chks) j)
    (hfinO : ∀ (St : Setting), St.Valid → ∀ a κ b i v M φ listed chks (j : J1 St), v / St.L ≠ κ → ¬ j.2.2 →
      Good a κ b j.1 j.2.1 → StepObl a κ b (.finalize i v M φ listed chks) j)
    (hkeeps : ∀ (St : Setting), St.Valid → ∀ a κ b x (j : J1 St), Inv a κ b j →
      ∀ r ∈ (hostPre St a κ b x j).support, Inv a κ b r.2)
    (hstart : ∀ (St : Setting) a κ b, Inv a κ b (j1Start St)) : Reduces := by
  intro St 𝒜 qG qV hV hG hVt
  have hE := reduces_of fewFinal Core.consentAnswer (fun a κ b s T hG bad f => win_transfer a κ b s T hG bad f) 𝒜
    (fun a κ b x j hb hg => obl_all hV a κ b (hfinT St hV a κ b) (hfinO St hV a κ b) x j hb hg)
    (hkeeps St hV) (hstart St)
  have hB := hBad St 𝒜 qG qV hV hG hVt
  have hC : ∀ κ, 0 ≤ Core.chance St.S Core.consentAnswer (toCore κ 𝒜) := fun κ => ENNReal.toReal_nonneg
  have h2 : lazy Point.law (game St fewFinal 𝒜) (fun _ => none) True ≤
      ENNReal.ofReal (∑ κ ∈ range St.U, Core.chance St.S Core.consentAnswer (toCore κ 𝒜) + lockLoss St (gCalls St qG qV)) := by
    rw [ENNReal.ofReal_add (Finset.sum_nonneg fun κ _ => hC κ) (lockLoss_nonneg St _), ENNReal.ofReal_sum_of_nonneg
      fun κ _ => hC κ]
    exact hE.trans (add_le_add le_rfl hB)
  have := ENNReal.toReal_le_of_le_ofReal (add_nonneg (Finset.sum_nonneg fun κ _ => hC κ) (lockLoss_nonneg St _)) h2
  exact this

/-- **The weaker claim's first step from its parts.** -/
theorem reduces_notarize_of_parts (hBad : BadBound)
    (hfinT : ∀ (St : Setting), St.Valid → ∀ a κ b i v M φ listed chks (j : J1 St), v / St.L = κ → ¬ j.2.2 →
      Good a κ b j.1 j.2.1 → StepObl a κ b (.finalize i v M φ listed chks) j)
    (hfinO : ∀ (St : Setting), St.Valid → ∀ a κ b i v M φ listed chks (j : J1 St), v / St.L ≠ κ → ¬ j.2.2 →
      Good a κ b j.1 j.2.1 → StepObl a κ b (.finalize i v M φ listed chks) j)
    (hkeeps : ∀ (St : Setting), St.Valid → ∀ a κ b x (j : J1 St), Inv a κ b j →
      ∀ r ∈ (hostPre St a κ b x j).support, Inv a κ b r.2)
    (hstart : ∀ (St : Setting) a κ b, Inv a κ b (j1Start St)) : ReducesNotarize := by
  intro St 𝒜 qG qV hV hG hVt
  have hE := reduces_of fewNotarize Core.consentBind (fun a κ b s T hG bad f => win_transfer_notarize a κ b s T hG bad f) 𝒜
    (fun a κ b x j hb hg => obl_all hV a κ b (hfinT St hV a κ b) (hfinO St hV a κ b) x j hb hg)
    (hkeeps St hV) (hstart St)
  have hB := hBad St 𝒜 qG qV hV hG hVt
  have hC : ∀ κ, 0 ≤ Core.chance St.S Core.consentBind (toCore κ 𝒜) := fun κ => ENNReal.toReal_nonneg
  have h2 : lazy Point.law (game St fewNotarize 𝒜) (fun _ => none) True ≤
      ENNReal.ofReal (∑ κ ∈ range St.U, Core.chance St.S Core.consentBind (toCore κ 𝒜) + lockLoss St (gCalls St qG qV)) := by
    rw [ENNReal.ofReal_add (Finset.sum_nonneg fun κ _ => hC κ) (lockLoss_nonneg St _), ENNReal.ofReal_sum_of_nonneg
      fun κ _ => hC κ]
    exact hE.trans (add_le_add le_rfl hB)
  exact ENNReal.toReal_le_of_le_ofReal (add_nonneg (Finset.sum_nonneg fun κ _ => hC κ) (lockLoss_nonneg St _)) h2

/-- **Theorem A's first step**, from the bound on the flag and the steps of the finalize votes. -/
theorem reduces_of_fin (hBad : BadBound)
    (hfinT : ∀ (St : Setting), St.Valid → ∀ a κ b i v M φ listed chks (j : J1 St), v / St.L = κ → ¬ j.2.2 →
      Good a κ b j.1 j.2.1 → StepObl a κ b (.finalize i v M φ listed chks) j)
    (hfinO : ∀ (St : Setting), St.Valid → ∀ a κ b i v M φ listed chks (j : J1 St), v / St.L ≠ κ → ¬ j.2.2 →
      Good a κ b j.1 j.2.1 → StepObl a κ b (.finalize i v M φ listed chks) j) : Reduces :=
  reduces_of_parts hBad hfinT hfinO (fun _ hV a κ b x j hj => inv_keeps hV a κ b x j hj) (fun _ a κ b => inv_start a κ b)

/-- **The weaker claim's first step**, from the bound on the flag and the steps of the finalize votes. -/
theorem reduces_notarize_of_fin (hBad : BadBound)
    (hfinT : ∀ (St : Setting), St.Valid → ∀ a κ b i v M φ listed chks (j : J1 St), v / St.L = κ → ¬ j.2.2 →
      Good a κ b j.1 j.2.1 → StepObl a κ b (.finalize i v M φ listed chks) j)
    (hfinO : ∀ (St : Setting), St.Valid → ∀ a κ b i v M φ listed chks (j : J1 St), v / St.L ≠ κ → ¬ j.2.2 →
      Good a κ b j.1 j.2.1 → StepObl a κ b (.finalize i v M φ listed chks) j) : ReducesNotarize :=
  reduces_notarize_of_parts hBad hfinT hfinO (fun _ hV a κ b x j hj => inv_keeps hV a κ b x j hj)
    (fun _ a κ b => inv_start a κ b)

/-- The reduction makes at most `qH + 4 qV` calls of `H`. -/
def CountCalls : Prop := ∀ (St : Setting) (𝒜 : Adversary St) (qH qV κ : ℕ), (∀ a, (𝒜 a).Calls Move.isH qH) →
  (∀ a, (𝒜 a).Calls Move.isVote qV) → ∀ a, (toCore κ 𝒜 a).Calls Core.Move.isHash (qH + 4 * qV)

/-- **Theorem A**, from its first step, the core's bound and the count of calls. -/
theorem unforgeable_of (hR : Reduces) (hB : Core.BoundAnswer) (hC : CountCalls) : Unforgeable := by
  intro St W eS μ e δ hV hFit he hImg hδ o₀ 𝒜 qH qG qV hH hG hVt
  refine (hR St 𝒜 qG qV hV hG hVt).trans (add_le_add (Finset.sum_le_sum fun κ _ => ?_) le_rfl)
  exact hB St.S W eS μ e δ hFit he hImg hδ (toCore κ 𝒜) (qH + 4 * qV) o₀ (hC St 𝒜 qH qV κ hH hVt)

/-- **The weaker claim**, from its first step, the core's bound at binding and the count of calls. -/
theorem unforgeable_notarize_of (hR : ReducesNotarize) (hB : Core.BoundBind) (hC : CountCalls) : UnforgeableNotarize := by
  intro St W eS μ hV hFit o₀ 𝒜 qH qG qV hH hG hVt
  refine (hR St 𝒜 qG qV hV hG hVt).trans (add_le_add (Finset.sum_le_sum fun κ _ => ?_) le_rfl)
  exact hB St.S W eS μ hFit (toCore κ 𝒜) (qH + 4 * qV) o₀ (hC St 𝒜 qH qV κ hH hVt)

theorem countCalls : CountCalls := fun _ 𝒜 qH qV κ hH hV a => toCore_calls κ 𝒜 qH qV hH hV a

/-- **The step of a finalize vote in a view of the target**, with its premises from the invariant. -/
theorem finStepTarget : ∀ (St : Setting), St.Valid → ∀ a κ b i v M φ listed chks (j : J1 St), v / St.L = κ → ¬ j.2.2 →
    Good a κ b j.1 j.2.1 → StepObl a κ b (.finalize i v M φ listed chks) j :=
  fun _ hV a κ b i v M φ listed chks j hv hb hG F =>
    obl_finalize_target hV a κ b i v M φ listed chks hv j hb hG.settled hG.share hG.mults hG.pads hG.bound hG.slots
      hG.together (fun j' w M' j'' w' M'' z hw hw' hj' hj'' h3 ho h3' hp hp' =>
        hG.padOne j' j'' w w' M' M'' z hw hw' hj' hj'' h3 ho h3' hp hp') hG.v3tab F

/-- **The step of a finalize vote in a view of another key.** -/
theorem finStepOther : ∀ (St : Setting), St.Valid → ∀ a κ b i v M φ listed chks (j : J1 St), v / St.L ≠ κ → ¬ j.2.2 →
    Good a κ b j.1 j.2.1 → StepObl a κ b (.finalize i v M φ listed chks) j :=
  fun _ _ a κ b i v M φ listed chks j hv hb hG F => obl_finalize_other a κ b i v M φ listed chks hv j hb hG.settled F

/-- **Theorem A's first step**, from the bound on the flag. -/
theorem reduces_fin (hBad : BadBound) : Reduces := reduces_of_fin hBad finStepTarget finStepOther

/-- **The weaker claim's first step**, from the bound on the flag. -/
theorem reduces_notarize_fin (hBad : BadBound) : ReducesNotarize :=
  reduces_notarize_of_fin hBad finStepTarget finStepOther

/-- **Theorem A**, from the bound on the flag and the core's bound. -/
theorem unforgeable_fin (hBad : BadBound) (hB : Core.BoundAnswer) : Unforgeable :=
  unforgeable_of (reduces_fin hBad) hB countCalls

/-- **The weaker claim**, from the bound on the flag and the core's bound at binding. -/
theorem unforgeable_notarize_fin (hBad : BadBound) (hB : Core.BoundBind) : UnforgeableNotarize :=
  unforgeable_notarize_of (reduces_notarize_fin hBad) hB countCalls
end Freshet.Views
