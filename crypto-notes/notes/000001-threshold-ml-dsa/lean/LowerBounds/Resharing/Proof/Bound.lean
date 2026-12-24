import LowerBounds.Resharing.Proof.Sim
/-! # The count of chances

The old parties stop with chance `1 - δ`, the others then sign but for `1 - p`, signing by `sim` costs `ε`, and
judging with the true oracles costs `ν`. The attack puts out the string of the run with `sim`. -/
noncomputable section
namespace LowerBounds.Resharing
open Classical MeasureTheory
open scoped ENNReal
variable {T : Sorts} (X : System T)

theorem System.Pr_mono {A B : World T → T.Coins → Prop}
    (h : ∀ w ∈ X.μ.support, ∀ ω ∈ X.κ.support, A w ω → B w ω) : X.Pr A ≤ X.Pr B := by
  refine PMF.toOuterMeasure_mono _ fun x hx => ?_
  obtain ⟨w, hw, hx2⟩ := (PMF.mem_support_bind_iff _ _ _).1 hx.2
  rw [PMF.support_map] at hx2
  obtain ⟨ω, hω, rfl⟩ := hx2
  exact h w hw ω hω hx.1

theorem System.Pr_or (A B : World T → T.Coins → Prop) : X.Pr (fun w ω => A w ω ∨ B w ω) ≤ X.Pr A + X.Pr B :=
  measure_union_le {x : World T × T.Coins | A x.1 x.2} {x | B x.1 x.2}

/-- An event splits along another. -/
theorem System.Pr_split (A B : World T → T.Coins → Prop) : X.Pr A ≤ X.Pr B + X.Pr fun w ω => A w ω ∧ ¬ B w ω :=
  (X.Pr_mono fun w _ ω _ h => by by_cases h' : B w ω <;> simp [h, h']).trans (X.Pr_or _ _)

theorem System.Pr_zero {A : World T → T.Coins → Prop} (h : ∀ w ∈ X.μ.support, ∀ ω ∈ X.κ.support, ¬ A w ω) :
    X.Pr A = 0 :=
  le_antisymm ((X.Pr_mono (B := fun _ _ => False) h).trans (by simp [System.Pr])) zero_le

theorem System.Pr_le_one (A : World T → T.Coins → Prop) : X.Pr A ≤ 1 :=
  (PMF.toOuterMeasure_mono _ fun _ _ => trivial).trans
    (le_of_eq ((PMF.toOuterMeasure_apply_eq_one_iff _ Set.univ).2 (Set.subset_univ _)))

theorem System.Pr_one {A : World T → T.Coins → Prop} (h : ∀ w ∈ X.μ.support, ∀ ω ∈ X.κ.support, A w ω) :
    X.Pr A = 1 :=
  le_antisymm (X.Pr_le_one A) ((le_of_eq ((PMF.toOuterMeasure_apply_eq_one_iff _ Set.univ).2
    (Set.subset_univ _)).symm).trans (X.Pr_mono (A := fun _ _ => True) fun w hw ω hω _ => h w hw ω hω))

theorem bound_arith (p δ x : ℝ≥0∞) (hp : p ≤ 1) (h : 1 - δ ≤ x + (1 - p)) : p - δ ≤ x := by
  rw [tsub_le_iff_right] at h ⊢
  have h2 : p + 1 ≤ (x + δ) + 1 :=
    calc p + 1 ≤ p + (x + (1 - p) + δ) := by gcongr
      _ = (x + δ) + ((1 - p) + p) := by ring
      _ = (x + δ) + 1 := by rw [tsub_add_cancel_of_le hp]
  exact (ENNReal.add_le_add_iff_right ENNReal.one_ne_top).1 h2

theorem claim_holds : Claim := by
  intro T X L F m sch ord sim p δ ε ν hp ⟨hord, h1⟩ ⟨hL, h2⟩ h3a h3b hS hV
  set forge := X.forges (L ∪ F)ᶜ sch m (X.replay sim ord)
  have hsim : X.Pr (X.Signed sch ord m (System.simFor L sim)) ≤ forge + ν := by
    refine (X.Pr_split _ fun w ω =>
      X.Accepts w (X.atD sch w).orc m (X.after sch ord (System.simFor L sim w) w ω).out).trans (add_le_add ?_ hV)
    refine X.Pr_mono fun w hw ω _ h => ?_
    rwa [replay_eq X L F sch ord sim hord hL h3a h3b w hw ω]
  have key : 1 - δ ≤ (forge + ν + ε) + (1 - p) :=
    calc 1 - δ ≤ _ := h2
      _ ≤ X.Pr (X.Signed sch ord m World.sign) + (1 - p) := (X.Pr_split _ _).trans (add_le_add le_rfl h1)
      _ ≤ (forge + ν + ε) + (1 - p) := add_le_add (hS.trans (add_le_add hsim le_rfl)) le_rfl
  rw [tsub_le_iff_right, tsub_le_iff_right]
  exact bound_arith p δ _ hp key

theorem claimClass_holds : ClaimClass := by
  intro T X f p δ ε ν h sim F m hp hF hd hm hS hV
  obtain ⟨hD, h2, hu⟩ := h.leave h.empty h.card_empty
  refine ⟨?_, hu m hm, claim_holds T X _ F m _ _ sim p δ ε ν hp (h.signs F m _ hF hD (hu m hm)) h2 (h.inbox F m)
    h.start hS hV⟩
  rw [Finset.card_compl, Fintype.card_fin, Finset.card_union_of_disjoint hd, h.card_empty, hF, two_mul]

theorem simFor_eq {L : Finset (Fin T.N)} {sim : T.Sim} {w : World T} (h : w.sign = sim w.pub) :
    System.simFor L sim w = w.sign := by
  funext q; unfold System.simFor; split_ifs <;> simp [h]

/-- If the simulator is the true signing, (S) holds with no loss. -/
theorem simulates_zero {L : Finset (Fin T.N)} {sim : T.Sim} (h : ∀ w ∈ X.μ.support, w.sign = sim w.pub) (m sch ord) :
    X.Simulates L m sch ord sim 0 := by
  refine (X.Pr_mono fun w hw ω _ hx => ?_).trans le_self_add
  unfold System.Signed at hx ⊢
  rwa [simFor_eq (h w hw)]

/-- If moreover no signing changes a verdict, (V) holds with no loss. -/
theorem unnoticed_zero {L : Finset (Fin T.N)} {sim : T.Sim} (h : ∀ w ∈ X.μ.support, w.sign = sim w.pub)
    (hv : ∀ w ∈ X.μ.support, ∀ q ms e o m s, X.verify w.key (w.sign q ms e o).2 m s = X.verify w.key o m s)
    (m sch ord) : X.Unnoticed L m sch ord sim 0 := by
  refine le_of_eq (X.Pr_zero ?_)
  rintro w hw ω - ⟨⟨s, hs, hx⟩, hna⟩
  refine hna ⟨s, hs, ?_⟩
  rw [simFor_eq (h w hw)] at hx
  rw [← hx]
  exact (run_verdict X.rule w.pub w.sign (fun o => X.verify w.key o m s)
    (fun q ms e o => hv w hw q ms e o m s) _ _ _).symm

theorem claimIdeal_holds : ClaimIdeal := by
  intro N Old Text Data Token State Coin H Str Pub Key X verify f p δ h F m hs hv hp hF hd hm
  simpa using claimClass_holds _ X f p δ 0 0 h (fun _ => idealSign) F m hp hF hd hm (simulates_zero X hs _ _ _)
    (unnoticed_zero X hs (fun w hw q ms e o m s => by rw [hs w hw, hv, hv]; rfl) _ _ _)

end LowerBounds.Resharing
