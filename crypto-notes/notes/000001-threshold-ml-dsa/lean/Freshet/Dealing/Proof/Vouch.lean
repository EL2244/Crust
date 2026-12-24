import Freshet.Dealing.Proof.VouchLog
/-! # A forgery carries an honest vouch, or forges an identity key (`VouchStep`)

After range keys' `RangeKeys.Proof.Outer`. At each fixed value of the oracles, a forgery whose card carries no vouch that
an honest listed party made has an honest listed party `i` whose vouch passes its check and was never vouched for; then
`eufGame 𝒜 i` wins at that point (`over_euf`). Averaging over the oracles gives `VouchStep`. -/
noncomputable section
namespace Freshet.Dealing
open Common Common.Hop ShortLived Classical Finset Function
open scoped ENNReal
variable {G : Setting} {α : Type}

/-- The verdict on the vouch at place `n` of a card, at the fixed oracles `g`. -/
def verdict (g : (z : Point G) → z.Ans) (pub : Keys G) (F : Forgery G) (n : Fin G.D) : PMF Prop :=
  fixed g ((G.Γ.verify (pub (F.who n)) (G.str F.pk F.terms) (F.vouches n)).via hashG)
/-- The verifier's tests, given the verdicts on the vouches and that of the stock verifier. -/
def Okay (a : Rho × Mat) (F : Forgery G) (card : Fin G.D → Prop) (ok : Prop) : Prop :=
  (∀ i, F.who i ∉ G.C → card i) ∧ G.covers F.terms (G.view F.M) ∧ (F.pk.rho = a.1 → F.pk.A = a.2) ∧ ok
theorem mean_passes (g : (z : Point G) → z.Ans) (a : Rho × Mat) (pub : Keys G) (F : Forgery G) (φ : Prop → ℝ≥0∞) :
    mean (fixed g (passes a pub F)) φ = mean (each G.D (verdict g pub F)) fun card =>
      mean (fixed g (accepts hashG 55 F.pk (Core.formatted F.salt F.M) F.sig)) fun ok => φ (Okay a F card ok) := by
  rw [passes, RangeKeys.mean_fixed_bind, RangeKeys.fixed_each']
  refine congrArg _ (funext fun card => ?_)
  rw [RangeKeys.mean_fixed_bind]
  refine congrArg _ (funext fun ok => ?_)
  rw [fixed_pure, mean_pure]; rfl

variable (g : (z : Point G) → z.Ans) (𝒜 : Adversary G)
/-- The mean of `φ` over the matrix, the run and the verdicts. -/
def overRun (φ : Rho × Mat → Forgery G → State G → (Fin G.D → Prop) → Prop → ℝ≥0∞) : ℝ≥0∞ :=
  mean (unif (Rho × Mat)) fun a => mean (fixed g (body a 𝒜)) fun r =>
    mean (each G.D (verdict g (fun i => (r.1 i).1) r.2.1)) fun card =>
      mean (fixed g (accepts hashG 55 r.2.1.pk (Core.formatted r.2.1.salt r.2.1.M) r.2.1.sig)) (φ a r.2.1 r.2.2 card)
/-- Fewer than `N - 2f` honest finalize votes on the block under the card's key. -/
def Few (a : Rho × Mat) (F : Forgery G) (s : State G) : Prop := #(s.finalizers a F.pk F.M) < G.N - 2 * G.f
/-- The card carries a vouch of its string that an honest listed party made. -/
def Carried (F : Forgery G) (s : State G) : Prop := ∃ n, F.who n ∉ G.C ∧ (F.who n, G.str F.pk F.terms) ∈ s.vouched
theorem over_forged : mean (fixed g (Ending.Forged <$> game 𝒜)) ind =
    overRun g 𝒜 fun a F s card ok => ind (Okay a F card ok ∧ Few a F s) := by
  simp only [game, play_eq, RangeKeys.mean_fixed_map, RangeKeys.mean_fixed_bind, RangeKeys.mean_fixed_sample,
    mean_passes]; rfl
theorem over_carried : mean (fixed g ((fun e => e.Forged ∧ e.Vouched) <$> game 𝒜)) ind =
    overRun g 𝒜 fun a F s card ok => ind ((Okay a F card ok ∧ Few a F s) ∧ Carried F s) := by
  simp only [game, play_eq, RangeKeys.mean_fixed_map, RangeKeys.mean_fixed_bind, RangeKeys.mean_fixed_sample,
    mean_passes]; rfl

/-- The card holds a vouch of party `i` on a string that `i` did not vouch for. -/
def Unvouched (F : Forgery G) (s : State G) (i : Party G) : Prop :=
  F.who (F.slot i) = i ∧ (i, G.str F.pk F.terms) ∉ s.vouched
theorem slot_who (F : Forgery G) (n : Fin G.D) : F.slot (F.who n) = n := by
  have e : ∃ m, F.who m = F.who n := ⟨n, rfl⟩
  rw [Forgery.slot, dif_pos e]; exact F.who.injective e.choose_spec
/-- A card of `D = f + 1` distinct parties lists an honest one. -/
theorem some_honest (hG : G.Fit) (F : Forgery G) : ∃ n, F.who n ∉ G.C := by
  by_contra hc
  push_neg at hc
  have hsub : univ.map F.who ⊆ G.C := fun x hx => by
    obtain ⟨n, -, rfl⟩ := Finset.mem_map.1 hx; exact hc n
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_map, Finset.card_univ, Fintype.card_fin, hG.1.2.2.1] at h1
  exact absurd h1 (by simp [RangeKeys.Setting.D])
theorem split_forged (hG : G.Fit) {a : Rho × Mat} {F : Forgery G} {s : State G} {card : Fin G.D → Prop} {ok : Prop}
    (h : Okay a F card ok ∧ Few a F s) :
    (∃ i ∈ G.Cᶜ, card (F.slot i) ∧ Unvouched F s i) ∨ ((Okay a F card ok ∧ Few a F s) ∧ Carried F s) := by
  by_cases v : Carried F s
  · exact .inr ⟨h, v⟩
  · refine .inl ?_
    obtain ⟨n, hn⟩ := some_honest hG F
    refine ⟨F.who n, mem_compl.2 hn, by rw [slot_who]; exact h.1.1 n hn, by rw [slot_who], fun hv => v ⟨n, hn, hv⟩⟩

theorem over_euf (i : Party G) :
    (overRun g 𝒜 fun _ F s card _ => ind (card (F.slot i) ∧ Unvouched F s i)) ≤ mean (fixed g (eufGame 𝒜 i)) ind := by
  simp only [eufGame, overRun, body, RangeKeys.mean_fixed_map, RangeKeys.mean_fixed_bind, RangeKeys.mean_fixed_sample,
    RangeKeys.fixed_each', mean_const]
  rw [mean_comm (fixed g (G.Γ.keygen.via hashG))]
  refine mean_mono _ fun a _ => ?_
  rw [mean_each_update _ i]
  refine mean_mono _ fun k₀ _ => mean_mono _ fun k _ => ?_
  have pub : (fun j => (update k i k₀ j).1) = update (fun j => (k j).1) i k₀.1 := funext fun j => by
    by_cases e : j = i
    · subst e; simp
    · simp [e]
  rw [← logged_fst i k k₀ _ [], RangeKeys.mean_fixed_map, pub]
  refine mean_mono _ fun r hr => ?_
  have al := RangeKeys.fixed_leaves g (logged_run i k₀.2 k a _) r hr
  rw [RangeKeys.mean_coord _ (r.1.1.slot i) fun v => ind (v ∧ Unvouched r.1.1 r.1.2 i)]
  by_cases u : Unvouched r.1.1 r.1.2 i
  · rw [verdict, u.1, update_self]
    exact mean_mono _ fun v _ => ind_mono fun h => ⟨h.1, fun c => (al _ c).elim u.2 fun n => n _ _ rfl⟩
  · exact (mean_le _ fun v _ => (ind_neg fun h => u h.2).le).trans zero_le

theorem vouchStep : VouchStep := by
  intro G hG 𝒜
  have key := RangeKeys.averaged_sum Point.law G.Cᶜ (Ending.Forged <$> game 𝒜) (eufGame 𝒜)
    ((fun e => e.Forged ∧ e.Vouched) <$> game 𝒜) (pure false) fun g => by
    rw [over_forged, over_carried]
    have z : mean (fixed g (pure false : O G Bool)) (fun b => ind (b = true)) = 0 := by
      simp [fixed_pure, ind]
    rw [z, add_zero]
    refine le_trans ?_ (add_le_add (sum_le_sum fun i _ => over_euf g 𝒜 i) le_rfl)
    simp only [overRun, ← mean_sum, ← mean_add]
    refine mean_mono _ fun a _ => mean_mono _ fun r _ => mean_mono _ fun card _ => mean_mono _ fun ok _ => ?_
    by_cases h : Okay a r.2.1 card ok ∧ Few a r.2.1 r.2.2
    · refine (ind_mono fun _ => split_forged hG h).trans ((ind_or_le ..).trans (add_le_add ?_ le_rfl))
      exact ind_exists_mem_le ..
    · rw [ind_neg h]; exact zero_le
  have ne {β : Type} (p : PMF β) (x) : p x ≠ ⊤ := PMF.apply_ne_top _ _
  have e : lazy Point.law (pure false : O G Bool) (fun _ => none) true = 0 := by
    show (PMF.pure false) true = 0; simp
  rw [e, add_zero] at key
  have s : ∑ i ∈ G.Cᶜ, lazy Point.law (eufGame 𝒜 i) (fun _ => none) True ≠ ⊤ := ENNReal.sum_ne_top.2 fun _ _ => ne _ _
  have h1 := toReal_le_add s (ne _ _) key
  rw [ENNReal.toReal_sum fun _ _ => ne _ _] at h1
  have h2 : ∑ i ∈ G.Cᶜ, (lazy Point.law (eufGame 𝒜 i) (fun _ => none) True).toReal ≤
      ∑ i, (lazy Point.law (eufGame 𝒜 i) (fun _ => none) True).toReal :=
    Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => ENNReal.toReal_nonneg
  have h3 : forged 𝒜 = ∑ i, (lazy Point.law (eufGame 𝒜 i) (fun _ => none) True).toReal := by
    simp only [forged, euf_eq]
  rw [h3]
  exact h1.trans (add_le_add h2 le_rfl)
end Freshet.Dealing
