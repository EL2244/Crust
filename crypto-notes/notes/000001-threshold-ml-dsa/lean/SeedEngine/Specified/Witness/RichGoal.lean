import SeedEngine.Specified.Witness.RichPasses
import SeedEngine.Specified.Witness.PassesGoalMet
import SeedEngine.Specified.Witness.PassesControl
/-! # A second instance at the sizes of the specification: numbers for the ideal world, controls, and terms among 25 holders -/
noncomputable section
namespace SeedEngine.Specified.Witness.Rich
open Finset Function Classical Common SeedEngine.Witness
open Setup.Setting (Serves)
open Size (Met InGoal caps Block blockCount)
open Streaming
open scoped ENNReal

variable (Z : Terms) (x : Fin Z.N → Priv Z) (v : Res true) (y : Fin Z.N → Res true) (j₀ : Fin Z.N)

theorem asks_le : ((program Z).last + 2) * labels (G Z) 0 ≤ 2 ^ 52 := by
  have n : Fintype.card (G Z).H ≤ 31 := (Fintype.card_fin _).trans_le Z.few
  have a := last_le Z
  have b : Fintype.card (G Z).Sets ≤ 2 ^ 31 := (Fintype.card_subtype_le _).trans
    (Fintype.card_finset.trans_le (Nat.pow_le_pow_right two_pos n))
  have c : Fintype.card (Sym2 (G Z).H) ≤ 496 := Sym2.card.trans_le (Nat.choose_le_choose 2 (show _ ≤ 32 by omega))
  have e := card_family Z
  have d : labels (G Z) 0 ≤ 2 ^ 31 + 31 ^ 2 + 31 * 496 + (0 + 1) * (496 + 2 ^ 15) := by
    unfold labels
    gcongr
  exact (Nat.mul_le_mul (Nat.add_le_add_right a 2) d).trans (by norm_num)

variable (S : Streaming (hashing Z))

/-- On the set-up of the designs with one run for each of 31 parties. -/
def GoalMet : Prop := ∀ h₁ h₂ h₃, ∃ (T : Serves (G Z) S.short (setUp S 31 h₁ h₂ h₃)) (τ : _), T.fits τ ∧
  InGoal T (profile Z) (matching Z) (intake Z) (plan Z x v y j₀) (strings Z) τ id sizes caps (2 ^ 126) (2 ^ 112) (2 ^ 20)

variable {Z x v y}

set_option exponentiation.threshold 300 in
theorem goalMet (h : Sound Z x v y) (k : GyreHelped.Links.Key ≃ S.Key) (pages : ∀ l, ∑ i, (S.reach l).count i ≤ 2 ^ 22)
    (met : ∀ {P : Setup.Setting}, P.Ok → Met S P (profile Z) (matching Z) sizes caps (2 ^ 126) (2 ^ 112)) : GoalMet Z x v y j₀ S := by
  intro h₁ h₂ h₃
  obtain ⟨a, ⟨T, ⟨τ, fit⟩, -⟩, -, names, -⟩ := ready S 31 h₁ h₂ h₃ k
  obtain ⟨j, -, hj⟩ := exists_mem_notMem_of_card_lt_card (s := Z.corrupt) (t := univ) (by
    have := (card_le_card Z.within).trans_eq Z.plus.2
    have := Z.many
    rw [card_univ, Fintype.card_fin]; omega)
  exact ⟨T, τ, fit, (met a).inGoal (plan_fits Z (coins Z) (expand Z) x v y (Classical.arbitrary _) j₀ h) never wraps fit (Set.injOn_id _)
    ((small Z x v y j₀).trans (ENNReal.ofReal_le_ofReal (by norm_num))) ⟨mem_univ j, hj⟩ names (asks_le Z) (counted pages)⟩

/-- **In the form with Keccak** the honest run passes in the ideal world but for `2⁻¹¹⁹`, among up to 31 holders. Counter mode costs nothing here, so the
right side of `Whole` is at most `2⁻¹¹⁸` for the event that the run fails. -/
theorem keccak_goal (h : Sound Z x v y) : GoalMet Z x v y j₀ (keccak Z) ∧ ∀ P F₀, (keccakForm Z P F₀).squares {(G Z).plus} (2 ^ 20) = 0 :=
  ⟨goalMet j₀ _ h (.refl _) (keccak_pages Z) (met Z _ (keccak_reads Z _) (keccak_timed Z _) fun _ => le_rfl),
    fun P F₀ => by simp [Form.squares, keccakForm]⟩

/-- **So in the form with AES.** The right side of `Whole` is at most `2⁻⁶⁰` for this one batch. -/
theorem aes_goal (h : Sound Z x v y) : GoalMet Z x v y j₀ (aes Z) ∧
    ∀ P enc F₀, 1 / 2 ^ 118 + 2 * (aesForm Z P enc F₀).squares {(G Z).plus} (2 ^ 20) ≤ 1 / 2 ^ 60 := by
  refine ⟨goalMet j₀ _ h (.refl _) (aes_pages Z) (met Z _ (aes_reads Z _) (aes_timed Z _) fun _ => Nat.zero_le _), fun P enc F₀ => ?_⟩
  have c : Fintype.card Block = 2 ^ 128 :=
    (Fintype.card_fun (α := Fin 16) (β := Fin 256)).trans (by rw [Fintype.card_fin, Fintype.card_fin]; norm_num)
  change _ + 2 * (((#{(G Z).plus} : ℕ) : ℝ) * ((3 : ℕ) * (2 ^ 20 : ℕ)) * ((blockCount : ℕ) * ((blockCount : ℕ) - 1) / 2 / (Fintype.card Block : ℕ))) ≤ _
  rw [card_singleton, c, show blockCount = 6324224 from rfl]
  norm_num

/-! ## Controls -/

/-- **Control: the results depend on the inputs.** Wherever the batch passes as stated, its results fit other inputs with another product in some slot with
chance at most `2⁻²²⁴` on keys. -/
theorem other_fails (h : Passes Z x v y j₀ S) {x' v' s} (ne : times Z x s ≠ times Z x' s) (F : S.short.Fn) (T k z) :
    mean (keyed (profile Z) (intake Z) {(G Z).plus} F T (keyedRun (profile Z) (plan Z x v y j₀) (strings Z) F k z))
      (fun r => ind (Yields Z x' v' r.2.2)) ≤ .ofReal (1 / 2 ^ 224) :=
  (mean_mono _ fun r _ => ind_mono fun a b => ne (yields_apart (h.1 r b) a s)).trans ((h.2.1 F k z).2.1 T)

variable (Z x v y) in
/-- **Control: the private reply must be read from its string.** Let parties complete their strings as before but read no private reply from them. Then holder 1 never
gets a result. -/
theorem deaf (F : S.short.Fn) (T k z) : ∀ r ∈ (keyed (profile Z) { intake Z with split := fun _ _ _ _ => [] } {(G Z).plus} F T
    (keyedRun (profile Z) (plan Z x v y j₀) (strings Z) F k z)).support, r.2.2 (owner Z true) = none :=
  deaf_fails (t := Place.tag) (by rintro _ _ ⟨⟩; rfl) (fun _ _ _ _ => rfl) _ F T k z

/-- The table with `c` added to all covers under the key of the set `B`. -/
def shifted {E : Setting} (t : E.Table) (B : Finset E.H) (c : (b : E.Bundle) → (E.carrier b).T) : E.Table :=
  { t with cover := fun r g B' => if B' = B then t.cover r g B' + c else t.cover r g B' }

theorem message_shifted {E : Setting} [E.Chosen] (L : E.Live) (t : E.Table) {B j b} (hB : B ∈ E.family) (sub : B ⊆ L.req.prog.preparers) (hj : j ∈ B)
    (w : L.req.prog.when (.bundle b) = L.view.len + 1) (c e z) : L.message (shifted t B c) j e z (.bundle b) =
      L.message t j e z (.bundle b) + c b * (E.carrier b).slots.word L.req.prog.preparers B j := by
  have no : ¬ (L.req.prog.when (.bundle b) = L.view.len + 1 ∧ L.req.prog.owner (.bundle b) = some j) := fun h => nomatch h.2
  have yes : L.req.prog.when (.bundle b) = L.view.len + 1 ∧ j ∈ L.req.prog.senders (.bundle b) := ⟨w, sub hj⟩
  have bun : (Setting.Spot.bundle b : E.Spot).IsBundle := ⟨b, rfl⟩
  simp only [Setting.Live.message, Setting.Live.padded, Setting.padding, if_neg no, if_pos yes, if_pos bun, Setting.Program.cut,
    Setting.covering, Slots.cover, add_zero]
  rw [add_assoc]
  congr 1
  have one (s : Finset (Finset E.H)) (mem : B ∈ s) (g : Finset E.H → (E.carrier b).T) (r d) :
      ∑ x ∈ s, (shifted t B c).cover r d x b * g x = ∑ x ∈ s, t.cover r d x b * g x + c b * g B := by
    rw [← add_sum_erase _ _ mem, ← add_sum_erase _ _ mem, add_right_comm, ← add_mul]
    exact congrArg₂ (· + ·) (by simp [shifted]) (sum_congr rfl fun B' h => by simp [shifted, ne_of_mem_erase h])
  exact one _ (by simp [hB, sub, hj]) ..

theorem word_unit {H R σ : Type} [CommRing R] [Fintype σ] {π : Points H R} (S : Slots π σ) (M : Finset H) {B j} (hj : j ∈ B) : IsUnit (S.word M B j) :=
  .mul (IsUnit.prod_iff.2 fun s _ => by simpa using (S.slot s j).neg)
    (IsUnit.prod_iff.2 fun l hl => π.apart _ _ fun e => (mem_sdiff.1 hl).2 (e ▸ hj))

variable (Z) in
/-- **The covers are in use.** With no folds, take a set with a key for covers, a member, and a run of the program after round 1 or 2. Two tables that differ under this key
alone give the member two different messages at the bundle of the next round. -/
theorem covers_move (flat : Z.fold = false) {B j} (hB : B ∈ (G Z).family) (hj : j ∈ B) (L : (G Z).Live) (hL : L.req.prog = program Z) (b : Bool)
    (len : L.view.len = 1 + b.toNat) (t e z) : L.message (shifted t B 1) j e z (.bundle b) ≠ L.message t j e z (.bundle b) := by
  have w : L.req.prog.when (.bundle b) = L.view.len + 1 := by
    rw [hL, len]
    cases b
    exacts [(when_bundle Z _ _ (.kept 0) _ ((bundle_iff Z).2 ⟨flat, rfl⟩)).symm, (when_bundle Z _ _ (.opened 0) _ ((bundle_iff Z).2 ⟨flat, rfl⟩)).symm]
  rw [message_shifted L t hB (hL ▸ subset_univ _) hj w, Ne, add_eq_left]
  exact (one_mul _).trans_ne (IsUnit.ne_zero (M₀ := Res true) (word_unit _ _ hj))

/-! ## Among 25 holders -/

/-- Both forms meet all premises, and each sound plan passes in the real and in the ideal world. -/
def Both (Z : Terms) : Prop :=
  (∀ n h₁ h₂ h₃, Met (keccak Z) (setUp (keccak Z) n h₁ h₂ h₃) (profile Z) (matching Z) sizes caps (2 ^ 126) (2 ^ 112) ∧
    Met (aes Z) (setUp (aes Z) n h₁ h₂ h₃) (profile Z) (matching Z) sizes caps (2 ^ 126) (2 ^ 112)) ∧
  ∀ x v y j₀, Sound Z x v y → Passes Z x v y j₀ (keccak Z) ∧ Passes Z x v y j₀ (aes Z) ∧ GoalMet Z x v y j₀ (keccak Z) ∧ GoalMet Z x v y j₀ (aes Z)

theorem both (Z : Terms) : Both Z :=
  ⟨fun n h₁ h₂ h₃ => ⟨(keccak_met Z n h₁ h₂ h₃ (Classical.arbitrary _)).1, (aes_met Z n h₁ h₂ h₃ 1 (Classical.arbitrary _)).1⟩,
    fun _ _ _ j₀ h => ⟨keccak_passes j₀ h, aes_passes j₀ h, (keccak_goal j₀ h).1, (aes_goal j₀ h).1⟩⟩

/-- **Among 25 holders.** With `f = 8` there are nine slots, no folds and the anchors of the specification, eight holders are corrupt, and a key for covers is hidden. With
`f = 12` there is one slot with folds, and twelve holders are corrupt. Holders 0 and 1 are honest in both. -/
theorem among25 : (Both nineLast ∧ Covered nineLast ∧ nineLast.N = 25 ∧ nineLast.f = 8 ∧ nineLast.κ = 9 ∧ nineLast.fold = false ∧
      nineLast.anchors = Setup.Witness.Served.anchors 25 8 9) ∧
    Both singleLast ∧ #singleLast.corrupt = 12 ∧ (∀ b, owner singleLast b ∉ singleLast.corrupt) ∧ singleLast.N = 25 ∧ singleLast.f = 12 ∧
      singleLast.κ = 1 ∧ singleLast.fold = true :=
  ⟨⟨both _, nine_covered, rfl, rfl, rfl, rfl, rfl⟩, both _, by decide, by decide, rfl, rfl, rfl, rfl⟩

end SeedEngine.Specified.Witness.Rich
