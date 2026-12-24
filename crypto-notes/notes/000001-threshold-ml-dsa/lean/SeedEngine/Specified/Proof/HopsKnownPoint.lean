import SeedEngine.Specified.Proof.HopsKnownPot
/-! The potential at a call that asks new keys of a first coin. -/
noncomputable section
namespace SeedEngine.Specified.Proof
open Finset Function Classical Common Setting Streaming
open SeedEngine.Proof.Pages (dom card_update mean_mem)
open scoped ENNReal
set_option linter.unusedSectionVars false
attribute [-instance] instDecidableEqSum instDecidableEqProd

variable {G : Setting} [G.Chosen] {Y : Hashing G} {S : Streaming Y} {F : S.short.Fn} {most n m N : ℕ} {b : Y.Book}
  {o : Option (S.short.Named × Y.Book)} {T : Tab (Hash.Ans G)} {Td : G.Dg × G.K.Λ → Option (Fin Y.first.keys → G.Dg)}

theorem bookLay_off {K No Page : Type} {e : Reach No} {κ : Fin e.keys → K} (w : e.Pages Page) (b : K × No → Page) {y : K × No}
    (h : ∀ k, κ k ≠ y.1) : bookLay e κ w b y = b y := dif_neg fun ⟨x, c⟩ => h x.1 (by rw [c])

theorem bookLay_idem {K No Page : Type} {e : Reach No} (κ : Fin e.keys → K) (w : e.Pages Page) (b : K × No → Page) :
    bookLay e κ w (bookLay e κ w b) = bookLay e κ w b := by
  funext y
  unfold bookLay
  split_ifs <;> rfl

/-- Pages under other keys do not disturb pages that are laid out. -/
theorem bookLay_apart {K No Page : Type} {e : Reach No} {κ κ' : Fin e.keys → K} {w : e.Pages Page} (w' : e.Pages Page)
    {b : K × No → Page} (h : bookLay e κ w b = b) (far : ∀ k k', κ' k' ≠ κ k) :
    bookLay e κ w (bookLay e κ' w' b) = bookLay e κ' w' b := by
  funext y
  by_cases c : ∃ x : Σ k, Fin (e.count k), y = (κ x.1, e.number x.1 x.2)
  · have a := congrFun h y
    rw [bookLay, dif_pos c] at a
    rw [bookLay, dif_pos c, a, bookLay_off]
    obtain ⟨x, rfl⟩ := c
    exact fun k => far _ _
  · rw [bookLay, dif_neg c]

theorem hops_under_rare (hm : ∀ l, (S.reach l).keys ≤ most) (rid : G.Dg) :
    mean (unif G.Dg) (fun κ => ind (hopsUnder F o rid κ)) ≤ (most * Fintype.card G.Sets : ℕ) * (Fintype.card G.Dg : ℝ≥0∞)⁻¹ := by
  cases o with
  | none => exact (mean_le _ fun κ _ => (ind_neg fun ⟨_, a, _⟩ => by cases a).le).trans zero_le
  | some v =>
    refine (mean_ind_mono _ (E' := fun κ => ∃ U ∈ (univ : Finset G.Sets),
      ∃ k ∈ (univ : Finset (Fin (S.reach (.inl (.seed rid U))).keys)), κ = (v.1.at F (.inl (.seed rid U))).1 k) ?_).trans ?_
    · rintro κ - ⟨_, a, U, k, e⟩
      cases a
      exact ⟨U, mem_univ _, k, mem_univ _, e.symm⟩
    refine (mean_ind_exists_le _ _ _).trans ((sum_le_card_nsmul _ _ (most * (Fintype.card G.Dg : ℝ≥0∞)⁻¹) fun U _ => ?_).trans_eq ?_)
    · refine (mean_ind_exists_le _ _ _).trans ?_
      simp only [mean_ind_eq, unif_apply, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      gcongr
      exact hm _
    · rw [card_univ, nsmul_eq_mul]; push_cast; ring

theorem hops_share_rare (hm : ∀ l, (S.reach l).keys ≤ most) :
    mean (unif G.Dg) (hopsShare F o) ≤ (most * Fintype.card G.Sets : ℕ) * (Fintype.card G.Dg : ℝ≥0∞)⁻¹ :=
  (mean_comm _ _ _).trans_le (mean_le _ fun rid _ => hops_under_rare hm rid)

/-- The keys that were asked. -/
def hopsAsked (Td : G.Dg × G.K.Λ → Option (Fin Y.first.keys → G.Dg)) : Finset G.Dg := {κ | ∃ j v k, Td j = some v ∧ v k = κ}

theorem card_hopsAsked : #(hopsAsked Td) ≤ #(dom Td) * Y.first.keys := by
  refine (card_le_card (t := (dom Td).biUnion fun j => univ.image ((Td j).getD (Classical.arbitrary _))) fun κ h => ?_).trans
    (card_biUnion_le_card_mul _ _ _ fun j _ => card_image_le.trans (by simp))
  obtain ⟨j, v, k, e, rfl⟩ := (mem_filter.1 h).2
  exact mem_biUnion.2 ⟨j, by simp [dom, e], mem_image.2 ⟨k, mem_univ _, by rw [e]; rfl⟩⟩

variable (Y) in
/-- The price of one call, among N calls. -/
def hopsEach (most N : ℕ) : ℝ≥0∞ :=
  (Y.first.keys * (Y.first.keys + most * Fintype.card G.Sets) * N : ℕ) * (Fintype.card G.Dg : ℝ≥0∞)⁻¹

theorem hopsPot_point (hm : ∀ l, (S.reach l).keys ≤ most) (good : ¬ hopsBad F b o T Td) {i : G.Dg × G.K.Λ} (hi : Td i = none)
    (names : #(hopsNames T) + (m + 1) ≤ N) (asked : #(dom Td) + (m + 1) ≤ N) :
    mean (unif (Fin Y.first.keys → G.Dg)) (fun κ => mean (ro (Hash.law G) (.coin i.1 false i.2) T) fun r =>
      hopsPot F (hopsEach Y most N) m (bookLay Y.first κ (Y.join.symm r.1.2) b) o r.2 (update Td i (some κ))) ≤
    hopsPot F (hopsEach Y most N) (m + 1) b o T Td := by
  have laid : hopsLaid b T Td := by_contra fun c => good (.inl c)
  have moved (κ : Fin Y.first.keys → G.Dg) (w) : hopsMoved (bookLay Y.first κ w b) o ⊆ hopsMoved b o ∪ univ.image κ := fun y h => by
    by_cases c : ∃ k, κ k = y
    · exact mem_union_right _ (by simpa using c)
    · obtain ⟨v, a, no, e⟩ := (mem_filter.1 h).2
      rw [bookLay_off _ _ fun k e => c ⟨k, e⟩] at e
      exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, v, a, no, e⟩)
  refine (mean_mono _ (g' := fun κ => ∑ k, ind (κ k ∈ hopsAsked Td) + ∑ k, ∑ rid ∈ hopsNames T, ind (hopsUnder F o rid (κ k)) +
    m * (∑ y ∈ hopsMoved b o, hopsShare F o y + ∑ k, hopsShare F o (κ k)) + m * hopsEach Y most N)
    fun κ _ => mean_le _ fun r hr => ?_).trans ?_
  · unfold hopsPot
    gcongr
    · by_cases c : ∃ k, κ k ∈ hopsAsked Td
      · obtain ⟨k, c⟩ := c
        exact le_add_right ((ind_le_one _).trans ((ind_pos c).ge.trans
          (single_le_sum (f := fun k => ind (κ k ∈ hopsAsked Td)) (fun _ _ => zero_le) (mem_univ k))))
      refine le_add_left ((ind_mono (p' := ∃ k ∈ univ, ∃ rid ∈ hopsNames T, hopsUnder F o rid (κ k)) fun a => ?_).trans
        ((ind_exists_mem_le _ _).trans (sum_le_sum fun k _ => ind_exists_mem_le _ _)))
      rcases a with a | ⟨rid, a, y, e, u⟩
      · refine absurd (fun j v e => ?_) a
        by_cases k : j = i
        · subst k
          rw [update_self] at e
          cases e
          exact ⟨r.1, by rw [(mem_ro _ hr).1, update_self], bookLay_idem ..⟩
        · rw [update_of_ne k] at e
          obtain ⟨a, t, l⟩ := laid j v e
          exact ⟨a, hops_tab_keep hr t, bookLay_apart _ l fun k k' q => c ⟨k', mem_filter.2 ⟨mem_univ _, j, v, k, e, q.symm⟩⟩⟩
      · have a' : rid ∈ hopsNames T := by
          have : rid ∈ hopsAdd (hopsNames T) (.coin i.1 false i.2) r.1 := hops_names_step hr ▸ mem_coe.2 a
          exact this
        rcases mem_union.1 (moved κ _ e) with e | e
        · exact absurd (.inr ⟨rid, a', y, e, u⟩) good
        · obtain ⟨k, -, rfl⟩ := mem_image.1 e
          exact ⟨k, mem_univ _, rid, a', u⟩
    · refine (sum_le_sum_of_subset (moved κ _)).trans ((le_self_add.trans_eq sum_union_inter).trans (add_le_add_right ?_ _))
      exact sum_image_le_of_nonneg fun _ _ => zero_le
  have e₁ : ∑ k : Fin Y.first.keys, mean (unif (Fin Y.first.keys → G.Dg)) (fun κ => ind (κ k ∈ hopsAsked Td)) ≤
      Y.first.keys * ((N * Y.first.keys : ℕ) * (Fintype.card G.Dg : ℝ≥0∞)⁻¹) := by
    refine (sum_le_card_nsmul _ _ _ fun k _ => ?_).trans_eq (by rw [card_univ, Fintype.card_fin, nsmul_eq_mul])
    rw [hops_mean_entry k fun y => ind (y ∈ hopsAsked Td)]
    refine (mean_mem _).trans ?_
    rw [div_eq_mul_inv]
    gcongr
    exact card_hopsAsked.trans (Nat.mul_le_mul_right _ (by omega))
  have e₂ : ∑ k : Fin Y.first.keys, ∑ rid ∈ hopsNames T,
      mean (unif (Fin Y.first.keys → G.Dg)) (fun κ => ind (hopsUnder F o rid (κ k))) ≤
      Y.first.keys * (#(hopsNames T) * ((most * Fintype.card G.Sets : ℕ) * (Fintype.card G.Dg : ℝ≥0∞)⁻¹)) := by
    refine (sum_le_card_nsmul _ _ _ fun k _ => ?_).trans_eq (by rw [card_univ, Fintype.card_fin, nsmul_eq_mul])
    refine (sum_le_card_nsmul _ _ _ fun rid _ => ?_).trans_eq (nsmul_eq_mul ..)
    rw [hops_mean_entry k fun y => ind (hopsUnder F o rid y)]
    exact hops_under_rare hm rid
  have e₃ : ∑ k : Fin Y.first.keys, mean (unif (Fin Y.first.keys → G.Dg)) (fun κ => hopsShare F o (κ k)) ≤
      Y.first.keys * ((most * Fintype.card G.Sets : ℕ) * (Fintype.card G.Dg : ℝ≥0∞)⁻¹) := by
    refine (sum_le_card_nsmul _ _ _ fun k _ => ?_).trans_eq (by rw [card_univ, Fintype.card_fin, nsmul_eq_mul])
    rw [hops_mean_entry k (hopsShare F o)]
    exact hops_share_rare hm
  simp only [mean_add, mean_mul, mean_sum, mean_const]
  have hN : (#(hopsNames T) : ℝ≥0∞) + m ≤ N := by exact_mod_cast (by omega : #(hopsNames T) + m ≤ N)
  unfold hopsPot
  generalize ∑ y ∈ hopsMoved b o, hopsShare F o y = x
  have last : Y.first.keys * ((N * Y.first.keys : ℕ) * (Fintype.card G.Dg : ℝ≥0∞)⁻¹) + (#(hopsNames T) + m) *
      (Y.first.keys * ((most * Fintype.card G.Sets : ℕ) * (Fintype.card G.Dg : ℝ≥0∞)⁻¹)) ≤ hopsEach Y most N := by
    refine (add_le_add_right (mul_le_mul_left hN _) _).trans_eq ?_
    unfold hopsEach
    push_cast
    ring
  calc _ ≤ _ := add_le_add_left (add_le_add (add_le_add e₁ e₂) (mul_le_mul_right (add_le_add_right e₃ x) _)) _
    _ = m * x + m * hopsEach Y most N + (Y.first.keys * ((N * Y.first.keys : ℕ) * (Fintype.card G.Dg : ℝ≥0∞)⁻¹) +
      (#(hopsNames T) + m) * (Y.first.keys * ((most * Fintype.card G.Sets : ℕ) * (Fintype.card G.Dg : ℝ≥0∞)⁻¹))) := by ring
    _ ≤ m * x + m * hopsEach Y most N + hopsEach Y most N := add_le_add_right last _
    _ ≤ _ := (le_self_add (b := ind (hopsBad F b o T Td) + x)).trans_eq (by push_cast; ring)

end SeedEngine.Specified.Proof
