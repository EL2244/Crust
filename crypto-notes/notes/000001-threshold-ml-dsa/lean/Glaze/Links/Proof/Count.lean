import Glaze.Links.Proof.Step

/-! # A count of lists of hits and misses

Fix some open columns, and the digits of all other columns. A test then splits the vectors that are left only at an open
column that is not known. A hit there makes it known and a miss costs a failure, so Pascal's rule bounds the count. -/

set_option linter.unusedSectionVars false

noncomputable section

namespace Glaze.Links

open Finset Glaze.Lasting
open scoped Classical

variable {Pair Digit : Type} [Fintype Pair] [Fintype Digit] {n : ℕ}

/-- The vectors of `D` fit, and agree off the open columns `U`. -/
def Tight (U : Pair → Finset (Fin n)) (s : Book Pair Digit n) (D : Finset (Pair → Fin n → Digit)) : Prop :=
  (∀ Δ ∈ D, s.Fits Δ) ∧ ∀ Δ ∈ D, ∀ Δ' ∈ D, ∀ p, ∀ c ∉ U p, Δ p c = Δ' p c

/-- The sum of `f` over each such set is at most the weight `W` of failures and known columns. -/
def Under (U : Pair → Finset (Fin n)) (W : (Pair → ℕ) → (Pair → Finset (Fin n)) → ℝ)
    (f : (Pair → Fin n → Digit) → Book Pair Digit n → ℝ) : Prop :=
  ∀ s D, Tight U s D → ∑ Δ ∈ D, f Δ s ≤ W s.fails s.known

/-- What the count asks of a weight, for summands of size at most `M`. -/
structure Weight (Digit : Type) (F : ℕ) (U : Pair → Finset (Fin n)) (M : ℝ) (W : (Pair → ℕ) → (Pair → Finset (Fin n)) → ℝ) : Prop where
  nonneg : ∀ a k, 0 ≤ W a k
  mono : ∀ a k p {x x' y y'}, x ≤ x' → y ⊆ y' →
    W (Function.update a p x') (Function.update k p y') ≤ W (Function.update a p x) (Function.update k p y)
  dead : ∀ a k p, (U p).Nonempty → W (Function.update a p (F + 1)) k ≤ 0
  pascal : ∀ a k p x y c, x ≤ F → c ∈ U p → c ∉ y →
    W (Function.update a p x) (Function.update k p (insert c y)) + W (Function.update a p (x + 1)) (Function.update k p y) ≤
      W (Function.update a p x) (Function.update k p y) ∨
    ∀ D : Finset (Pair → Fin n → Digit), (∀ Δ ∈ D, ∀ Δ' ∈ D, ∀ r c, c ∉ U r ∨ (r = p ∧ c ∈ y) → Δ r c = Δ' r c) →
      D.card * M ≤ W (Function.update a p x) (Function.update k p y)

variable {F : ℕ} {U : Pair → Finset (Fin n)} {M : ℝ} {W : (Pair → ℕ) → (Pair → Finset (Fin n)) → ℝ}

/-- The outcome at the column number `k`, or a pass. -/
def at_ (n k : ℕ) : WithTop (Fin n) := if h : k < n then ((⟨k, h⟩ : Fin n) : WithTop (Fin n)) else ⊤

theorem lt_at {k : ℕ} (c : Fin n) : (c : WithTop (Fin n)) < at_ n k ↔ c.val < k := by
  unfold at_
  split_ifs with h
  · rw [WithTop.coe_lt_coe, Fin.lt_def]
  · simp only [WithTop.coe_lt_top, true_iff]; omega

theorem Under.test (hW : Weight Digit F U M W) {f : (Pair → Fin n → Digit) → Book Pair Digit n → ℝ} (hM : ∀ Δ s, f Δ s ≤ M)
    (h : Under U W f) {s : Book Pair Digit n} {D : Finset (Pair → Fin n → Digit)} (hD : Tight U s D) {t : Probe Pair Digit n}
    (ht : ¬ s.Refuses F t) : ∑ Δ ∈ D, f Δ (s.next F t (firstMiss t.pass (Δ t.pair))) ≤ W s.fails s.known := by
  let G := fun k => narrow (s.fits t.pair) t.pass (at_ n k)
  let Kn := fun k => univ.filter fun c => (G k c).card = 1
  let w := fun x y => W (Function.update s.fails t.pair x) (Function.update s.known t.pair y)
  let X := fun k => D.filter fun Δ => ∀ c : Fin n, c.val < k → Δ t.pair c ∈ t.pass c
  let g := fun Δ => f Δ (s.next F t (firstMiss t.pass (Δ t.pair)))
  have live : s.fails t.pair ≤ F := not_lt.1 (not_or.1 ht).1
  have part : ∀ (k : ℕ) (Y : Finset (Pair → Fin n → Digit)), Y ⊆ D → (∀ Δ ∈ Y, firstMiss t.pass (Δ t.pair) = at_ n k) →
      ∑ Δ ∈ Y, g Δ ≤ w (s.count F t (at_ n k)) (Kn k) := fun k Y hY e => by
    rw [sum_congr rfl fun Δ hΔ => show g Δ = f Δ (s.next F t (at_ n k)) from by rw [← e Δ hΔ]]
    have := h (s.next F t (at_ n k)) Y ⟨fun Δ hΔ => e Δ hΔ ▸ (hD.1 Δ (hY hΔ)).next t,
      fun Δ hΔ Δ' hΔ' => hD.2 Δ (hY hΔ) Δ' (hY hΔ')⟩
    rwa [Book.known_next] at this
  have inG : ∀ k, ∀ Δ ∈ X k, ∀ c, Δ t.pair c ∈ G k c := fun k Δ hΔ c => by
    obtain ⟨h1, h2⟩ := mem_filter.1 hΔ
    simp only [G, narrow, lt_at]
    split_ifs with e
    exacts [mem_inter.2 ⟨hD.1 Δ h1 _ c, h2 c e⟩, hD.1 Δ h1 _ c]
  have sub : ∀ k c, G (k + 1) c ⊆ G k c := fun k c => by
    simp only [G, narrow, lt_at]
    split_ifs with e1 e2 e2
    exacts [Subset.refl _, inter_subset_left, absurd (by omega) e1, Subset.refl _]
  have all : ∀ j k, k + j = n → ∑ Δ ∈ X k, g Δ ≤ w (s.fails t.pair) (Kn k) := fun j => by
    induction j with
    | zero =>
      intro k hk
      have top : at_ n k = ⊤ := dif_neg (by omega)
      have := part k (X k) (filter_subset _ _) fun Δ hΔ =>
        firstMiss_eq (fun c hc => (mem_filter.1 hΔ).2 c ((lt_at c).1 hc)) fun c e => by simp [top] at e
      rwa [Book.count, if_pos top] at this
    | succ j ih =>
      intro k hk
      have hk' : k < n := by omega
      let c : Fin n := ⟨k, hk'⟩
      have ec : at_ n k = c := dif_pos hk'
      let Y := (X k).filter fun Δ => Δ t.pair c ∉ t.pass c
      have e1 : (X k).filter (fun Δ => Δ t.pair c ∈ t.pass c) = X (k + 1) := by
        ext Δ
        simp only [X, mem_filter, and_assoc]
        refine and_congr_right fun _ => ⟨fun ⟨h1, h2⟩ d hd => ?_, fun h1 => ⟨fun d hd => h1 d (by omega), h1 c (by simp [c])⟩⟩
        by_cases e : d = c
        · exact e ▸ h2
        · exact h1 d (by have := Fin.val_ne_of_ne e; simp only [c] at this; omega)
      have split : ∑ Δ ∈ X k, g Δ = ∑ Δ ∈ X (k + 1), g Δ + ∑ Δ ∈ Y, g Δ := by
        rw [← e1, sum_filter_add_sum_filter_not]
      have b1 := ih (k + 1) (by omega)
      have b2 := part k Y ((filter_subset _ _).trans (filter_subset _ _)) fun Δ hΔ =>
        firstMiss_eq (fun d hd => (mem_filter.1 (mem_filter.1 hΔ).1).2 d ((lt_at d).1 hd)) fun d e => by
          obtain rfl : c = d := WithTop.coe_injective (ec.symm.trans e)
          exact (mem_filter.1 hΔ).2
      rcases (X (k + 1)).eq_empty_or_nonempty with e | ⟨Δ₁, h₁⟩
      · rw [split, e, sum_empty, zero_add]
        exact b2.trans (hW.mono _ _ _ (Book.le_count ht _) (Subset.refl _))
      have grow : Kn k ⊆ Kn (k + 1) := fun d hd =>
        mem_filter.2 ⟨mem_univ _, card_eq_one_of_subset (inG _ Δ₁ h₁ d) (sub k d) (mem_filter.1 hd).2.le⟩
      rcases Y.eq_empty_or_nonempty with e | ⟨Δ₂, h₂⟩
      · rw [split, e, sum_empty, add_zero]
        exact b1.trans (hW.mono _ _ _ le_rfl grow)
      have h₁' := mem_filter.1 (e1 ▸ h₁)
      have h₂' := mem_filter.1 h₂
      have ne : Δ₁ t.pair c ≠ Δ₂ t.pair c := fun e => h₂'.2 (e ▸ h₁'.2)
      have hU : c ∈ U t.pair := by_contra fun e => ne (hD.2 _ (mem_filter.1 h₁'.1).1 _ (mem_filter.1 h₂'.1).1 _ c e)
      have hK : c ∉ Kn k := fun e => ne (card_le_one.1 (mem_filter.1 e).2.le _ (inG k _ h₁'.1 c) _ (inG k _ h₂'.1 c))
      rw [Book.count, if_neg (by simp [ec])] at b2
      by_cases late : t.late
      · rw [if_pos late] at b2
        have one : (t.pass c).card ≤ 1 := (t.plain late c).resolve_left fun e => h₂'.2 (e ▸ mem_univ _)
        have new : insert c (Kn k) ⊆ Kn (k + 1) := insert_subset (mem_filter.2 ⟨mem_univ _,
          card_eq_one_of_subset (inG _ Δ₁ h₁ c) (by
            simp only [G, narrow, lt_at, c, Nat.lt_succ_self, if_true]; exact inter_subset_right) one⟩) grow
        rcases hW.pascal s.fails s.known t.pair _ (Kn k) c live hU hK with p | p
        · rw [split]
          exact (add_le_add (b1.trans (hW.mono _ _ _ le_rfl new)) b2).trans p
        · refine le_trans ?_ (p (X k) fun Δ hΔ Δ' hΔ' r d hd => ?_)
          · exact (sum_le_card_nsmul _ _ M fun Δ _ => hM Δ _).trans_eq (nsmul_eq_mul _ _)
          · rcases hd with hd | ⟨rfl, hd⟩
            · exact hD.2 _ (mem_filter.1 hΔ).1 _ (mem_filter.1 hΔ').1 r d hd
            · exact card_le_one.1 (mem_filter.1 hd).2.le _ (inG k _ hΔ d) _ (inG k _ hΔ' d)
      · rw [if_neg late] at b2
        rw [split]
        exact (add_le_add b1 (b2.trans (hW.dead _ _ _ ⟨c, hU⟩))).trans ((add_zero _).trans_le (hW.mono _ _ _ le_rfl grow))
  have := all n 0 (Nat.zero_add n)
  have e0 : X 0 = D := filter_true_of_mem fun _ _ _ hc => absurd hc (Nat.not_lt_zero _)
  have e1 : Kn 0 = s.known t.pair := by simp only [Kn, G, narrow, lt_at, Nat.not_lt_zero, if_false, Book.known]
  rw [e0, e1] at this
  simpa only [w, Function.update_eq_self] using this

variable (σ : List (Shown n) → Probe Pair Digit n)

theorem Under.step (hW : Weight Digit F U M W) {f : (Pair → Fin n → Digit) → Book Pair Digit n → ℝ} (hM : ∀ Δ s, f Δ s ≤ M)
    (h : Under U W f) : Under U W fun Δ s => f Δ (Book.step F σ Δ s) := fun s D hD => by
  by_cases e : s.Refuses F (σ s.view)
  · simp only [Book.step_refused σ _ e]
    exact h { s with view := none :: s.view } D hD
  · simp only [Book.step_taken σ _ e]
    exact h.test hW hM hD e

theorem Under.play (hW : Weight Digit F U M W) {f : (Pair → Fin n → Digit) → Book Pair Digit n → ℝ} (hM : ∀ Δ s, f Δ s ≤ M)
    (h : Under U W f) (t : ℕ) : Under U W fun Δ s => f Δ (Book.play F σ Δ s t) := by
  induction t with
  | zero => exact h
  | succ t ih => exact ih.step σ hW fun _ _ => hM _ _

/-- The count of vectors that ever reach an event. -/
theorem Under.hit (hW : Weight Digit F U 1 W) (E : Book Pair Digit n → Prop)
    (hE : ∀ s D, Tight U s D → E s → D.card ≤ W s.fails s.known) :
    Under U W fun Δ s => ind (∃ t, E (Book.play F σ Δ s t)) := by
  have one : ∀ p : Prop, ind p ≤ 1 := fun p => ind_le zero_le_one fun _ => le_rfl
  have now : ∀ (f : (Pair → Fin n → Digit) → Prop) s D, Tight U s D → E s → ∑ Δ ∈ D, ind (f Δ) ≤ W s.fails s.known :=
    fun f s D hD e => ((sum_le_card_nsmul _ _ 1 fun Δ _ => one _).trans_eq (by simp)).trans (hE s D hD e)
  have upTo : ∀ m, Under U W fun Δ s => ind (∃ t ≤ m, E (Book.play F σ Δ s t)) := by
    intro m
    induction m with
    | zero =>
      intro s D hD
      by_cases e : E s
      · exact now _ s D hD e
      · refine (sum_eq_zero fun Δ _ => ind_neg fun ⟨t, ht, e'⟩ => ?_).trans_le (hW.nonneg _ _)
        obtain rfl := Nat.le_zero.1 ht
        exact e e'
    | succ m ih =>
      intro s D hD
      by_cases e : E s
      · exact now _ s D hD e
      · refine le_trans (sum_le_sum fun Δ _ => ind_mono fun ⟨t, ht, e'⟩ => ?_) (ih.step σ hW (fun _ _ => one _) s D hD)
        cases t with
        | zero => exact absurd e' e
        | succ t => exact ⟨t, by omega, e'⟩
  intro s D hD
  have : ∀ Δ, ∃ m, (∃ t, E (Book.play F σ Δ s t)) → E (Book.play F σ Δ s m) := fun Δ => by
    by_cases e : ∃ t, E (Book.play F σ Δ s t)
    · exact ⟨e.choose, fun _ => e.choose_spec⟩
    · exact ⟨0, fun e' => absurd e' e⟩
  choose m hm using this
  exact le_trans (sum_le_sum fun Δ hΔ => ind_mono fun e => ⟨m Δ, le_sup hΔ, hm Δ e⟩) (upTo (D.sup m) s D hD)

/-- The vectors in a product of sets. -/
def cell (H : Pair → Fin n → Finset Digit) : Finset (Pair → Fin n → Digit) := Fintype.piFinset fun p => Fintype.piFinset (H p)

theorem mem_cell {H : Pair → Fin n → Finset Digit} {Δ : Pair → Fin n → Digit} : Δ ∈ cell H ↔ ∀ p c, Δ p c ∈ H p c := by
  simp only [cell, Fintype.mem_piFinset]

theorem card_cell (H : Pair → Fin n → Finset Digit) : ((cell H).card : ℝ) = ∏ p, vol (H p) := by
  simp only [cell, Fintype.card_piFinset, vol, Nat.cast_prod]

/-- A product splits by the digits off the open columns. -/
theorem Under.cover {f : (Pair → Fin n → Digit) → Book Pair Digit n → ℝ} (h : Under U W f)
    {s : Book Pair Digit n} {H : Pair → Fin n → Finset Digit} (hH : ∀ p c, H p c ⊆ s.fits p c) :
    ∑ Δ ∈ cell H, f Δ s ≤ (∏ p, ∏ c ∈ (U p)ᶜ, ((H p c).card : ℝ)) * W s.fails s.known := by
  let ρ : (Pair → Fin n → Digit) → Pair → Fin n → Option Digit := fun Δ p c => if c ∈ U p then none else some (Δ p c)
  let T : Finset (Pair → Fin n → Option Digit) := cell fun p c => if c ∈ U p then {none} else (H p c).map Function.Embedding.some
  have maps : ∀ Δ ∈ cell H, ρ Δ ∈ T := fun Δ hΔ => mem_cell.2 fun p c => by
    by_cases e : c ∈ U p <;> simp [ρ, e, mem_cell.1 hΔ p c]
  have cT : (T.card : ℝ) = ∏ p, ∏ c ∈ (U p)ᶜ, ((H p c).card : ℝ) := by
    rw [card_cell]
    refine prod_congr rfl fun p _ => ?_
    rw [vol, ← prod_mul_prod_compl (U p), prod_eq_one fun c hc => by simp [hc], one_mul]
    exact prod_congr rfl fun c hc => by simp [mem_compl.1 hc]
  rw [← sum_fiberwise_of_maps_to maps, ← cT, ← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun y _ => h s _ ⟨fun Δ hΔ p c => hH p c (mem_cell.1 (mem_filter.1 hΔ).1 p c),
    fun Δ hΔ Δ' hΔ' p c hc => ?_⟩
  have := congrFun (congrFun ((mem_filter.1 hΔ).2.trans (mem_filter.1 hΔ').2.symm) p) c
  simpa [ρ, hc] using this

end Glaze.Links

end
