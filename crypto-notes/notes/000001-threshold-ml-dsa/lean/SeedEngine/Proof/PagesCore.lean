import Common.Tools.Same
import Common.Tools.StatDist
/-! Pages under a uniform key against pages of their own, which show under the key once the key is asked. -/
noncomputable section
namespace SeedEngine.Proof.Pages
open Common Finset Function Classical
open scoped ENNReal
variable {O I K W α σ : Type} {RO : O → Type}

/-- The pages of a point, the key of a point, and the pages under a key. -/
abbrev Ask (I K : Type) := I ⊕ I ⊕ K
abbrev Ask.Ans (W : Type) : Ask I K → Type := Two (fun _ => W) (Two (fun _ => K) fun _ => W)

/-- The pages of a point are those under its key. -/
def chained (d : I → K) (g : K → W) : (c : O ⊕ Ask I K) → Prog O RO (Two RO (Ask.Ans W) c)
  | .inl y => call y
  | .inr (.inl i) => pure (g (d i))
  | .inr (.inr (.inl i)) => pure (d i)
  | .inr (.inr (.inr κ)) => pure (g κ)

/-- A point has pages of its own. -/
def apart (d : I → K) (g : K → W) (t : I → W) :
    (c : O ⊕ Ask I K) → (I → Option K) → Prog O RO (Two RO (Ask.Ans W) c × (I → Option K))
  | .inl y, s => (·, s) <$> call y
  | .inr (.inl i), s => pure (t i, s)
  | .inr (.inr (.inl i)), s => pure (d i, update s i (some (d i)))
  | .inr (.inr (.inr κ)), s => pure (if h : ∃ i, s i = some κ then t h.choose else g κ, s)

/-- A table, filled from a function. -/
def filled {A B : Type} (T : A → Option B) (t : A → B) (a : A) : B := (T a).getD (t a)

section Tables
variable {A B : Type}
theorem filled_update {T : A → Option B} {c : A} (hc : T c = none) (t : A → B) (v : B) :
    filled T (update t c v) = filled (update T c (some v)) t := by
  funext l
  by_cases e : l = c
  · subst e; simp [filled, hc]
  · simp [filled, e]

theorem filled_some {T : A → Option B} {c : A} {v : B} (hc : T c = some v) (t : A → B) : filled T t c = v := by simp [filled, hc]

variable [Fintype A]
theorem redraw [Fintype B] [Nonempty B] (c : A) (g : (A → B) → ℝ≥0∞) :
    mean (unif (A → B)) g = mean (unif B) fun v => mean (unif (A → B)) fun t => g (update t c v) := by
  let e : Equiv.Perm (B × (A → B)) :=
    ⟨fun z => (z.2 c, update z.2 c z.1), fun z => (z.2 c, update z.2 c z.1), fun z => by simp, fun z => by simp⟩
  have h := mean_unif_equiv e fun z => g z.2
  simp only [mean_unif_prod, mean_const] at h
  exact h.symm

/-- The points at which a table holds a value. -/
def dom (T : A → Option B) : Finset A := {a | T a ≠ none}

theorem card_update (T : A → Option B) (c : A) (v : B) : #(dom (update T c (some v))) ≤ #(dom T) + 1 := by
  refine (card_le_card fun a ha => ?_).trans (card_insert_le c _)
  by_cases e : a = c
  · simp [e]
  · simpa [dom, e] using ha

theorem mean_mem [Nonempty A] (S : Finset A) : mean (unif A) (fun a => ind (a ∈ S)) ≤ #S / Fintype.card A := by
  have := mean_ind_exists_le S (unif A) fun b a => a = b
  simp only [mean_ind_eq, unif_apply, sum_const, nsmul_eq_mul, exists_eq_right'] at this
  exact this
end Tables

/-- The keys of points with pages differ from each other and from the keys with pages. -/
def Good (d : I → K) (Tt : I → Option W) (Tg : K → Option W) : Prop :=
  (∀ i i', Tt i ≠ none → Tt i' ≠ none → d i = d i' → i = i') ∧ ∀ i, Tt i ≠ none → Tg (d i) = none

/-- The pages under each key. -/
def pagesAt (d : I → K) (Tt : I → Option W) (Tg : K → Option W) (g : K → W) (κ : K) : W :=
  if h : ∃ i, Tt i ≠ none ∧ d i = κ then (Tt h.choose).getD (g κ) else filled Tg g κ

variable {d : I → K} {Td : I → Option K} {Tt : I → Option W} {Tg : K → Option W}

theorem pagesAt_point (h : Good d Tt Tg) {i : I} {w : W} (e : Tt i = some w) (g : K → W) : pagesAt d Tt Tg g (d i) = w := by
  have ex : ∃ j, Tt j ≠ none ∧ d j = d i := ⟨i, by simp [e], rfl⟩
  rw [pagesAt, dif_pos ex, h.1 _ i ex.choose_spec.1 (by simp [e]) ex.choose_spec.2, e]; rfl

theorem pagesAt_key {κ : K} (h : ∀ i, Tt i ≠ none → d i ≠ κ) (g : K → W) : pagesAt d Tt Tg g κ = filled Tg g κ :=
  dif_neg fun ⟨i, a, b⟩ => h i a b

theorem good_point (h : Good d Tt Tg) {i : I} (a : ∀ j, Tt j ≠ none → d j ≠ d i) (b : Tg (d i) = none) (w : W) :
    Good d (update Tt i (some w)) Tg := by
  have old (j) (hj : update Tt i (some w) j ≠ none) : j = i ∨ Tt j ≠ none := by
    by_cases e : j = i
    exacts [.inl e, .inr (by simpa [e] using hj)]
  refine ⟨fun j j' hj hj' e => ?_, fun j hj => ?_⟩
  · rcases old j hj with rfl | c <;> rcases old j' hj' with rfl | c'
    exacts [rfl, absurd e.symm (a _ c'), absurd e (a _ c), h.1 _ _ c c' e]
  · rcases old j hj with rfl | c
    exacts [b, h.2 j c]

theorem pagesAt_new_point (h : Good d Tt Tg) {i : I} (a : ∀ j, Tt j ≠ none → d j ≠ d i) (b : Tg (d i) = none) (w : W) (g : K → W) :
    pagesAt d Tt Tg (update g (d i) w) = pagesAt d (update Tt i (some w)) Tg g := by
  funext κ
  have h' := good_point h a b w
  by_cases e : κ = d i
  · subst e
    rw [pagesAt_point h' (update_self ..), pagesAt_key a]
    simp [filled, b]
  by_cases ex : ∃ j, Tt j ≠ none ∧ d j = κ
  · obtain ⟨j, hj, rfl⟩ := ex
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 hj
    rw [pagesAt_point h hv, pagesAt_point h' ((update_of_ne (fun c => e (by rw [c])) ..).trans hv)]
  · rw [pagesAt_key fun j a b => ex ⟨j, a, b⟩, pagesAt_key fun j a b => ?_]
    · simp [filled, e]
    · by_cases c : j = i
      exacts [e (c ▸ b.symm), ex ⟨j, by simpa [c] using a, b⟩]

theorem good_key (h : Good d Tt Tg) {κ : K} (a : ∀ j, Tt j ≠ none → d j ≠ κ) (w : W) : Good d Tt (update Tg κ (some w)) :=
  ⟨h.1, fun j hj => (update_of_ne (a j hj) ..).trans (h.2 j hj)⟩

theorem pagesAt_new_key {κ : K} (b : Tg κ = none) (a : ∀ j, Tt j ≠ none → d j ≠ κ) (w : W) (g : K → W) :
    pagesAt d Tt Tg (update g κ w) = pagesAt d Tt (update Tg κ (some w)) g := by
  funext κ'
  unfold pagesAt
  split_ifs with ex
  · obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 ex.choose_spec.1
    simp [hv]
  · rw [filled_update b]

variable [Fintype I] [Fintype K] [Nonempty K] [Fintype W] [Nonempty W]

/-- The mean over the keys and pages that are still free, on good keys. -/
def avg (Td : I → Option K) (Tt : I → Option W) (Tg : K → Option W) (F : (I → K) → (K → W) → ℝ≥0∞) : ℝ≥0∞ :=
  mean (unif (I → K)) fun d => mean (unif (K → W)) fun g =>
    ind (Good (filled Td d) Tt Tg) * F (filled Td d) (pagesAt (filled Td d) Tt Tg g)

variable {F F' : (I → K) → (K → W) → ℝ≥0∞}

theorem avg_congr (e : ∀ d g, Good (filled Td d) Tt Tg → F (filled Td d) (pagesAt (filled Td d) Tt Tg g) =
    F' (filled Td d) (pagesAt (filled Td d) Tt Tg g)) : avg Td Tt Tg F = avg Td Tt Tg F' :=
  mean_congr _ fun d _ => mean_congr _ fun g _ => by
    by_cases h : Good (filled Td d) Tt Tg
    · rw [e d g h]
    · rw [ind_neg h, zero_mul, zero_mul]

theorem avg_mean {β : Type} (p : PMF β) (F : β → (I → K) → (K → W) → ℝ≥0∞) :
    avg Td Tt Tg (fun d g => mean p fun b => F b d g) = mean p fun b => avg Td Tt Tg (F b) := by
  simp only [avg, ← mean_mul]
  rw [mean_comm p]
  exact mean_congr _ fun d _ => mean_comm _ _ _

theorem avg_digest {i : I} (hi : Td i = none) : avg Td Tt Tg F = mean (unif K) fun κ => avg (update Td i (some κ)) Tt Tg F := by
  unfold avg
  rw [redraw i]
  simp only [filled_update hi]

/-- One step: off the event `E` on keys, the pages under `c d` are drawn afresh. -/
theorem avg_step (h1 : ∀ d g, F d g ≤ 1) (c : (I → K) → K) (E : (I → K) → Prop) {Tt' : W → I → Option W} {Tg' : W → K → Option W}
    {ε : ℝ≥0∞} (rare : mean (unif (I → K)) (fun d => ind (E (filled Td d))) ≤ ε)
    (off : ∀ d, Good d Tt Tg → ¬ E d → ∀ w, Good d (Tt' w) (Tg' w) ∧
      ∀ g, pagesAt d Tt Tg (update g (c d) w) = pagesAt d (Tt' w) (Tg' w) g) :
    avg Td Tt Tg F ≤ mean (unif W) (fun w => avg Td (Tt' w) (Tg' w) F) + ε := by
  unfold avg
  rw [mean_comm (unif W)]
  refine le_trans ?_ (add_le_add_right rare _)
  rw [← mean_add]
  refine mean_mono _ fun d _ => ?_
  by_cases e : E (filled Td d)
  · rw [ind_pos e]
    exact le_add_left (mean_le_one _ fun g => mul_le_one' (ind_le_one _) (h1 _ _))
  by_cases g : Good (filled Td d) Tt Tg
  · refine le_add_right (le_of_eq ?_)
    rw [redraw (c (filled Td d))]
    refine mean_congr _ fun w _ => mean_congr _ fun t _ => ?_
    rw [ind_pos g, ind_pos (off _ g e w).1, (off _ g e w).2]
  · simp only [ind_neg g, zero_mul, mean_const, zero_le]

theorem avg_point (h1 : ∀ d g, F d g ≤ 1) {i : I} (hi : Tt i = none) (hd : Td i = none) :
    avg Td Tt Tg F ≤ mean (unif W) (fun w => avg Td (update Tt i (some w)) Tg F) + (#(dom Tt) + #(dom Tg) : ℕ) / Fintype.card K := by
  refine avg_step h1 (· i) (fun d => d i ∈ (dom Tt).image d ∪ dom Tg) (Tg' := fun _ => Tg) ?_ fun d g e w => ?_
  · rw [redraw i, mean_comm]
    refine mean_le _ fun d _ => ?_
    have (κ : K) : (dom Tt).image (filled Td (update d i κ)) = (dom Tt).image (filled Td d) := image_congr fun j hj => by
      have : j ≠ i := fun c => by simp [dom, c, hi] at hj
      simp [filled, this]
    simp only [this, show ∀ κ, filled Td (update d i κ) i = κ from fun κ => by simp [filled, hd]]
    refine (mean_mem _).trans ?_
    gcongr
    exact (card_union_le _ _).trans (Nat.add_le_add_right card_image_le _)
  · have a (j) (hj : Tt j ≠ none) : d j ≠ d i := fun c => e (mem_union_left _ (mem_image.2 ⟨j, by simpa [dom] using hj, c⟩))
    have b : Tg (d i) = none := by_contra fun c => e (mem_union_right _ (by simpa [dom] using c))
    exact ⟨good_point g a b w, pagesAt_new_point g a b w⟩

theorem avg_key (h1 : ∀ d g, F d g ≤ 1) {κ : K} (hg : Tg κ = none) (hd : ∀ i, Td i ≠ some κ) :
    avg Td Tt Tg F ≤ mean (unif W) (fun w => avg Td Tt (update Tg κ (some w)) F) + #(dom Tt) / Fintype.card K := by
  refine avg_step h1 (fun _ => κ) (fun d => ∃ i ∈ dom Tt, d i = κ) (Tt' := fun _ => Tt) ?_ fun d g e w => ?_
  · refine (mean_ind_exists_le _ _ _).trans ((sum_le_card_nsmul _ _ (1 / (Fintype.card K : ℝ≥0∞)) fun i _ => ?_).trans_eq ?_)
    · rw [redraw i, mean_comm]
      refine mean_le _ fun d _ => ?_
      cases e : Td i with
      | some v =>
        simp only [filled_some e, ind_neg fun c : v = κ => hd i (c ▸ e), mean_const, zero_le]
      | none => simp [filled, e, mean_ind_eq, unif_apply]
    · rw [nsmul_eq_mul, mul_one_div]
  · have a (j) (hj : Tt j ≠ none) : d j ≠ κ := fun c => e ⟨j, by simpa [dom] using hj, c⟩
    exact ⟨good_key g a w, pagesAt_new_key hg a w⟩

end SeedEngine.Proof.Pages
