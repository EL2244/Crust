import Seed.Proof.SessionSignedTree
import Seed.Proof.UniqueHit
/-! # A birthday bound for a table that each call reads in two layers, and two steps on programs -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Tree
open Classical Common Finset
open scoped ENNReal
variable {M Dp X Q Q' α β σ τ : Type} {R : Q → Type} {R' : Q' → Type}

def setAt (ω : (M → Dp) × X) (a : M) (g : Dp) : (M → Dp) × X := (Function.update ω.1 a g, ω.2)
theorem setAt_ne {ω : (M → Dp) × X} {a m : M} {g : Dp} (h : m ≠ a) : (setAt ω a g).1 m = ω.1 m :=
  Function.update_of_ne h ..
/-- A new input meets one of W digests with chance W / |Dp| at most. -/
theorem fresh_at [Fintype Dp] (D : Finset ((M → Dp) × X)) (old all : (M → Dp) × X → Finset M) (m W : ℕ)
    (hm : ∀ ω ∈ D, #(all ω \ old ω) ≤ m)
    (hD : ∀ ω ∈ D, ∀ a ∉ old ω, ∀ g, setAt ω a g ∈ D ∧ old (setAt ω a g) = old ω ∧ all (setAt ω a g) = all ω) :
    #{ω ∈ D | #(all ω) ≤ W ∧ ∃ a ∈ all ω \ old ω, ω.1 a ∈ ((all ω).erase a).image ω.1} * Fintype.card Dp ≤
      m * (W * #D) := by
  let el (n : ℕ) (ω : (M → Dp) × X) : Option M := (all ω \ old ω).toList[n]?
  let E (n : ℕ) := D.filter fun ω => #(all ω) ≤ W
  have mem : ∀ n ω a, el n ω = some a → a ∉ old ω := fun n ω a h =>
    (mem_sdiff.1 (mem_toList.1 (List.mem_of_getElem? h))).2
  have one : ∀ n, #{ω ∈ E n | ∃ a ∈ el n ω, ω.1 a ∈ ((all ω).erase a).image ω.1} * Fintype.card Dp ≤ W * #D :=
    fun n => by
    rcases isEmpty_or_nonempty M with hM | ⟨⟨a₀⟩⟩
    · rw [filter_eq_empty_iff.2 fun ω _ ⟨a, _⟩ => hM.elim a]; simp
    let A := (E n).filter fun ω => (el n ω).isSome
    let pt (ω : (M → Dp) × X) := (el n ω).getD a₀
    have hp : ∀ ω ∈ A, el n ω = some (pt ω) := fun ω h => by
      obtain ⟨a, e⟩ := Option.isSome_iff_exists.1 (mem_filter.1 h).2
      simp only [pt, e, Option.getD_some]
    have st : ∀ ω ∈ A, ∀ g, setAt ω (pt ω) g ∈ D ∧ el n (setAt ω (pt ω) g) = el n ω ∧
        all (setAt ω (pt ω) g) = all ω := fun ω h g => by
      obtain ⟨a, b, c⟩ := hD ω (mem_filter.1 (mem_filter.1 h).1).1 _ (mem n ω _ (hp ω h)) g
      exact ⟨a, by simp only [el, b, c], c⟩
    have keep : ∀ ω ∈ A, ∀ g, pt (setAt ω (pt ω) g) = pt ω := fun ω h g => by simp only [pt, (st ω h g).2.1]
    refine le_trans (Nat.mul_le_mul_right _ (card_le_card fun ω hω => ?_)) ((card_meets_on (fun ω => ω.1 (pt ω))
      (fun ω g => setAt ω (pt ω) g) A (fun ω h g => by rw [keep ω h]; simp [setAt])
      (fun ω h g => by rw [keep ω h]; simp [setAt]) (fun ω h g => ?_)
      (fun ω => ((all ω).erase (pt ω)).image ω.1) (fun ω h g => ?_) (fun _ => W) fun ω h => ?_).trans ?_)
    · obtain ⟨h1, a, h2, h3⟩ := Uq.mem_filter'.1 hω
      have h2 : el n ω = some a := h2
      exact Uq.mem_filter'.2 ⟨mem_filter.2 ⟨h1, by rw [h2]; rfl⟩, by simpa only [pt, h2, Option.getD_some] using h3⟩
    · obtain ⟨a, b, c⟩ := st ω h g
      exact mem_filter.2 ⟨mem_filter.2 ⟨a, c ▸ (mem_filter.1 (mem_filter.1 h).1).2⟩, b ▸ (mem_filter.1 h).2⟩
    · rw [keep ω h, (st ω h g).2.2]
      exact image_congr fun t ht => Function.update_of_ne (ne_of_mem_erase ht) ..
    · exact (card_image_le.trans card_erase_le).trans (mem_filter.1 (mem_filter.1 h).1).2
    · rw [sum_const, smul_eq_mul, mul_comm]
      exact Nat.mul_le_mul_left _ ((card_filter_le _ _).trans (card_filter_le _ _))
  refine le_trans (Nat.mul_le_mul_right _ ((card_le_card (t := (range m).biUnion fun n =>
    {ω ∈ E n | ∃ a ∈ el n ω, ω.1 a ∈ ((all ω).erase a).image ω.1}) fun ω hω => ?_).trans card_biUnion_le)) ?_
  · obtain ⟨h1, h2, a, h3, h4⟩ := Uq.mem_filter'.1 hω
    obtain ⟨n, hn⟩ := List.getElem?_of_mem (mem_toList.2 h3)
    have : n < #(all ω \ old ω) := by rw [← length_toList]; exact (List.getElem?_eq_some_iff.1 hn).1
    exact mem_biUnion.2 ⟨n, mem_range.2 (this.trans_le (hm ω h1)),
      Uq.mem_filter'.2 ⟨mem_filter.2 ⟨h1, h2⟩, a, hn, h4⟩⟩
  · rw [sum_mul]
    exact (sum_le_card_nsmul _ _ _ fun n _ => one n).trans (by simp)

theorem new_clash {h : M → Dp} {L L' : Finset M} (a : Set.InjOn h L) (b : ¬ Set.InjOn h L') :
    ∃ t ∈ L' \ L, h t ∈ (L'.erase t).image h := by
  by_contra hn
  refine b fun t ht t' ht' e => by_contra fun ne => ?_
  by_cases h1 : t ∈ L
  · by_cases h2 : t' ∈ L
    · exact ne (a h1 h2 e)
    · exact hn ⟨t', mem_sdiff.2 ⟨ht', h2⟩, mem_image.2 ⟨t, mem_erase.2 ⟨ne, ht⟩, e⟩⟩
  · exact hn ⟨t, mem_sdiff.2 ⟨ht, h1⟩, mem_image.2 ⟨t', mem_erase.2 ⟨Ne.symm ne, ht'⟩, e.symm⟩⟩

/-- The inputs read along a path, where each call reads l₀ and then l₁. -/
def touched (l₀ l₁ : List Q → Q → Finset M) : List Q → Finset M
  | [] => ∅
  | x :: xs => touched l₀ l₁ xs ∪ l₀ xs x ∪ l₁ xs x
theorem mem_touched {l₀ l₁ : List Q → Q → Finset M} {x : Q} {xs : List Q} {m : M} :
    m ∈ touched l₀ l₁ (x :: xs) ↔ m ∈ touched l₀ l₁ xs ∨ m ∈ l₀ xs x ∨ m ∈ l₁ xs x := by
  simp only [touched, mem_union, or_assoc]
theorem touched_cons {l₀ l₁ k₀ k₁ : List Q → Q → Finset M} {x : Q} {xs : List Q}
    (h : touched k₀ k₁ xs = touched l₀ l₁ xs) (h₀ : k₀ xs x = l₀ xs x) (h₁ : k₁ xs x = l₁ xs x) :
    touched k₀ k₁ (x :: xs) = touched l₀ l₁ (x :: xs) := by simp only [touched, h, h₀, h₁]
theorem touched_nil {l₀ l₁ k₀ k₁ : List Q → Q → Finset M} : touched k₀ k₁ [] = touched l₀ l₁ [] := rfl
theorem touched_mono {l₀ l₁ : List Q → Q → Finset M} {xs ys : List Q} (h : ys <:+ xs) :
    touched l₀ l₁ ys ⊆ touched l₀ l₁ xs := by
  induction xs with
  | nil => rw [List.suffix_nil.1 h]
  | cons x xs ih =>
    rcases List.suffix_cons_iff.1 h with rfl | h
    · exact Subset.refl _
    · exact (ih h).trans (subset_union_left.trans subset_union_left)

theorem birthday [Fintype Dp] [Nonempty Dp] [Fintype ((M → Dp) × X)] [Nonempty ((M → Dp) × X)]
    (rep : Rep ((M → Dp) × X) Q R) (l₀ l₁ : (M → Dp) × X → List Q → Q → Finset M) (c₀ c₁ : ℕ)
    (h₀ : ∀ ω xs x, #(l₀ ω xs x) ≤ c₀) (h₁ : ∀ ω xs x, #(l₁ ω xs x) ≤ c₁)
    (hA : ∀ ω xs a g, a ∉ touched (l₀ ω) (l₁ ω) xs → (∀ y ys, y :: ys <:+ xs → rep (setAt ω a g) ys y = rep ω ys y) ∧
      touched (l₀ (setAt ω a g)) (l₁ (setAt ω a g)) xs = touched (l₀ ω) (l₁ ω) xs ∧ ∀ x,
        l₀ (setAt ω a g) xs x = l₀ ω xs x ∧ (a ∉ l₀ ω xs x → l₁ (setAt ω a g) xs x = l₁ ω xs x))
    (𝒜 : Prog Q R α) (q : ℕ) (hq : 𝒜.Calls (fun _ => true) q) :
    (prob rep 𝒜 fun _ ω xs => ¬ Set.InjOn ω.1 (touched (l₀ ω) (l₁ ω) xs)).toReal ≤
      ((c₀ + c₁) * q : ℝ) ^ 2 / Fintype.card Dp := by
  set W := (c₀ + c₁) * q with hW
  let lay (n : Bool) (ω : (M → Dp) × X) (xs : List Q) (x : Q) : Finset M × Finset M :=
    if n then (touched (l₀ ω) (l₁ ω) xs ∪ l₀ ω xs x, touched (l₀ ω) (l₁ ω) (x :: xs))
    else (touched (l₀ ω) (l₁ ω) xs, touched (l₀ ω) (l₁ ω) xs ∪ l₀ ω xs x)
  let hit (n : Bool) (ω : (M → Dp) × X) (xs : List Q) (x : Q) : Prop := #(lay n ω xs x).2 ≤ W ∧
    ∃ a ∈ (lay n ω xs x).2 \ (lay n ω xs x).1, ω.1 a ∈ ((lay n ω xs x).2.erase a).image ω.1
  have k1 : (Fintype.card Dp : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have one : ∀ n : Bool, prob rep 𝒜 (fun _ ω xs => ∃ x ys, x :: ys <:+ xs ∧ hit n ω ys x) ≤
      q * ((((if n then c₁ else c₀) * W : ℕ) : ℝ≥0∞) / Fintype.card Dp) := fun n => by
    refine (hits_pot rep _ (fun _ _ => 0) (fun _ => true) _ 0 (fun _ => le_rfl) (fun xs x D hD => ?_) 𝒜 q
      hq).trans_eq (zero_add _)
    simp only [sum_const_zero, add_zero, zero_add, Bool.toNat_true, Nat.cast_one, one_mul]
    rw [ENNReal.div_eq_inv_mul, mul_assoc, ← Nat.cast_mul, ← ENNReal.div_eq_inv_mul,
      ENNReal.le_div_iff_mul_le (.inl k1) (.inl (ENNReal.natCast_ne_top _)), mul_assoc]
    have := fresh_at D (fun ω => (lay n ω xs x).1) (fun ω => (lay n ω xs x).2) (if n then c₁ else c₀) W
      (fun ω _ => ?_) fun ω hω a ha g => ?_
    · exact_mod_cast le_trans (le_of_eq (by congr!)) this
    · cases n
      · exact (card_le_card (by simp [lay, union_sdiff_left, sdiff_subset])).trans (h₀ ω xs x)
      · exact (card_le_card (by simp [lay, touched, union_sdiff_left, sdiff_subset])).trans (h₁ ω xs x)
    · cases n
      · obtain ⟨b1, b2, b3⟩ := hA ω xs a g ha
        exact ⟨hD ω hω _ b1, b2, by simp only [lay, b2, (b3 x).1, Bool.false_eq_true, if_false]⟩
      · obtain ⟨b1, b2, b3⟩ := hA ω xs a g fun e => ha (mem_union_left _ e)
        exact ⟨hD ω hω _ b1, by simp only [lay, b2, (b3 x).1, if_true], by
          simp only [lay, touched, b2, (b3 x).1, (b3 x).2 fun e => ha (mem_union_right _ e), if_true]⟩
  have size : ∀ ω xs, #(touched (l₀ ω) (l₁ ω) xs) ≤ (c₀ + c₁) * xs.countP fun _ => true := fun ω xs => by
    induction xs with
    | nil => simp [touched]
    | cons x xs ih =>
      have := (card_union_le _ _).trans (add_le_add ((card_union_le _ _).trans (add_le_add ih (h₀ ω xs x))) (h₁ ω xs x))
      rw [List.countP_cons, if_pos rfl, mul_add]
      exact this.trans (by omega)
  have first : ∀ ω xs, #(touched (l₀ ω) (l₁ ω) xs) ≤ W → ¬ Set.InjOn ω.1 (touched (l₀ ω) (l₁ ω) xs) →
      (∃ x ys, x :: ys <:+ xs ∧ hit false ω ys x) ∨ ∃ x ys, x :: ys <:+ xs ∧ hit true ω ys x := fun ω xs => by
    induction xs with
    | nil => exact fun _ h => absurd (by simp [touched]) h
    | cons x xs ih =>
      intro hw h
      by_cases e : Set.InjOn ω.1 (touched (l₀ ω) (l₁ ω) xs)
      · by_cases e' : Set.InjOn ω.1 (touched (l₀ ω) (l₁ ω) xs ∪ l₀ ω xs x : Finset M)
        · exact .inr ⟨x, xs, List.suffix_rfl, hw, new_clash e' h⟩
        · exact .inl ⟨x, xs, List.suffix_rfl, (card_le_card subset_union_left).trans hw, new_clash e e'⟩
      · exact (ih ((card_le_card (touched_mono (List.suffix_cons _ _))).trans hw) e).imp
          (fun ⟨y, ys, a, b⟩ => ⟨y, ys, a.trans (List.suffix_cons _ _), b⟩)
          fun ⟨y, ys, a, b⟩ => ⟨y, ys, a.trans (List.suffix_cons _ _), b⟩
  rw [prob_within rep 𝒜 _ _ q hq]
  refine (ENNReal.toReal_mono (by finiteness) ((prob_mono rep 𝒜 fun _ ω xs h => first ω xs
    ((size ω xs).trans (Nat.mul_le_mul_left _ h.2)) h.1).trans ((prob_or_le rep 𝒜 _ _).trans
      (add_le_add (one false) (one true))))).trans (le_of_eq ?_)
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_natCast, hW]
  push_cast
  ring

/-- A program that draws first, as the mean over its draw. -/
theorem chance_sample {Ω D : Type} [Fintype Ω] [Nonempty Ω] [Fintype D] [Nonempty D] (h : Ω → (x : Q) → σ → R x × σ)
    (s : σ) (f : D → Prog Q R α) (E : α → Ω → σ → Prop) :
    chance h s (sample (unif D) >>= f) E = mean D fun e => chance h s (f e) E := by
  unfold chance
  simp only [PMF.bind_apply (unif Ω), toReal_unif _ fun _ => PMF.apply_ne_top _ _]
  rw [mean_comm]
  refine mean_congr fun ω => ?_
  rw [lawWith_sample_seq, PMF.map_bind, PMF.bind_apply, toReal_unif _ fun _ => PMF.apply_ne_top _ _]
/-- A host seen through g acts as another host, whose state f carries over. -/
theorem law_via (h : (x : Q) → σ → R x × σ) (h' : (y : Q') → τ → R' y × τ) (g : (x : Q) → Prog Q' R' (R x)) (f : σ → τ)
    (e : ∀ x s, lawWith (fun y t => .pure (h' y t)) (g x) (f s) = .pure ((h x s).1, f (h x s).2)) (p : Prog Q R α)
    (s : σ) : lawWith (fun y t => .pure (h' y t)) (p.via g) (f s) =
      (lawWith (fun x s => .pure (h x s)) p s).map fun r => (r.1, f r.2) := by
  rw [lawWith_via]
  induction p generalizing s with
  | ret a => simp only [lawWith, PMF.pure_map]
  | draw q k ih => simp only [lawWith, PMF.map_bind, ih]
  | ask x k ih => simp only [lawWith, e, PMF.pure_bind, ih]
end Seed.Tree
