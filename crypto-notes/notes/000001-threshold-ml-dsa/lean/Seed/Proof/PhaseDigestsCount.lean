import Seed.Proof.SessionKemTree
/-! # The event Collide for a game that hashes inputs, shows some, and keeps others in layers -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Tree
open Classical Finset Common
open scoped ENNReal
variable {Ω X Hs Q α : Type} {R : Q → Type}

/-- No two inputs of L share a digest, and none has a digest of J. -/
def Apart (h : X → Hs) (L : Finset X) (J : Finset Hs) : Prop := Set.InjOn h L ∧ ∀ a ∈ L, h a ∉ J
theorem apart_step {h : X → Hs} {L L' : Finset X} {J : Finset Hs} (a : Apart h L J) (b : ¬ Apart h L' J) :
    ∃ t ∈ L' \ L, h t ∈ J ∪ (L'.erase t).image h := by
  by_contra hn
  refine b ⟨fun t ht t' ht' e => by_contra fun ne => ?_, fun t ht e => ?_⟩
  · by_cases h1 : t ∈ L
    · by_cases h2 : t' ∈ L
      · exact ne (a.1 h1 h2 e)
      · exact hn ⟨t', mem_sdiff.2 ⟨ht', h2⟩, mem_union_right _ (mem_image.2 ⟨t, mem_erase.2 ⟨ne, ht⟩, e⟩)⟩
    · exact hn ⟨t, mem_sdiff.2 ⟨ht, h1⟩, mem_union_right _ (mem_image.2 ⟨t', mem_erase.2 ⟨Ne.symm ne, ht'⟩, e.symm⟩)⟩
  · by_cases h1 : t ∈ L
    · exact a.2 t h1 e
    · exact hn ⟨t, mem_sdiff.2 ⟨ht, h1⟩, mem_union_left _ e⟩

variable [Fintype Ω] [Nonempty Ω] [Fintype Hs] [Nonempty Hs] (hash : Ω → X → Hs) (set : Ω → X → Hs → Ω)
  (hset : ∀ ω a g, hash (set ω a g) = Function.update (hash ω) a g) (hback : ∀ ω a g, set (set ω a g) a (hash ω a) = ω)
include hset hback
/-- A new input meets one of W digests with chance W / |Hs| at most. -/
theorem fresh_input (a₀ : X) (D : Finset Ω) (old all : Ω → Finset X) (out : Ω → Finset Hs) (m W : ℕ)
    (hm : ∀ ω ∈ D, #(all ω \ old ω) ≤ m) (hW : ∀ ω ∈ D, #(out ω) + #(all ω) ≤ W)
    (hD : ∀ ω ∈ D, ∀ a ∉ old ω, ∀ g, set ω a g ∈ D ∧ old (set ω a g) = old ω ∧ all (set ω a g) = all ω ∧
      out (set ω a g) = out ω) :
    #{ω ∈ D | ∃ a ∈ all ω \ old ω, hash ω a ∈ out ω ∪ ((all ω).erase a).image (hash ω)} * Fintype.card Hs ≤
      m * W * #D := by
  let el (n : ℕ) (ω : Ω) : X := (all ω \ old ω).toList.getD n a₀
  let E (n : ℕ) := D.filter fun ω => n < #(all ω \ old ω)
  let T (n : ℕ) (ω : Ω) := out ω ∪ ((all ω).erase (el n ω)).image (hash ω)
  have mem : ∀ n, ∀ ω ∈ E n, el n ω ∉ old ω := fun n ω hω => by
    have : n < (all ω \ old ω).toList.length := by rw [length_toList]; exact (mem_filter.1 hω).2
    rw [show el n ω = _ from List.getD_eq_getElem _ _ this]
    exact (mem_sdiff.1 (mem_toList.1 (List.getElem_mem this))).2
  have keep : ∀ n, ∀ ω ∈ E n, ∀ g, el n (set ω (el n ω) g) = el n ω := fun n ω hω g => by
    obtain ⟨-, a, b, -⟩ := hD ω (mem_filter.1 hω).1 _ (mem n ω hω) g
    simp only [el, a, b]
  have one : ∀ n, #{ω ∈ E n | hash ω (el n ω) ∈ T n ω} * Fintype.card Hs ≤ W * #D := fun n => by
    refine (card_meets_on (fun ω => hash ω (el n ω)) (fun ω g => set ω (el n ω) g) (E n)
      (fun ω hω g => by rw [keep n ω hω, hset, Function.update_self]) (fun ω hω g => by rw [keep n ω hω, hback])
      (fun ω hω g => ?_) (T n) (fun ω hω g => ?_) (fun _ => W) fun ω hω => ?_).trans ?_
    · obtain ⟨a, b, d, -⟩ := hD ω (mem_filter.1 hω).1 _ (mem n ω hω) g
      exact mem_filter.2 ⟨a, by rw [b, d]; exact (mem_filter.1 hω).2⟩
    · obtain ⟨-, -, d, e⟩ := hD ω (mem_filter.1 hω).1 _ (mem n ω hω) g
      simp only [T, keep n ω hω, d, e]
      exact congrArg _ (image_congr fun t ht => by rw [hset, Function.update_of_ne (mem_erase.1 ht).1])
    · exact (card_union_le _ _).trans ((add_le_add le_rfl (card_image_le.trans card_erase_le)).trans
        (hW ω (mem_filter.1 hω).1))
    · rw [sum_const, smul_eq_mul, mul_comm]
      exact Nat.mul_le_mul_left _ (card_filter_le _ _)
  refine le_trans (Nat.mul_le_mul_right _ ((card_le_card (t := (range m).biUnion fun n =>
    {ω ∈ E n | hash ω (el n ω) ∈ T n ω}) fun ω hω => ?_).trans card_biUnion_le)) ?_
  · obtain ⟨h1, a, h3, h4⟩ := mem_filter.1 hω
    obtain ⟨n, hn, e⟩ := List.getElem_of_mem (mem_toList.2 h3)
    have e' : el n ω = a := (List.getD_eq_getElem _ _ hn).trans e
    rw [length_toList] at hn
    exact mem_biUnion.2 ⟨n, mem_range.2 (hn.trans_le (hm ω h1)),
      mem_filter.2 ⟨mem_filter.2 ⟨h1, hn⟩, by simp only [T, e']; exact h4⟩⟩
  · rw [sum_mul, mul_assoc]
    exact (sum_le_card_nsmul _ _ _ fun n _ => one n).trans (by simp)

omit hset hback in
theorem le_share {a b c : ℕ} (e : a * Fintype.card Hs ≤ b * c) : (a : ℝ≥0∞) ≤ (b : ℕ) / Fintype.card Hs * c := by
  rw [ENNReal.div_eq_inv_mul, mul_assoc, ← Nat.cast_mul, ← ENNReal.div_eq_inv_mul]
  exact (ENNReal.le_div_iff_mul_le (.inl (Nat.cast_ne_zero.2 Fintype.card_ne_zero))
    (.inl (ENNReal.natCast_ne_top _))).2 (by exact_mod_cast e)

/-- B ω xs 0 holds the inputs that the answers read, B ω xs n those of the first n hidden layers too, and J the digests
named with no input. -/
theorem collide_le (rep : Rep Ω Q R) (B : Ω → List Q → ℕ → Finset X) (J : Ω → List Q → Finset Hs) (heavy : Q → Bool)
    (a₀ a₁ : X) (ne : a₀ ≠ a₁) (k m W : ℕ) (mh : ℕ → ℕ) (h0 : ∀ ω, B ω [] 0 = {a₀, a₁} ∧ J ω [] = ∅)
    (mono : ∀ ω xs x, B ω xs k ⊆ B ω (x :: xs) k ∧ J ω xs ⊆ J ω (x :: xs))
    (up : ∀ ω xs n, B ω xs n ⊆ B ω xs (n + 1))
    (bar : ∀ ω xs x, ∀ t ∈ B ω xs 0, hash ω t ∈ J ω (x :: xs) → hash ω t ∈ J ω xs)
    (s1 : ∀ ω xs a g, Apart (hash ω) (B ω xs 0) (J ω xs) → a ∉ B ω xs 0 →
      (∀ x ys, x :: ys <:+ xs → rep (set ω a g) ys x = rep ω ys x) ∧ B (set ω a g) xs 0 = B ω xs 0 ∧
      J (set ω a g) xs = J ω xs ∧ ∀ x, B (set ω a g) (x :: xs) 0 = B ω (x :: xs) 0 ∧
        J (set ω a g) (x :: xs) = J ω (x :: xs))
    (s2 : ∀ ω xs n a g, Apart (hash ω) (B ω xs 0) (J ω xs) → a ∉ B ω xs n →
      B (set ω a g) xs (n + 1) = B ω xs (n + 1))
    (c1 : ∀ ω xs x, #(B ω (x :: xs) 0 \ B ω xs 0) ≤ if heavy x then m else 1)
    (c2 : ∀ ω xs n, #(B ω xs (n + 1) \ B ω xs n) ≤ mh n * xs.countP heavy)
    (𝒜 : Prog Q R α) (q r : ℕ) (hq : 𝒜.Calls (fun _ => true) q) (hr : 𝒜.Calls heavy r)
    (cW : ∀ ω xs, xs.countP (fun _ => true) ≤ q → xs.countP heavy ≤ r → #(J ω xs) + #(B ω xs k) ≤ W) :
    prob rep 𝒜 (fun _ ω xs => ¬ Apart (hash ω) (B ω xs k) (J ω xs)) ≤
      (1 + (q + m * r + (∑ n ∈ range k, mh n) * r) * W : ℕ) / Fintype.card Hs := by
  have le : ∀ ω xs n n', n ≤ n' → B ω xs n ⊆ B ω xs n' := fun ω xs n n' a => by
    induction a with
    | refl => exact Subset.rfl
    | step _ ih => exact ih.trans (up ω xs _)
  have keep : ∀ ω xs a g, Apart (hash ω) (B ω xs 0) (J ω xs) → a ∉ B ω xs 0 →
      Apart (hash (set ω a g)) (B (set ω a g) xs 0) (J (set ω a g) xs) := fun ω xs a g c n => by
    obtain ⟨-, e1, e2, -⟩ := s1 ω xs a g c n
    have : ∀ t ∈ B ω xs 0, hash (set ω a g) t = hash ω t := fun t b => by
      rw [hset, Function.update_of_ne fun e : t = a => n (e ▸ b)]
    rw [e1, e2]
    exact ⟨fun t b t' b' e => c.1 b b' (by rwa [this t b, this t' b'] at e), fun t b => this t b ▸ c.2 t b⟩
  let small (ω : Ω) (xs : List Q) := #(J ω xs) + #(B ω xs 0) ≤ W
  let hit (b : Bool) (ω : Ω) (xs : List Q) (x : Q) := heavy x = b ∧ Apart (hash ω) (B ω xs 0) (J ω xs) ∧
    small ω (x :: xs) ∧ ∃ t ∈ B ω (x :: xs) 0 \ B ω xs 0,
      hash ω t ∈ J ω (x :: xs) ∪ ((B ω (x :: xs) 0).erase t).image (hash ω)
  let last (n : ℕ) (ω : Ω) (xs : List Q) := xs.countP heavy ≤ r ∧ Apart (hash ω) (B ω xs 0) (J ω xs) ∧
    #(J ω xs) + #(B ω xs (n + 1)) ≤ W ∧ ∃ t ∈ B ω xs (n + 1) \ B ω xs n,
      hash ω t ∈ J ω xs ∪ ((B ω xs (n + 1)).erase t).image (hash ω)
  have k0 : prob rep 𝒜 (fun _ ω _ => hash ω a₀ = hash ω a₁) ≤ (1 : ℕ) / Fintype.card Hs := by
    rw [prob_draws]
    refine ENNReal.div_le_of_le_mul (le_share (le_trans (le_of_eq (by simp only [mem_singleton]))
      ((card_meets_on (hash · a₀) (fun ω g => set ω a₀ g) univ (fun _ _ _ => by rw [hset, Function.update_self])
        (fun _ _ _ => hback _ _ _) (fun _ _ _ => mem_univ _) (fun ω => {hash ω a₁})
        (fun ω _ g => by rw [hset, Function.update_of_ne ne.symm]) (fun _ => 1)
        fun _ _ => (card_singleton _).le).trans (by simp))))
  have k1 : ∀ b (o : Q → Bool) (n : ℕ), (∀ x, heavy x = b → o x) → 𝒜.Calls o n →
      prob rep 𝒜 (fun _ ω xs => ∃ x ys, x :: ys <:+ xs ∧ hit b ω ys x) ≤
        n * (((if b then m else 1) * W : ℕ) / Fintype.card Hs) := fun b o n ho hn => by
    refine (hits_pot rep _ (fun _ _ => 0) o _ 0 (fun _ => le_rfl) (fun xs x A hA => ?_) 𝒜 n hn).trans_eq (zero_add _)
    by_cases hb : heavy x = b
    swap
    · simp [hit, hb]
    simp only [sum_const_zero, add_zero, zero_add, ho x hb, Bool.toNat_true, Nat.cast_one, one_mul]
    have := fresh_input hash set hset hback a₀ {ω ∈ A | Apart (hash ω) (B ω xs 0) (J ω xs) ∧ small ω (x :: xs)}
      (B · xs 0) (B · (x :: xs) 0) (J · (x :: xs)) (if b then m else 1) W (fun ω _ => hb ▸ c1 ω xs x)
      (fun ω a => (mem_filter.1 a).2.2) fun ω a t n g => by
        obtain ⟨a1, a2, a3⟩ := mem_filter.1 a
        obtain ⟨e0, e1, -, e3⟩ := s1 ω xs t g a2 n
        exact ⟨mem_filter.2 ⟨hA ω a1 _ e0, keep ω xs t g a2 n, by simp only [small, e3 x]; exact a3⟩, e1, e3 x⟩
    refine le_share (le_trans (Nat.mul_le_mul_right _ (card_le_card fun ω a => ?_))
      (this.trans (Nat.mul_le_mul_left _ (card_filter_le _ _))))
    obtain ⟨a1, -, a2, a3, a4⟩ := (@mem_filter _ _ (_) _ _).1 a
    exact mem_filter.2 ⟨mem_filter.2 ⟨a1, a2, a3⟩, a4⟩
  have k2 : ∀ n, prob rep 𝒜 (fun _ ω xs => last n ω xs) ≤ (mh n * r * W : ℕ) / Fintype.card Hs := fun n => by
    refine le_trans (prob_mono _ _ fun _ _ _ a => .inl a) ((hits_le rep (fun _ _ _ => False) (last n)
      (fun _ => (mh n * r * W : ℕ) / Fintype.card Hs) (fun _ => true) 0 (fun xs x A _ => by simp)
      (fun xs A hA => ?_) 𝒜 q hq).trans (by simp))
    by_cases hx : xs.countP heavy ≤ r
    swap
    · simp [last, hx]
    have := fresh_input hash set hset hback a₀
      {ω ∈ A | Apart (hash ω) (B ω xs 0) (J ω xs) ∧ #(J ω xs) + #(B ω xs (n + 1)) ≤ W}
      (B · xs n) (B · xs (n + 1)) (J · xs) (mh n * r) W (fun ω _ => (c2 ω xs n).trans (Nat.mul_le_mul_left _ hx))
      (fun ω a => (mem_filter.1 a).2.2) fun ω a t n' g => by
        obtain ⟨a1, a2, a3⟩ := mem_filter.1 a
        have n0 : t ∉ B ω xs 0 := fun b => n' (le ω xs 0 n (Nat.zero_le _) b)
        obtain ⟨e0, e1, e2, -⟩ := s1 ω xs t g a2 n0
        have e4 := s2 ω xs n t g a2 n'
        refine ⟨mem_filter.2 ⟨hA ω a1 _ e0, keep ω xs t g a2 n0, by rw [e2, e4]; exact a3⟩, ?_, e4, e2⟩
        rcases n with _ | n
        · exact e1
        · exact s2 ω xs n t g a2 fun b => n' (up ω xs n b)
    refine le_share (le_trans (Nat.mul_le_mul_right _ (card_le_card fun ω a => ?_))
      (this.trans (Nat.mul_le_mul_left _ (card_filter_le _ _))))
    obtain ⟨a1, -, a2, a3, a4⟩ := (@mem_filter _ _ (_) _ _).1 a
    exact mem_filter.2 ⟨mem_filter.2 ⟨a1, a2, a3⟩, a4⟩
  have first : ∀ ω xs, #(J ω xs) + #(B ω xs k) ≤ W → ¬ Apart (hash ω) (B ω xs 0) (J ω xs) →
      hash ω a₀ = hash ω a₁ ∨ ∃ x ys, x :: ys <:+ xs ∧ hit (heavy x) ω ys x := fun ω xs hW hn => by
    induction xs with
    | nil =>
      rw [(h0 ω).1, (h0 ω).2] at hn
      refine .inl (by_contra fun c => hn ⟨fun t ht t' ht' e => ?_, fun _ _ => notMem_empty _⟩)
      simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at ht ht'
      rcases ht with rfl | rfl <;> rcases ht' with rfl | rfl <;> first | rfl | exact absurd e c | exact absurd e.symm c
    | cons x xs ih =>
      by_cases c : Apart (hash ω) (B ω xs 0) (J ω xs)
      · exact .inr ⟨x, xs, List.suffix_rfl, rfl, c,
          (add_le_add le_rfl (card_le_card (le ω _ 0 k (Nat.zero_le _)))).trans hW,
          apart_step ⟨c.1, fun t b e => c.2 t b (bar ω xs x t b e)⟩ hn⟩
      · exact (ih ((add_le_add (card_le_card (mono ω xs x).2) (card_le_card (mono ω xs x).1)).trans hW) c).imp_right
          fun ⟨y, ys, a, b⟩ => ⟨y, ys, a.trans (List.suffix_cons _ _), b⟩
  rw [prob_within rep 𝒜 _ _ q hq, prob_within rep 𝒜 _ _ r hr]
  refine le_trans (prob_mono _ _ fun _ ω xs ⟨⟨a, b⟩, c⟩ => ?_) (le_trans ((prob_or_le _ _ _ _).trans (add_le_add k0
    ((prob_or_le _ _ _ _).trans (add_le_add (k1 false _ q (fun _ _ => rfl) hq) ((prob_or_le _ _ _ _).trans
      (add_le_add (k1 true _ r (fun _ a => a) hr) ((prob_exists_le rep 𝒜 (range k) fun n _ ω xs => last n ω xs).trans
        (sum_le_sum fun n _ => k2 n)))))))) (le_of_eq ?_))
  · simp only [div_eq_mul_inv, Bool.false_eq_true, if_false, if_true, ← sum_mul]
    push_cast
    rw [← sum_mul, ← sum_mul]
    ring
  · have hW := cW ω xs b c
    by_cases f0 : Apart (hash ω) (B ω xs 0) (J ω xs)
    · refine .inr (.inr (.inr (by_contra fun hn => a ?_)))
      have : ∀ n ≤ k, Apart (hash ω) (B ω xs n) (J ω xs) := fun n hn' => by
        induction n with
        | zero => exact f0
        | succ n ih =>
          exact by_contra fun d => hn ⟨n, mem_range.2 hn', c, f0,
            (add_le_add le_rfl (card_le_card (le ω xs _ k hn'))).trans hW, apart_step (ih (Nat.le_of_succ_le hn')) d⟩
      exact this k le_rfl
    · refine (first ω xs hW f0).imp_right fun ⟨x, ys, d, e⟩ => ?_
      cases hx : heavy x <;> rw [hx] at e
      · exact .inl ⟨x, ys, d, e⟩
      · exact .inr (.inl ⟨x, ys, d, e⟩)
end Seed.Tree
