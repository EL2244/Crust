import Seed.Proof.PhaseKemTree
/-! # Two tables whose places are read one after another: a bad pair of entries is rare -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Tree
open Classical Common Finset
open scoped ENNReal
variable {Ω Q α A B S M : Type} {R : Q → Type}

theorem sum_mart (rep : Rep Ω Q R) (E : Ω → List Q → Prop) (φ : Ω → List Q → ℝ≥0∞) (hE : ∀ ω xs, E ω xs → 1 ≤ φ ω xs)
    (hstep : ∀ xs x D, Whole rep xs D → ∑ ω ∈ D, φ ω (x :: xs) ≤ ∑ ω ∈ D, φ ω xs) (p : Prog Q R α) (xs : List Q)
    (D : Finset Ω) (hD : Whole rep xs D) :
    ∑ ω ∈ D, val (rep ω) (fun _ zs => if E ω zs then 1 else 0) p xs ≤ ∑ ω ∈ D, φ ω xs := by
  induction p generalizing xs D with
  | ret a => exact sum_le_sum fun ω _ => by rw [val]; split_ifs with h; exacts [hE ω xs h, zero_le]
  | draw q k ih =>
    simp only [val]
    rw [sum_draw]
    refine (ENNReal.tsum_le_tsum fun b => mul_le_mul_right (ih b xs D hD) _).trans (le_of_eq ?_)
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  | ask x k ih =>
    simp only [val]
    have ht : ∀ ω ∈ D, rep ω xs x ∈ D.image fun ω => rep ω xs x := fun ω hω => mem_image_of_mem _ hω
    rw [sum_by_reply D (fun ω => rep ω xs x) _ ht fun ω y => val (rep ω) (fun _ zs => if E ω zs then 1 else 0) (k y)
      (x :: xs)]
    refine (sum_le_sum fun y _ => ih y (x :: xs) _ fun ω hω ω' he => ?_).trans
      ((sum_fiberwise_of_maps_to ht _).trans_le (hstep xs x D hD))
    have hω := mem_filter.1 hω
    exact mem_filter.2 ⟨hD ω hω.1 ω' fun z ys hz => he z ys (hz.trans (List.suffix_cons x xs)),
      (he x xs List.suffix_rfl).trans hω.2⟩
/-- A place that may be written freely is read at its mean. -/
theorem sum_fresh [Fintype S] [Nonempty S] (D : Finset Ω) (get : Ω → S) (set : Ω → S → Ω) (ψ : Ω → S → ℝ≥0∞)
    (h : ∀ ω ∈ D, ∀ g, set ω g ∈ D ∧ get (set ω g) = g ∧ set (set ω g) (get ω) = ω ∧ ψ (set ω g) = ψ ω) :
    ∑ ω ∈ D, ψ ω (get ω) = ∑ ω ∈ D, (∑ g, ψ ω g) / Fintype.card S := by
  have k0 : (Fintype.card S : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have : ∑ y ∈ D ×ˢ (univ : Finset S), ψ y.1 (get y.1) = ∑ y ∈ D ×ˢ (univ : Finset S), ψ y.1 y.2 :=
    sum_bij' (fun y _ => (set y.1 y.2, get y.1)) (fun y _ => (set y.1 y.2, get y.1))
      (fun y hy => mem_product.2 ⟨(h _ (mem_product.1 hy).1 _).1, mem_univ _⟩)
      (fun y hy => mem_product.2 ⟨(h _ (mem_product.1 hy).1 _).1, mem_univ _⟩)
      (fun y hy => Prod.ext (h _ (mem_product.1 hy).1 _).2.2.1 (h _ (mem_product.1 hy).1 _).2.1)
      (fun y hy => Prod.ext (h _ (mem_product.1 hy).1 _).2.2.1 (h _ (mem_product.1 hy).1 _).2.1)
      fun y hy => by rw [(h _ (mem_product.1 hy).1 y.2).2.2.2]
  rw [sum_product, sum_product] at this
  simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum] at this
  simp only [div_eq_mul_inv, ← sum_mul]
  rw [← this, mul_comm, ← mul_assoc, ENNReal.inv_mul_cancel k0 (by simp), one_mul]
/-- The mean of t at a value that is not yet drawn. -/
def avg [Fintype S] (t : S → ℝ≥0∞) : Option S → ℝ≥0∞ | some s => t s | none => (∑ s, t s) / Fintype.card S
theorem sum_step [Fintype S] [Nonempty S] (D : Finset Ω) (o o' : Ω → Option A) (ka : Ω → A → S) (set : Ω → A → S → Ω)
    (t : Ω → S → ℝ≥0∞) (keep : ∀ ω a, o ω = some a → o' ω = some a) (h1 : ∀ ω a g, ka (set ω a g) a = g)
    (h2 : ∀ ω a g, set (set ω a g) a (ka ω a) = ω) (h : ∀ ω ∈ D, ∀ a g, o ω = none → o' ω = some a →
      set ω a g ∈ D ∧ o (set ω a g) = none ∧ o' (set ω a g) = some a ∧ t (set ω a g) = t ω) :
    ∑ ω ∈ D, avg (t ω) ((o' ω).map (ka ω)) = ∑ ω ∈ D, avg (t ω) ((o ω).map (ka ω)) := by
  rw [← sum_filter_add_sum_filter_not D fun ω => o ω = none ∧ (o' ω).isSome,
    ← sum_filter_add_sum_filter_not D fun ω => o ω = none ∧ (o' ω).isSome]
  congr 1
  · have key : ∀ ω ∈ D.filter fun ω => o ω = none ∧ (o' ω).isSome, ∃ a, ω ∈ D ∧ o ω = none ∧ o' ω = some a :=
      fun ω hω => let ⟨a, b, c⟩ := mem_filter.1 hω; let ⟨d, e⟩ := Option.isSome_iff_exists.1 c; ⟨d, a, b, e⟩
    refine Eq.trans (sum_congr rfl fun ω hω => ?_) ((sum_fresh _ (fun ω => ((o' ω).map (ka ω)).getD (choice ‹_›))
      (fun ω g => ((o' ω).map (set ω · g)).getD ω) t fun ω hω g => ?_).trans (sum_congr rfl fun ω hω => ?_))
    · obtain ⟨a, -, -, e⟩ := key ω hω
      rw [e]; rfl
    · obtain ⟨a, a1, a2, e⟩ := key ω hω
      obtain ⟨b1, b2, b3, b4⟩ := h ω a1 a g a2 e
      simp only [e, Option.map_some, Option.getD_some, b3, h1, h2, b4, and_true]
      exact mem_filter.2 ⟨b1, b2, by rw [b3]; rfl⟩
    · rw [(mem_filter.1 hω).2.1]; rfl
  · refine sum_congr rfl fun ω hω => ?_
    cases e : o ω with
    | some a => rw [keep ω a e]
    | none => rw [Option.not_isSome_iff_eq_none.1 fun a => (mem_filter.1 hω).2 ⟨e, a⟩]

/-- The places that the calls touch, oldest first. -/
def visited (new : List Q → Q → List A) : List Q → List A
  | [] => []
  | x :: xs => visited new xs ++ new xs x
/-- The place with the number p, if it is new there. -/
def nth (l : List A) (p : ℕ) : Option A := l[p]?.filter (· ∉ l.take p)
theorem nth_append {l l' : List A} {p} (h : p < l.length) : nth (l ++ l') p = nth l p := by
  rw [nth, nth, List.getElem?_append_left h, List.take_append_of_le_length h.le]
theorem nth_keep {l l' : List A} {p a} (h : nth l p = some a) : nth (l ++ l') p = some a :=
  (nth_append (List.getElem?_eq_some_iff.1 (Option.filter_eq_some_iff.1 h).1).1).trans h
theorem nth_new {l l' : List A} {p a} (h : nth l p = none) (h' : nth (l ++ l') p = some a) : a ∉ l := fun b => by
  by_cases c : p < l.length
  · rw [nth_append c, h] at h'; cases h'
  · refine of_decide_eq_true (Option.filter_eq_some_iff.1 h').2 ?_
    rw [List.take_append, List.take_of_length_le (not_lt.1 c)]
    exact List.mem_append_left _ b
theorem exists_nth {l : List A} {a} (h : a ∈ l) : ∃ p < l.length, nth l p = some a :=
  ⟨l.idxOf a, List.idxOf_lt_length_of_mem h, Option.filter_eq_some_iff.2 ⟨List.getElem?_idxOf h,
    decide_eq_true fun b => lt_irrefl _ ((List.mem_take_iff_idxOf_lt h).1 b)⟩⟩
theorem visited_congr {new new' : List Q → Q → List A} {xs} (h : ∀ ys, ys <:+ xs → new' ys = new ys) :
    visited new' xs = visited new xs ∧ ∀ x, visited new' (x :: xs) = visited new (x :: xs) := by
  induction xs with
  | nil => exact ⟨rfl, fun x => by rw [visited, visited, h _ List.suffix_rfl]; rfl⟩
  | cons y ys ih =>
    have := (ih fun zs a => h zs (a.trans (List.suffix_cons _ _))).2 y
    exact ⟨this, fun x => by rw [visited, this, h _ List.suffix_rfl]; rfl⟩
theorem mem_visited {new : List Q → Q → List A} {xs ys x a} (h : x :: ys <:+ xs) (ha : a ∈ new ys x) :
    a ∈ visited new xs := by
  induction xs with
  | nil => simp at h
  | cons y zs ih => exact List.mem_append.2 ((List.suffix_cons_iff.1 h).elim (fun e => by cases e; exact .inr ha)
      fun e => .inl (ih e))
theorem length_visited {new : List Q → Q → List A} {heavy : Q → Bool} {c : ℕ}
    (h : ∀ xs x, (new xs x).length ≤ if heavy x then c else 1) (xs : List Q) :
    (visited new xs).length ≤ xs.countP (fun _ => true) + c * xs.countP heavy := by
  induction xs with
  | nil => simp [visited]
  | cons x xs ih =>
    have := h xs x
    rw [visited, List.length_append, List.countP_cons, List.countP_cons]
    cases e : heavy x <;> simp [e, mul_add] at this ih ⊢ <;> omega

variable [Fintype Ω] [Nonempty Ω] [Fintype S] [Nonempty S] [Fintype M] [Nonempty M]
theorem pairs_le (rep : Rep Ω Q R) (ka : Ω → A → S) (kb : Ω → B → M) (sa : Ω → A → S → Ω) (sb : Ω → B → M → Ω)
    (na : Ω → List Q → Q → List A) (nb : Ω → List Q → Q → List B) (bad : S → M → Prop) (heavy : Q → Bool) (ca cb : ℕ)
    (a1 : ∀ ω a g, ka (sa ω a g) a = g) (a2 : ∀ ω a g, sa (sa ω a g) a (ka ω a) = ω) (a3 : ∀ ω a g, kb (sa ω a g) = kb
        ω)
    (b1 : ∀ ω a g, kb (sb ω a g) a = g) (b2 : ∀ ω a g, sb (sb ω a g) a (kb ω a) = ω) (b3 : ∀ ω a g, ka (sb ω a g) = ka
        ω)
    (ha : ∀ ω xs a g, a ∉ visited (na ω) xs → (∀ x ys, x :: ys <:+ xs → rep (sa ω a g) ys x = rep ω ys x) ∧
      ∀ ys, ys <:+ xs → na (sa ω a g) ys = na ω ys ∧ nb (sa ω a g) ys = nb ω ys)
    (hb : ∀ ω xs a g, a ∉ visited (nb ω) xs → (∀ x ys, x :: ys <:+ xs → rep (sb ω a g) ys x = rep ω ys x) ∧
      ∀ ys, ys <:+ xs → na (sb ω a g) ys = na ω ys ∧ nb (sb ω a g) ys = nb ω ys)
    (la : ∀ ω xs x, (na ω xs x).length ≤ if heavy x then ca else 1)
    (lb : ∀ ω xs x, (nb ω xs x).length ≤ if heavy x then cb else 1)
    (𝒜 : Prog Q R α) (q n : ℕ) (hq : 𝒜.Calls (fun _ => true) q) (hn : 𝒜.Calls heavy n) :
    (prob rep 𝒜 fun _ ω xs => ∃ a ∈ visited (na ω) xs, ∃ b ∈ visited (nb ω) xs, bad (ka ω a) (kb ω b)).toReal ≤
      (q + ca * n) * (q + cb * n) * share fun d : S × M => bad d.1 d.2 := by
  let I (s : S) (m : M) : ℝ≥0∞ := if bad s m then 1 else 0
  let V (x : Option S) (y : Option M) : ℝ≥0∞ := avg (fun s => avg (I s) y) x
  have swap : ∀ x y, V x y = avg (fun m => avg (I · m) x) y := fun x y => by
    rcases x with _ | s <;> rcases y with _ | m <;> try rfl
    simp only [V, avg, div_eq_mul_inv, ← sum_mul]
    rw [sum_comm, mul_right_comm]
  have one : ∀ p p', prob rep 𝒜 (fun _ ω xs => ∃ a ∈ nth (visited (na ω) xs) p, ∃ b ∈ nth (visited (nb ω) xs) p',
      bad (ka ω a) (kb ω b)) ≤ V none none := fun p p' => by
    have := sum_mart rep _ (fun ω xs => V ((nth (visited (na ω) xs) p).map (ka ω))
      ((nth (visited (nb ω) xs) p').map (kb ω))) (fun ω xs (h : ∃ a ∈ nth (visited (na ω) xs) p,
        ∃ b ∈ nth (visited (nb ω) xs) p', bad (ka ω a) (kb ω b)) => by
          obtain ⟨a, e, b, e', h⟩ := h
          rw [Option.mem_def.1 e, Option.mem_def.1 e']
          exact (if_pos h).ge) (fun xs x D hD => le_of_eq ?_) 𝒜 [] univ fun _ _ _ _ => mem_univ _
    · refine ENNReal.div_le_of_le_mul (le_of_eq_of_le (sum_congr rfl fun ω _ => val_congr _ (fun _ _ => by congr) _ _)
        (this.trans_eq ?_))
      change ∑ _ω : Ω, V none none = _
      rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]
    refine (sum_step D (fun ω => nth (visited (na ω) xs) p) (fun ω => nth (visited (na ω) (x :: xs)) p) ka sa
      (fun ω s => avg (I s) ((nth (visited (nb ω) (x :: xs)) p').map (kb ω))) (fun _ _ => nth_keep) a1 a2
      fun ω hω a g e e' => ?_).trans ?_
    · obtain ⟨c1, c2⟩ := ha ω xs a g (nth_new e e')
      have d1 := visited_congr fun ys h => (c2 ys h).1
      have d2 := visited_congr fun ys h => (c2 ys h).2
      exact ⟨hD ω hω _ c1, d1.1 ▸ e, (d1.2 x).symm ▸ e', by rw [d2.2, a3]⟩
    change ∑ ω ∈ D, V _ _ = _
    simp only [swap]
    refine sum_step D (fun ω => nth (visited (nb ω) xs) p') (fun ω => nth (visited (nb ω) (x :: xs)) p') kb sb
      (fun ω m => avg (I · m) ((nth (visited (na ω) xs) p).map (ka ω))) (fun _ _ => nth_keep) b1 b2
      fun ω hω a g e e' => ?_
    obtain ⟨c1, c2⟩ := hb ω xs a g (nth_new e e')
    have d1 := visited_congr fun ys h => (c2 ys h).1
    have d2 := visited_congr fun ys h => (c2 ys h).2
    exact ⟨hD ω hω _ c1, d2.1 ▸ e, (d2.2 x).symm ▸ e', by rw [d1.1, b3]⟩
  have v : (V none none).toReal = share fun d : S × M => bad d.1 d.2 := by
    simp only [V, avg, div_eq_mul_inv, ← sum_mul]
    rw [← Fintype.sum_prod_type' I, sum_boole, share, Fintype.card_prod]
    simp [div_eq_mul_inv, mul_assoc]
  have top : V none none ≠ ∞ := by
    simp only [V, avg, div_eq_mul_inv, ← sum_mul]
    rw [← Fintype.sum_prod_type' I, sum_boole]
    finiteness
  rw [prob_within rep 𝒜 _ _ q hq, prob_within rep 𝒜 _ _ n hn]
  refine (ENNReal.toReal_mono ?_ ((prob_mono rep 𝒜 fun _ ω xs h => ?_).trans ((prob_exists_le rep 𝒜
    (range (q + ca * n) ×ˢ range (q + cb * n)) fun p _ ω xs => ∃ a ∈ nth (visited (na ω) xs) p.1,
      ∃ b ∈ nth (visited (nb ω) xs) p.2, bad (ka ω a) (kb ω b)).trans
        (sum_le_card_nsmul _ _ _ fun p _ => one p.1 p.2)))).trans_eq ?_
  · rw [nsmul_eq_mul]; finiteness
  · obtain ⟨⟨⟨a, c1, b, c2, c3⟩, h4⟩, h5⟩ := h
    obtain ⟨p, d1, d2⟩ := exists_nth c1
    obtain ⟨p', d3, d4⟩ := exists_nth c2
    exact ⟨(p, p'), mem_product.2 ⟨mem_range.2 (d1.trans_le ((length_visited (la ω) xs).trans
      (add_le_add h4 (Nat.mul_le_mul_left _ h5)))), mem_range.2 (d3.trans_le ((length_visited (lb ω) xs).trans
      (add_le_add h4 (Nat.mul_le_mul_left _ h5))))⟩, a, d2, b, d4, c3⟩
  · rw [nsmul_eq_mul, ENNReal.toReal_mul, v, card_product, card_range, card_range, ENNReal.toReal_natCast]
    push_cast
    rfl
end Seed.Tree
