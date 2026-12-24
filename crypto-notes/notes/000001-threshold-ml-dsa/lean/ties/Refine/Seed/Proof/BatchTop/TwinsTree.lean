import Refine.Seed.Proof.SessionTop.RareTree

/-! # The birthday bound for a relation between the cells that a game reads

Two cells meet if their contents stand in a symmetric relation. Beside fewer than W cells with given contents, at most M
contents of another cell meet one of them. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Seed.BatchTop.Proof.Twins
open Classical Common Finset _root_.Seed Refine.Seed.SessionTop.Proof.Cells
open scoped ENNReal
variable {I D : Type} [Fintype I] [Fintype D] [Nontrivial D] (g : I → D → I → D → Prop)

/-- Two cells of L meet. -/
def Near (h : I → D) (L : List I) : Prop := ∃ a ∈ L, ∃ b ∈ L, a ≠ b ∧ g a (h a) b (h b)
theorem Near.mono {g : I → D → I → D → Prop} {h : I → D} {L L' : List I} (x : Near g h L) (e : ∀ a ∈ L, a ∈ L') :
    Near g h L' := let ⟨a, y, b, y', w⟩ := x; ⟨a, e a y, b, e b y', w⟩
/-- The relation is symmetric, and few contents meet one of fewer than W cells. -/
def Sparse (W M : ℕ) : Prop := (∀ a v b w, g a v b w → g b w a v) ∧
  ∀ (L : List I) (h₀ : I → D) a, L.length + 1 ≤ W → #{v | ∃ b ∈ L, g a v b (h₀ b)} ≤ M

theorem mem_all {P : D → Prop} {i : DecidablePred P} {v : D} : v ∈ @filter D P i univ ↔ P v := by simp
theorem card_cover {J : Type} {P : D → Prop} {i : DecidablePred P} (S : Finset J) (Q : J → D → Prop) {n : ℕ}
    (h1 : ∀ v, P v → ∃ d ∈ S, Q d v) (h2 : ∀ d, ∃ T : Finset D, #T ≤ n ∧ ∀ v, Q d v → v ∈ T) :
    #(@filter D P i univ) ≤ #S * n := by
  choose T t1 t2 using h2
  refine (card_le_card fun v hv => ?_).trans (card_biUnion_le_card_mul S T n fun d _ => t1 d)
  obtain ⟨d, a, b⟩ := h1 v (mem_all.1 hv)
  exact mem_biUnion.2 ⟨d, a, t2 d v b⟩
theorem few_fit {P Q : D → Prop} {i : DecidablePred P} {n : ℕ} (h : #(@filter D P i univ) ≤ n) (e : ∀ v, Q v → P v) :
    ∃ T : Finset D, #T ≤ n ∧ ∀ v, Q v → v ∈ T := ⟨_, h, fun v w => mem_all.2 (e v w)⟩
theorem one_fits {Q : D → Prop} (h : ∀ v w, Q v → Q w → v = w) : ∃ T : Finset D, #T ≤ 1 ∧ ∀ v, Q v → v ∈ T :=
  ⟨univ.filter Q, card_le_one.2 fun v a w b => h v w (mem_all.1 a) (mem_all.1 b), fun _ => mem_all.2⟩

variable (W M : ℕ) (hM : Sparse g W M)
include hM

theorem one_cell (L : List I) (hL : L.length + 1 ≤ W) (h₀ : I → D) (a : I) :
    (#{h ∈ cyl L h₀ | Near g h (a :: L)} : ℝ≥0∞) ≤
      #{h ∈ cyl L h₀ | Near g h L} + (M : ℕ) / Fintype.card D * #(cyl L h₀) := by
  by_cases c : a ∈ L
  · refine le_add_right (Nat.cast_le.2 (card_le_card fun h x => ?_))
    exact mem_filter.2 ⟨(mem_filter.1 x).1, (mem_filter.1 x).2.mono fun b y => (List.mem_cons.1 y).elim (· ▸ c) id⟩
  obtain ⟨B, hB⟩ : ∃ B : Finset D, B = univ.filter fun v => ∃ b ∈ L, g a v b (h₀ b) := ⟨_, rfl⟩
  have k := Tree.card_meets_le (fun h : I → D => h a) (fun h v => Function.update h a v) (fun _ _ => by simp)
    (fun _ => by simp) (fun _ _ _ => by simp) (cyl L h₀) (fun h x v => mem_cyl.2 fun b y => by
      rw [Function.update_of_ne (fun e : b = a => c (e ▸ y)), mem_cyl.1 x b y]) (fun _ => B)
    (fun _ _ _ => rfl) M fun _ _ => hB ▸ hM.2 L h₀ a hL
  have k' : (#{h ∈ cyl L h₀ | h a ∈ B} : ℝ≥0∞) ≤ (M : ℕ) / Fintype.card D * #(cyl L h₀) := by
    rw [ENNReal.div_eq_inv_mul, mul_assoc, ← ENNReal.div_eq_inv_mul]
    exact (ENNReal.le_div_iff_mul_le (.inl (Nat.cast_ne_zero.2 Fintype.card_ne_zero))
      (.inl (ENNReal.natCast_ne_top _))).2 (by convert k)
  refine le_trans ?_ (add_le_add le_rfl k')
  rw [← Nat.cast_add, Nat.cast_le]
  refine (card_le_card fun h x₀ => ?_).trans (card_union_le _ _)
  obtain ⟨x, b, y₁, d, y₂, ne, e⟩ := mem_filter.1 x₀
  have v := mem_cyl.1 x
  have w : ∀ b ∈ L, g a (h a) b (h b) → h ∈ {h ∈ cyl L h₀ | Near g h L} ∪ {h ∈ cyl L h₀ | h a ∈ B} :=
    fun b y e => mem_union_right _ (mem_filter.2 ⟨x, hB ▸ mem_filter.2 ⟨mem_univ _, b, y, v b y ▸ e⟩⟩)
  rcases List.mem_cons.1 y₁ with y | y <;> rcases List.mem_cons.1 y₂ with y' | y'
  · exact absurd (y.trans y'.symm) ne
  · exact w d y' (y ▸ e)
  · exact w b y (y' ▸ hM.1 _ _ _ _ e)
  · exact mem_union_left _ (mem_filter.2 ⟨x, b, y, d, y', ne, e⟩)

theorem tree_sum (Φ : (I → D) → ℝ≥0∞) (c : ℝ≥0∞) (t : Ask I D) : ∀ (k : ℕ) (L : List I) (h₀ : I → D),
    t.Deep k → L.length + k ≤ W →
    (∀ h₁ ∈ cyl L h₀, ∑ h ∈ cyl ((t.cells h₁).reverse ++ L) h₁, Φ h ≤
      #{h ∈ cyl ((t.cells h₁).reverse ++ L) h₁ | Near g h ((t.cells h₁).reverse ++ L)} +
        c * #(cyl ((t.cells h₁).reverse ++ L) h₁)) →
    ∑ h ∈ cyl L h₀, Φ h ≤ #{h ∈ cyl L h₀ | Near g h L} + (k * ((M : ℕ) / Fintype.card D) + c) * #(cyl L h₀) := by
  induction t with
  | nil =>
    intro k L h₀ _ _ e
    refine (e h₀ (mem_cyl.2 fun _ _ => rfl)).trans ?_
    simp only [Ask.cells, List.reverse_nil, List.nil_append]
    exact add_le_add le_rfl (mul_le_mul_left le_add_self _)
  | ask a t ih =>
    intro k L h₀ d hW e
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by have := d.1; omega⟩
    have fib (v : D) : ∑ h ∈ cyl L h₀ with h a = v, Φ h ≤ #{h ∈ {h ∈ cyl L h₀ | h a = v} | Near g h (a :: L)} +
        (k * ((M : ℕ) / Fintype.card D) + c) * #{h ∈ cyl L h₀ | h a = v} := by
      by_cases x : {h ∈ cyl L h₀ | h a = v}.Nonempty
      swap
      · rw [not_nonempty_iff_eq_empty.1 x]; simp
      obtain ⟨h₁, x₀⟩ := x
      have x := (mem_filter.1 x₀).1
      obtain rfl := (mem_filter.1 x₀).2
      have q : {h ∈ cyl L h₀ | h a = h₁ a} = cyl (a :: L) h₁ := by
        ext h
        rw [mem_filter, mem_cyl, mem_cyl, List.forall_mem_cons]
        exact ⟨fun y => ⟨y.2, fun b w => (y.1 b w).trans (mem_cyl.1 x b w).symm⟩,
          fun y => ⟨fun b w => (y.2 b w).trans (mem_cyl.1 x b w), y.1⟩⟩
      rw [q]
      refine ih (h₁ a) k (a :: L) h₁ (d.2 _) (by rw [List.length_cons]; omega) fun h₂ y => ?_
      have y' := mem_cyl.1 y
      have := e h₂ (mem_cyl.2 fun b w => (y' b (List.mem_cons_of_mem _ w)).trans (mem_cyl.1 x b w))
      rwa [Ask.cells, List.reverse_cons, List.append_assoc, List.singleton_append, y' a List.mem_cons_self] at this
    rw [← sum_fiberwise (cyl L h₀) (fun h => h a)]
    refine (sum_le_sum fun v _ => fib v).trans ?_
    rw [sum_add_distrib, ← mul_sum, ← Nat.cast_sum, ← Nat.cast_sum,
      ← card_eq_sum_card_fiberwise (f := fun h => h a) (s := cyl L h₀) (t := univ) fun _ _ => mem_univ _]
    have : ∑ v, #{h ∈ {h ∈ cyl L h₀ | h a = v} | Near g h (a :: L)} = #{h ∈ cyl L h₀ | Near g h (a :: L)} := by
      rw [card_eq_sum_card_fiberwise (f := fun h => h a) (s := {h ∈ cyl L h₀ | Near g h (a :: L)}) (t := univ)
        fun _ _ => mem_univ _]
      exact sum_congr rfl fun v _ => by rw [filter_comm]
    rw [this]
    refine (add_le_add (one_cell g W M hM L (by omega) h₀ a) le_rfl).trans (le_of_eq ?_)
    push_cast
    ring


variable {Q S α : Type} {R : Q → Type} (F : (I → D) → S → (x : Q) → R x × S) (E : (I → D) → S → Q → List I) (s₀ : S)

theorem game_sum (Inv : S → Prop) (hinv : ∀ h s x, Inv s → Inv (F h s x).2) (o big : Q → Bool) (a b : ℕ)
    (hdec : ∀ s x, Inv s → big x = false → Dec Set.univ (a + if o x then b else 0)
      fun h => (F h s x, (E h s x).map fun c => (c, h c))) (p : Prog Q R α) :
    ∀ q c, p.Calls (fun _ => true) q → p.Calls o c → p.Calls big 0 → ∀ xs L h₀, Inv (state F s₀ h₀ xs) →
      L.length + (a * q + b * c) ≤ W →
      (∀ h ∈ cyl L h₀, state F s₀ h xs = state F s₀ h₀ xs ∧ ∀ y ∈ seen F E s₀ h xs, y ∈ L) →
      ∑ h ∈ cyl L h₀, Tree.val (fun xs x => (F h (state F s₀ h xs) x).1)
          (fun _ zs => if Near g h (seen F E s₀ h zs) then 1 else 0) p xs ≤
        #{h ∈ cyl L h₀ | Near g h L} + ((a * q + b * c : ℕ) * ((M : ℕ) / Fintype.card D)) * #(cyl L h₀) := by
  induction p with
  | ret y =>
    intro q c _ _ _ xs L h₀ _ _ e
    simp only [Tree.val, sum_boole]
    refine le_add_right (Nat.cast_le.2 (card_le_card fun h x => ?_))
    obtain ⟨x, w⟩ := mem_filter.1 x
    exact mem_filter.2 ⟨x, w.mono (e h x).2⟩
  | draw d k ih =>
    intro q c h1 h2 h3 xs L h₀ i hW e
    simp only [Tree.val]
    rw [Tree.sum_draw]
    refine (ENNReal.tsum_le_tsum fun y => mul_le_mul_right (ih y q c (h1 y) (h2 y) (h3 y) xs L h₀ i hW e) _).trans
      (le_of_eq ?_)
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  | ask x k ih =>
    intro q c h1 h2 h3 xs L h₀ i hW e
    have hb : big x = false := by have := h3.1; cases w : big x <;> simp [w] at this ⊢
    obtain ⟨t, d, fx⟩ := hdec _ x i hb
    obtain ⟨q, rfl⟩ : ∃ j, q = j + 1 := ⟨q - 1, by have := h1.1; simp at this; omega⟩
    obtain ⟨c, rfl⟩ : ∃ j, c = j + (o x).toNat := ⟨c - (o x).toNat, by have := h2.1; omega⟩
    have sz : a * (q + 1) + b * (c + (o x).toNat) = (a + if o x then b else 0) + (a * q + b * c) := by
      cases o x <;> simp <;> ring
    rw [sz] at hW ⊢
    simp only [Tree.val]
    refine (tree_sum g W M hM _ ((a * q + b * c : ℕ) * ((M : ℕ) / Fintype.card D)) t _ L h₀ d (by omega)
      fun h₁ x₁ => ?_).trans (le_of_eq (by push_cast; ring))
    have s₁ := (e h₁ x₁).1
    have inL {h} (y : h ∈ cyl ((t.cells h₁).reverse ++ L) h₁) : h ∈ cyl L h₀ := mem_cyl.2 fun u w =>
      (mem_cyl.1 y u (List.mem_append_right _ w)).trans (mem_cyl.1 x₁ u w)
    have same {h} (y : h ∈ cyl ((t.cells h₁).reverse ++ L) h₁) : ∀ u ∈ t.cells h₁, h u = h₁ u := fun u w =>
      mem_cyl.1 y u (List.mem_append_left _ (List.mem_reverse.2 w))
    have := ih (F h₁ (state F s₀ h₁ xs) x).1 q c (by simpa using h1.2 _) (by simpa using h2.2 _)
      (by simpa using h3.2 _) (x :: xs) ((t.cells h₁).reverse ++ L) h₁ (hinv _ (state F s₀ h₁ xs) _ (s₁ ▸ i))
      (by have := d.length h₁; rw [List.length_append, List.length_reverse]; omega) fun h y => by
        have w := fx h₁ trivial h trivial (same y)
        have sh := (e h (inL y)).1
        refine ⟨?_, fun u v => ?_⟩
        · show (F h (state F s₀ h xs) x).2 = (F h₁ (state F s₀ h₁ xs) x).2
          rw [sh, s₁, (Prod.mk.inj w).1]
        rcases List.mem_append.1 v with v | v
        · rw [sh] at v
          refine List.mem_append_left _ (List.mem_reverse.2 ?_)
          rw [← t.same (same y)]
          exact Fixed.covers (L := fun h => E h (state F s₀ h₀ xs) x)
            (fun h x h' y w => (Prod.mk.inj (fx h x h' y w)).2) h u v
        · exact List.mem_append_right _ ((e h (inL y)).2 u v)
    refine le_trans (le_of_eq (sum_congr rfl fun h y => ?_)) this
    rw [(e h (inL y)).1, s₁, (Prod.mk.inj (fx h₁ trivial h trivial (same y))).1]


/-- The bound for a game whose calls read a + b cells at most, b only at the marked calls. -/
theorem birthday (Inv : S → Prop) (h0 : Inv s₀) (hinv : ∀ h s x, Inv s → Inv (F h s x).2) (o : Q → Bool)
    (a b : ℕ) (hdec : ∀ s x, Inv s → Dec Set.univ (a + if o x then b else 0)
      fun h => (F h s x, (E h s x).map fun c => (c, h c))) (p : Prog Q R α) (q c : ℕ)
    (h1 : p.Calls (fun _ => true) q) (h2 : p.Calls o c) (h3 : p.Calls (fun _ => false) 0) (hW : a * q + b * c ≤ W) :
    ∑ h : I → D, Tree.val (fun xs x => (F h (state F s₀ h xs) x).1)
        (fun _ zs => if Near g h (seen F E s₀ h zs) then 1 else 0) p [] ≤
      ((a * q + b * c : ℕ) * M / Fintype.card D) * Fintype.card (I → D) := by
  obtain ⟨z⟩ : Nonempty D := inferInstance
  have := game_sum g W M hM F E s₀ Inv hinv o (fun _ => false) a b (fun s x i _ => hdec s x i) p q c h1 h2
    h3 [] [] (fun _ => z) h0 (by simpa using hW) fun _ _ => ⟨rfl, nofun⟩
  have u : cyl ([] : List I) (fun _ => z) = univ := by ext h; simp [mem_cyl]
  rw [u, filter_false_of_mem fun h _ x => by simp [Near] at x, card_empty, Nat.cast_zero, zero_add, card_univ] at this
  refine this.trans (le_of_eq ?_)
  simp only [div_eq_mul_inv, mul_assoc]

omit hM in
theorem calls_none : ∀ p : Prog Q R α, p.Calls (fun _ => false) 0
  | .ret _ => trivial
  | .draw _ k => fun y => calls_none (k y)
  | .ask _ k => ⟨le_rfl, fun y => calls_none (k y)⟩

end Refine.Seed.BatchTop.Proof.Twins
