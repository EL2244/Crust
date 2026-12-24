import Seed.Proof.CapsulesTree

/-! # Functions that read few cells of a random table, and the birthday bound on the cells that a game reads -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Seed.SessionTop.Proof.Cells
open Classical Common Finset _root_.Seed
open scoped ENNReal
variable {I D β γ : Type}

/-- A rule for reading cells: each next cell follows from the values so far. -/
inductive Ask (I D : Type) | nil | ask (a : I) (k : D → Ask I D)
def Ask.cells : Ask I D → (I → D) → List I
  | .nil, _ => []
  | .ask a k, h => a :: (k (h a)).cells h
def Ask.Deep : Ask I D → ℕ → Prop
  | .nil, _ => True
  | .ask _ k, n => 0 < n ∧ ∀ v, (k v).Deep (n - 1)
/-- On the tables of A, the values at the cells L fix f. -/
def Fixed (A : Set (I → D)) (L : (I → D) → List I) (f : (I → D) → β) : Prop :=
  ∀ h ∈ A, ∀ h' ∈ A, (∀ a ∈ L h, h' a = h a) → f h' = f h
/-- On the tables of A, f follows from n cells at most. -/
def Dec (A : Set (I → D)) (n : ℕ) (f : (I → D) → β) : Prop := ∃ t : Ask I D, t.Deep n ∧ Fixed A t.cells f

theorem Ask.Deep.mono : ∀ {t : Ask I D} {n m : ℕ}, t.Deep n → n ≤ m → t.Deep m
  | .nil, _, _, _, _ => trivial
  | .ask _ _, _, _, h, e => ⟨h.1.trans_le e, fun v => (h.2 v).mono (by omega)⟩
theorem Ask.Deep.length : ∀ {t : Ask I D} {n : ℕ}, t.Deep n → ∀ h, (t.cells h).length ≤ n
  | .nil, _, _, _ => Nat.zero_le _
  | .ask a _, _, d, h => by have := (d.2 (h a)).length h; have := d.1; simp only [Ask.cells, List.length_cons]; omega
theorem Ask.same : ∀ (t : Ask I D) {h h' : I → D}, (∀ a ∈ t.cells h, h' a = h a) → t.cells h' = t.cells h
  | .nil, _, _, _ => rfl
  | .ask a k, h, h', e => by
    simp only [Ask.cells, List.forall_mem_cons] at e ⊢
    rw [e.1, (k (h a)).same e.2]

variable {A B : Set (I → D)} {n m : ℕ} {f : (I → D) → β} {g : (I → D) → γ}
theorem Dec.le (d : Dec A n f) (e : n ≤ m) : Dec A m f := let ⟨t, a, b⟩ := d; ⟨t, a.mono e, b⟩
theorem Dec.sub (d : Dec A n f) (e : B ⊆ A) : Dec B n f :=
  let ⟨t, a, b⟩ := d; ⟨t, a, fun h x h' y => b h (e x) h' (e y)⟩
theorem Dec.of (d : Dec A n f) (e : ∀ h ∈ A, ∀ h' ∈ A, f h' = f h → g h' = g h) : Dec A n g :=
  let ⟨t, a, b⟩ := d; ⟨t, a, fun h x h' y c => e h x h' y (b h x h' y c)⟩
theorem Dec.const (e : ∀ h ∈ A, ∀ h' ∈ A, f h' = f h) : Dec A n f := ⟨.nil, trivial, fun h x h' y _ => e h x h' y⟩
theorem Dec.bind (d : Dec A n f) (e : ∀ h₀ ∈ A, Dec {h ∈ A | f h = f h₀} m g) : Dec A (n + m) g := by
  obtain ⟨t, a, b⟩ := d
  induction t generalizing A n with
  | nil =>
    by_cases hA : A.Nonempty
    · obtain ⟨h₀, x⟩ := hA
      exact ((e h₀ x).sub fun h y => ⟨y, b h₀ x h y nofun⟩).le (Nat.le_add_left ..)
    · exact .const fun h x => absurd ⟨h, x⟩ hA
  | ask c k ih =>
    have := fun v => ih v (A := {h ∈ A | h c = v}) (n := n - 1)
      (fun h₀ x => (e h₀ x.1).sub fun h y => ⟨y.1.1, y.2⟩) (a.2 v) fun h x h' y w => b h x.1 h' y.1 (by
        simp only [Ask.cells, List.forall_mem_cons]
        exact ⟨y.2.trans x.2.symm, x.2 ▸ w⟩)
    choose t ht using this
    refine ⟨.ask c t, ⟨by have := a.1; omega, fun v => (ht v).1.mono (by have := a.1; omega)⟩, fun h x h' y w => ?_⟩
    simp only [Ask.cells, List.forall_mem_cons] at w
    exact (ht (h c)).2 h ⟨x, rfl⟩ h' ⟨y, w.1⟩ w.2
/-- A cell that is the same for all tables of A. -/
theorem Dec.cell {a : (I → D) → I} (e : ∀ h ∈ A, ∀ h' ∈ A, a h' = a h) : Dec A 1 fun h => h (a h) := by
  by_cases hA : A.Nonempty
  · obtain ⟨h₀, x⟩ := hA
    refine ⟨.ask (a h₀) fun _ => .nil, ⟨Nat.one_pos, fun _ => trivial⟩, fun h y h' y' w => ?_⟩
    dsimp only
    rw [e h₀ x h y, e h₀ x h' y']
    exact w _ List.mem_cons_self
  · exact .const fun h x => absurd ⟨h, x⟩ hA
theorem Dec.pair (d : Dec A n f) (e : Dec A m g) : Dec A (n + m) fun h => (f h, g h) :=
  d.bind fun _ _ => (e.sub fun _ x => x.1).of fun h x h' y w => by rw [w, x.2, y.2]
theorem Dec.list {J : Type} {f : J → (I → D) → β} : ∀ l : List J, (∀ j ∈ l, Dec A m (f j)) →
    Dec A (l.length * m) fun h => l.map (f · h)
  | [], _ => .const fun _ _ _ _ => rfl
  | j :: l, d => (((d j List.mem_cons_self).pair (Dec.list l fun i x => d i (List.mem_cons_of_mem _ x))).of
      fun h _ h' _ w => by
        obtain ⟨w1, w2⟩ := Prod.mk.inj w
        simp only [List.map_cons, w1, w2]).le (by rw [List.length_cons]; nlinarith)
/-- A family that varies at the places of l alone. -/
theorem Dec.pi {J : Type} {f : J → (I → D) → β} (l : List J) (d : ∀ j ∈ l, Dec A m (f j))
    (e : ∀ j ∉ l, ∀ h ∈ A, ∀ h' ∈ A, f j h' = f j h) : Dec A (l.length * m) fun h j => f j h :=
  (Dec.list l d).of fun h x h' y w => funext fun j => by
    by_cases c : j ∈ l
    · exact List.map_inj_left.1 w j c
    · exact e j c h x h' y
/-- Cells that are the same for all tables of A, with their values. -/
theorem Dec.cells {L : (I → D) → List I} (e : ∀ h ∈ A, ∀ h' ∈ A, L h' = L h) (hl : ∀ h ∈ A, (L h).length ≤ n) :
    Dec A n fun h => (L h).map fun a => (a, h a) := by
  by_cases hA : A.Nonempty
  · obtain ⟨h₀, x⟩ := hA
    refine ((Dec.list (m := 1) (f := fun a h => h a) (L h₀) fun a _ => .cell fun _ _ _ _ => rfl).of
      fun h y h' y' w => ?_).le (by simpa using hl h₀ x)
    rw [e h₀ x h y, e h₀ x h' y']
    exact List.map_congr_left fun a c => by rw [List.map_inj_left.1 w a c]
  · exact .const fun h x => absurd ⟨h, x⟩ hA
/-- A rule that fixes cells with their values reads these cells. -/
theorem Fixed.covers [Nontrivial D] {t : Ask I D} {L : (I → D) → List I}
    (d : Fixed Set.univ t.cells fun h => (L h).map fun a => (a, h a)) (h : I → D) : ∀ a ∈ L h, a ∈ t.cells h := by
  intro a x
  by_contra c
  obtain ⟨v, hv⟩ := exists_ne (h a)
  have := d h trivial (Function.update h a v) trivial fun b y =>
    Function.update_of_ne (fun e : b = a => c (e ▸ y)) ..
  have w : (a, h a) ∈ (L (Function.update h a v)).map fun b => (b, Function.update h a v b) := by
    dsimp only at this
    rw [this]
    exact List.mem_map_of_mem (f := fun b => (b, h b)) x
  obtain ⟨b, -, e⟩ := List.mem_map.1 w
  obtain ⟨rfl, e⟩ := Prod.mk.inj e
  exact hv (by rwa [Function.update_self] at e)

/-! ## The bound -/
variable [Fintype I] [Fintype D] [Nontrivial D] (z : D)
/-- A cell of L holds z, or two hold one value. -/
def Hit (h : I → D) (L : List I) : Prop := (∃ a ∈ L, h a = z) ∨ ∃ a ∈ L, ∃ b ∈ L, a ≠ b ∧ h a = h b
theorem Hit.mono {z : D} {h : I → D} {L M : List I} (x : Hit z h L) (e : ∀ a ∈ L, a ∈ M) : Hit z h M :=
  x.imp (fun ⟨a, y, w⟩ => ⟨a, e a y, w⟩) fun ⟨a, y, b, y', w⟩ => ⟨a, e a y, b, e b y', w⟩
theorem Hit.same {z : D} {h h' : I → D} {L : List I} (x : Hit z h L) (e : ∀ a ∈ L, h' a = h a) : Hit z h' L :=
  x.imp (fun ⟨a, y, w⟩ => ⟨a, y, (e a y).trans w⟩) fun ⟨a, y, b, y', w, v⟩ => ⟨a, y, b, y', w, by rw [e a y, e b y', v]⟩
/-- The tables with the values of h₀ at the cells L. -/
def cyl (L : List I) (h₀ : I → D) : Finset (I → D) := {h | ∀ a ∈ L, h a = h₀ a}
theorem mem_cyl {L : List I} {h₀ h : I → D} : h ∈ cyl L h₀ ↔ ∀ a ∈ L, h a = h₀ a := by simp [cyl]

theorem one_cell (W : ℕ) (L : List I) (hL : L.length + 1 ≤ W) (h₀ : I → D) (a : I) :
    (#{h ∈ cyl L h₀ | Hit z h (a :: L)} : ℝ≥0∞) ≤
      #{h ∈ cyl L h₀ | Hit z h L} + W / Fintype.card D * #(cyl L h₀) := by
  by_cases c : a ∈ L
  · refine le_add_right (Nat.cast_le.2 (card_le_card fun h x => ?_))
    exact mem_filter.2 ⟨(mem_filter.1 x).1, (mem_filter.1 x).2.mono fun b y => (List.mem_cons.1 y).elim (· ▸ c) id⟩
  have k := Tree.card_meets_le (fun h : I → D => h a) (fun h v => Function.update h a v) (fun _ _ => by simp)
    (fun _ => by simp) (fun _ _ _ => by simp) (cyl L h₀) (fun h x v => mem_cyl.2 fun b y => by
      rw [Function.update_of_ne (fun e : b = a => c (e ▸ y)), mem_cyl.1 x b y]) (fun _ => insert z (L.map h₀).toFinset)
    (fun _ _ _ => rfl) W fun _ _ => (card_insert_le _ _).trans (by
      have := List.toFinset_card_le (L.map h₀); rw [List.length_map] at this; omega)
  have k' : (#{h ∈ cyl L h₀ | h a ∈ insert z (L.map h₀).toFinset} : ℝ≥0∞) ≤ W / Fintype.card D * #(cyl L h₀) := by
    rw [ENNReal.div_eq_inv_mul, mul_assoc, ← ENNReal.div_eq_inv_mul]
    exact (ENNReal.le_div_iff_mul_le (.inl (Nat.cast_ne_zero.2 Fintype.card_ne_zero))
      (.inl (ENNReal.natCast_ne_top _))).2 (by convert k)
  refine le_trans ?_ (add_le_add le_rfl k')
  rw [← Nat.cast_add, Nat.cast_le]
  refine (card_le_card fun h x₀ => ?_).trans (card_union_le _ _)
  obtain ⟨x, y₀⟩ := mem_filter.1 x₀
  have v := mem_cyl.1 x
  have w : ∀ b ∈ L, h a = h b → h ∈ {h ∈ cyl L h₀ | Hit z h L} ∪
      {h ∈ cyl L h₀ | h a ∈ insert z (L.map h₀).toFinset} := fun b y e => mem_union_right _ (mem_filter.2 ⟨x,
    mem_insert_of_mem (List.mem_toFinset.2 (List.mem_map.2 ⟨b, y, by rw [e, v b y]⟩))⟩)
  rcases y₀ with ⟨b, y₁, e⟩ | ⟨b, y₁, d, y₂, ne, e⟩
  · rcases List.mem_cons.1 y₁ with y | y
    · exact mem_union_right _ (mem_filter.2 ⟨x, mem_insert.2 (.inl (y ▸ e))⟩)
    · exact mem_union_left _ (mem_filter.2 ⟨x, .inl ⟨b, y, e⟩⟩)
  · rcases List.mem_cons.1 y₁ with y | y <;> rcases List.mem_cons.1 y₂ with y' | y'
    · exact absurd (y.trans y'.symm) ne
    · exact w d y' (y ▸ e)
    · exact w b y (y' ▸ e.symm)
    · exact mem_union_left _ (mem_filter.2 ⟨x, .inr ⟨b, y, d, y', ne, e⟩⟩)

theorem tree_sum (Φ : (I → D) → ℝ≥0∞) (W : ℕ) (c : ℝ≥0∞) (t : Ask I D) : ∀ (k : ℕ) (L : List I) (h₀ : I → D),
    t.Deep k → L.length + k ≤ W →
    (∀ h₁ ∈ cyl L h₀, ∑ h ∈ cyl ((t.cells h₁).reverse ++ L) h₁, Φ h ≤
      #{h ∈ cyl ((t.cells h₁).reverse ++ L) h₁ | Hit z h ((t.cells h₁).reverse ++ L)} +
        c * #(cyl ((t.cells h₁).reverse ++ L) h₁)) →
    ∑ h ∈ cyl L h₀, Φ h ≤ #{h ∈ cyl L h₀ | Hit z h L} + (k * (W / Fintype.card D) + c) * #(cyl L h₀) := by
  induction t with
  | nil =>
    intro k L h₀ _ _ e
    refine (e h₀ (mem_cyl.2 fun _ _ => rfl)).trans ?_
    simp only [Ask.cells, List.reverse_nil, List.nil_append]
    exact add_le_add le_rfl (mul_le_mul_left le_add_self _)
  | ask a t ih =>
    intro k L h₀ d hW e
    obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by have := d.1; omega⟩
    have fib (v : D) : ∑ h ∈ cyl L h₀ with h a = v, Φ h ≤ #{h ∈ {h ∈ cyl L h₀ | h a = v} | Hit z h (a :: L)} +
        (k * (W / Fintype.card D) + c) * #{h ∈ cyl L h₀ | h a = v} := by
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
    have : ∑ v, #{h ∈ {h ∈ cyl L h₀ | h a = v} | Hit z h (a :: L)} = #{h ∈ cyl L h₀ | Hit z h (a :: L)} := by
      rw [card_eq_sum_card_fiberwise (f := fun h => h a) (s := {h ∈ cyl L h₀ | Hit z h (a :: L)}) (t := univ)
        fun _ _ => mem_univ _]
      exact sum_congr rfl fun v _ => by rw [filter_comm]
    rw [this]
    refine (add_le_add (one_cell z W L (by omega) h₀ a) le_rfl).trans (le_of_eq ?_)
    push_cast
    ring

variable {Q S α : Type} {R : Q → Type} (F : (I → D) → S → (x : Q) → R x × S) (E : (I → D) → S → Q → List I) (s₀ : S)
/-- The state after the calls xs, and the cells that they name. -/
def state (h : I → D) (xs : List Q) : S := xs.foldr (fun x s => (F h s x).2) s₀
def seen (h : I → D) : List Q → List I
  | [] => []
  | x :: xs => E h (state F s₀ h xs) x ++ seen h xs

theorem game_sum (Inv : S → Prop) (hinv : ∀ h s x, Inv s → Inv (F h s x).2) (o big : Q → Bool) (a b W : ℕ)
    (hdec : ∀ s x, Inv s → big x = false → Dec Set.univ (a + if o x then b else 0)
      fun h => (F h s x, (E h s x).map fun c => (c, h c))) (p : Prog Q R α) :
    ∀ q c, p.Calls (fun _ => true) q → p.Calls o c → p.Calls big 0 → ∀ xs L h₀, Inv (state F s₀ h₀ xs) →
      L.length + (a * q + b * c) ≤ W →
      (∀ h ∈ cyl L h₀, state F s₀ h xs = state F s₀ h₀ xs ∧ ∀ y ∈ seen F E s₀ h xs, y ∈ L) →
      ∑ h ∈ cyl L h₀, Tree.val (fun xs x => (F h (state F s₀ h xs) x).1)
          (fun _ zs => if Hit z h (seen F E s₀ h zs) then 1 else 0) p xs ≤
        #{h ∈ cyl L h₀ | Hit z h L} + ((a * q + b * c : ℕ) * (W / Fintype.card D)) * #(cyl L h₀) := by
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
    refine (tree_sum z _ W ((a * q + b * c : ℕ) * (W / Fintype.card D)) t _ L h₀ d (by omega)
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

/-- The birthday bound: a game whose calls read a + b cells at most, b only at the marked calls. -/
theorem birthday (Inv : S → Prop) (h0 : Inv s₀) (hinv : ∀ h s x, Inv s → Inv (F h s x).2) (o big : Q → Bool)
    (a b : ℕ) (hdec : ∀ s x, Inv s → big x = false → Dec Set.univ (a + if o x then b else 0)
      fun h => (F h s x, (E h s x).map fun c => (c, h c))) (p : Prog Q R α) (q c : ℕ)
    (h1 : p.Calls (fun _ => true) q) (h2 : p.Calls o c) (h3 : p.Calls big 0) :
    ∑ h : I → D, Tree.val (fun xs x => (F h (state F s₀ h xs) x).1)
        (fun _ zs => if Hit z h (seen F E s₀ h zs) then 1 else 0) p [] ≤
      ((a * q + b * c : ℕ) ^ 2 / Fintype.card D) * Fintype.card (I → D) := by
  have := game_sum z F E s₀ Inv hinv o big a b (a * q + b * c) hdec p q c h1 h2 h3 [] [] (fun _ => z) h0 (by simp)
    fun _ _ => ⟨rfl, nofun⟩
  have u : cyl ([] : List I) (fun _ => z) = univ := by ext h; simp [mem_cyl]
  rw [u, filter_false_of_mem fun h _ x => by simp [Hit] at x, card_empty, Nat.cast_zero, zero_add, card_univ] at this
  refine this.trans (le_of_eq ?_)
  rw [sq, mul_div_assoc]

end Refine.Seed.SessionTop.Proof.Cells
