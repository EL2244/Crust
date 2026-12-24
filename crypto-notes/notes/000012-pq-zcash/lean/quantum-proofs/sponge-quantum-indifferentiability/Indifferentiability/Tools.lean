import Indifferentiability.Model
/-! Bounds on supports, controlled operators, and the lemmas on reflections. -/
open Finset Matrix Classical
open QueryEngine (pm UniM)
noncomputable section
namespace SpongeIndiff

variable {A B B' B'' : Type} [Fintype A] [Fintype B] [Fintype B'] [Fintype B'']
def On (S : B → Prop) (v : B → ℂ) : Prop := ∀ b, v b ≠ 0 → S b
/-- M and N differ by at most c on the span of S. -/
def Near (S : B → Prop) (M N : Matrix B' B ℂ) (c : ℝ) : Prop := ∀ v, On S v → nm (M *ᵥ v - N *ᵥ v) ≤ c * nm v
def Con (S : B → Prop) (M : Matrix B' B ℂ) : Prop := ∀ v, On S v → nm (M *ᵥ v) ≤ nm v
def Keeps (S : B → Prop) (S' : B' → Prop) (M : Matrix B' B ℂ) : Prop := ∀ v, On S v → On S' (M *ᵥ v)
/-- M is an isometry on the span of S. -/
def Gram (S : B → Prop) (M : Matrix B' B ℂ) : Prop := ∀ b b', S b → S b' → ∑ i, star (M i b) * M i b' = if b = b' then 1 else 0
/-- The matrix of a partial map. -/
def pk (f : B → Option B') : Matrix B' B ℂ := of fun b' b => if f b = some b' then 1 else 0
/-- A lookup: the second register decides how the first is changed; none removes the state. -/
def look (lk : A → B → Option A) : Matrix (A × B) (A × B) ℂ := pk fun x => (lk x.1 x.2).map (·, x.2)
def cut (S : B → Prop) (v : B → ℂ) : B → ℂ := fun b => if S b then v b else 0
def WF (par : B → Option B) : Prop := ∀ b e, par b = some e → par e = none
/-- S is a union of blocks of par. -/
def Cl (par : B → Option B) (S : B → Prop) : Prop := ∀ b e, par b = some e → (S b ↔ S e)
variable {S S₁ : B → Prop} {S' : B' → Prop} {M N L : Matrix B' B ℂ} {K : Matrix B'' B' ℂ} {c d : ℝ} {v u : B → ℂ}
  {par par₁ : B → Option B} {par' : B' → Option B'}

theorem least_some {p : B → Prop} {b : B} (h : least p = some b) : p b := by
  obtain ⟨i, a, rfl⟩ := Option.map_eq_some_iff.1 h
  exact (mem_filter.1 (mem_of_min a)).2
theorem least_none {p : B → Prop} : least p = none ↔ ∀ b, ¬ p b := by
  refine Option.map_eq_none_iff.trans ((min_eq_top (α := Fin _)).trans ?_)
  simp only [filter_eq_empty_iff, mem_univ, true_imp_iff]
  exact ⟨fun h b => by simpa using h (x := Fintype.equivFin B b), fun h _ => h _⟩
theorem least_uniq {p : B → Prop} {b : B} (h : p b) (u : ∀ b', p b' → b' = b) : least p = some b := by
  cases e : least p with
  | none => exact absurd h (least_none.1 e b)
  | some b' => rw [u b' (least_some e)]
theorem least_congr {p q : B → Prop} (h : ∀ b, p b ↔ q b) : least p = least q := by rw [show p = q from funext fun b => propext (h b)]
theorem nm0 (v : B → ℂ) : 0 ≤ nm v := norm_nonneg _
theorem nm_sq (v : B → ℂ) : nm v ^ 2 = ∑ b, ‖v b‖ ^ 2 := PiLp.norm_sq_eq_of_L2 _ _
theorem nm_le (c0 : 0 ≤ c) (h : ∑ b, ‖v b‖ ^ 2 ≤ c ^ 2) : nm v ≤ c := (pow_le_pow_iff_left₀ (nm0 v) c0 two_ne_zero).1 (nm_sq v ▸ h)
theorem nm_add (v u : B → ℂ) : nm (v + u) ≤ nm v + nm u := by unfold nm; rw [WithLp.toLp_add]; exact norm_add_le _ _
theorem nm_tri (v u w : B → ℂ) : nm (v - w) ≤ nm (v - u) + nm (u - w) := by simpa using nm_add (v - u) (u - w)
theorem nm_rev (v u : B → ℂ) : nm (v - u) = nm (u - v) := by unfold nm; rw [WithLp.toLp_sub, WithLp.toLp_sub, norm_sub_rev]
theorem nm_zero : nm (0 : B → ℂ) = 0 := by unfold nm; simp
theorem nm_cut (S : B → Prop) (v : B → ℂ) : nm (cut S v) ≤ nm v := nm_le (nm0 v) (by
  rw [nm_sq]; exact sum_le_sum fun b _ => by unfold cut; split_ifs <;> simp)
theorem nm_parts {ι : Type} [Fintype ι] (l : B → ι) (v : B → ℂ) : ∑ i, nm (cut (l · = i) v) ^ 2 = nm v ^ 2 := by
  simp only [nm_sq, cut]; rw [sum_comm]
  exact sum_congr rfl fun b _ => by simp [apply_ite (‖·‖ : ℂ → ℝ)]
theorem sum_parts {ι : Type} [Fintype ι] (l : B → ι) (v : B → ℂ) : ∑ i, cut (l · = i) v = v := by funext b; simp [cut]
/-- The family f has mean square length at most α². -/
def Av {Ω : Type} [Fintype Ω] (α : ℝ) (f : Ω → B → ℂ) : Prop := 0 ≤ α ∧ ∑ ω, nm (f ω) ^ 2 ≤ α ^ 2 * Fintype.card Ω
theorem Av.con {Ω : Type} [Fintype Ω] {α : ℝ} {f : Ω → B → ℂ} {g : Ω → B' → ℂ} (n : Av α f) (h : ∀ ω, nm (g ω) ≤ nm (f ω)) : Av α g :=
  ⟨n.1, (sum_le_sum fun ω _ => pow_le_pow_left₀ (nm0 _) (h ω) 2).trans n.2⟩
theorem Av.one {Ω : Type} [Fintype Ω] {f : Ω → B → ℂ} (n : ∀ ω, nm (f ω) ≤ 1) : Av 1 f :=
  ⟨one_pos.le, by simpa using sum_le_card_nsmul univ _ 1 fun ω _ => pow_le_one₀ (n := 2) (nm0 _) (n ω)⟩
theorem On.mono (o : On S v) (h : ∀ b, S b → S₁ b) : On S₁ v := fun b z => h b (o b z)
theorem On.sub (o : On S v) (p : On S u) : On S (v - u) := fun b z => by
  by_cases h : v b = 0
  exacts [p b fun k => z (by simp [h, k]), o b h]
theorem On.cut (o : On S v) (q : B → Prop) : On (fun b => S b ∧ q b) (cut q v) := fun b z => by
  unfold SpongeIndiff.cut at z; split_ifs at z with h
  exacts [⟨o b z, h⟩, absurd rfl z]
theorem mv_nz {b' : B'} (h : (M *ᵥ v) b' ≠ 0) : ∃ b, M b' b ≠ 0 ∧ v b ≠ 0 := by
  obtain ⟨b, -, k⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨b, left_ne_zero_of_mul k, right_ne_zero_of_mul k⟩
theorem keeps_of (h : ∀ b b', S b → M b' b ≠ 0 → S' b') : Keeps S S' M := fun _ o b' z => let ⟨b, a, c⟩ := mv_nz z; h b b' (o b c) a
theorem Keeps.mul {S'' : B'' → Prop} (a : Keeps S' S'' K) (b : Keeps S S' M) : Keeps S S'' (K * M) := fun v o => mulVec_mulVec v K M ▸ a _ (b v o)
theorem mv_congr (o : On S v) (h : ∀ b b', S b → M b' b = N b' b) : M *ᵥ v = N *ᵥ v := funext fun b' => sum_congr rfl fun b _ => by
  by_cases z : v b = 0
  exacts [by simp [z], by simp only [h b b' (o b z)]]
theorem Near.of_eq (h : ∀ v, On S v → M *ᵥ v = N *ᵥ v) : Near S M N 0 := fun v o => by rw [h v o, sub_self, nm_zero, zero_mul]
theorem Near.eq (h : Near S M N 0) (o : On S v) : M *ᵥ v = N *ᵥ v := by
  have := h v o
  rw [zero_mul] at this
  exact sub_eq_zero.1 (WithLp.toLp_injective 2 (norm_le_zero_iff.1 this))
theorem Near.mono (h : Near S M N c) (s : ∀ b, S₁ b → S b) (l : c ≤ d) : Near S₁ M N d := fun v o => (h v (o.mono s)).trans (mul_le_mul_of_nonneg_right l (nm0 v))
theorem Near.symm (h : Near S M N c) : Near S N M c := fun v o => (nm_rev _ _).trans_le (h v o)
theorem Near.trans (h : Near S M N c) (k : Near S N L d) : Near S M L (c + d) := fun v o => (nm_tri _ _ _).trans ((add_le_add (h v o) (k v o)).trans_eq (add_mul _ _ _).symm)
theorem Near.left (h : Near S M N c) (k : Con S' K) (a : Keeps S S' M) (b : Keeps S S' N) : Near S (K * M) (K * N) c := fun v o => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_sub]; exact (k _ ((a v o).sub (b v o))).trans (h v o)
theorem Near.left' (h : Near S M N c) (k : Con (fun _ => True) K) : Near S (K * M) (K * N) c := h.left k (fun _ _ _ _ => trivial) fun _ _ _ _ => trivial
theorem Near.right {K' : Matrix B'' B' ℂ} (h : Near S' K K' c) (c0 : 0 ≤ c) (a : Keeps S S' M) (b : Con S M) :
    Near S (K * M) (K' * M) c := fun v o => by
  rw [← mulVec_mulVec, ← mulVec_mulVec]; exact (h _ (a v o)).trans (mul_le_mul_of_nonneg_left (b v o) c0)
theorem Con.mono (h : Con S M) (s : ∀ b, S₁ b → S b) : Con S₁ M := fun v o => h v (o.mono s)
theorem Con.mul (k : Con S' K) (a : Keeps S S' M) (h : Con S M) : Con S (K * M) := fun v o => by rw [← mulVec_mulVec]; exact (k _ (a v o)).trans (h v o)
theorem Con.mul' (k : Con (fun _ => True) K) (h : Con S M) : Con S (K * M) := k.mul (fun _ _ _ _ => trivial) h
theorem Gram.inner (g : Gram S M) (o : On S v) (p : On S u) : ∑ i, (M *ᵥ v) i * star ((M *ᵥ u) i) = ∑ b, v b * star (u b) := by
  simp only [mulVec, dotProduct, star_sum, sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm, sum_congr rfl (g := fun b' => if b' = b then v b * star (u b') else 0) fun b' _ => ?_]; · simp
  by_cases x : v b = 0; · simp [x]
  by_cases y : u b' = 0; · simp [y]
  rw [← boole_mul, ← g b' b (p _ y) (o _ x), sum_mul]
  exact sum_congr rfl fun i _ => by rw [star_mul']; ring
theorem Gram.nm (g : Gram S M) (o : On S v) : nm (M *ᵥ v) = nm v := by
  have := congrArg Complex.re (g.inner o o)
  simp only [Complex.re_sum, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re, ← nm_sq] at this
  exact (sq_eq_sq₀ (nm0 _) (nm0 _)).1 this
theorem Gram.con (g : Gram S M) : Con S M := fun _ o => (g.nm o).le
theorem Gram.mul (k : Gram S' K) (a : ∀ b b', S b → M b' b ≠ 0 → S' b') (h : Gram S M) : Gram S (K * M) := fun b b' s s' => by
  have := congrArg star (k.inner (v := fun i => M i b) (u := fun i => M i b') (fun i => a b i s) fun i => a b' i s')
  simp only [star_sum, star_mul', star_star] at this
  exact this.trans (h b b' s s')
theorem uni_gram {U : Matrix B B ℂ} (u : UniM U) : Gram (fun _ => True) U := fun b b' _ _ => by simpa [Matrix.mul_apply, one_apply] using congrFun (congrFun u.1 b) b'
theorem gram_uni {U : Matrix B B ℂ} (g : Gram (fun _ => True) U) : UniM U := by
  have : Uᴴ * U = 1 := by ext b b'; simpa [Matrix.mul_apply, one_apply] using g b b' trivial trivial
  exact ⟨this, mul_eq_one_comm.1 this⟩
/-- Operators that respect a labelling are compared label by label. -/
theorem near_blocks {ι : Type} [Fintype ι] (l : B → ι) (l' : B' → ι) (c0 : 0 ≤ c)
    (a : ∀ i, Keeps (fun b => S b ∧ l b = i) (l' · = i) M) (b : ∀ i, Keeps (fun b => S b ∧ l b = i) (l' · = i) N)
    (h : ∀ i, Near (fun b => S b ∧ l b = i) M N c) : Near S M N c := fun v o => by
  have k : ∀ i, cut (l' · = i) (M *ᵥ v - N *ᵥ v) = M *ᵥ cut (l · = i) v - N *ᵥ cut (l · = i) v := fun i => by
    funext b'
    have e : M *ᵥ v - N *ᵥ v = ∑ j, (M *ᵥ cut (l · = j) v - N *ᵥ cut (l · = j) v) := by
      rw [sum_sub_distrib, ← mulVec_sum, ← mulVec_sum, sum_parts]
    have z : ∀ j, l' b' ≠ j → (M *ᵥ cut (l · = j) v - N *ᵥ cut (l · = j) v) b' = 0 := fun j n =>
      by_contra fun z => n (((a j _ (o.cut _)).sub (b j _ (o.cut _))) b' z)
    rw [cut]; split_ifs with c
    · rw [e, Finset.sum_apply, sum_eq_single i (fun j _ n => z j (c ▸ n.symm)) (by simp)]
    · exact (z i c).symm
  rw [← pow_le_pow_iff_left₀ (nm0 _) (mul_nonneg c0 (nm0 _)) two_ne_zero, ← nm_parts l', mul_pow, ← nm_parts l, mul_sum]
  exact sum_le_sum fun i _ => by rw [k, ← mul_pow]; exact pow_le_pow_left₀ (nm0 _) (h i _ (o.cut _)) 2
theorem nm_sum {ι : Type} (s : Finset ι) (x : ι → B → ℂ) : nm (∑ i ∈ s, x i) ≤ ∑ i ∈ s, nm (x i) := by
  unfold nm; rw [WithLp.toLp_sum]; exact norm_sum_le _ _
theorem nm_re (v : B → ℂ) : nm v ^ 2 = (∑ b, star (v b) * v b).re := by
  simp only [Complex.re_sum, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re, nm_sq]
theorem nm_orth {ι : Type} [Fintype ι] (x : ι → B → ℂ) (o : ∀ i i', i ≠ i' → ∑ b, star (x i b) * x i' b = 0) :
    nm (∑ i, x i) ^ 2 = ∑ i, nm (x i) ^ 2 := by
  simp only [nm_re, ← Complex.re_sum, Finset.sum_apply, star_sum, sum_mul_sum]
  rw [sum_comm]; congr 1
  exact sum_congr rfl fun i _ => by rw [sum_comm, sum_eq_single i (fun j _ n => o i j n.symm) (by simp)]
/-- Groups that are orthogonal, with at most t terms in each. -/
theorem nm_groups {ι κ : Type} [Fintype ι] [Fintype κ] (x : ι → κ → B → ℂ) {t : ℕ}
    (o : ∀ i i' k k', i ≠ i' → ∑ b, star (x i k b) * x i' k' b = 0) (n : ∀ i, (univ.filter fun k => x i k ≠ 0).card ≤ t) :
    nm (∑ i, ∑ k, x i k) ^ 2 ≤ t * ∑ i, ∑ k, nm (x i k) ^ 2 := by
  rw [nm_orth _ fun i i' ne => by
    simp only [Finset.sum_apply, star_sum, sum_mul_sum]
    rw [sum_comm]; exact sum_eq_zero fun k _ => by rw [sum_comm]; exact sum_eq_zero fun k' _ => o i i' k k' ne, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_filter_ne_zero]
  exact (pow_le_pow_left₀ (nm0 _) (nm_sum _ _) 2).trans (sq_sum_le_card_mul_sum_sq.trans (mul_le_mul (Nat.cast_le.2 (n i))
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _) (by positivity) (by positivity)))
theorem pm_pk (σ : B → B) : pm σ = pk fun b => some (σ b) := by ext b' b; simp [pm, pk, eq_comm]
theorem pk_nz {f : B → Option B'} {b : B} {b' : B'} (h : pk f b' b ≠ 0) : f b = some b' := by_contra fun n => h (if_neg n)
theorem mul_pk (K : Matrix B'' B' ℂ) (f : B → Option B') (i : B'') (b : B) : (K * pk f) i b = (f b).elim 0 (K i) := by cases e : f b <;> simp [Matrix.mul_apply, pk, e]
theorem pk_mul (g : B' → Option B'') (f : B → Option B') : pk g * pk f = pk fun b => (f b).bind g := by
  ext i b; rw [mul_pk]; cases e : f b <;> simp [pk, e]
theorem pk_mv (f : B → Option B') (v : B → ℂ) (b' : B') : (pk f *ᵥ v) b' = ∑ b, if f b = some b' then v b else 0 := by
  simp [mulVec, dotProduct, pk]
theorem pk_con {f : B → Option B'} (h : ∀ b b₁ b', S b → S b₁ → f b = some b' → f b₁ = some b' → b = b₁) : Con S (pk f) := fun v o => nm_le (nm0 v) (by
  rw [nm_sq]
  refine (sum_le_sum (g := fun b' => ∑ b, if f b = some b' then ‖v b‖ ^ 2 else 0) fun b' _ => ?_).trans ?_
  · rw [pk_mv]
    by_cases e : ∃ b, f b = some b' ∧ v b ≠ 0
    · obtain ⟨b, x, y⟩ := e
      rw [sum_eq_single b (fun a _ n => ite_eq_right_iff.2 fun k => by_contra fun z => n (h a b b' (o a z) (o b y) k x)) (by simp), if_pos x]
      exact le_trans (by rw [if_pos x]) (single_le_sum (f := fun b => if f b = some b' then ‖v b‖ ^ 2 else 0)
        (fun _ _ => by positivity) (mem_univ b))
    · rw [sum_eq_zero fun a _ => ite_eq_right_iff.2 fun k => by_contra fun z => e ⟨a, k, z⟩]
      simpa using sum_nonneg fun _ _ => by positivity
  · rw [sum_comm]; exact sum_le_sum fun b _ => by cases f b <;> simp)
theorem pk_gram {f : B → B'} (h : ∀ b b₁, S b → S b₁ → f b = f b₁ → b = b₁) : Gram S (pk fun b => some (f b)) := fun b b' s s' => by
  by_cases e : b = b'
  · simp [pk, e]
  · rw [if_neg e]; exact sum_eq_zero fun i _ => by
      by_cases x : f b' = i <;> by_cases y : f b = i <;> simp [pk, x, y]
      exact e (h b b' s s' (y.trans x.symm))
theorem pk_one (v : B → ℂ) : pk some *ᵥ v = v := by funext b; simp [pk_mv]
section bk
variable {T : A × B → Prop} {M N : A → Matrix B' B ℂ}
theorem bk_mv (M : A → Matrix B' B ℂ) (v : A × B → ℂ) (a : A) (b' : B') : (bk M *ᵥ v) (a, b') = (M a *ᵥ fun b => v (a, b)) b' := by
  simp [bk, mulVec, dotProduct, Fintype.sum_prod_type, ite_mul]
theorem bk_mul (K : A → Matrix B'' B' ℂ) (M : A → Matrix B' B ℂ) : bk K * bk M = bk fun a => K a * M a := by
  ext x' x
  simp only [bk, Matrix.mul_apply, of_apply, Fintype.sum_prod_type, mul_ite, mul_zero, ite_mul, zero_mul, sum_ite_irrel, sum_const_zero,
    sum_ite_eq', mem_univ, if_true]
theorem nm_prod (v : A × B → ℂ) : nm v ^ 2 = ∑ a, nm (fun b => v (a, b)) ^ 2 := by simp only [nm_sq, Fintype.sum_prod_type]
theorem bk_near (c0 : 0 ≤ c) (h : ∀ a, Near (fun b => T (a, b)) (M a) (N a) c) : Near T (bk M) (bk N) c := fun v o => by
  rw [← pow_le_pow_iff_left₀ (nm0 _) (mul_nonneg c0 (nm0 _)) two_ne_zero, nm_prod, mul_pow, nm_prod, mul_sum]
  refine sum_le_sum fun a _ => ?_
  simp only [Pi.sub_apply, bk_mv, ← mul_pow]
  exact pow_le_pow_left₀ (nm0 _) (h a _ fun b z => o _ z) 2
theorem bk_con (h : ∀ a, Con (fun b => T (a, b)) (M a)) : Con T (bk M) := fun v o => by
  rw [← pow_le_pow_iff_left₀ (nm0 _) (nm0 _) two_ne_zero, nm_prod, nm_prod]
  refine sum_le_sum fun a _ => ?_
  simp only [bk_mv]
  exact pow_le_pow_left₀ (nm0 _) (h a _ fun b z => o _ z) 2
theorem bk_gram (h : ∀ a, Gram (fun b => T (a, b)) (M a)) : Gram T (bk M) := fun ⟨a, b⟩ ⟨a', b'⟩ s s' => by
  by_cases e : a = a'
  · subst e
    simpa [bk, Fintype.sum_prod_type, apply_ite star] using h a b b' s s'
  · rw [if_neg fun k => e (congrArg Prod.fst k)]
    exact sum_eq_zero fun i _ => by by_cases k : i.1 = a <;> simp [bk, k, e]
theorem bk_keeps {T' : A × B' → Prop} (h : ∀ a, Keeps (fun b => T (a, b)) (fun b => T' (a, b)) (M a)) : Keeps T T' (bk M) := fun v o x z =>
  h x.1 _ (fun _ k => o _ k) x.2 (bk_mv M v x.1 x.2 ▸ z)
theorem bk_lft (M : Matrix B' B ℂ) (U : Matrix A A ℂ) : 
    bk (fun _ => M) * (lft U : Matrix (A × B) (A × B) ℂ) = (lft U : Matrix (A × B') (A × B') ℂ) * bk fun _ => M := by
  ext x' x; rw [Matrix.mul_apply, Matrix.mul_apply]; simp [bk, lft, Fintype.sum_prod_type, mul_comm]
theorem lft_gram {U : Matrix A A ℂ} (u : UniM U) : Gram (fun _ => True) (lft U : Matrix (A × B) (A × B) ℂ) := fun ⟨a, b⟩ ⟨a', b'⟩ _ _ => by
  by_cases e : b = b'
  · subst e
    simpa [lft, Fintype.sum_prod_type, apply_ite star] using uni_gram u a a' trivial trivial
  · rw [if_neg fun k => e (congrArg Prod.snd k)]
    exact sum_eq_zero fun i _ => by by_cases k : i.2 = b <;> simp [lft, k, e]
theorem lft_keeps (U : Matrix A A ℂ) (S : B → Prop) : Keeps (fun x => S x.2) (fun x => S x.2) (lft U : Matrix (A × B) (A × B) ℂ) := keeps_of fun x x' s z => (ite_ne_right_iff.1 z).1 ▸ s
theorem swp_bk (p : A → B → Option B) : swp (fun x : A × B => (p x.1 x.2).map (x.1, ·)) = bk fun a => swp (p a) := by
  have k : ∀ a e, kids (fun x : A × B => (p x.1 x.2).map (x.1, ·)) (a, e) = (kids (p a) e).map ⟨(a, ·), Prod.mk_right_injective a⟩ :=
    fun a e => by ext ⟨a', b⟩; simp [kids]; aesop
  have d : ∀ a e a' b, dif (fun x : A × B => (p x.1 x.2).map (x.1, ·)) (a, e) (a', b) = if a' = a then dif (p a) e b else 0 :=
    fun a e a' b => by by_cases c : a' = a <;> simp [dif, k, c, eq_comm (a := a)]
  ext ⟨a', b'⟩ ⟨a, b⟩
  simp only [swp, bk, Fintype.sum_prod_type, k, d, of_apply, Prod.mk.injEq, map_nonempty]
  by_cases c : a' = a
  · subst c
    rw [sum_eq_single a' (fun x _ n => sum_eq_zero fun e _ => by simp [n.symm]) (by simp)]; simp
  · rw [sum_eq_zero fun x _ => sum_eq_zero fun e _ => by
      by_cases y : a = x
      exacts [by simp [show a' ≠ x from y ▸ c], by simp [y]]]
    simp [c]
theorem look_con {lk : A → B → Option A} (h : ∀ a a₁ a' b, lk a b = some a' → lk a₁ b = some a' → a = a₁) :
    Con (fun _ => True) (look lk) := pk_con fun ⟨x, b⟩ ⟨y, b'⟩ ⟨z, e⟩ _ _ p q => by
  simp only [Option.map_eq_some_iff, Prod.mk.injEq] at p q
  obtain ⟨u, p, rfl, rfl⟩ := p
  obtain ⟨u', q, rfl, rfl⟩ := q
  rw [h _ _ _ _ p q]
theorem look_keeps {lk : A → B → Option A} {T' : A × B → Prop} (h : ∀ a b a', T (a, b) → lk a b = some a' → T' (a', b)) :
    Keeps T T' (look lk) := keeps_of fun x x' s z => by
  obtain ⟨u, a, rfl⟩ := Option.map_eq_some_iff.1 (pk_nz z)
  exact h _ _ _ s a
theorem look_mv (lk : A → B → Option A) (v : A × B → ℂ) (a' : A) (b : B) :
    (look lk *ᵥ v) (a', b) = ∑ a, if lk a b = some a' then v (a, b) else 0 := by
  rw [look, pk_mv, Fintype.sum_prod_type]
  exact sum_congr rfl fun a _ => (sum_eq_single b (fun y _ n => if_neg (by simp [n])) (by simp)).trans (by simp)
/-- A lookup passes through a map that keeps the value read. -/
theorem look_bk {lk : A → B → Option A} {lk' : A → B' → Option A} {v : A × B → ℂ} (o : On T v)
    (h : ∀ a b b', T (a, b) → M a b' b ≠ 0 → lk' a b' = lk a b) (k : ∀ a b a', T (a, b) → lk a b = some a' → M a' = M a) :
    look lk' *ᵥ (bk M *ᵥ v) = bk M *ᵥ (look lk *ᵥ v) := by
  funext ⟨a', b'⟩
  rw [look_mv, bk_mv]
  simp only [bk_mv]
  simp only [look_mv]
  simp only [mulVec, dotProduct, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => (ite_sum_zero _ _ _).trans (sum_congr rfl fun b _ => ?_)
  by_cases z : v (a, b) = 0; · simp [z]
  by_cases y : lk a b = some a'
  · rw [if_pos y, k _ _ _ (o _ z) y]
    by_cases m : M a b' b = 0
    exacts [by simp [m], if_pos ((h _ _ _ (o _ z) m).trans y)]
  · rw [if_neg y, mul_zero]
    exact ite_eq_right_iff.2 fun e => mul_eq_zero_of_left (by_contra fun m => y ((h _ _ _ (o _ z) m).symm.trans e)) _
end bk

theorem mem_kids {b e : B} : b ∈ kids par e ↔ par b = some e := by simp [kids]
def rt (par : B → Option B) (b : B) : B := (par b).getD b
def dd (par : B → Option B) (e b : B) : ℝ := if (kids par e).Nonempty then dif par e b else 0
def ip (par : B → Option B) (e : B) (v : B → ℂ) : ℂ := ∑ b, dd par e b * v b
theorem WF.root (w : WF par) {e : B} (h : (kids par e).Nonempty) : par e = none := w _ _ (mem_kids.1 h.choose_spec)
theorem dd_nz {e b : B} (h : dd par e b ≠ 0) : (kids par e).Nonempty ∧ (b = e ∨ par b = some e) :=
  ⟨(ite_ne_right_iff.1 h).1, by_contra fun n => (ite_ne_right_iff.1 h).2 (by simp [dif, mem_kids, not_or.1 n])⟩
theorem dd_rt (w : WF par) {e b : B} (h : dd par e b ≠ 0) : rt par b = e := by
  rcases dd_nz h with ⟨a, rfl | c⟩
  exacts [by rw [rt, w.root a]; rfl, by rw [rt, c]; rfl]
theorem swp_ap (b' b : B) : swp par b' b = (if b' = b then 1 else 0) - ∑ e, (dd par e b' * dd par e b : ℂ) := by
  simp only [swp, of_apply, dd]; congr 1
  exact sum_congr rfl fun e _ => by split_ifs <;> simp
theorem swp_sum (v : B → ℂ) (b : B) : (swp par *ᵥ v) b = v b - ∑ e, dd par e b * ip par e v := by
  simp only [mulVec, dotProduct, swp_ap, sub_mul, sum_sub_distrib, ip, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]; simp
theorem swp_mv (w : WF par) (v : B → ℂ) (b : B) : (swp par *ᵥ v) b = v b - dd par (rt par b) b * ip par (rt par b) v := by
  rw [swp_sum, sum_eq_single (rt par b) (fun e _ n => by rw [show dd par e b = 0 from by_contra fun z => n (dd_rt w z).symm]; simp) (by simp)]
theorem dd_kid (w : WF par) {e b : B} (h : par b = some e) : dd par e b = -(√(kids par e).card)⁻¹ := by
  have n : b ≠ e := fun k => by rw [k, w _ _ h] at h; cases h
  simp [dd, dif, mem_kids, h, n, show (kids par e).Nonempty from ⟨b, mem_kids.2 h⟩]
theorem dd_self (w : WF par) {e : B} (h : (kids par e).Nonempty) : dd par e e = 1 := by simp [dd, dif, mem_kids, h, w.root h]
theorem ip_eq {e : B} (h : (kids par e).Nonempty) (v : B → ℂ) :
    ip par e v = v e - ((√(kids par e).card)⁻¹ : ℝ) * ∑ b ∈ kids par e, v b := by
  simp only [ip, dd, if_pos h, dif, Complex.ofReal_sub, sub_mul, sum_sub_distrib, apply_ite ((↑) : ℝ → ℂ), ite_mul, mul_sum]
  simp
theorem rs_sq {s : Finset B} (h : s.Nonempty) : (√s.card)⁻¹ * (s.card * (√s.card)⁻¹) = (1 : ℝ) := by
  have : (0 : ℝ) < s.card := Nat.cast_pos.2 h.card_pos
  rw [mul_left_comm, ← sq, inv_pow, Real.sq_sqrt this.le, mul_inv_cancel₀ this.ne']
theorem ip_dd (w : WF par) (e e' : B) : ip par e (fun b => dd par e' b) = if e = e' ∧ (kids par e).Nonempty then 2 else 0 := by
  split_ifs with c
  · obtain ⟨rfl, c⟩ := c
    rw [ip_eq c, dd_self w c, sum_congr rfl fun b hb => by rw [dd_kid w (mem_kids.1 hb)], sum_const, nsmul_eq_mul]
    have := congrArg ((↑) : ℝ → ℂ) (rs_sq c)
    push_cast at this ⊢; linear_combination this
  · refine sum_eq_zero fun b _ => by_contra fun z => c ?_
    have a : dd par e b ≠ 0 := by simpa using left_ne_zero_of_mul z
    exact ⟨(dd_rt w a).symm.trans (dd_rt w (by simpa using right_ne_zero_of_mul z)), (dd_nz a).1⟩
theorem ip_swp (w : WF par) (e : B) (v : B → ℂ) : ip par e (swp par *ᵥ v) = -ip par e v := by
  have : ip par e (swp par *ᵥ v) = ip par e v - ∑ e', ip par e (fun b => dd par e' b) * ip par e' v := by
    rw [ip, ip]
    simp only [swp_sum, mul_sub, sum_sub_distrib, mul_sum]
    rw [sum_comm]; congr 1
    exact sum_congr rfl fun x _ => by rw [ip.eq_def par e, sum_mul]; simp only [mul_assoc]
  rw [this]
  simp only [ip_dd w, ite_and, ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true]
  split_ifs with c
  exacts [by ring, by simp [ip, dd, c]]
theorem swp_swp' (w : WF par) (v : B → ℂ) : swp par *ᵥ (swp par *ᵥ v) = v := by
  funext b; rw [swp_mv w, ip_swp w, swp_mv w]; ring
theorem swp_symm' (b b' : B) : swp par b b' = swp par b' b := by simp only [swp_ap, eq_comm (a := b), mul_comm]
theorem ip_nz {e : B} (h : ip par e v ≠ 0) : ∃ b, dd par e b ≠ 0 ∧ v b ≠ 0 := by
  obtain ⟨b, -, k⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨b, by simpa using left_ne_zero_of_mul k, right_ne_zero_of_mul k⟩
theorem Cl.rt (c : Cl par S) (b : B) : S (rt par b) ↔ S b := by
  cases e : par b with
  | none => rw [SpongeIndiff.rt, e]; rfl
  | some x => rw [SpongeIndiff.rt, e]; exact (c _ _ e).symm
theorem swp_gram (w : WF par) : Gram (fun _ => True) (swp par) := fun b b' _ _ => by
  have := congrFun (swp_swp' w fun x => if x = b' then 1 else 0) b
  refine Eq.trans (sum_congr rfl fun i _ => ?_) this
  beta_reduce
  rw [swp_symm' b i]
  simp [mulVec, dotProduct, swp_ap]
theorem swp_con (w : WF par) : Con (fun _ => True) (swp par) := (swp_gram w).con
theorem swp_swp (w : WF par) (v : B → ℂ) : swp par *ᵥ (swp par *ᵥ v) = v := swp_swp' w v
theorem swp_nz (w : WF par) {b b' : B} (h : swp par b' b ≠ 0) : (par b').getD b' = (par b).getD b := by
  by_cases e : b' = b; · rw [e]
  rw [swp_ap, if_neg e, zero_sub, neg_ne_zero] at h
  obtain ⟨x, -, k⟩ := exists_ne_zero_of_sum_ne_zero h
  exact (dd_rt w (by simpa using left_ne_zero_of_mul k)).trans (dd_rt w (by simpa using right_ne_zero_of_mul k)).symm
theorem swp_keeps (w : WF par) (c : Cl par S) : Keeps S S (swp par) := keeps_of fun b b' s z =>
  (c.rt b').1 ((show rt par b' = rt par b from swp_nz w z) ▸ (c.rt b).2 s)
theorem swp_cut (w : WF par) (c : Cl par S) (v : B → ℂ) : swp par *ᵥ cut S v = cut S (swp par *ᵥ v) := by
  funext b'
  simp only [mulVec, dotProduct, cut]
  rw [ite_sum_zero]
  refine sum_congr rfl fun b _ => ?_
  by_cases z : swp par b' b = 0; · simp [z]
  rw [mul_ite, mul_zero]
  exact if_congr (by rw [← c.rt b, ← c.rt b', show rt par b' = rt par b from swp_nz w z]) rfl rfl
theorem swp_none (v : B → ℂ) : swp (fun _ => none) *ᵥ v = v := by funext b; simp [swp_sum, dd, kids]
/-- The column of a state with kids. -/
theorem swp_root (w : WF par) {e : B} (h : (kids par e).Nonempty) (b : B) :
    swp par b e = if par b = some e then (((√(kids par e).card)⁻¹ : ℝ) : ℂ) else 0 := by
  have := swp_mv w (fun x => if x = e then 1 else 0) b
  simp only [mulVec, dotProduct, ip, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true] at this
  rw [this]
  by_cases c : par b = some e
  · have n : b ≠ e := fun k => by rw [k, w _ _ c] at c; cases c
    rw [show rt par b = e by rw [rt, c]; rfl, dd_kid w c, dd_self w h]; simp [c, n]
  have r : rt par e = e := by rw [rt, w.root h]; rfl
  rw [if_neg c]
  by_cases n : b = e
  · rw [n, r, dd_self w h]; simp
  by_cases z : dd par (rt par b) e = 0; · simp [z, n]
  rw [← dd_rt w z, r, show dd par e b = 0 from by_contra fun k => (dd_nz k).2.elim n c]; simp [n]
theorem swp_fix {e : B} (a : par e = none) (h : ∀ b, par b ≠ some e) (b : B) : swp par b e = if b = e then 1 else 0 := by
  rw [swp_ap, sum_eq_zero fun x _ => ?_, sub_zero]
  rw [show dd par x e = 0 from by_contra fun z => ?_]; · simp
  rcases dd_nz z with ⟨⟨y, k⟩, rfl | k'⟩
  exacts [h y (mem_kids.1 k), by rw [a] at k'; cases k']
theorem swp_congr (w : WF par) (w₁ : WF par₁) (c : Cl par S) (c₁ : Cl par₁ S) (h : ∀ b, S b → par b = par₁ b) (o : On S v) :
    swp par *ᵥ v = swp par₁ *ᵥ v := by
  have k : ∀ e, S e → kids par e = kids par₁ e := fun e s => by
    ext b; simp only [mem_kids]
    exact ⟨fun a => h b ((c _ _ a).2 s) ▸ a, fun a => (h b ((c₁ _ _ a).2 s)).trans a⟩
  have z : ∀ {p : B → Option B}, WF p → Cl p S → ∀ e, ¬ S e → ip p e v = 0 := fun w c e n => by_contra fun x =>
    let ⟨b, a, y⟩ := ip_nz x; n (dd_rt w a ▸ (c.rt b).2 (o b y))
  funext b
  simp only [swp_sum]; congr 1
  refine sum_congr rfl fun e _ => ?_
  by_cases s : S e
  exacts [by simp only [ip, dd, dif, k e s], by rw [z w c e s, z w₁ c₁ e s, mul_zero, mul_zero]]
open scoped InnerProductSpace in
theorem two_refl {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] (a b w : E) {g : ℝ} (ha : ‖a‖ ^ 2 = 2) (hb : ‖b‖ ^ 2 = 2)
    (hg : ⟪a, b⟫_ℂ = g) (g0 : 0 ≤ g) : ‖⟪b, w⟫_ℂ • b - ⟪a, w⟫_ℂ • a‖ ^ 2 ≤ (4 - g ^ 2) * ‖w‖ ^ 2 := by
  have aa : ⟪a, a⟫_ℂ = 2 := by rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, ha]; norm_num
  have bb : ⟪b, b⟫_ℂ = 2 := by rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, hb]; norm_num
  have ba : ⟪b, a⟫_ℂ = g := by rw [← inner_conj_symm, hg, Complex.conj_ofReal]
  have o : ⟪b + a, b - a⟫_ℂ = 0 := by simp only [inner_add_left, inner_sub_right, aa, bb, ba, hg]; ring
  have P : ‖b + a‖ ^ 2 = 4 + 2 * g := by rw [QuantumRewinding.nadd, ha, hb, ba, Complex.ofReal_re]; ring
  have M : ‖b - a‖ ^ 2 = 4 - 2 * g := by rw [QuantumRewinding.nsub, ha, hb, ba, Complex.ofReal_re]; ring
  rw [show ⟪b, w⟫_ℂ • b - ⟪a, w⟫_ℂ • a = ((1 / 2 : ℝ) : ℂ) • (⟪b - a, w⟫_ℂ • (b + a) + ⟪b + a, w⟫_ℂ • (b - a)) by
    rw [inner_add_left, inner_sub_left]; push_cast; module, show 4 - g ^ 2 = (4 + 2 * g) * (4 - 2 * g) / 4 by ring, ← P, ← M]
  have p0 : 0 < ‖b + a‖ ^ 2 := by linarith
  generalize b + a = p, b - a = m at *
  have n : ∀ s t : ℂ, ‖s • p + t • m‖ ^ 2 = ‖s‖ ^ 2 * ‖p‖ ^ 2 + ‖t‖ ^ 2 * ‖m‖ ^ 2 := fun s t => by
    rw [QuantumRewinding.nadd, inner_smul_left, inner_smul_right, o, norm_smul, norm_smul]; simp [mul_pow]
  rw [QuantumRewinding.nsmul, n]
  by_cases z : m = 0; · simp [z]
  have m0 : 0 < ‖m‖ ^ 2 := by positivity
  have k := QuantumRewinding.nsub (((‖p‖ ^ 2 * ‖m‖ ^ 2 : ℝ) : ℂ) • w)
    ((((‖m‖ ^ 2 : ℝ) : ℂ) * ⟪p, w⟫_ℂ) • p + (((‖p‖ ^ 2 : ℝ) : ℂ) * ⟪m, w⟫_ℂ) • m)
  have c : ∀ x : E, ⟪x, w⟫_ℂ * ⟪w, x⟫_ℂ = ((‖⟪x, w⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := fun x => by
    rw [← inner_conj_symm w x, Complex.mul_conj']; push_cast; rfl
  rw [n, QuantumRewinding.nsmul, QuantumRewinding.re_smul_left, inner_add_right, inner_smul_right, inner_smul_right, mul_assoc _ _ ⟪w, p⟫_ℂ,
    mul_assoc _ _ ⟪w, m⟫_ℂ, c, c, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_re, norm_mul, norm_mul,
    Complex.norm_real, Complex.norm_real, mul_pow, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at k
  have := le_of_le_of_eq (sq_nonneg _) k
  generalize ‖p‖ ^ 2 = P', ‖m‖ ^ 2 = M', ‖⟪p, w⟫_ℂ‖ ^ 2 = x, ‖⟪m, w⟫_ℂ‖ ^ 2 = y, ‖w‖ ^ 2 = n at *
  exact le_of_mul_le_mul_left (by nlinarith) (mul_pos p0 m0)
theorem ip_pk (f : B → B') (e : B') (u : B → ℂ) : ip par' e (pk (fun b => some (f b)) *ᵥ u) = ∑ b, dd par' e (f b) * u b := by
  simp only [ip, pk_mv, mul_sum]; rw [sum_comm]; simp
theorem dd_on (w : WF par) (c : Cl par S) {e : B} (s : S e) : On S fun b => (dd par e b : ℂ) := fun b z =>
  (c.rt b).1 (dd_rt w (by simpa using z) ▸ s)
open scoped InnerProductSpace in
theorem inner_dd (e : B) (v : B → ℂ) :
    ⟪(WithLp.toLp 2 fun b => (dd par e b : ℂ) : EuclideanSpace ℂ B), WithLp.toLp 2 v⟫_ℂ = ip par e v := by
  simp [PiLp.inner_apply, ip, mul_comm]
theorem nm_dd (w : WF par) {e : B} (h : (kids par e).Nonempty) : nm (fun b => (dd par e b : ℂ)) ^ 2 = 2 := by
  have := congrArg Complex.re (ip_dd w e e)
  rw [if_pos ⟨rfl, h⟩] at this
  simpa [nm_re, ip] using this
theorem swp_one (e : B) (h : ∀ x, x ≠ e → ip par x v = 0) : swp par *ᵥ v = v - ip par e v • fun b => (dd par e b : ℂ) := by
  funext b; rw [swp_sum, sum_eq_single e (fun x _ n => by rw [h x n, mul_zero]) (by simp)]; simp [mul_comm]
/-- Lemma 10, along an injective map f of bases. -/
theorem swp_near {ζ : ℝ} (f : B → B') (w : WF par) (w' : WF par') (c : Cl par S) (i : ∀ b b₁, S b → S b₁ → f b = f b₁ → b = b₁)
    (h1 : ∀ b e, S b → par b = some e → par' (f b) = some (f e))
    (h2 : ∀ b e', S b → (par' (f b)).getD (f b) = e' → (kids par' e').Nonempty →
      ∃ e, S e ∧ f e = e' ∧ (1 - ζ) * (kids par' e').card ≤ (kids par e).card) (z0 : 0 ≤ ζ) (z1 : ζ ≤ 1 / 2) :
    Near S (pk (fun b => some (f b)) * swp par) (swp par' * pk fun b => some (f b)) (1.5 * √ζ) := by
  have r : ∀ b, S b → rt par' (f (rt par b)) = rt par' (f b) := fun b s => by
    cases e : par b with
    | none => rw [rt.eq_def par, e]; rfl
    | some x => simp only [rt, e, h1 _ _ s e, w' _ _ (h1 _ _ s e), Option.getD_some, Option.getD_none]
  have cl : ∀ e', Cl par fun b => S b ∧ rt par' (f b) = e' := fun e' b e k =>
    (and_congr_right fun s => by rw [← r b s, rt.eq_def par, k]; rfl).trans (and_congr_left' (c b e k))
  have kf : ∀ e', Keeps (fun b => S b ∧ rt par' (f b) = e') (rt par' · = e') (pk fun b => some (f b)) := fun e' =>
    keeps_of fun b b' s z => Option.some.inj (pk_nz z) ▸ s.2
  have cl' : ∀ e', Cl par' (rt par' · = e') := fun e' b e k => by simp only [rt, k, w' _ _ k]; rfl
  refine near_blocks (fun b => rt par' (f b)) (rt par') (by positivity) (fun e' => (kf e').mul (swp_keeps w (cl e')))
    (fun e' => (swp_keeps w' (cl' e')).mul (kf e')) fun e' v o => ?_
  have g := pk_gram (S := S) i
  have up : ∀ x, ip par x v ≠ 0 → S x ∧ f x = e' ∧ (kids par' e').Nonempty := fun x z => by
    obtain ⟨b, a, y⟩ := ip_nz z
    have s := ((cl e').rt b).2 (o b y)
    rw [dd_rt w a] at s
    obtain ⟨k, hk⟩ := (dd_nz a).1
    have p := h1 _ _ ((c _ _ (mem_kids.1 hk)).2 s.1) (mem_kids.1 hk)
    have : f x = e' := by rw [← s.2, rt, w' _ _ p]; rfl
    exact ⟨s.1, this, _, mem_kids.2 (this ▸ p)⟩
  rw [← mulVec_mulVec, ← mulVec_mulVec, swp_one (par := par') e' fun x n => by_contra fun z =>
    let ⟨b, a, y⟩ := ip_nz z; n ((dd_rt w' a).symm.trans (kf e' v o b y))]
  by_cases ne : (kids par' e').Nonempty
  swap
  · rw [show swp par *ᵥ v = v from funext fun b => by
      rw [swp_sum, sum_eq_zero fun x _ => by rw [show ip par x v = 0 from by_contra fun z => ne (up x z).2.2, mul_zero], sub_zero]]
    simp only [ip, dd, if_neg ne, Complex.ofReal_zero, zero_mul, sum_const_zero, zero_smul, sub_zero, sub_self, nm_zero]
    exact mul_nonneg (by positivity) (nm0 v)
  by_cases v0 : v = 0; · simp [v0, nm_zero, ip]
  obtain ⟨b, hb⟩ := Function.ne_iff.1 v0
  obtain ⟨e, s, rfl, l⟩ := h2 b e' (o b hb).1 (o b hb).2 ne
  have k' : (0 : ℝ) < (kids par' (f e)).card := Nat.cast_pos.2 ne.card_pos
  have k0 : (0 : ℝ) < (kids par e).card := by nlinarith
  have n0 : (kids par e).Nonempty := card_pos.1 (Nat.cast_pos.1 k0)
  have le : ((kids par e).card : ℝ) ≤ (kids par' (f e)).card := Nat.cast_le.2 (card_le_card_of_injOn f
    (fun x hx => mem_kids.2 (h1 _ _ ((c _ _ (mem_kids.1 hx)).2 s) (mem_kids.1 hx)))
    fun x hx y hy => i x y ((c _ _ (mem_kids.1 hx)).2 s) ((c _ _ (mem_kids.1 hy)).2 s))
  have od := dd_on w c s
  have o1 : On S v := o.mono fun _ => And.left
  rw [swp_one e fun x n => by_contra fun z => n (i _ _ (up x z).1 s (up x z).2.1), mulVec_sub, mulVec_smul, sub_sub_sub_cancel_left,
    ← g.nm o1, ← pow_le_pow_iff_left₀ (nm0 _) (mul_nonneg (by positivity) (nm0 _)) two_ne_zero, nm_rev]
  have t := two_refl (E := EuclideanSpace ℂ B') (WithLp.toLp 2 fun b => (dd par' (f e) b : ℂ))
    (WithLp.toLp 2 (pk (fun b => some (f b)) *ᵥ fun b => (dd par e b : ℂ))) (WithLp.toLp 2 (pk (fun b => some (f b)) *ᵥ v))
    (g := 1 + √(kids par e).card * (√(kids par' (f e)).card)⁻¹) (nm_dd w' ne) ((congrArg (· ^ 2) (g.nm od)).trans (nm_dd w n0)) (by
      rw [inner_dd, ip_pk, sum_congr rfl fun b _ => mul_comm _ _, ← ip.eq_def par e fun b => dd par' (f e) (f b), ip_eq n0, dd_self w' ne,
        sum_congr rfl fun x hx => by rw [dd_kid w' (h1 _ _ ((c _ _ (mem_kids.1 hx)).2 s) (mem_kids.1 hx))], sum_const, nsmul_eq_mul]
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub]; congr 1
      nth_rw 2 [← Real.mul_self_sqrt k0.le]
      have := (Real.sqrt_pos.2 k0).ne'
      field_simp; ring) (by positivity)
  have q := g.inner o1 od
  rw [inner_dd, show inner ℂ (WithLp.toLp 2 (pk (fun b => some (f b)) *ᵥ fun b => (dd par e b : ℂ)) : EuclideanSpace ℂ B') _ = ip par e v from
    q.trans (by simp [ip, mul_comm])] at t
  refine t.trans ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt z0]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have s0 : 0 ≤ √(kids par e).card * (√(kids par' (f e)).card)⁻¹ := by positivity
  have s2 : (√(kids par e).card * (√(kids par' (f e)).card)⁻¹) ^ 2 = (kids par e).card / (kids par' (f e)).card := by
    rw [mul_pow, inv_pow, Real.sq_sqrt k0.le, Real.sq_sqrt k'.le, div_eq_mul_inv]
  have a1 := s2 ▸ (le_div_iff₀ k').2 l
  have a2 := s2 ▸ (div_le_one k').2 le
  generalize √(kids par e).card * (√(kids par' (f e)).card)⁻¹ = s at *
  have : 0.6 ≤ s := by nlinarith
  have : s ≤ 1 := by nlinarith
  nlinarith
theorem sum_kids (F : B → B → ℝ) (h : ∀ e b, 0 ≤ F e b) {G : B → ℝ} (g : ∀ b, 0 ≤ G b) (k : ∀ e b, par b = some e → F e b ≤ G b) :
    ∑ e, ∑ b ∈ kids par e, F e b ≤ ∑ b, G b := by
  simp only [kids, sum_filter]; rw [sum_comm]
  exact sum_le_sum fun b _ => by cases e : par b <;> simp [g, k _ _, e]
theorem ip_thin {e : B} (h : (kids par e).Nonempty) (z : v e = 0) (o : On S v) :
    ‖ip par e v‖ ^ 2 ≤ ((kids par e).filter S).card / (kids par e).card * ∑ b ∈ kids par e, ‖v b‖ ^ 2 := by
  rw [ip_eq h, z, zero_sub, norm_neg, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg _), div_eq_inv_mul, mul_assoc,
    ← sum_subset (filter_subset S _) fun b a n => by_contra fun k => n (mem_filter.2 ⟨a, o b k⟩)]
  exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans (sq_sum_le_card_mul_sum_sq.trans
    (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _) (by positivity)))) (by positivity)
/-- The reflections agree along f when f maps blocks onto blocks. -/
theorem swp_exact (f : B → B') (w : WF par) (w' : WF par') (c : Cl par S) (i : ∀ b b₁, S b → S b₁ → f b = f b₁ → b = b₁)
    (h1 : ∀ b, S b → par' (f b) = (par b).map f) (h2 : ∀ b' e, S e → par' b' = some (f e) → ∃ b, S b ∧ f b = b') (o : On S v) :
    swp par' *ᵥ (pk (fun b => some (f b)) *ᵥ v) = pk (fun b => some (f b)) *ᵥ (swp par *ᵥ v) := by
  have := swp_near (ζ := 0) f w w' c i (fun b e s k => by rw [h1 b s, k]; rfl) (fun b e' s k _ => ⟨rt par b, (c.rt b).2 s, by
    rw [← k, h1 b s, rt]; cases par b <;> rfl, by
    obtain rfl : f (rt par b) = e' := by rw [← k, h1 b s, rt]; cases par b <;> rfl
    rw [sub_zero, one_mul, Nat.cast_le]
    refine (card_le_card fun x hx => ?_).trans (card_image_le (f := f))
    obtain ⟨y, a, rfl⟩ := h2 x _ ((c.rt b).2 s) (mem_kids.1 hx)
    obtain ⟨e, p, q⟩ := Option.map_eq_some_iff.1 ((h1 y a).symm.trans (mem_kids.1 hx))
    exact mem_image_of_mem f (mem_kids.2 (i _ _ ((c _ _ p).1 a) ((c.rt b).2 s) q ▸ p))⟩) le_rfl (by norm_num)
  rw [Real.sqrt_zero, mul_zero] at this
  rw [mulVec_mulVec, mulVec_mulVec, this.eq o]
theorem WF.ctl {p : A → B → Option B} (w : ∀ a, WF (p a)) : WF fun x : A × B => (p x.1 x.2).map (x.1, ·) := fun x e h => by
  obtain ⟨y, k, rfl⟩ := Option.map_eq_some_iff.1 h
  simp only [w _ _ _ k, Option.map_none]
theorem lft_mv (U : Matrix A A ℂ) (v : A × B → ℂ) (a : A) (b : B) : (lft U *ᵥ v) (a, b) = ∑ a', U a a' * v (a', b) := by
  simp [lft, mulVec, dotProduct, Fintype.sum_prod_type]
theorem pm_keeps {σ : B → B} (h : ∀ b, S b → S₁ (σ b)) : Keeps S S₁ (pm σ) :=
  pm_pk σ ▸ keeps_of fun b _ s z => Option.some.inj (pk_nz z) ▸ h b s
/-- Lemma 11: S holds no state with kids, and at most a fraction σ of the kids of each state. -/
theorem swp_thin {σ : ℝ} (w : WF par) (σ0 : 0 ≤ σ) (r : ∀ b e, par b = some e → ¬ S e)
    (h : ∀ e, (((kids par e).filter S).card : ℝ) ≤ σ * (kids par e).card) (o : On S v) :
    nm (swp par *ᵥ v - v) ≤ √(2 * σ) * nm v := nm_le (mul_nonneg (by positivity) (nm0 v)) (by
  rw [mul_pow, Real.sq_sqrt (by positivity), nm_sq, ← sum_fiberwise (s := univ) (rt par), mul_assoc, mul_sum univ _ σ]
  refine le_trans (sum_le_sum (g := fun e => 2 * ∑ b ∈ kids par e, σ * ‖v b‖ ^ 2) fun e _ => ?_) ?_
  · rw [sum_congr rfl (g := fun b => ‖(dd par e b : ℂ)‖ ^ 2 * ‖ip par e v‖ ^ 2) fun b hb => by
      rw [Pi.sub_apply, swp_mv w, (mem_filter.1 hb).2, sub_sub_cancel_left, norm_neg, norm_mul, mul_pow], ← sum_mul]
    by_cases n : (kids par e).Nonempty
    · refine mul_le_mul ((sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _).trans ((nm_sq _).symm.trans (nm_dd w n)).le)
        ((ip_thin n (by_contra fun z => r _ _ (mem_kids.1 n.choose_spec) (o e z)) o).trans ?_) (sq_nonneg _) two_pos.le
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (Nat.cast_pos.2 n.card_pos)).2 (h e)) (by positivity)
    · simp only [dd, if_neg n, Complex.ofReal_zero, norm_zero, zero_pow two_ne_zero, sum_const_zero, zero_mul]; positivity
  · rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_kids _ (fun _ _ => by positivity) (fun _ => by positivity) fun _ _ _ => le_rfl) two_pos.le)
/-- What the reflection moves from S into Q, when Q is thin in the blocks that S meets. -/
theorem swp_leak {σ : ℝ} {Q : B → Prop} (w : WF par) (σ0 : 0 ≤ σ) (r : ∀ b e, par b = some e → ¬ S e) (d : ∀ b, S b → ¬ Q b)
    (h : ∀ b e, S b → par b = some e → ¬ Q e ∧ (((kids par e).filter Q).card : ℝ) ≤ σ * (kids par e).card) (o : On S v) :
    nm (cut Q (swp par *ᵥ v)) ≤ √σ * nm v := nm_le (mul_nonneg (by positivity) (nm0 v)) (by
  rw [mul_pow, Real.sq_sqrt σ0, nm_sq, ← sum_fiberwise (s := univ) (rt par), mul_sum univ _ σ]
  refine le_trans (sum_le_sum (g := fun e => ∑ b ∈ kids par e, σ * ‖v b‖ ^ 2) fun e _ => ?_)
    (sum_kids _ (fun _ _ => by positivity) (fun _ => by positivity) fun _ _ _ => le_rfl)
  have q : ∀ b, Q b → v b = 0 := fun b k => by_contra fun z => d b (o b z) k
  by_cases z : ip par e v = 0
  · exact (sum_eq_zero fun b hb => by
      rw [cut]; split_ifs with k <;> simp [swp_mv w, (mem_filter.1 hb).2, z, q b, *]).trans_le (by positivity)
  obtain ⟨x, a, y⟩ := ip_nz z
  obtain ⟨n, c⟩ := dd_nz a
  have ve : v e = 0 := by_contra fun z => r _ _ (mem_kids.1 n.choose_spec) (o e z)
  obtain ⟨a1, a2⟩ := h x e (o x y) (c.resolve_left fun k => y (k ▸ ve))
  have k0 : (0 : ℝ) < (kids par e).card := Nat.cast_pos.2 n.card_pos
  have t := ip_thin (S := fun _ => True) n ve fun _ _ => trivial
  rw [filter_true, div_self k0.ne', one_mul] at t
  refine (sum_le_sum (g := fun b => if b ∈ (kids par e).filter Q then ((kids par e).card : ℝ)⁻¹ * ‖ip par e v‖ ^ 2 else 0)
    fun b hb => ?_).trans ((sum_le_univ_sum_of_nonneg fun _ => by positivity).trans ?_)
  · rw [cut, swp_mv w, (mem_filter.1 hb).2]
    by_cases k : Q b
    swap; · simp [k]
    by_cases m : par b = some e
    · rw [if_pos k, if_pos (mem_filter.2 ⟨mem_kids.2 m, k⟩), q b k, dd_kid w m, zero_sub, norm_neg, norm_mul, mul_pow, Complex.norm_real,
        Real.norm_eq_abs, sq_abs, neg_sq, inv_pow, Real.sq_sqrt k0.le]
    · rw [show dd par e b = 0 from by_contra fun z => (dd_nz z).2.elim (fun l => a1 (l ▸ k)) m, q b k]; simp [mem_kids, m]
  · rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, ← mul_assoc, ← mul_sum, ← div_eq_mul_inv]
    exact mul_le_mul ((div_le_iff₀ k0).2 a2) t (sq_nonneg _) σ0)
theorem swp_along (φ : B ≃ B') (p : B' → Option B') (b' b : B) : swp (fun b => (p (φ b)).map φ.symm) b' b = swp p (φ b') (φ b) := by
  have k : ∀ e, kids (fun b => (p (φ b)).map φ.symm) e = (kids p (φ e)).map φ.symm.toEmbedding := fun e => by
    ext b; simp [kids, Equiv.symm_apply_eq]
  simp only [swp, of_apply, dif, k, ← φ.sum_comp, card_map, map_nonempty, mem_map_equiv, Equiv.symm_symm, φ.apply_eq_iff_eq]
/-- A compression of one cell w, which may depend on the other cells. -/
theorem swp_site {ι V : Type} [Fintype ι] [DecidableEq ι] [Fintype V] (w : ι) (p : (ι → V) → V → Option V)
    (h : ∀ g x, p (Function.update g w x) = p g) (g' g : ι → V) :
    swp (fun g => (p g (g w)).map (Function.update g w)) g' g = if ∀ u, u ≠ w → g' u = g u then swp (p g) (g' w) (g w) else 0 := by
  let φ : (ι → V) ≃ ({u // u ≠ w} → V) × V := (Equiv.funSplitAt w V).trans (Equiv.prodComm _ _)
  have e : ∀ g x, φ.symm ((φ g).1, x) = Function.update g w x := fun g x => by
    funext u; by_cases c : u = w <;> simp [φ, c, Equiv.funSplitAt, Equiv.piSplitAt]
  have := swp_along φ (fun x => (p (φ.symm x) x.2).map (x.1, ·)) g' g
  simp only [Option.map_map, Function.comp_def, e, h] at this
  refine this.trans ((congrFun₂ (swp_bk fun r x => p (φ.symm (r, x)) x) _ _).trans ?_)
  simp only [bk, of_apply, e, h]
  exact if_congr (by simp [φ, funext_iff, Equiv.funSplitAt, Equiv.piSplitAt]) rfl rfl
end SpongeIndiff
