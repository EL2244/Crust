import IncrementalProofs.CountingCores
/-! t-wise independent families; the second shear bound. -/
open Classical
set_option linter.unusedSectionVars false
namespace IncrementalProofs
open Law
variable {H X Y : Type} [Fintype H] [Fintype Y] [Nonempty Y]

/-- t-wise independent, uniform on Y -/
def TW (μ : Law H) (h : H → X → Y) (t : ℕ) : Prop :=
  ∀ s : Finset X, s.card ≤ t → ∀ f : X → Y,
    μ.pr (fun η => ∀ x ∈ s, h η x = f x) = 1 / (Fintype.card Y : ℝ) ^ s.card

theorem TW.mono {μ : Law H} {h : H → X → Y} {t t' : ℕ} (ht : t' ≤ t) (hw : TW μ h t) : TW μ h t' :=
  fun s hs => hw s (hs.trans ht)

theorem Law.pr_part {G : Type} [Fintype G] (μ : Law H) (r : H → G) (p : H → Prop) :
    μ.pr p = ∑ g, μ.pr (fun η => r η = g ∧ p η) := by
  simp only [pr]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [Finset.sum_eq_single (r η)] <;> simp +contextual [eq_comm]

theorem Law.pr_false (μ : Law H) {p : H → Prop} (h : ∀ η, ¬ p η) : μ.pr p = 0 := by
  simp [pr, h]

def DepOn {Z : Type} (s : Finset X) (φ : (X → Y) → Z) : Prop :=
  ∀ f f', (∀ x ∈ s, f x = f' x) → φ f = φ f'

/-- a fresh point is uniform given what was read on s -/
theorem TW.fresh {μ : Law H} {h : H → X → Y} {t : ℕ} (hw : TW μ h t) {s : Finset X} {a : X}
    (ha : a ∉ s) (hs : s.card + 1 ≤ t) {p : (X → Y) → Prop} {φ : (X → Y) → Y}
    (hp : DepOn s p) (hφ : DepOn s φ) :
    μ.pr (fun η => p (h η) ∧ h η a = φ (h η)) = μ.pr (fun η => p (h η)) / Fintype.card Y := by
  rw [μ.pr_part (fun η (x : s) => h η x), μ.pr_part (fun η (x : s) => h η x) (fun η => p (h η)),
    Finset.sum_div]
  refine Finset.sum_congr rfl fun g _ => ?_
  let f : X → Y := fun x => if hx : x ∈ s then g ⟨x, hx⟩ else Classical.arbitrary Y
  have hf : ∀ η, ((fun x : s => h η x) = g) ↔ ∀ x ∈ s, h η x = f x := fun η =>
    ⟨fun e x hx => by simp [f, hx, ← e], fun e => funext fun x => by simpa [f, x.2] using e x x.2⟩
  simp only [hf]
  by_cases hpf : p f
  · have e1 := hw s (by omega) f
    have e2 := hw (insert a s) (by rw [Finset.card_insert_of_notMem ha]; exact hs)
      (Function.update f a (φ f))
    rw [Finset.card_insert_of_notMem ha, pow_succ, ← div_div, ← e1] at e2
    have up : ∀ x ∈ s, Function.update f a (φ f) x = f x := fun x hx =>
      Function.update_of_ne (fun e : x = a => ha (e ▸ hx)) _ _
    rw [μ.pr_congr (q := fun η => ∀ x ∈ insert a s, h η x = Function.update f a (φ f) x), e2]
    · congr 1
      exact μ.pr_congr fun η => ⟨fun e => ⟨e, hp _ _ e ▸ hpf⟩, fun e => e.1⟩
    · intro η
      simp only [Finset.forall_mem_insert, Function.update_self]
      constructor
      · rintro ⟨e, -, e'⟩
        exact ⟨e'.trans (hφ _ _ e), fun x hx => (e x hx).trans (up x hx).symm⟩
      · rintro ⟨e', e⟩
        have e : ∀ x ∈ s, h η x = f x := fun x hx => (e x hx).trans (up x hx)
        exact ⟨e, hp _ _ e ▸ hpf, e'.trans (hφ _ _ e).symm⟩
  · rw [μ.pr_false, μ.pr_false, zero_div]
    · exact fun η e => hpf (hp _ _ e.1 ▸ e.2)
    · exact fun η e => hpf (hp _ _ e.1 ▸ e.2.1)

theorem TW.all_mem {μ : Law H} {h : H → X → Y} {t : ℕ} (hw : TW μ h t) (A : X → Finset Y)
    (s : Finset X) (hs : s.card ≤ t) :
    μ.pr (fun η => ∀ x ∈ s, h η x ∈ A x) = ∏ x ∈ s, ((A x).card / Fintype.card Y : ℝ) := by
  induction s using Finset.induction_on with
  | empty => simp [pr, μ.one]
  | insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha] at hs
    rw [Finset.prod_insert ha, ← ih (by omega), μ.pr_part (fun η => h η a)]
    have : ∀ c, μ.pr (fun η => h η a = c ∧ ∀ x ∈ insert a s, h η x ∈ A x) =
        if c ∈ A a then μ.pr (fun η => ∀ x ∈ s, h η x ∈ A x) / Fintype.card Y else 0 := by
      intro c
      split_ifs with hc
      · rw [← hw.fresh ha hs (p := fun f => ∀ x ∈ s, f x ∈ A x) (φ := fun _ => c)
          (fun f f' e => propext (forall₂_congr fun x hx => by rw [e x hx])) (fun _ _ _ => rfl)]
        refine μ.pr_congr fun η => ?_
        simp only [Finset.forall_mem_insert]
        exact ⟨fun e => ⟨e.2.2, e.1⟩, fun e => ⟨e.2, e.2 ▸ hc, e.1⟩⟩
      · exact μ.pr_false fun η e => hc (e.1 ▸ e.2 a (by simp))
    simp only [this, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    ring

/-- elementary symmetric sums S_i -/
def esym (p : X → ℝ) : List X → ℕ → ℝ
  | _, 0 => 1
  | [], _+1 => 0
  | a :: l, i+1 => esym p l (i+1) + p a * esym p l i
def alt (p : X → ℝ) (l : List X) (n : ℕ) : ℝ := ∑ i ∈ Finset.range (n+1), (-1) ^ i * esym p l i

theorem alt_cons (p : X → ℝ) (a : X) (l : List X) (n : ℕ) :
    alt p (a :: l) (n+1) = alt p l (n+1) - p a * alt p l n := by
  unfold alt
  rw [Finset.sum_range_succ' _ (n+1), Finset.sum_range_succ' _ (n+1), Finset.mul_sum]
  simp only [esym]
  rw [add_sub_right_comm, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Bonferroni, both directions -/
theorem bonf {p : X → ℝ} (h0 : ∀ x, 0 ≤ p x) (h1 : ∀ x, p x ≤ 1) : ∀ (l : List X) (n : ℕ),
    0 ≤ (-1) ^ n * (alt p l n - (l.map fun x => 1 - p x).prod)
  | [], n => by simp [alt, Finset.sum_range_succ', esym]
  | a :: l, 0 => by
      have := bonf h0 h1 l 0
      have nn : 0 ≤ (l.map fun x => 1 - p x).prod :=
        List.prod_nonneg (by simp only [List.mem_map]; rintro _ ⟨x, -, rfl⟩; linarith [h1 x])
      simp [alt, esym] at this ⊢
      nlinarith [h0 a]
  | a :: l, n+1 => by
      have e1 := bonf h0 h1 l (n+1)
      have e2 := mul_nonneg (h0 a) (bonf h0 h1 l n)
      rw [alt_cons, List.map_cons, List.prod_cons]
      rw [pow_succ] at e1 ⊢
      nlinarith

theorem esym_le {p : X → ℝ} (h0 : ∀ x, 0 ≤ p x) : ∀ (l : List X) (i : ℕ),
    esym p l i ≤ (l.map p).sum ^ i / i.factorial
  | _, 0 => by simp [esym]
  | [], i+1 => by simp [esym]
  | a :: l, i+1 => by
      have nn : 0 ≤ (l.map p).sum :=
        List.sum_nonneg (by simp only [List.mem_map]; rintro _ ⟨x, -, rfl⟩; exact h0 x)
      have e1 := esym_le h0 l (i+1)
      have e2 := mul_le_mul_of_nonneg_left (esym_le h0 l i) (h0 a)
      rw [esym, List.map_cons, List.sum_cons]
      generalize (l.map p).sum = σ at *
      have b : ∀ j : ℕ, σ ^ (j+1) + (j+1) * p a * σ ^ j ≤ (p a + σ) ^ (j+1) := by
        intro j
        induction j with
        | zero => simp [add_comm]
        | succ j ih =>
          have := mul_le_mul_of_nonneg_right ih (add_nonneg (h0 a) nn)
          have q : 0 ≤ (j+1) * p a * σ ^ j * p a := by have := h0 a; positivity
          rw [pow_succ (p a + σ) (j+1)]; push_cast
          calc _ ≤ σ ^ (j+1+1) + (j+1+1) * p a * σ ^ (j+1) + (j+1) * p a * σ ^ j * p a := by linarith
            _ = _ := by ring
            _ ≤ _ := this
      refine (add_le_add e1 e2).trans (le_trans (le_of_eq ?_)
        (div_le_div_of_nonneg_right (b i) (by positivity)))
      rw [Nat.factorial_succ]; push_cast; field_simp

/-- the Bonferroni sums of order ≤ t are those of independent hits -/
theorem TW.esym_mean {μ : Law H} {h : H → X → Y} {t : ℕ} (hw : TW μ h t) (A : X → Finset Y) :
    ∀ (l : List X) (_ : l.Nodup) (i : ℕ) (T : Finset X) (_ : ∀ x ∈ l, x ∉ T) (_ : T.card + i ≤ t),
    ∑ η, μ.w η * ((∏ x ∈ T, if h η x ∈ A x then 1 else 0) *
        esym (fun x => if h η x ∈ A x then 1 else 0) l i)
      = (∏ x ∈ T, ((A x).card / Fintype.card Y : ℝ)) *
        esym (fun x => ((A x).card / Fintype.card Y : ℝ)) l i
  | _, _, 0, T, _, ht => by
      simp only [esym, mul_one]
      rw [← hw.all_mem A T ht, pr]
      exact Finset.sum_congr rfl fun η _ => by simp [Finset.prod_ite_zero]
  | [], _, _+1, _, _, _ => by simp [esym]
  | a :: l, hl, i+1, T, hT, ht => by
      have ha : a ∉ T := hT a (by simp)
      have hl' := List.nodup_cons.1 hl
      have e1 := hw.esym_mean A l hl'.2 (i+1) T (fun x hx => hT x (by simp [hx])) ht
      have e2 := hw.esym_mean A l hl'.2 i (insert a T) (fun x hx => by
        simp only [Finset.mem_insert, not_or]
        exact ⟨fun e => hl'.1 (e ▸ hx), hT x (by simp [hx])⟩)
        (by rw [Finset.card_insert_of_notMem ha]; omega)
      simp only [Finset.prod_insert ha] at e2
      simp only [esym, mul_add, Finset.sum_add_distrib, e1]
      congr 1
      rw [← mul_assoc, mul_comm (∏ x ∈ T, _), ← e2]
      exact Finset.sum_congr rfl fun η _ => by ring

theorem exp_half_pow {k : ℕ} (hk : 2 ≤ k) :
    Real.exp (-k) + (k:ℝ) ^ (4*k) / (4*k).factorial ≤ (1/2) ^ k := by
  have e1 : Real.exp (-k) ≤ (0.37:ℝ) ^ k := by
    rw [show (-k:ℝ) = k * (-1) by ring, Real.exp_nat_mul]
    gcongr; linarith [Real.exp_neg_one_lt_d9]
  have e2 : (k:ℝ) ^ (4*k) / (4*k).factorial ≤ (0.22:ℝ) ^ k := by
    have := Real.pow_div_factorial_le_exp ((4*k : ℕ) : ℝ) (by positivity) (4*k)
    rw [← mul_one ((4*k : ℕ) : ℝ), Real.exp_nat_mul, mul_one] at this
    push_cast at this
    have h3 : Real.exp 1 ^ (4*k) ≤ (0.22:ℝ) ^ k * 4 ^ (4*k) := by
      rw [pow_mul, pow_mul, ← mul_pow]
      gcongr
      calc _ ≤ (2.72:ℝ) ^ 4 := by gcongr; linarith [Real.exp_one_lt_d9]
        _ ≤ _ := by norm_num
    rw [mul_pow, mul_div_assoc] at this
    have h4 := this.trans h3
    rw [mul_comm] at h4
    exact le_of_mul_le_mul_right h4 (by positivity)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have a1 : (0.37:ℝ) ^ j ≤ (1/2) ^ j := by gcongr; norm_num
  have a2 : (0.22:ℝ) ^ j ≤ (1/2) ^ j := by gcongr; norm_num
  have a3 : (0:ℝ) ≤ (1/2) ^ j := by positivity
  rw [pow_add] at e1 e2 ⊢
  nlinarith

/-- the second shear bound: Y = B^lam (L = |Y|), X = B^a', h 4k-wise independent -/
theorem second_shear_bound [Fintype X] {μ : Law H} {h : H → X → Y} {k : ℕ} (hk : 2 ≤ k) (hw : TW μ h (4*k))
    (E : Finset (Y × X)) (hE : k * Fintype.card Y ≤ E.card) :
    μ.pr (fun η => ∀ y, (h η y, y) ∉ E) ≤ (1/2) ^ k := by
  obtain ⟨E', hE', hc⟩ := Finset.exists_subset_card_eq hE
  have hY : (0:ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  let A : X → Finset Y := fun y => Finset.univ.filter fun d => (d, y) ∈ E'
  let p : X → ℝ := fun x => (A x).card / Fintype.card Y
  let l := (Finset.univ : Finset X).toList
  have p0 : ∀ x, 0 ≤ p x := fun x => by positivity
  have p1 : ∀ x, p x ≤ 1 := fun x =>
    div_le_one_of_le₀ (by exact_mod_cast Finset.card_le_univ _) hY.le
  have ps : ∑ x, p x = k := by
    rw [← Finset.sum_div, div_eq_iff hY.ne']
    norm_cast; rw [← hc]
    simp only [A, Finset.card_filter]
    rw [← Fintype.sum_prod_type_right (fun z : Y × X => if z ∈ E' then 1 else 0)]
    simp
  obtain ⟨n, hn⟩ : ∃ n, 4 * k = n + 1 := ⟨4 * k - 1, by omega⟩
  have s1 : μ.pr (fun η => ∀ y, (h η y, y) ∉ E) ≤ alt p l (4*k) := by
    calc _ ≤ ∑ η, μ.w η * alt (fun x => if h η x ∈ A x then 1 else 0) l (4*k) :=
          Finset.sum_le_sum fun η _ => ?_
      _ = _ := ?_
    · have := bonf (p := fun x => if h η x ∈ A x then (1:ℝ) else 0)
        (fun x => by split_ifs <;> norm_num) (fun x => by split_ifs <;> norm_num) l (4*k)
      rw [Even.neg_one_pow ⟨2*k, by ring⟩, one_mul, sub_nonneg, Finset.prod_map_toList] at this
      refine le_trans ?_ (mul_le_mul_of_nonneg_left this (μ.nn η))
      split_ifs with e
      · rw [Finset.prod_eq_one, mul_one]
        intro x _
        rw [if_neg, sub_zero]
        exact fun e' => e x (hE' (Finset.mem_filter.1 e').2)
      · exact mul_nonneg (μ.nn η) (Finset.prod_nonneg fun x _ => by split_ifs <;> norm_num)
    · simp only [alt, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i hi => ?_
      have := hw.esym_mean A l (Finset.nodup_toList _) i ∅ (by simp)
        (by simpa [Nat.lt_succ_iff] using hi)
      simp only [Finset.prod_empty, one_mul] at this
      rw [← this, Finset.mul_sum]
      exact Finset.sum_congr rfl fun η _ => by ring
  have s2 : alt p l n ≤ Real.exp (-k) := by
    have := bonf p0 p1 l n
    rw [Odd.neg_one_pow ⟨2*k-1, by omega⟩, Finset.prod_map_toList] at this
    have h2 : ∏ x, (1 - p x) ≤ Real.exp (-k) := by
      rw [← ps, ← Finset.sum_neg_distrib, Real.exp_sum]
      exact Finset.prod_le_prod₀ (fun x _ => by linarith [p1 x])
        fun x _ => by linarith [Real.add_one_le_exp (-p x)]
    linarith
  have s3 := esym_le p0 l (4*k)
  rw [Finset.sum_map_toList, ps] at s3
  have s4 : alt p l (4*k) = alt p l n + esym p l (4*k) := by
    rw [alt, Finset.sum_range_succ, Even.neg_one_pow ⟨2*k, by ring⟩, one_mul, alt, hn]
  linarith [exp_half_pow hk]

#print axioms TW.fresh
#print axioms bonf
#print axioms second_shear_bound
end IncrementalProofs
