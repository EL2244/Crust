import QuantumEngine.ClassicalNameQueries
/-! The logged-run lemma: repeats. -/
open scoped InnerProductSpace
open LinearMap hiding range mem_range
open Finset hiding dens
open QuantumRewinding
noncomputable section
namespace QueryEngine

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

open Classical
variable {W X Y Pt Val : Type} [Fintype W] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Nonempty Y]
  [Fintype Pt] [DecidableEq Pt] [Fintype Val] [DecidableEq Val] [Nonempty Val]
/-- A repeat among the cells in G; the cell x meets a cell in G. -/
def Rp (G : X → Prop) (D : DB X Y) : Prop := ∃ x x', x ≠ x' ∧ G x ∧ G x' ∧ D x ≠ none ∧ D x = D x'
def Meets (G : X → Prop) (x : X) (D : DB X Y) : Prop := D x ≠ none ∧ ∃ x' ≠ x, G x' ∧ D x' = D x
section db
variable {G : X → Prop} {x : X} {D : DB X Y}
theorem Rp.mono {G' : X → Prop} (h : Rp G D) (k : ∀ x, G x → G' x) : Rp G' D :=
  let ⟨a, a', n, g, g', r⟩ := h; ⟨a, a', n, k _ g, k _ g', r⟩
theorem Rp.off (n : ¬ G x) (v : Option Y) : Rp G (Function.update D x v) ↔ Rp G D :=
  exists₂_congr fun a a' => and_congr_right fun _ => and_congr_right fun g => and_congr_right fun g' => by
    rw [Function.update_of_ne fun e : a = x => n (e ▸ g), Function.update_of_ne fun e : a' = x => n (e ▸ g')]
theorem Rp.of_none (h : Rp G (Function.update D x none)) : Rp G D := by
  obtain ⟨a, a', n, g, g', r, r'⟩ := h
  refine ⟨a, a', n, g, g', ?_⟩
  by_cases k : a = x <;> by_cases k' : a' = x <;> simp_all
theorem Rp.meets (h : Rp G D) (n : ¬ Rp G (Function.update D x none)) : Meets (fun _ => True) x D := by
  obtain ⟨a, a', ne, g, g', r, r'⟩ := h
  by_cases k : a = x
  · subst k; exact ⟨r, a', ne.symm, trivial, r'.symm⟩
  by_cases k' : a' = x
  · subst k'; exact ⟨r' ▸ r, a, ne, trivial, r'⟩
  exact absurd ⟨a, a', ne, g, g', by simpa [k, k'] using And.intro r r'⟩ n
theorem Meets.rp {G' : X → Prop} (h : Meets G x D) (g : G' x) (k : ∀ x, G x → G' x) : Rp G' D :=
  let ⟨r, a, n, g', e⟩ := h; ⟨x, a, n.symm, g, k _ g', r, e.symm⟩
theorem meets_few (D : DB X Y) (x : X) : (univ.filter fun y => Meets (fun _ => True) x (Function.update D x (some y))).card
    ≤ nfill (Function.update D x none) := by
  refine le_trans (Finset.card_le_card_of_injOn some (fun y h => ?_) (Option.some_injective _).injOn)
    (Finset.card_image_le (f := Function.update D x none))
  obtain ⟨-, a, n, -, e⟩ := (mem_filter.1 (mem_coe.1 h)).2
  rw [Function.update_of_ne n, Function.update_self] at e
  exact mem_coe.2 (mem_image.2 ⟨a, by simp [n, e], by simp [n, e]⟩)
end db
theorem pj_two {B : Type} [Fintype B] {p q r : B → Prop} (h : ∀ b, p b → r b ∧ ¬ q b) (k : ∀ b, q b → r b) (x : Reg B ℂ) :
    ‖pj p x‖ ^ 2 + ‖pj q x‖ ^ 2 ≤ ‖pj r x‖ ^ 2 := by
  simp only [pj_norm, ← sum_add_distrib]
  refine sum_le_sum fun b _ => ?_
  have := h b; have := k b; have := sq_nonneg ‖x b‖
  split_ifs <;> first | linarith | tauto
theorem pj_pass {B : Type} [Fintype B] {p : B → Prop} {U : Reg B ℂ →ₗ[ℂ] Reg B ℂ} (u : Uni U) (c : Commute (pj p) U)
    (x : Reg B ℂ) : ‖pj p (U x)‖ = ‖pj p x‖ :=
  (congrArg _ (LinearMap.congr_fun c.eq x)).trans ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (u.norm _))
namespace Two.Cl
variable {𝒯 : Two W X Y Pt Val} (c : 𝒯.Cl)
theorem st_norm (t : ℕ) : ‖c.st t‖ ^ 2 = 1 := ((c.CL_uni t).norm _).trans (𝒯.rep_ind t).1
def Fl (𝒯 : Two W X Y Pt Val) (t : ℕ) (b : B2 W X Y Pt Val) : Prop := nfill (Function.update b.1.2 (𝒯.nad t b.1.1) none) ≤ t
theorem Fl_set (t : ℕ) (b : B2 W X Y Pt Val) (v : Option Y) : Fl 𝒯 t ((at' (𝒯.nad t)).set b v) ↔ Fl 𝒯 t b := by simp [Fl, at']
theorem fill_step {t : ℕ} (h : pj (fun b => nfill b.1.2 ≤ t) (c.st t) = c.st t) :
    pj (Fl 𝒯 t) (𝒯.O t (c.st t)) = 𝒯.O t (c.st t) ∧
    pj (Fl 𝒯 t) (𝒯.N t (c.K t (𝒯.O t (c.st t)))) = 𝒯.N t (c.K t (𝒯.O t (c.st t))) ∧
    pj (fun b => nfill b.1.2 ≤ t + 1) (c.st (t + 1)) = c.st (t + 1) := by
  have k : ∀ x, pj (Fl 𝒯 t) (c.K t x) = c.K t (pj (Fl 𝒯 t) x) := pj_csw (fun _ _ => Iff.rfl) fun b v _ => Fl_set t b v
  have a : pj (Fl 𝒯 t) (𝒯.O t (c.st t)) = 𝒯.O t (c.st t) := by
    rw [← h, Two.O, ← pjD fun D _ => nfill D ≤ t, ← Module.End.mul_apply (pj _),
      pj_mul_of' (q := Fl 𝒯 t) fun b h => (nfill_le _ _).1.trans h]
  have b : pj (Fl 𝒯 t) (𝒯.N t (c.K t (𝒯.O t (c.st t)))) = 𝒯.N t (c.K t (𝒯.O t (c.st t))) :=
    (LinearMap.congr_fun (𝒯.pj_N t fun a D _ => nfill (Function.update D a none) ≤ t).eq _).trans
      (congrArg (𝒯.N t) ((k _).trans (congrArg _ a)))
  refine ⟨a, b, ?_⟩
  rw [st_succ, Two.V, pjD fun D _ => nfill D ≤ t + 1]
  refine congrArg _ (pj_fix_iff.2 fun x hx => (nfill_le _ _).2.trans (Nat.succ_le_succ ((pj_fix_iff (p := Fl 𝒯 t)).1 ?_ x hx)))
  split_ifs
  exacts [b, (k _).trans (congrArg _ b)]
theorem fill (t : ℕ) : pj (fun b => nfill b.1.2 ≤ t) (c.st t) = c.st t := by
  induction t with
  | zero => rw [st, CL_zero]; exact (𝒯.rep_ind 0).2.1
  | succ t ih => exact (c.fill_step ih).2.2
variable {x y : ℝ} (hx : (((range 𝒯.q).filter fun t => ¬ c.cl t).card : ℝ) ≤ x) (hy : (((range 𝒯.q).filter c.cl).card : ℝ) ≤ y)
include hx hy
set_option maxHeartbeats 800000 in
theorem rep {t : ℕ} (ht : t ≤ 𝒯.q) :
    ‖pj (fun b => Rep b.1.2) (c.st t)‖ ^ 2 ≤ 18 * (2 * x + √y) ^ 2 * 𝒯.q / Fintype.card Y := by
  have z : ∀ G : W → X → Prop, pj (fun b => Rp (G b.1.1) b.1.2) (c.st 0) = 0 := fun G => by
    rw [← c.fill 0, ← Module.End.mul_apply, pj_mul, pj_false fun b ⟨⟨a, _, _, _, _, r, _⟩, k⟩ =>
      absurd (card_pos.2 ⟨a, mem_filter.2 ⟨mem_univ _, r⟩⟩) (not_lt.2 k)]; rfl
  set S : ℕ → (Finset X → X → Prop) → B2 W X Y Pt Val → Prop := fun t G b => 𝒯.nad t b.1.1 ∉ c.lg t b.1.1 ∧
    Meets (G (c.lg t b.1.1)) (𝒯.nad t b.1.1) b.1.2 ∧ ¬ Rp (fun _ => True) (Function.update b.1.2 (𝒯.nad t b.1.1) none) with hS
  have hU : ∀ t (b : B2 W X Y Pt Val) v, 𝒯.nad t ((at' (𝒯.nad t)).set b v).1.1 ∉ c.lg t ((at' (𝒯.nad t)).set b v).1.1
    ↔ 𝒯.nad t b.1.1 ∉ c.lg t b.1.1 := fun _ _ _ => Iff.rfl
  have m0 : ∀ t (b : B2 W X Y Pt Val), ¬ Meets (fun _ => True) (𝒯.nad t b.1.1) ((at' (𝒯.nad t)).set b none).1.2 :=
    fun t b h => h.1 (Function.update_self _ _ _)
  have m1 : ∀ t < 𝒯.q, ∀ b, Fl 𝒯 t b → ((univ.filter fun y => Meets (fun _ => True) (𝒯.nad t b.1.1)
      ((at' (𝒯.nad t)).set b (some y)).1.2).card : ℝ) ≤ 𝒯.q := fun t ht b f =>
    Nat.cast_le.2 (((meets_few _ _).trans f).trans ht.le)
  have n1 : ∀ t, ‖𝒯.O t (c.st t)‖ ^ 2 = 1 := fun t => by rw [(𝒯.O_uni t).norm, st_norm]
  have ks := fun t ht (G : Finset X → X → Prop) χ a b => kstep (M := fun b => Meets (fun _ => True) (𝒯.nad t b.1.1) b.1.2)
    (U := fun b : B2 W X Y Pt Val => 𝒯.nad t b.1.1 ∉ c.lg t b.1.1) (hU t)
    (Fl_set t) (m0 t) (m1 t ht) (x := χ) a b (p := fun b => Rp (G (c.lg t b.1.1)) b.1.2) (fun b h => h.of_none) fun b => Rp.meets
  have kp : ∀ t (G : W → X → Prop) χ, (∀ w, 𝒯.nad t w ∉ c.lg t w → ¬ G w (𝒯.nad t w)) →
      ‖pj (fun b => Rp (G b.1.1) b.1.2) (c.K t χ)‖ ^ 2 = ‖pj (fun b => Rp (G b.1.1) b.1.2) χ‖ ^ 2 := fun t G χ h => by
    rw [← (c.K_uni t).norm (pj _ χ)]
    exact congrArg (‖·‖ ^ 2) (pj_csw (hU t) (fun b v u => Rp.off (h _ u) v) χ)
  have eO := fun t (G : Finset X → X → Prop) => pj_pass (𝒯.O_uni t) (c.pO t fun l D _ => Rp (G l) D) (c.st t)
  have eV := fun t (G : Finset X → X → Prop) => pj_pass (𝒯.V_uni t) (c.pV t fun l D _ => Rp (G l) D)
  have eN := fun t (G : X → Finset X → X → Prop) => pj_pass (𝒯.N_uni t) (c.pN t fun a l D _ => Rp (G a l) D)
  have k := hyb_arith 𝒯.q c.cl (fun t => ‖pj (fun b => Rp (fun _ => True) b.1.2) (c.st t)‖)
    (fun t => ‖pj (fun b => Rp (· ∈ c.lg t b.1.1) b.1.2) (c.st t)‖ ^ 2) (fun t => ‖pj (fun b => Rp (· ∉ c.lg t b.1.1) b.1.2) (c.st t)‖)
    (fun t => ‖pj (S t fun l a => a ∈ l) (c.K t (𝒯.O t (c.st t)))‖) (fun t => ‖pj (S t fun l a => a ∉ l) (𝒯.O t (c.st t))‖)
    (Real.sqrt_nonneg (2 * 𝒯.q / Fintype.card Y)) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    ⟨by rw [z fun _ _ => True, norm_zero], sq_nonneg _, by rw [z fun w a => a ∉ c.lg 0 w, norm_zero]⟩
    (fun t => (pj_proj _).le_of (pj_proj _) (pj_mul_of' fun b h => h.mono fun _ _ => trivial) _) hx hy
    (fun t ht k => ?_) (fun t ht k => ?_) t ht
  · rw [pj_congr (q := fun b : B2 W X Y Pt Val => Rp (fun _ => True) b.1.2) fun b => by simp [Rep, Rp]]
    refine (pow_le_pow_left₀ (norm_nonneg _) k 2).trans_eq ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
  all_goals
    beta_reduce
    obtain ⟨f1, f2, -⟩ := c.fill_step (c.fill t)
    rw [st_succ, eV _ fun _ _ => True, eV _ fun l a => a ∈ l, eV _ fun l a => a ∉ l, ← eO t fun _ _ => True,
      ← eO t fun l a => a ∈ l, ← eO t fun l a => a ∉ l]
    have n1 := n1 t
    generalize 𝒯.O t (c.st t) = χ at f1 f2 n1 ⊢
  · simp only [lg_succ, if_pos k, Module.End.one_apply]
    rw [eN t fun _ _ _ => True, eN t fun a l b => b ∈ insert a l, eN t fun a l b => b ∉ insert a l,
      ← kp t (fun w a => a ∈ c.lg t w) χ fun _ h => h,
      kp t (fun w a => a ∉ insert (𝒯.nad t w) (c.lg t w)) χ fun _ _ h => h (mem_insert_self _ _)]
    refine ⟨(ks t ht (fun _ _ => True) χ f1 n1).1.trans ?_, pj_two (fun b h => ⟨h.mono fun _ => mem_insert_of_mem,
      fun s => s.2.2 (((Rp.off (G := (· ∈ c.lg t b.1.1)) s.1 none).2 h).mono fun _ _ => trivial)⟩)
      (fun b s => s.2.1.rp (mem_insert_self _ _) fun _ => mem_insert_of_mem) _,
      pj_two (fun b h => ⟨h.mono fun _ n m => n (mem_insert_of_mem m), fun s => s.2.2 (((Rp.off
        (G := (· ∉ insert (𝒯.nad t b.1.1) (c.lg t b.1.1))) (fun h => h (mem_insert_self _ _)) none).2 h).mono
        fun _ _ => trivial)⟩) (fun b s => s.2.1.rp s.1 fun _ h => h) _⟩
    have s := (abs_le.1 (small (M := fun b => Meets (fun _ => True) (𝒯.nad t b.1.1) b.1.2)
      (U := fun b : B2 W X Y Pt Val => 𝒯.nad t b.1.1 ∉ c.lg t b.1.1) (hU t) (Fl_set t) (m0 t)
      (m1 t ht) f1 n1 (S := S t fun l a => a ∈ l) fun b h => h.2.1.imp_right fun ⟨a, n, _, e⟩ => ⟨a, n, trivial, e⟩)).1
    refine add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_trans (pow_le_pow_left_iff_le (by positivity)
      ((pj_le_or (q := S t fun l a => a ∈ l) (r := S t fun l a => a ∉ l) (fun b h => ?_) χ).trans
        (pow_add_pow_le (norm_nonneg _) (norm_nonneg _) two_ne_zero))) (add_le_add (by rw [K]; linarith) le_rfl))
      (by positivity))) le_rfl
    obtain ⟨r, a, n, -, e⟩ := h.1.meets h.2.2
    exact (Classical.em (a ∈ c.lg t b.1.1)).imp (fun m => ⟨h.2.1, ⟨r, a, n, m, e⟩, h.2.2⟩) fun m => ⟨h.2.1, ⟨r, a, n, m, e⟩, h.2.2⟩
  · simp only [lg_succ, if_neg k]
    have n2 : ‖𝒯.N t (c.K t χ)‖ ^ 2 = 1 := by rw [(𝒯.N_uni t).norm, (c.K_uni t).norm, n1]
    have g := fun G => ((ks t ht G _ f2 n2).2.trans (add_le_add ((eN t (fun _ => G) _).trans_le (ks t ht G χ f1 n1).2)
      le_rfl)).trans_eq ((add_assoc _ _ _).trans (congrArg _ (two_mul _).symm))
    refine ⟨g fun _ _ => True, le_of_eq ?_, g fun l a => a ∉ l⟩
    rw [kp t (fun w a => a ∈ c.lg t w) _ fun _ h => h, eN t fun _ l b => b ∈ l, kp t (fun w a => a ∈ c.lg t w) _ fun _ h => h]
theorem cons {Pl : Type} [LinearOrder X] (pl : X → Pl) (log : W → DB X Y) (tr : 𝒯.True' log)
    (sub : ∀ H g w, 𝒯.real H g w ≠ 0 → ∀ a, log w a ≠ none → a ∈ c.lg 𝒯.q w) :
    ‖pj (fun b => ¬ Cons pl (log b.1.1) b.1.2) (c.st 𝒯.q)‖ ^ 2 ≤ 18 * (2 * x + √y) ^ 2 * 𝒯.q / Fintype.card Y := by
  refine le_trans ?_ (c.rep hx hy le_rfl)
  rw [pj_supp (q := fun b => ¬ Cons pl (log b.1.1) b.1.2 ∧ c.st 𝒯.q b ≠ 0) fun b hb => (and_iff_left hb).symm]
  refine (pj_proj _).le_of (pj_proj _) (pj_mul_of' fun b h => ?_) _
  obtain ⟨H, n, l⟩ := c.st_log h.2
  by_contra r
  refine h.1 fun x y e => ?_
  have e' : b.1.2 x = some y := by rw [l x (sub H _ _ n x (by simp [e])), tr H _ _ n x y e]
  rw [lk, ← Finset.min_singleton]
  congr 1
  ext x'
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  refine ⟨fun a => ?_, fun a => by rw [a]; exact ⟨rfl, e'⟩⟩
  by_contra ne
  exact r ⟨x', x, ne, by simp [a.2], a.2.trans e'.symm⟩
end Two.Cl

end QueryEngine
