import CompressedOracle.Compress
import CompressedOracle.Runs
/-! Steps (1) and (2) of the proof of Theorem 13. -/
open Finset Classical Matrix
set_option linter.unusedSectionVars false
noncomputable section
namespace QueryPcd
variable {F Cu Y C Pt ι L T : Type} [AddCommGroup F] [Fintype F] [AddCommGroup Y] [Fintype Y] [Fintype C] [Fintype Cu] [Fintype ι]
  [Fintype T] {cl : Cu → ι} {π : Pic F Cu Y C Pt} {n : ℕ} {ε η η2 : ℝ} {M M' : Type} [Fintype M] [Fintype M']
/-- the state is real -/
def Pic.Real (π : Pic F Cu Y C Pt) (out : M → Finset ι) (χ : Ix C cl Y M → ℂ) : Prop :=
  ∀ x, (π.comp out *ᵥ χ) x ≠ 0 → ∀ i, x.2.1 i ≠ none
lemma Pic.Real.fil {out : M → Finset ι} {χ : Ix C cl Y M → ℂ} (h : π.Real out χ) (x) (n : χ x ≠ 0) : π.Fil out x := fun i hi => by
  rw [← π.comp_comp out χ] at n
  obtain ⟨y, a, b⟩ := mulVec_ne n
  rw [(ctl_ne a).2.2 i hi]; exact h y b i
lemma Pic.Real.lam {out : M → Finset ι} {χ : Ix C cl Y M → ℂ} (h : π.Real out χ) (J S x) (n : (π.lam out J S *ᵥ χ) x ≠ 0) :
    ∀ i ∈ π.K cl (out x.2.2) (J x.2.2) (S x.2.2) x.1, x.2.1 i ≠ none := fun i hi => by
  have : π.lam out J S *ᵥ χ = ctl (fun c m => π.rest cl (out m) (J m) (S m) c) *ᵥ (π.comp out *ᵥ χ) := by
    rw [(π.comp_split out J S χ).1, ctl_self]
  rw [this] at n
  obtain ⟨y, a, b⟩ := mulVec_ne n
  obtain ⟨-, p, hp, e⟩ := π.mem_K.1 hi
  rw [(ctl_ne a).2.2 i fun m => (π.mem_rest.1 m).2 p hp e]; exact h y b i
lemma sw_none {V : Type} [Fintype V] (u : Option V → ℂ) (h : ∀ v, u (some v) = 0) (o) :
    (sw V *ᵥ u) o = o.elim 0 fun _ => ((√(Fintype.card V))⁻¹ : ℝ) * u none := by
  cases o <;> simp [mulVec, dotProduct, Fintype.sum_option, h, sw, chi0]
lemma swS_erase {S : Finset ι} {i} (hi : i ∈ S) (v : DB cl Y → ℂ) : swS S *ᵥ v = swS {i} *ᵥ (swS (S.erase i) *ᵥ v) := by
  rw [mulVec_mulVec, swS_mul]; congr 2; ext j; simp only [mem_symmDiff, mem_singleton, mem_erase]; by_cases e : j = i <;> simp [e, hi]
/-- An empty cell that is conjugated is in uniform superposition. -/
lemma comp_empty (out : M → Finset ι) (ξ : ι) (v : Ix C cl Y M → ℂ)
    (h : ∀ x, v x ≠ 0 → ξ ∈ π.free cl (out x.2.2) x.1 ∧ x.2.1 ξ = none) (c m) :
    (ξ ∉ π.free cl (out m) c ∧ ∀ D, (π.comp out *ᵥ v) (c, D, m) = 0) ∨ (ξ ∈ π.free cl (out m) c ∧ ∀ D o,
      (π.comp out *ᵥ v) (c, Function.update D ξ o, m) = o.elim 0 fun _ => ((√(Fintype.card (Val cl Y ξ)))⁻¹ : ℝ) *
        (swS ((π.free cl (out m) c).erase ξ) *ᵥ fun D => v (c, D, m)) (Function.update D ξ none)) := by
  by_cases f : ξ ∈ π.free cl (out m) c
  · refine .inr ⟨f, fun D o => ?_⟩
    rw [Pic.comp, ctl_apply, swS_erase f, swS_one, sw_none]
    intro a
    by_contra n
    obtain ⟨y, p, q⟩ := mulVec_ne n
    have := swS_ne p ξ (notMem_erase _ _)
    rw [show y ξ = none from (h _ q).2] at this; simp at this
  · refine .inl ⟨f, fun D => ?_⟩
    by_contra n
    obtain ⟨y, p, q⟩ := mulVec_ne n
    have := ctl_ne p
    exact f (by have a := (h _ q).1; rwa [← this.1, ← this.2.1] at a)
lemma lam_good {a : ι} {out : M → Finset ι} {J S} {b k : ℕ} {v : Ix C cl Y M → ℂ} (hv : ∀ x, v x ≠ 0 → π.Good a out J S b k x) :
    ∀ x, (π.lam out J S *ᵥ v) x ≠ 0 → π.Good a out J S b k x := fun x n => by
  obtain ⟨y, a, b⟩ := mulVec_ne n
  have := ctl_ne a
  exact (hv y b).move this.1 this.2.1 this.2.2
lemma comm_lam {a : ι} {out : M → Finset ι} {J S} {b k : ℕ} {α : ℝ} (α0 : 0 ≤ α) (P : T → DB cl Y → Prop)
    (o : ∀ D i, i ≠ a → One (fun t o => P t (Function.update D i o)) α) {v : Ix C cl Y M → ℂ}
    (hv : ∀ x, v x ≠ 0 → π.Good a out J S b k x) :
    ∑ t, nn (cut (fun x => P t x.2.1) (π.lam out J S *ᵥ v) - π.lam out J S *ᵥ cut (fun x => P t x.2.1) v) ≤ (k * α) ^ 2 * nn v :=
  comm_ctl (fun c m => π.K cl (out m) (J m) (S m) c) (fun t x => P t x.2.1) α0 (π.Good a out J S b k)
    (fun x g => ⟨g.2.2, fun i hi => ⟨g.upd hi, o _ _ fun e => (g.ins hi).1 (by rw [e]; exact g.1)⟩⟩) v hv
namespace Ana
variable (A : Ana π cl L T n ε η η2) (log : M → L)
abbrev o : M → Finset ι := fun m => A.out (log m)
def Wm (x : ι × T) : F → Matrix M M ℂ := Pic.dg fun _ f => A.W x.1 x.2 f
def cW (x : ι × T) (v : Ix C cl Y M → ℂ) := π.cmp (A.Wm x) (A.o log) (A.o log) v
def Pb (x : ι × T) (m : M) (D : DB cl Y) : Prop := x.1 ∉ A.out (log m) ∧ D x.1 ≠ none ∧ A.tr x.1 D = x.2
def Psi (χ : Ix C cl Y M → ℂ) : ℝ := nf fun x => A.cW log x (cut (fun y => A.Pb log x y.2.2 y.2.1) χ)
lemma cW_le (x) (v : Ix C cl Y M → ℂ) : nn (A.cW log x v) ≤ nn v := by
  rw [cW, Pic.cmp, π.nn_comp, ← π.nn_comp (A.o log) v]; exact π.nn_dg _ _
lemma cW_sub (x) (u v : Ix C cl Y M → ℂ) : A.cW log x (u - v) = A.cW log x u - A.cW log x v := by simp only [cW, Pic.cmp, mulVec_sub]
lemma cW_empty (x) (v : Ix C cl Y M → ℂ) (h : ∀ y, v y ≠ 0 → x.1 ∈ π.free cl (A.out (log y.2.2)) y.1 ∧ y.2.1 x.1 = none) :
    nn (A.cW log x v) ≤ ε * nn v := by
  rw [cW, Pic.cmp, π.nn_comp, ← π.nn_comp (A.o log) v]
  refine π.fresh x.1 (A.J x.1 x.2) (A.Bad x.1 x.2) (A.Bad_inv _ _) (A.Bad_far _ _) (A.Bad_den _ _) _ ?_ fun c D m a b => ?_
  · rintro ⟨c, D, m⟩ z
    rcases comp_empty (A.o log) x.1 v h c m with k | k
    · exact absurd (k.2 D) z
    · refine ⟨fun e => z ?_, (π.mem_free.1 k.1).2⟩
      have := k.2 D none
      rwa [← (show D x.1 = none from e), Function.update_eq_self, (show D x.1 = none from e)] at this
  · rcases comp_empty (A.o log) x.1 v h c m with k | k
    · rw [k.2, k.2]
    · rw [k.2, k.2]; rfl
/-- what the swaps of one step add to Ψ -/
lemma theta (ε0 : 0 ≤ ε) (s : η ≤ 1 / 1000) {J S} {b k : ℕ} {χ : Ix C cl Y M → ℂ} (re : π.Real (A.o log) χ)
    (g : ∀ x, χ x ≠ 0 → π.Good A.app (A.o log) J S b k x) :
    nf (fun x => A.cW log x (cut (fun y => A.Pb log x y.2.2 y.2.1) χ - π.lam (A.o log) J S *ᵥ
      cut (fun y => A.Pb log x y.2.2 y.2.1) (π.lam (A.o log) J S *ᵥ χ))) ≤ (√k * √ε + k * (2.1 * √η) * √b) * nr χ := by
  let K : Ix C cl Y M → Finset ι := fun y => π.K cl (A.out (log y.2.2)) (J y.2.2) (S y.2.2) y.1
  let E : ι → Ix C cl Y M → Prop := fun ξ y => ξ ∉ A.out (log y.2.2) ∧ (y.2.1 ξ ≠ none ∨ ξ ∈ K y)
  let P : ι × T → Ix C cl Y M → Prop := fun x y => A.tr x.1 y.2.1 = x.2
  let Λ := π.lam (cl := cl) (A.o log) J S
  have Ko : ∀ {ξ y}, ξ ∈ K y → ξ ∉ A.out (log y.2.2) := fun h => (π.mem_free.1 (π.mem_K.1 h).1).1
  have EΛ : ∀ ξ, Λ *ᵥ cut (E ξ) χ = cut (E ξ) (Λ *ᵥ χ) := fun ξ => (cut_mulVec fun x y a _ => by
    obtain ⟨e1, e2, e3⟩ := ctl_ne a
    have eK : K y = K x := by simp only [K, e1, e2]
    simp only [E, eK, ← e2]
    by_cases c : ξ ∈ K x
    · simp [c]
    · rw [e3 ξ c]).symm
  have e : ∀ x, cut (fun y => A.Pb log x y.2.2 y.2.1) χ - Λ *ᵥ cut (fun y => A.Pb log x y.2.2 y.2.1) (Λ *ᵥ χ) =
      (cut (P x) (Λ *ᵥ (Λ *ᵥ cut (E x.1) χ)) - Λ *ᵥ cut (P x) (Λ *ᵥ cut (E x.1) χ)) -
        cut (fun y => x.1 ∈ K y ∧ y.2.1 x.1 = none ∧ P x y) χ := fun x => by
    rw [π.lam_lam, EΛ, cut_cut, cut_cut, cut_congr (E := fun y => P x y ∧ E x.1 y) (v := Λ *ᵥ χ)
      (E' := fun y => A.Pb log x y.2.2 y.2.1) fun y z => ⟨fun a => ⟨a.2.1, a.2.2.elim id (re.lam J S y z _), a.1⟩,
        fun a => ⟨a.2.2, a.1, .inl a.2.1⟩⟩, sub_right_comm]
    congr 1
    funext y
    simp only [cut, Pi.sub_apply, Pb, E, P]
    by_cases a : x.1 ∈ K y
    · have := Ko a
      by_cases y.2.1 x.1 = none <;> by_cases A.tr x.1 y.2.1 = x.2 <;> simp [*]
    · by_cases y.2.1 x.1 = none <;> by_cases A.tr x.1 y.2.1 = x.2 <;> simp [*]
  have b1 : ∀ ξ, ∑ t, nn (cut (P (ξ, t)) (Λ *ᵥ (Λ *ᵥ cut (E ξ) χ)) - Λ *ᵥ cut (P (ξ, t)) (Λ *ᵥ cut (E ξ) χ)) ≤
      (k * (2.1 * √η)) ^ 2 * nn (cut (E ξ) χ) := fun ξ => by
    have := comm_lam (α := 2.1 * √η) (by positivity) (fun t D => A.tr ξ D = t)
      (fun D i hi => one_fib (g := fun o => A.tr ξ (Function.update D i o)) (A.tr_thin ξ D i hi) s)
      (v := Λ *ᵥ cut (E ξ) χ) (lam_good fun y z => g y (cut_ne z).2)
    rw [π.nn_lam] at this
    exact this
  have b2 : ∑ ξ, nn (cut (E ξ) χ) ≤ b * nn χ := cut_sum' id (fun y => dom A.app y.2.1 ∪ K y) fun y z =>
    ⟨(g y z).2.1, fun ξ ⟨a, c⟩ => mem_union.2 (c.imp (fun c => mem_filter.2 ⟨mem_univ _, fun e => a (by
      rw [show ξ = A.app from e]; exact (g y z).1), c⟩) id), fun _ _ _ _ e => e⟩
  have b3 : ∑ x : ι × T, nn (cut (fun y => x.1 ∈ K y ∧ y.2.1 x.1 = none ∧ P x y) χ) ≤ k * nn χ :=
    cut_sum' Prod.fst K fun y z => ⟨(g y z).2.2, fun _ h => h.1, fun x x' h h' e => Prod.ext e (by
      rw [← show A.tr x.1 y.2.1 = x.2 from h.2.2, ← show A.tr x'.1 y.2.1 = x'.2 from h'.2.2, e])⟩
  have c1 : nf (fun x => A.cW log x (cut (P x) (Λ *ᵥ (Λ *ᵥ cut (E x.1) χ)) - Λ *ᵥ cut (P x) (Λ *ᵥ cut (E x.1) χ))) ≤
      k * (2.1 * √η) * √b * nr χ := by
    refine nf_le_of_sq (mul_nonneg (by positivity) (nr0 _)) ((sum_le_sum fun x _ => A.cW_le log x _).trans ?_)
    rw [Fintype.sum_prod_type]
    refine (sum_le_sum fun ξ _ => b1 ξ).trans ?_
    rw [← mul_sum, mul_pow _ (nr χ), mul_pow _ √b, nr_sq, Real.sq_sqrt (Nat.cast_nonneg _), mul_assoc]
    exact mul_le_mul_of_nonneg_left b2 (by positivity)
  have c2 : nf (fun x => A.cW log x (cut (fun y => x.1 ∈ K y ∧ y.2.1 x.1 = none ∧ P x y) χ)) ≤ √k * √ε * nr χ := by
    refine nf_le_of_sq (mul_nonneg (by positivity) (nr0 _)) ((sum_le_sum fun x _ => A.cW_empty log x _ fun y z =>
      ⟨(π.mem_K.1 (cut_ne z).1.1).1, (cut_ne z).1.2.1⟩).trans ?_)
    rw [← mul_sum, mul_pow, mul_pow, nr_sq, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt ε0, mul_comm (k:ℝ), mul_assoc]
    exact mul_le_mul_of_nonneg_left b3 ε0
  refine le_trans (le_of_eq ?_) ((nf_sub _ _).trans ((add_le_add c1 c2).trans_eq (by ring)))
  congr 1; funext x
  rw [← cW_sub, ← e]

/-- what holds of the compressed state after steps of total weight j -/
structure Inv (j : ℕ) (a b : ℝ) (χ : Ix C cl Y M → ℂ) : Prop where
  real : π.Real (A.o log) χ
  sup : ∀ x, χ x ≠ 0 → π.uses j x.1 ∧ #(dom A.app x.2.1) ≤ j ∧ A.app ∈ A.out (log x.2.2)
  norm : nn χ ≤ 1
  psi : A.Psi log χ ≤ a
  unc : nr (cut (fun x => A.Unc (log x.2.2) x.2.1) χ) ≤ b
variable {A log}
lemma Inv.nr1 {j a b} {χ : Ix C cl Y M → ℂ} (h : A.Inv log j a b χ) : nr χ ≤ 1 := Real.sqrt_le_one.2 h.norm
lemma Inv.pre {j a b} {χ : Ix C cl Y M → ℂ} (h : A.Inv log j a b χ) {J S} {k : ℕ}
    (wt : ∀ m, π.weight cl (A.out (log m)) (J m) (S m) ≤ k) (hn : j + k ≤ n) (room : n ≤ π.n0) :
    ∀ x, χ x ≠ 0 → π.Pre A.app (A.o log) J S (j + k) k x := fun x z =>
  Pic.pre_of (h.sup x z).2.2 (h.real.fil x z) (h.sup x z).1 (h.sup x z).2.1 (by
    have := wt x.2.2; have := Nat.le_mul_of_pos_left (#(J x.2.2)) π.iota_pos
    unfold Pic.weight at *; omega) (wt _) le_rfl
theorem Inv.step (ε0 : 0 ≤ ε) (s : η ≤ 1 / 1000) {log' : M' → L} {j a b} {χ : Ix C cl Y M → ℂ} (h : A.Inv log j a b χ)
    {O : F → Matrix M' M ℂ} {J S J' S'} {k : ℕ} (rd : π.Reads O J S J' S') (iso : ∀ f, (O f)ᴴ * O f = 1)
    (keep : ∀ f m' m, O f m' m ≠ 0 → log' m' = log m) (wt : ∀ m, π.weight cl (A.out (log m)) (J m) (S m) ≤ k)
    (hn : j + k ≤ n) (room : n ≤ π.n0) :
    A.Inv log' (j + k) (a + 2 * (√k * √ε + k * (2.1 * √η) * √n)) (b + 2 * k * √(2 * η2)) (π.cmp O (A.o log) (A.o log') χ) := by
  have ko : ∀ f m' m, O f m' m ≠ 0 → A.o log' m' = A.o log m := fun f m' m z => by simp only [o, keep f m' m z]
  have pre := h.pre wt hn room
  have post := (Pic.cmp_good rd ko pre).2
  have nO : ∀ v : Ix C cl Y M → ℂ, nn (π.cmp O (A.o log) (A.o log') v) = nn v := fun v => by rw [Pic.cmp, π.nn_comp, π.nn_hat iso, π.nn_comp]
  have re : π.Real (A.o log') (π.cmp O (A.o log) (A.o log') χ) := fun x z => by
    rw [Pic.cmp, π.comp_comp] at z
    obtain ⟨y, p, q⟩ := mulVec_ne z
    rw [(π.hat_ne rd p).1]; exact h.real y q
  refine ⟨re, fun x z => ⟨?_, (card_le_card subset_union_left).trans (post x z).2.1, (post x z).1⟩, (nO χ).trans_le h.norm, ?_, ?_⟩
  · obtain ⟨y, p, q⟩ := mulVec_ne z
    obtain ⟨y', p', q'⟩ := mulVec_ne q
    obtain ⟨y'', p'', q''⟩ := mulVec_ne q'
    rw [(ctl_ne p).1]
    refine π.uses_mono _ _ _ ?_ (π.uses_step _ j _ _ ((ctl_ne p'').1 ▸ (h.sup _ q'').1) (π.hat_ne rd p').2.1)
    have := wt y'.2.2; have := Nat.le_mul_of_pos_left (#(J y'.2.2)) π.iota_pos
    unfold Pic.weight at *; omega
  · have t1 := A.theta log ε0 s h.real fun x z => (pre x z).1
    have t2 := A.theta log' ε0 s re post
    have WO : ∀ x (v : Ix C cl Y M → ℂ), A.cW log' x (π.cmp O (A.o log) (A.o log') v) = π.cmp O (A.o log) (A.o log') (A.cW log x v) := fun x v => by
      simp only [cW, Pic.cmp, π.comp_comp]
      rw [mulVec_mulVec _ (π.hat _) (π.hat _), mulVec_mulVec _ (π.hat _) (π.hat _), π.hat_mul, π.hat_mul]
      congr 3; funext f; ext m' m
      simp [Wm, Pic.dg, diagonal_mul, mul_diagonal]
    have PO : ∀ x, π.lam (A.o log') J' S' *ᵥ cut (fun y => A.Pb log' x y.2.2 y.2.1)
        (π.lam (A.o log') J' S' *ᵥ π.cmp O (A.o log) (A.o log') χ) = π.cmp O (A.o log) (A.o log')
        (π.lam (A.o log) J S *ᵥ cut (fun y => A.Pb log x y.2.2 y.2.1) (π.lam (A.o log) J S *ᵥ χ)) := fun x => by
      rw [π.cmp_eq rd ko, π.cmp_eq rd ko, π.lam_lam, π.lam_lam, cut_mulVec (E := fun y => A.Pb log x y.2.2 y.2.1) fun y y' z _ => by
        obtain ⟨e, -, f, gf⟩ := π.hat_ne rd z
        simp only [Pb, e, keep f _ _ gf]]
    simp only [PO] at t2
    have sq : √((j + k : ℕ) : ℝ) ≤ √n := Real.sqrt_le_sqrt (by exact_mod_cast hn)
    have n1 := h.nr1
    have n2 : nr (π.cmp O (A.o log) (A.o log') χ) ≤ 1 := Real.sqrt_le_one.2 ((nO χ).trans_le h.norm)
    have bd : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → (√k * √ε + k * (2.1 * √η) * √((j + k : ℕ) : ℝ)) * r ≤ √k * √ε + k * (2.1 * √η) * √n :=
      fun r r0 r1 => (mul_le_of_le_one_right (by positivity) r1).trans (by gcongr)
    have u1 := (nf_le fun x => (nO _).le).trans h.psi
    have u2 := (nf_le fun x => (nO _).le).trans (t1.trans (bd _ (nr0 _) n1))
    refine le_trans (le_of_eq ?_) ((nf_add _ _).trans ((add_le_add ((nf_sub _ _).trans (add_le_add u1 u2))
      (t2.trans (bd _ (nr0 _) n2))).trans_eq (by ring)))
    unfold Psi; congr 1; funext x
    rw [← WO, ← WO, cW_sub, ← cW_sub, ← cW_sub]
    simp only [cW, Pic.cmp, mulVec_sub]; abel
  · have := Pic.comm_cmp (T := Unit) rd ko (fun u => (π.nn_hat iso u).le) (fun _ m D => A.Unc (log m) D)
      (fun _ m D => A.Unc (log' m) D) (fun f m' m z _ => by rw [keep f m' m z]) (Real.sqrt_nonneg (2 * η2))
      (fun m D i a c d => one_prop (A.unc_thin _ D i a c (d.trans hn)))
      (fun m D i a c d => one_prop (A.unc_thin _ D i a c (d.trans hn))) χ pre
    rw [nf, Fintype.sum_unique] at this
    exact (nr_tri _ _).trans (add_le_add ((nr_le (nO _).le).trans h.unc) (this.trans (mul_le_of_le_one_right (by positivity) h.nr1)))
end Ana
end QueryPcd
