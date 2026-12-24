import QuantumEngine.ClockMass
/-! The bad-event bound and the weights of the marks. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset
open QuantumRewinding hiding Flags
noncomputable section
namespace QueryEngine.LayerBudget

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

open Classical Flags
/-- The marks: No·P̄, and for each step Fi·P̄ before it and Qu·P̄ before and after it. -/
abbrev Mx (Q : ℕ) := Option (Fin Q × Option Bool)
/-- The time of a mark. -/
def mT {Q : ℕ} : Mx Q → ℕ
  | none => Q
  | some (t, some true) => t + 1
  | some (t, _) => t
/-- n + 1 vertices; the steps below tj j belong to the vertices up to j; the mark No·P̄ sits at vm. -/
structure Seg (Q : ℕ) where
  n : ℕ
  v : Fin Q → Fin (n + 1)
  vm : Fin (n + 1)
  tj : Fin (n + 1) → ℕ
  hv : ∀ s j, v s ≤ j ↔ s.1 < tj j
structure Wts (R g : ℝ) : Prop where
  R0 : 0 < R
  g0 : 0 < g
/-- Λ = 2dg + √R. -/
def LamG (d : ℕ) (R g : ℝ) : ℝ := 2 * d * g + √R
theorem Wts.lam {R g : ℝ} (h : Wts R g) (d : ℕ) : 0 < LamG d R g := by
  have := Real.sqrt_pos.2 h.R0; have := h.g0; unfold LamG; positivity
@[reducible] def Seg.line {Q : ℕ} (sg : Seg Q) (d : ℕ) {R g : ℝ} (hR : Wts R g) : Line (Mx Q) where
  n := sg.n
  h := 4.05
  v x := x.elim sg.vm fun y => sg.v y.1
  w x := x.elim √R (fun y => y.2.elim √R fun _ => g) / LamG d R g
  h0 := by norm_num
  pos x := div_pos (by rcases x with _ | ⟨_, _ | _⟩; exacts [Real.sqrt_pos.2 hR.R0, Real.sqrt_pos.2 hR.R0, hR.g0]) (hR.lam d)
theorem Mx_sum {M : Type} [AddCommMonoid M] {Q : ℕ} (f : Mx Q → M) : ∑ x, f x
    = f none + ∑ t : Fin Q, (f (some (t, none)) + (f (some (t, some true)) + f (some (t, some false)))) := by
  simp only [Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_bool]
theorem sum_min {M : Type} [AddCommMonoid M] (Q k : ℕ) (f : ℕ → M) :
    (∑ t : Fin Q, if t.1 < k then f t else 0) = ∑ t ∈ range (min k Q), f t := by
  rw [Fin.sum_univ_eq_sum_range (fun t => if t < k then f t else 0), ← sum_filter]
  exact sum_congr (by ext t; simp [and_comm]) fun _ _ => rfl

variable {A Pt Val : Type} [Fintype A] [Fintype Pt] [DecidableEq Pt] [Fintype Val] [DecidableEq Val]
  {𝒜 : Lay A Pt Val} {d : ℕ} (L : Flags 𝒜 d) (sg : Seg 𝒜.q) {R g : ℝ} (hR : Wts R g)
/-- The flag part of a mark. -/
def mN (z : Pt) (x : Mx 𝒜.q) : Sp A Pt Val →ₗ[ℂ] Sp A Pt Val :=
  x.elim (pNo L z 𝒜.q) fun y => y.2.elim (pFi L z y.1) fun _ => pQu L y.1
def mark (z : Pt) (S : Finset Val) (x : Mx 𝒜.q) : Sp A Pt Val →ₗ[ℂ] Sp A Pt Val :=
  mN L z x * fr (At 𝒜.U 𝒜.O 𝒜.q (mT x)) (cell z (avg S))
/-- F_β with the clock. -/
def cfilt (p : Bas A Pt Val → Prop) (z : Pt) (S : Finset Val) (τ τβ : ℝ) : Sp A Pt Val →ₗ[ℂ] Sp A Pt Val :=
  (sg.line d hR).filt (pj p) (mark L z S) τ τβ
theorem mN_pj (z : Pt) (x : Mx 𝒜.q) : ∃ p : A → Prop, mN L z x = pj fun b => p b.1 := by
  rcases x with _ | ⟨t, _ | _⟩
  exacts [⟨_, rfl⟩, ⟨_, rfl⟩, ⟨fun a => ∃ n : Fin d, L.Qu n t a, rfl⟩]
theorem mN_proj (z : Pt) (x : Mx 𝒜.q) : Proj (mN L z x) := by obtain ⟨p, e⟩ := mN_pj L z x; rw [e]; exact pj_proj _
theorem mN_dg (z : Pt) (x : Mx 𝒜.q) (f : Bas A Pt Val → ℂ) : Commute (mN L z x) (dg f) := by
  obtain ⟨p, e⟩ := mN_pj L z x; rw [e]; exact pj_dg_comm _ _
theorem mN_pjc (z : Pt) (x : Mx 𝒜.q) (f : Bas A Pt Val → Prop) : Commute (mN L z x) (pj f) := by
  obtain ⟨p, e⟩ := mN_pj L z x; rw [e]; exact pj_comm _ _
theorem mN_fr (z : Pt) (x : Mx 𝒜.q) (m : Matrix Val Val ℂ) : Commute (mN L z x) (fr (At 𝒜.U 𝒜.O 𝒜.q (mT x)) (cell z m)) := by
  refine fr_comm (uA 𝒜 _) ?_ (by obtain ⟨p, e⟩ := mN_pj L z x; rw [e]; exact A_cell _ _ _)
  rcases x with _ | ⟨t, _ | _ | _⟩
  exacts [No_At L z (Nat.le_succ _), Fi_At L z le_rfl, Qu_At L le_rfl, Qu_At L (Nat.le_succ _)]
theorem mark_proj (z : Pt) {S : Finset Val} (hS : S.Nonempty) (x : Mx 𝒜.q) : Proj (mark L z S x) :=
  (mN_proj L z x).mul (fr_proj (uA 𝒜 _) (avg_proj z hS)) (mN_fr L z x _)
theorem NF_le (z : Pt) (y : Sp A Pt Val) : ‖pNo L z 𝒜.q y‖ ^ 2 + ∑ t : Fin 𝒜.q, ‖pFi L z t y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
  simpa only [Fintype.sum_option, Option.elim] using (NF_orth L z 𝒜.q).sum_le univ y
/-- The flag parts of all marks weigh at most 1. -/
theorem load (z : Pt) (y : Sp A Pt Val) : ∑ x, (sg.line d hR).w x * ‖mN L z x y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
  have a := mul_le_mul_of_nonneg_left (NF_le L z y) (Real.sqrt_nonneg R)
  have b := (Qu_sum L 𝒜.q y).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (min_le_left _ _)) (sq_nonneg _))
  rw [← Fin.sum_univ_eq_sum_range fun t => ‖pQu L t y‖ ^ 2] at b
  simp only [Mx_sum, Seg.line, mN, Option.elim, div_mul_eq_mul_div, ← add_div, ← sum_div, sum_add_distrib, ← mul_sum]
  rw [div_le_iff₀ (hR.lam d), LamG]; linarith [mul_le_mul_of_nonneg_left b hR.g0.le]
/-- At most k layers of a vertex can have an unset flag. -/
def Marks (k : ℕ) : Prop := ∀ j, (univ.filter fun s => sg.v s = j ∧ ∃ a, L.cl s a = none).card ≤ k
/-- Those at one vertex weigh at most (√R + 2kg)/Λ. -/
theorem load_at {k : ℕ} (hk : Marks L sg k) (z : Pt) (j : Fin (sg.n + 1)) (y : Sp A Pt Val) :
    ∑ x ∈ univ.filter fun x => (sg.line d hR).v x = j, (sg.line d hR).w x * ‖mN L z x y‖ ^ 2
      ≤ (√R + 2 * (k * g)) / LamG d R g * ‖y‖ ^ 2 := by
  have hL := hR.lam d
  have g0 := hR.g0
  have a := mul_le_mul_of_nonneg_left (NF_le L z y) (show 0 ≤ √R / LamG d R g by positivity)
  have b : (∑ t : Fin 𝒜.q, if sg.v t = j then g / LamG d R g * ‖pQu L t y‖ ^ 2 else 0) ≤ k * (g / LamG d R g * ‖y‖ ^ 2) := by
    rw [sum_congr rfl (g := fun t : Fin 𝒜.q => if sg.v t = j ∧ ∃ a, L.cl t a = none then g / LamG d R g * ‖pQu L t y‖ ^ 2 else 0)
      fun t _ => by
        by_cases c : ∃ a, L.cl t a = none
        · simp only [c, and_true]
        · rw [if_neg (mt And.right c), pQu, pj_false fun b ⟨_, k⟩ => c ⟨_, k.1⟩]; simp, ← sum_filter]
    refine (sum_le_card_nsmul _ _ _ fun t _ => mul_le_mul_of_nonneg_left ((pj_proj _).le y) (by positivity)).trans ?_
    rw [nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hk j)) (by positivity)
  have c : (∑ t : Fin 𝒜.q, if sg.v t = j then √R / LamG d R g * ‖pFi L z t y‖ ^ 2 else 0)
      ≤ √R / LamG d R g * ∑ t : Fin 𝒜.q, ‖pFi L z t y‖ ^ 2 := by
    rw [mul_sum]; exact sum_le_sum fun t _ => by split_ifs; exacts [le_rfl, by positivity]
  have d : (if sg.vm = j then √R / LamG d R g * ‖pNo L z 𝒜.q y‖ ^ 2 else 0) ≤ √R / LamG d R g * ‖pNo L z 𝒜.q y‖ ^ 2 := by
    split_ifs; exacts [le_rfl, by positivity]
  rw [sum_filter, Mx_sum, sum_add_distrib, sum_add_distrib]
  refine (add_le_add d (add_le_add c (add_le_add b b))).trans ?_
  rw [← add_assoc, ← mul_add]
  exact (add_le_add a le_rfl).trans_eq (by ring)
/-- The bad-event bound.  D is a predicate on the cells with ‖P̄ D‖² ≤ ε. -/
theorem bad_event_bound (p : Bas A Pt Val → Prop) (z : Pt) (S : Finset Val) (D : (Pt → Val) → Prop) {ε τ τβ : ℝ} (hε : 0 ≤ ε)
    (t0 : 0 < τ) (hτ : 0 < τβ) (h : ∀ x : Sp A Pt Val, ‖cell z (avg S) (pj (fun b => D b.2) x)‖ ^ 2 ≤ ε * ‖x‖ ^ 2) :
    pj (fun b => D b.2) * pj p ≼ ((1 + ε / τβ : ℝ) : ℂ) • cfilt L sg hR p z S τ τβ := by
  have hD := pj_proj fun b : Bas A Pt Val => D b.2
  refine (sg.line d hR).bad (pj_proj p) hD (pj_comm _ _) hε t0 hτ fun y => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (load L sg hR z _) hε)
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ ((sg.line d hR).pos x).le
  have k : Commute (pj fun b : Bas A Pt Val => D b.2) (At 𝒜.U 𝒜.O 𝒜.q (mT x))† :=
    comm_adj hD.sym (run_comm (fun _ => pj_ctrl D _) (fun _ => pj_ctrl D _) _ _)
  rw [mark, (mN_fr L z x _).eq, Module.End.mul_apply, fr_norm (uA 𝒜 _), capp (mN_pjc L z x _),
    ← (uA 𝒜 (mT x)).adj.norm (pj _ _)]
  nth_rw 1 [← hD.ap]
  rw [← capp k]
  exact h _

variable [Nonempty Val] {Lab : Type} [Fintype Lab] {c : ℕ → ℝ} (Λ : Labels 𝒜 Lab c)
/-- The vectors on which the marks act. -/
def mV (z : Pt) (sh : A → Prop) : Mx 𝒜.q → Sp A Pt Val
  | none => pNo L z 𝒜.q (pj (fun b => sh b.1) 𝒜.φ)
  | some (t, none) => pFi L z t 𝒜.φ
  | some (t, some true) => -Yt L z t
  | some (t, some false) => Yt L z t
def mS {Q : ℕ} (x : Mx Q) : ℕ := x.elim Q fun y => y.1
def xi (z : Pt) (l : Lab) (S : Finset Val) (sh : A → Prop) (x : Mx 𝒜.q) : Sp A Pt Val :=
  pZ z S (Qt 𝒜 z (mT x) (Λ.Mt z (mS x) l (mV L z sh x)))
def chi (z : Pt) (l : Lab) (S : Finset Val) (t : ℕ) : Sp A Pt Val := pZ z S (Λ.Mt z t l (asked L z t))
theorem csite (z : Pt) (us : L.Use z) (l : Lab) {S : Finset Val} (hS : S.Nonempty) (p : Bas A Pt Val → Prop) (sh : A → Prop)
    (hp : ∀ b, p b → sh b.1 ∧ b.2 z ∈ S) {τ τβ : ℝ} (t0 : 0 < τ) (hτ : 0 < τβ) :
    ev (cfilt L sg hR p z S τ τβ) (Λ.M z l 𝒜.φ) ≤ τβ * ∑ x, ‖xi L Λ z l S sh x‖ ^ 2 / (sg.line d hR).w x
      + 4.05 * τ * (sg.n + 1) * ∑ j : Fin (sg.n + 1), ‖chi L Λ z l S (min (sg.tj j) 𝒜.q)
        + ((if sg.vm ≤ j then xi L Λ z l S sh none else 0)
          + ((if j.1 < sg.n then -(((j : ℝ) + 1) / (sg.n + 1)) else 0 : ℝ) : ℂ) • pj p (Λ.M z l 𝒜.φ))‖ ^ 2
      + (sg.n + 1) * ∑ j, ‖∑ s ∈ univ.filter fun s => sg.v s = j, pZ z S (Λ.rest L z l s)‖ ^ 2 := by
  refine ((sg.line d hR).decomp (pj_proj p) (fun x => (mark_proj L z hS x).sym) t0 hτ _ (xi L Λ z l S sh) (fun x => ?_)
    (fun j => ∑ s ∈ univ.filter fun s => sg.v s = j, pZ z S (Λ.rest L z l s))
    (fun j => chi L Λ z l S (min (sg.tj j) 𝒜.q) + if sg.vm ≤ j then xi L Λ z l S sh none else 0) (fun j => ?_) ?_).trans
    (le_of_eq ?_)
  · have a : fr (At 𝒜.U 𝒜.O 𝒜.q (mT x)) (cell z (avg S)) * (pZ z S * Qt 𝒜 z (mT x)) = pZ z S * Qt 𝒜 z (mT x) := by
      rw [← fr_fix (uA 𝒜 (mT x)) (Z_At z S _), Qt, fr_mul (uA 𝒜 _), fr_mul (uA 𝒜 _), pZ, avg_absorb z hS]
    have b : Commute (mN L z x) (Λ.Mt z (mS x) l) := fr_comm (uA 𝒜 _) (by
      rcases x with _ | ⟨t, _ | _⟩
      exacts [No_At L z (Nat.le_succ _), Fi_At L z le_rfl, Qu_At L le_rfl]) (mN_pjc L z x _)
    have d : mN L z x (mV L z sh x) = mV L z sh x := by
      rcases x with _ | ⟨t, _ | _ | _⟩
      exacts [(pj_proj _).ap _, (pj_proj _).ap _, Qu_Y L us t.2, (map_neg _ _).trans (congrArg _ (Qu_Y L us t.2))]
    rw [mark, Module.End.mul_apply, xi]
    refine (congrArg _ (LinearMap.congr_fun a _)).trans ?_
    rw [Module.End.mul_apply, pZ, capp (mN_pjc L z x _), Qt, capp (mN_fr L z x _), capp b, d]
  · have st : ∀ t : Fin 𝒜.q, xi L Λ z l S sh (some (t, none)) + (xi L Λ z l S sh (some (t, some true))
        + xi L Λ z l S sh (some (t, some false))) + pZ z S (Λ.rest L z l t) = chi L Λ z l S (t + 1) - chi L Λ z l S t := fun t => by
      have k := asked_step L us t.2
      rw [sum_sub_distrib, ← map_sum, ← map_sum, L.y_sum us t.2] at k
      have k2 := congrArg (fun y => pZ z S (Λ.Mt z t l y)) k
      simp only [map_add, map_sub, capp (Λ.Mt_Q z t l), capp (Λ.Mt_Q' z t.2 l)] at k2
      simp only [xi, chi, mV, mT, mS, Option.elim, Labels.rest, map_sub, map_neg, Yt, pNo, pFi]
      rw [neg_add_eq_sub, ← k2]; abel
    have r : (∑ i : Fin (sg.n + 1), if i ≤ j then ∑ s ∈ univ.filter fun s => sg.v s = i, pZ z S (Λ.rest L z l s) else 0)
        = ∑ t : Fin 𝒜.q, if sg.v t ≤ j then pZ z S (Λ.rest L z l t) else 0 := by
      rw [← sum_fiberwise univ sg.v]
      refine sum_congr rfl fun i _ => ?_
      split_ifs with h
      · exact sum_congr rfl fun s hs => (if_pos ((mem_filter.1 hs).2 ▸ h)).symm
      · exact (sum_eq_zero fun s hs => if_neg ((mem_filter.1 hs).2 ▸ h)).symm
    refine Eq.trans ?_ (congrArg₂ (· + ·) (Mx_sum _).symm r.symm)
    rw [add_assoc, ← sum_add_distrib, add_comm]
    refine congrArg₂ (· + ·) rfl ?_
    have tl := sum_range_sub (chi L Λ z l S) (min (sg.tj j) 𝒜.q)
    rw [show chi L Λ z l S 0 = 0 by rw [chi, asked_zero, map_zero, map_zero], sub_zero] at tl
    rw [← tl, ← sum_min]
    refine sum_congr rfl fun t _ => ?_
    rw [← st]
    simp only [Seg.line, Option.elim, sg.hv]
    split_ifs
    exacts [rfl, by simp]
  · have m : min (sg.tj (Fin.last sg.n)) 𝒜.q = 𝒜.q := min_eq_right (by
      by_contra h; exact lt_irrefl _ ((sg.hv ⟨_, not_le.1 h⟩ _).1 (Fin.le_last _)))
    have z1 : ∀ y, pj p (pZ z S y) = pj p y := LinearMap.congr_fun (pj_mul_of fun b k => (hp b k).2)
    have z2 : ∀ y, pj p (pj (fun b => sh b.1) y) = pj p y := LinearMap.congr_fun (pj_mul_of fun b k => (hp b k).1)
    show pj p (chi L Λ z l S (min (sg.tj (Fin.last sg.n)) 𝒜.q) + if sg.vm ≤ Fin.last sg.n then _ else 0) = _
    rw [m, if_pos (Fin.le_last _)]
    simp only [chi, xi, mV, mT, mS, Option.elim, map_add, z1, asked, Qt, Labels.Mt, At_end, fr, adj_one, one_mul, mul_one,
      map_sub, pNo]
    rw [capp (Y := pj fun b : Bas A Pt Val => sh b.1) (pj_comm _ _), Labels.M,
      capp (Y := pj fun b : Bas A Pt Val => sh b.1) (pj_comm _ _), ← capp (X := pj fun b : Bas A Pt Val => sh b.1) (Y := cell z (avg univ)) (A_cell sh z _), z2, ← Labels.M,
      capp (Λ.M_cell z l _), sub_add_cancel]
  · rw [Fin.sum_univ_castSucc (n := sg.n) fun j => ‖_ + _‖ ^ 2]
    simp only [Fin.val_castSucc, Fin.is_lt, if_true, Fin.val_last, lt_irrefl, if_false, Complex.ofReal_zero, zero_smul,
      add_zero, Complex.ofReal_neg, neg_smul, ← sub_eq_add_neg, add_sub_assoc]

end QueryEngine.LayerBudget
