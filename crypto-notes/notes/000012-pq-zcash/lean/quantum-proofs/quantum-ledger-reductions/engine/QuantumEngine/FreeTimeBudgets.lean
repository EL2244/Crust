import QuantumEngine.NameLayerStatement
/-! Mean budgets, and widths set by the flags (free times). -/
open scoped InnerProductSpace
open LinearMap hiding range mem_range
open Finset hiding dens
open QuantumRewinding hiding Flags
noncomputable section
namespace QueryEngine.LayerBudget

open Classical Flags
variable {A Pt Val : Type} [Fintype A] [Fintype Pt] [DecidableEq Pt] [Fintype Val] [DecidableEq Val]
  {𝒜 : Lay A Pt Val} {d : ℕ} (L : Flags 𝒜 d)
def Xt (z : Pt) (t : ℕ) : Sp A Pt Val →ₗ[ℂ] Sp A Pt Val := 1 - Qt 𝒜 z t * pj fun b => L.No z t b.1
theorem Xt_succ [Nonempty Val] {z : Pt} (us : L.Use z) {S : Finset Val} {p : ℝ} (p0 : 0 ≤ p)
    (hp : (S.card : ℝ) ≤ p * Fintype.card Val) {t : ℕ} (ht : t < 𝒜.q) (χ : Sp A Pt Val) :
    ‖pj (fun b => b.2 z ∈ S) (Xt L z (t + 1) χ)‖ ^ 2
      ≤ ‖pj (fun b => b.2 z ∈ S) (Xt L z t χ)‖ ^ 2 + min 1 (2 * √p + p) * ‖It 𝒜 z t χ‖ ^ 2 := by
  have cP : ∀ p : A → Prop, Commute (pj fun b : Bas A Pt Val => p b.1) (cell z (avg univ)) := fun p =>
    pj_cell_comm _ _ _ fun _ _ _ => Iff.rfl
  have pT : ∀ t, Proj (Qt 𝒜 z t * pj fun b => L.No z t b.1) := fun t =>
    (fr_proj (uA 𝒜 t) (avg_proj z univ_nonempty)).mul (pj_proj _) (fr_comm (uA 𝒜 t) (L.At_comm (t := t) le_rfl
      fun a a' e => L.No_dep z t a a' fun i hi => e i (by omega)) (cP _)).symm
  have pI : Proj (It 𝒜 z t) := fr_proj (uA 𝒜 t) (pj_proj _)
  have k : Qt 𝒜 z t - Qt 𝒜 z (t + 1) = (Qt 𝒜 z t - Qt 𝒜 z (t + 1)) * It 𝒜 z t :=
    fork_step 𝒜.uniU 𝒜.uniO (U := 𝒜.U) (O := 𝒜.O) ht (cell_ctrl z (avg univ) _) (𝒜.query_cell t z _)
  have c1 : (pj fun b => L.No z (t + 1) b.1) * It 𝒜 z t = It 𝒜 z t * pj fun b => L.No z (t + 1) b.1 :=
    fr_comm (uA 𝒜 t) (L.At_comm le_rfl (L.No_dep z (t + 1))) (pj_comm _ _)
  have c2 : (pj fun b => L.Fi z t b.1) * It 𝒜 z t = pj fun b => L.Fi z t b.1 := by
    have c := L.At_comm (t := t) (t' := t) (p := L.Fi z t) le_rfl fun a a' e h =>
      ⟨L.No_dep z t a a' (fun i hi => e i (by omega)) h.1, L.Hit_dep z t a a' e h.2⟩
    rw [← fr_fix (uA 𝒜 t) c, It, fr_mul (uA 𝒜 t), pj_mul_of fun b h => (us t _ _ h.2.choose_spec.1).2 h.2.choose_spec.2]
  have sp : (pj fun b : Bas A Pt Val => L.No z t b.1) = (pj fun b => L.Fi z t b.1) + pj fun b => L.No z (t + 1) b.1 := by
    rw [pj_split (fun b : Bas A Pt Val => L.No z t b.1) fun b => L.Hit z t b.1,
      pj_congr (p := fun b : Bas A Pt Val => L.No z t b.1 ∧ ¬ L.Hit z t b.1) (q := fun b => L.No z (t + 1) b.1)
        fun b => Nat.forall_lt_succ_right.symm]; rfl
  set D := Qt 𝒜 z t * (pj fun b => L.No z t b.1) - Qt 𝒜 z (t + 1) * pj fun b => L.No z (t + 1) b.1 with hD
  have d1 : D * It 𝒜 z t = D := by
    rw [hD, sp, mul_add, add_sub_assoc, ← sub_mul, add_mul, mul_assoc, c2, mul_assoc, c1, ← mul_assoc, ← k]
  have d2 : It 𝒜 z t * D = D := by
    have := congrArg LinearMap.adjoint d1
    rwa [adj_mul, sym_adj pI.sym, sym_adj ((pT t).sym.sub (pT (t + 1)).sym)] at this
  have cZ : ∀ s, Commute (pj fun b : Bas A Pt Val => b.2 z ∈ S) (At 𝒜.U 𝒜.O 𝒜.q s) := fun s =>
    run_comm (fun _ => pj_ctrl (fun g => g z ∈ S) _) (fun _ => pj_ctrl (fun g => g z ∈ S) _) _ _
  have zT : ∀ s x, ‖pj (fun b => b.2 z ∈ S) (Qt 𝒜 z s (pj (fun b => L.No z s b.1) x))‖ ^ 2 ≤ p * ‖x‖ ^ 2 := fun s x => by
    rw [← Module.End.mul_apply, ← fr_fix (uA 𝒜 s) (cZ s), Qt, fr_mul (uA 𝒜 s), fr_norm (uA 𝒜 s)]
    refine (dens_bound z univ_nonempty S (by simpa using hp) _).trans (mul_le_mul_of_nonneg_left ?_ p0)
    rw [(uA 𝒜 s).adj.norm]; exact (pj_proj _).le x
  have i0 : Commute (It 𝒜 z t) (Qt 𝒜 z t * pj fun b => L.No z t b.1) :=
    (fr_comm2 (uA 𝒜 t) (cP fun a => z ∈ 𝒜.asks t a)).mul_right (Commute.symm (fr_comm (uA 𝒜 t) (L.At_comm (t := t) le_rfl
      fun a a' e => L.No_dep z t a a' fun i hi => e i (by omega)) (pj_comm _ _)))
  have iZ : Commute (It 𝒜 z t) (pj fun b : Bas A Pt Val => b.2 z ∈ S) := Commute.symm (fr_comm (uA 𝒜 t) (cZ t) (pj_comm _ _))
  have s0 := (span (pj_proj _) (pT t) p0 (zT t) (It 𝒜 z t χ)).1
  have s1 := (span (pj_proj _) (pT (t + 1)) p0 (zT (t + 1)) (It 𝒜 z t χ)).2
  have s2 := ((pj_proj fun b : Bas A Pt Val => b.2 z ∈ S).le _).trans ((pT (t + 1)).compl.le (It 𝒜 z t χ))
  change ‖pj _ ((1 - Qt 𝒜 z (t + 1) * pj fun b : Bas A Pt Val => L.No z (t + 1) b.1 : Sp A Pt Val →ₗ[ℂ] Sp A Pt Val) χ)‖ ^ 2
    ≤ ‖pj _ ((1 - Qt 𝒜 z t * pj fun b : Bas A Pt Val => L.No z t b.1 : Sp A Pt Val →ₗ[ℂ] Sp A Pt Val) χ)‖ ^ 2 + _
  rw [hD] at d1 d2
  clear_value D
  generalize (Qt 𝒜 z (t + 1) * pj fun b => L.No z (t + 1) b.1) = T' at *
  generalize (Qt 𝒜 z t * pj fun b => L.No z t b.1) = T at *
  generalize (pj fun b : Bas A Pt Val => b.2 z ∈ S) = Z at *
  generalize It 𝒜 z t = I at *
  have i1 : Commute I T' := by
    have : Commute I (T - (T - T')) := i0.sub_right (d2.trans d1.symm)
    rwa [sub_sub_cancel] at this
  have e : ∀ {X : Sp A Pt Val →ₗ[ℂ] Sp A Pt Val}, Commute I X → I (Z ((1 - X) χ)) = Z ((1 - X) (I χ)) := fun c =>
    LinearMap.congr_fun (iZ.mul_right ((Commute.one_right I).sub_right c)).eq χ
  have e' : (1 - I) (Z ((1 - T') χ)) = (1 - I) (Z ((1 - T) χ)) := by
    have x : I (Z ((T - T') χ)) = Z ((T - T') χ) :=
      (LinearMap.congr_fun iZ.eq _).trans (congrArg Z (LinearMap.congr_fun d2 _))
    rw [← sub_eq_zero, ← map_sub, ← map_sub, ← LinearMap.sub_apply, sub_sub_sub_cancel_left, LinearMap.sub_apply (1 : _ →ₗ[ℂ] _), x]
    simp
  have n := sq_nonneg ‖Z ((1 - T) (I χ))‖
  rw [← pI.pyth (Z ((1 - T') χ)), ← pI.pyth (Z ((1 - T) χ)), e', e i0, e i1, min_mul_of_nonneg _ _ (sq_nonneg _),
    ← min_add_add_left]
  exact le_min (by linarith) (by linarith)
namespace Flags
/-- Budgets in the mean: q for the points of 𝒵 asked under unset flags, Q for all. -/
structure Mean (𝒵 : Finset Pt) (q : ℝ) (qc : ℕ) (Q : ℝ) : Prop where
  use : ∀ z ∈ 𝒵, L.Use z
  quant : ∑ t ∈ range 𝒜.q, ∑ z ∈ 𝒵, ‖It 𝒜 z t (pj (fun b => L.cl t b.1 = none) 𝒜.φ)‖ ^ 2 ≤ q
  all : ∑ t ∈ range 𝒜.q, ∑ z ∈ 𝒵, ‖It 𝒜 z t 𝒜.φ‖ ^ 2 ≤ Q
  few : ∀ b, 𝒜.φ b ≠ 0 → (𝒵.filter fun z => ∃ t < 𝒜.q, L.Hit z t b.1).card ≤ qc
theorem Mean.Q0 {L : Flags 𝒜 d} {𝒵 : Finset Pt} {q Q : ℝ} {qc : ℕ} (B : L.Mean 𝒵 q qc Q) : 0 ≤ Q :=
  le_trans (by positivity) B.all
abbrev Dep (t : ℕ) (p : A → Prop) : Prop := ∀ a a', (∀ i < t + 1, L.cl i a = L.cl i a') → p a → p a'
def Rn (n t : ℕ) (a : A) : Prop := ∀ i < t, ¬ L.Qu n i a
theorem Rn_dep (n : ℕ) {s t : ℕ} (h : s ≤ t + 1) : L.Dep t (L.Rn n s) := fun a a' e k i hi c =>
  k i hi (L.Qu_dep n i a' a (fun j hj => (e j (by omega)).symm) c)
theorem Rn_split (n t : ℕ) (y : Sp A Pt Val) : ‖pj (fun b => L.Rn n t b.1) y‖ ^ 2
    = ‖pj (fun b => L.Qu n t b.1) y‖ ^ 2 + ‖pj (fun b => L.Rn n (t + 1) b.1) y‖ ^ 2 := by
  simp only [pj_norm, ← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  by_cases c : L.Qu n t b.1
  · rw [if_pos c, if_pos (show L.Rn n t b.1 from fun i hi k => lt_irrefl _ (L.Qu_lt k c.2.le hi)),
      if_neg fun k : L.Rn n (t + 1) b.1 => k t (by omega) c, add_zero]
  · rw [if_neg c, zero_add]
    exact if_congr ((and_iff_left c).symm.trans Nat.forall_lt_succ_right.symm) rfl rfl
variable {p : A → Prop} {t : ℕ} (hp : L.Dep t p)
include hp
theorem It_c (z : Pt) (x) : pj (fun b => p b.1) (It 𝒜 z t x) = It 𝒜 z t (pj (fun b => p b.1) x) :=
  LinearMap.congr_fun (fr_comm (uA 𝒜 t) (L.At_comm le_rfl hp) (pj_comm _ _)) x
theorem Xt_c (z : Pt) {s : ℕ} (h : t ≤ s) (S : Finset Val) (x) : pj (fun b => p b.1) (pj (fun b => b.2 z ∈ S) (Xt L z s x))
    = pj (fun b => b.2 z ∈ S) (Xt L z s (pj (fun b => p b.1) x)) :=
  LinearMap.congr_fun (Commute.mul_right (a := pj fun b : Bas A Pt Val => p b.1) (b := pj fun b => b.2 z ∈ S) (c := Xt L z s)
    (pj_comm _ _) ((Commute.one_right _).sub_right (Commute.mul_right
    (fr_comm (uA 𝒜 s) (L.At_comm h hp) (pj_cell_comm _ _ _ fun _ _ _ => Iff.rfl)) (pj_comm _ _)))).eq x
theorem step_c (ht : t < 𝒜.q) : Commute (pj fun b : Bas A Pt Val => p b.1) (𝒜.O t) ∧
    Commute (pj fun b : Bas A Pt Val => p b.1) (𝒜.U (t + 1)) :=
  ⟨com_dep (fun i b => L.cl i b.1) (t + 1) (fun i hi v => (L.diag i t (by omega) ht v).1) fun b b' => hp b.1 b'.1,
    com_dep (fun i b => L.cl i b.1) (t + 1) (fun i hi v => (L.diag i t (by omega) ht v).2) fun b b' => hp b.1 b'.1⟩
omit hp
theorem set_dep (t : ℕ) : L.Dep t (L.cl t · ≠ none) := fun _ _ e h k => h ((e t (by omega)).trans k)
theorem unset_dep (t : ℕ) : L.Dep t (L.cl t · = none) := fun _ _ e h => (e t (by omega)).symm.trans h
theorem Qu_orth (n : ℕ) : Orth fun t : Fin 𝒜.q => pj fun b : Bas A Pt Val => L.Qu n t b.1 := pj_orth fun t t' b h k =>
  Fin.ext (by
    rcases lt_trichotomy t.1 t'.1 with l | l | l
    exacts [absurd (L.Qu_lt h k.2.le l) (lt_irrefl _), l, absurd (L.Qu_lt k h.2.le l) (lt_irrefl _)])
/-- Vectors on at most d unset flags: terms under a set flag add, those of the n-th unset flag are orthogonal. -/
theorem free_sum {ι : Type} [Fintype ι] (y : ℕ → ι → Sp A Pt Val) (a : ℕ → ℝ) {aq : ℝ} (a0 : ∀ t, 0 ≤ a t) (q0 : 0 ≤ aq)
    (sp : ∀ t < 𝒜.q, ∀ i b, y t i b ≠ 0 → L.cl t b.1 = none → ((range t).filter fun i => L.cl i b.1 = none).card < d)
    (h1 : ∀ t < 𝒜.q, ∑ i, ‖pj (fun b => L.cl t b.1 ≠ none) (y t i)‖ ^ 2 ≤ a t ^ 2)
    (h2 : ∀ n, ∑ t ∈ range 𝒜.q, ∑ i, ‖pj (fun b => L.Qu n t b.1) (y t i)‖ ^ 2 ≤ aq ^ 2) :
    ∑ i, ‖∑ t ∈ range 𝒜.q, y t i‖ ^ 2 ≤ (∑ t ∈ range 𝒜.q, a t + d * aq) ^ 2 := by
  have k := tri univ (Sum.elim (fun (t : Fin 𝒜.q) i => pj (fun b => L.cl t b.1 ≠ none) (y t i))
    fun (n : Fin d) i => ∑ t : Fin 𝒜.q, pj (fun b => L.Qu n t b.1) (y t i)) (Sum.elim (fun t => a t) fun _ => aq)
    (by rintro (t | n) -; exacts [a0 t, q0]) (by
      rintro (t | n) -
      · exact h1 t t.2
      · simp only [Sum.elim_inr, (L.Qu_orth n).norm_mix]
        rw [sum_comm, Fin.sum_univ_eq_sum_range fun t => ∑ i, ‖pj (fun b => L.Qu n t b.1) (y t i)‖ ^ 2]
        exact h2 n)
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    Fin.sum_univ_eq_sum_range] at k
  refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) k
  rw [sum_comm, ← sum_add_distrib, ← Fin.sum_univ_eq_sum_range fun t => y t i]
  congr 2
  refine sum_congr rfl fun t _ => ?_
  rw [← LinearMap.sum_apply, pj_sum univ (p := fun (n : Fin d) (b : Bas A Pt Val) => L.Qu n t b.1)
    fun n _ n' _ b h k => Fin.ext (h.2.symm.trans k.2), pj_supp (p := fun b => ∃ n ∈ (univ : Finset (Fin d)), L.Qu n t b.1)
    (q := fun b => L.cl t b.1 = none) fun b hb =>
      ⟨fun ⟨_, _, h⟩ => h.1, fun h => ⟨⟨_, sp t t.2 i b hb h⟩, mem_univ _, h, rfl⟩⟩, pj_not]
  simp
theorem qu_mass [Nonempty Val] {z : Pt} (us : L.Use z) {S : Finset Val} {p : ℝ} (p0 : 0 ≤ p)
    (hp : (S.card : ℝ) ≤ p * Fintype.card Val) (n : Option ℕ) (T : ℕ) (hT : T ≤ 𝒜.q) :
    ∑ t ∈ range T, ‖pj (fun b => ∃ j ∈ n, L.Qu j t b.1) (pj (fun b => b.2 z ∈ S) (asked L z (t + 1)))‖ ^ 2
      + ‖pj (fun b => ∀ j ∈ n, L.Rn j T b.1) (pj (fun b => b.2 z ∈ S) (asked L z T))‖ ^ 2
      ≤ min 1 (2 * √p + p) * ∑ t ∈ range T, ‖It 𝒜 z t 𝒜.φ‖ ^ 2 := by
  induction T with
  | zero => simp [asked_zero]
  | succ T ih =>
    have dp : L.Dep T fun a => ∀ j ∈ n, L.Rn j T a := fun a a' e k j hj => L.Rn_dep j (by omega) a a' e (k j hj)
    have k := Xt_succ L us p0 hp hT (pj (fun b => ∀ j ∈ n, L.Rn j T b.1) 𝒜.φ)
    rw [← L.Xt_c dp z (Nat.le_succ T), ← L.Xt_c dp z le_rfl, ← L.It_c dp] at k
    have l := mul_le_mul_of_nonneg_left ((pj_proj fun b : Bas A Pt Val => ∀ j ∈ n, L.Rn j T b.1).le (It 𝒜 z T 𝒜.φ))
      (le_min one_pos.le (by positivity) : 0 ≤ min 1 (2 * √p + p))
    have i := ih (by omega)
    change ‖pj _ (pj _ (asked L z (T + 1)))‖ ^ 2 ≤ ‖pj _ (pj _ (asked L z T))‖ ^ 2 + _ at k
    rw [sum_range_succ, sum_range_succ, mul_add]
    cases n with
    | none => simp only [Option.not_mem_none, false_and, exists_false, false_imp_iff, implies_true, pj_false fun _ => not_false,
        LinearMap.zero_apply, norm_zero] at *; linarith
    | some n =>
      simp only [Option.mem_def, Option.some.injEq, exists_eq_left', forall_eq'] at *
      rw [L.Rn_split] at k; linarith
/-- A bad set entered with amplitude a t under a set flag and aq under an unset one. -/
theorem bad_free (Rp : Bas A Pt Val → Prop) (Inv : ℕ → Bas A Pt Val → Prop) (a : ℕ → ℝ) {aq : ℝ} (a0 : ∀ t, 0 ≤ a t)
    (q0 : 0 ≤ aq) (h0 : ∀ b, 𝒜.U 0 𝒜.init b ≠ 0 → Inv 0 b ∧ ¬ Rp b)
    (inv : ∀ t < 𝒜.q, ∀ x : Sp A Pt Val, (∀ b, x b ≠ 0 → Inv t b) → ∀ b, 𝒜.U (t + 1) (𝒜.O t x) b ≠ 0 → Inv (t + 1) b)
    (st : ∀ t < 𝒜.q, ∀ (c : Prop) (x : Sp A Pt Val), (∀ b, x b ≠ 0 → Inv t b ∧ ¬ Rp b ∧
      ((range (t + 1)).filter fun i => L.cl i b.1 = none).card ≤ d ∧ (L.cl t b.1 = none ↔ c)) →
      ‖pj Rp (𝒜.U (t + 1) (𝒜.O t x))‖ ^ 2 ≤ (if c then aq else a t) ^ 2 * ‖x‖ ^ 2) :
    ‖pj Rp 𝒜.φ‖ ^ 2 ≤ (∑ t ∈ range 𝒜.q, a t + d * aq) ^ 2 := by
  obtain ⟨v, v0, vs⟩ : ∃ v : ℕ → Sp A Pt Val, v 0 = 𝒜.U 0 𝒜.init ∧
      ∀ t, v (t + 1) = pj (fun b => ¬ Rp b) (𝒜.U (t + 1) (𝒜.O t (v t))) :=
    ⟨fun t => Nat.rec (motive := fun _ => Sp A Pt Val) (𝒜.U 0 𝒜.init) (fun t x => pj (fun b => ¬ Rp b) (𝒜.U (t + 1) (𝒜.O t x))) t, rfl, fun _ => rfl⟩
  have uU : ∀ t, Uni (𝒜.U t) := 𝒜.uniU
  have uO : ∀ t, Uni (𝒜.O t) := 𝒜.uniO
  have cs : ∀ {p : A → Prop} {t}, L.Dep t p → t < 𝒜.q → ∀ (r : Bas A Pt Val → Prop) x,
      pj (fun b => p b.1) (pj r (𝒜.U (t + 1) (𝒜.O t x))) = pj r (𝒜.U (t + 1) (𝒜.O t (pj (fun b => p b.1) x))) :=
    fun hp ht r => LinearMap.congr_fun (Commute.mul_right (b := pj r) (pj_comm _ _)
      ((L.step_c hp ht).2.mul_right (L.step_c hp ht).1)).eq
  have i1 : ∀ t ≤ 𝒜.q, (∀ b, v t b ≠ 0 → Inv t b ∧ ¬ Rp b) ∧ ‖v t‖ ^ 2 ≤ 1 ∧
      𝒜.φ = At 𝒜.U 𝒜.O 𝒜.q t (v t) + ∑ s ∈ range t, At 𝒜.U 𝒜.O 𝒜.q (s + 1) (pj Rp (𝒜.U (s + 1) (𝒜.O s (v s)))) ∧
      ∀ n, ∑ s ∈ range t, ‖pj (fun b => L.Qu n s b.1) (v s)‖ ^ 2 + ‖pj (fun b => L.Rn n t b.1) (v t)‖ ^ 2 ≤ 1 := by
    intro t ht
    induction t with
    | zero =>
      have : ‖v 0‖ ^ 2 = 1 := by rw [v0, (uU 0).norm, 𝒜.unit, one_pow]
      exact ⟨v0 ▸ h0, this.le, by simp [v0, Lay.φ], fun n => by simpa [this] using (pj_proj _).le (v 0)⟩
    | succ t ih =>
      obtain ⟨j1, j2, j3, j4⟩ := ih (by omega)
      rw [vs]
      refine ⟨fun b hb => ⟨inv t ht _ (fun b k => (j1 b k).1) b (pj_ne hb).2, (pj_ne hb).1⟩,
        ((pj_proj _).le _).trans (by rwa [(uU _).norm, (uO _).norm]), ?_, fun n => ?_⟩
      · rw [sum_range_succ, add_left_comm, ← map_add, pj_not, LinearMap.sub_apply, sub_add_cancel, add_comm, j3, At_step ht]
        rfl
      · rw [sum_range_succ, cs (L.Rn_dep n le_rfl) ht]
        have := (pj_proj fun b => ¬ Rp b).le (𝒜.U (t + 1) (𝒜.O t (pj (fun b => L.Rn n (t + 1) b.1) (v t))))
        rw [(uU _).norm, (uO _).norm] at this
        linarith [j4 n, L.Rn_split n t (v t)]
  have on : ∀ t < 𝒜.q, ∀ (c : Prop) (p : A → Prop), L.Dep t p → (∀ x, p x → (L.cl t x = none ↔ c)) →
      ‖pj (fun b => p b.1) (pj (fun b => ((range 𝒜.q).filter fun i => L.cl i b.1 = none).card ≤ d)
        (At 𝒜.U 𝒜.O 𝒜.q (t + 1) (pj Rp (𝒜.U (t + 1) (𝒜.O t (v t))))))‖ ^ 2
        ≤ (if c then aq else a t) ^ 2 * ‖pj (fun b => p b.1) (v t)‖ ^ 2 := fun t ht c p hp pc => by
    have dp : L.Dep t fun x => p x ∧ ((range (t + 1)).filter fun i => L.cl i x = none).card ≤ d := fun x x' e k =>
      ⟨hp x x' e k.1, (card_le_card fun i hi => mem_filter.2 ⟨(mem_filter.1 hi).1,
        (e i (mem_range.1 (mem_filter.1 hi).1)).trans (mem_filter.1 hi).2⟩).trans k.2⟩
    rw [← Module.End.mul_apply, pj_mul]
    refine ((pj_proj _).le_of (pj_proj fun b : Bas A Pt Val => p b.1 ∧
      ((range (t + 1)).filter fun i => L.cl i b.1 = none).card ≤ d) (pj_mul_of' fun b k => ⟨k.1, (card_le_card
        (filter_subset_filter _ (range_subset_range.2 ht))).trans k.2⟩) _).trans ?_
    rw [← Module.End.mul_apply, (L.At_comm (Nat.le_succ t) dp).eq, Module.End.mul_apply, (uA 𝒜 _).norm, cs dp ht]
    exact (st t ht c _ fun b hb => ⟨((i1 t ht.le).1 b (pj_ne hb).2).1, ((i1 t ht.le).1 b (pj_ne hb).2).2, (pj_ne hb).1.2,
      pc _ (pj_ne hb).1.1⟩).trans (mul_le_mul_of_nonneg_left ((pj_proj _).le_of (pj_proj _) (pj_mul_of' fun b k => k.1) _)
        (sq_nonneg _))
  obtain ⟨j1, -, j3, j4⟩ := i1 _ le_rfl
  have k := L.free_sum (fun t (_ : Unit) => pj (fun b => ((range 𝒜.q).filter fun i => L.cl i b.1 = none).card ≤ d)
    (At 𝒜.U 𝒜.O 𝒜.q (t + 1) (pj Rp (𝒜.U (t + 1) (𝒜.O t (v t)))))) a a0 q0
    (fun t ht _ b hb c => L.Qu_lt ⟨c, rfl⟩ (pj_ne hb).1 ht)
    (fun t ht => by
      have := on t ht False _ (L.set_dep t) fun x k => iff_false_intro k
      rw [if_neg not_false] at this
      rw [Fintype.sum_unique]
      exact this.trans (mul_le_of_le_one_right (sq_nonneg _) (((pj_proj _).le _).trans (i1 t ht.le).2.1)))
    fun n => by
      simp only [Fintype.sum_unique]
      refine (sum_le_sum fun t ht => on t (mem_range.1 ht) True _ (L.Qu_dep n t) fun x k => iff_true_intro k.1).trans ?_
      simp only [if_true, ← mul_sum]
      exact mul_le_of_le_one_right (sq_nonneg _) (le_trans (le_add_of_nonneg_right (sq_nonneg _)) (j4 n))
  rw [Fintype.sum_unique, ← map_sum] at k
  refine le_trans (le_trans (le_of_eq ?_) ((pj_proj Rp).le _)) k
  rw [← pj_fix_iff.2 L.unset, j3, At_end, Module.End.one_apply, map_add, map_add, norm_eq_zero.1 (pj_zero (q := Rp) fun b hb =>
    (j1 b (pj_ne hb).2).2), zero_add]
/-- Width wd t under a set flag and k under an unset one give q = dk and Q = dk + Σ wd. -/
theorem mean_of {𝒵 : Finset Pt} {qc k : ℕ} {wd : ℕ → ℕ} (use : ∀ z ∈ 𝒵, L.Use z)
    (w : ∀ t a, (𝒵 ∩ 𝒜.asks t a).card ≤ if L.cl t a = none then k else wd t)
    (few : ∀ b, 𝒜.φ b ≠ 0 → (𝒵.filter fun z => ∃ t < 𝒜.q, L.Hit z t b.1).card ≤ qc) :
    L.Mean 𝒵 (d * k) qc (d * k + ∑ t ∈ range 𝒜.q, wd t) := by
  have on : ∀ t (p : A → Prop) (j : ℕ), L.Dep t p → (∀ a, p a → (𝒵 ∩ 𝒜.asks t a).card ≤ j) →
      ∑ z ∈ 𝒵, ‖It 𝒜 z t (pj (fun b => p b.1) 𝒜.φ)‖ ^ 2 ≤ j * ‖pj (fun b => p b.1) 𝒜.φ‖ ^ 2 := fun t p j hp h => by
    have e : ∀ z, It 𝒜 z t (pj (fun b => p b.1) 𝒜.φ) = fr (At 𝒜.U 𝒜.O 𝒜.q t) (pj fun b => z ∈ 𝒜.asks t b.1 ∧ p b.1)
        (pj (fun b => p b.1) 𝒜.φ) := fun z => by
      rw [← pj_mul, ← fr_mul (uA 𝒜 t), fr_fix (uA 𝒜 t) (L.At_comm le_rfl hp), Module.End.mul_apply, (pj_proj _).ap]; rfl
    simp only [e, fr_norm (uA 𝒜 t)]
    rw [← (uA 𝒜 t).adj.norm (pj _ 𝒜.φ), ← Finset.sum_coe_sort]
    refine pj_count (fun (z : 𝒵) (b : Bas A Pt Val) => z.1 ∈ 𝒜.asks t b.1 ∧ p b.1) (fun b => Nat.cast_le.2 ?_) _
    by_cases c : p b.1
    · exact (Finset.card_le_card_of_injOn Subtype.val (fun β h => by simpa [c] using h) Subtype.val_injective.injOn).trans
        (h _ c)
    · simp [c]
  have u : ∑ t ∈ range 𝒜.q, ‖pj (fun b => L.cl t b.1 = none) 𝒜.φ‖ ^ 2 ≤ d := by
    simp only [pj_norm]
    rw [sum_comm, ← mul_one (d : ℝ), ← 𝒜.φ_norm, reg_norm, mul_sum]
    refine sum_le_sum fun b _ => ?_
    by_cases hb : 𝒜.φ b = 0
    · simp [hb]
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (by convert L.unset b hb)) (sq_nonneg _)
  have q1 := (sum_le_sum fun t _ => on t _ k (L.unset_dep t) fun a c => (w t a).trans_eq (if_pos c)).trans
    ((mul_sum _ _ _).ge.trans ((mul_le_mul_of_nonneg_left u (Nat.cast_nonneg k)).trans_eq (mul_comm _ _)))
  refine ⟨use, q1, le_trans ?_ (add_le_add q1 ((sum_le_sum fun t _ => (on t _ (wd t) (L.set_dep t) fun a c =>
    (w t a).trans_eq (if_neg c)).trans (mul_le_of_le_one_right (Nat.cast_nonneg _)
      (((pj_proj _).le _).trans_eq 𝒜.φ_norm))).trans (Nat.cast_sum _ _).ge)), few⟩
  simp only [← sum_add_distrib]
  refine sum_le_sum fun t _ => sum_le_sum fun z _ => le_of_eq ?_
  rw [← L.It_c (L.unset_dep t), ← L.It_c (L.set_dep t), pj_not, (pj_proj _).pyth]
end Flags

namespace Labels
variable {Lab : Type} [Fintype Lab] {c : ℕ → ℝ} (Λ : Labels 𝒜 Lab c)
/-- Step t moves the label by cn t under a set flag and by cq under an unset one. -/
structure Split (cn : ℕ → ℝ) (cq : ℝ) : Prop where
  c0 : ∀ t, 0 ≤ cn t
  q0 : 0 ≤ cq
  set : ∀ t < 𝒜.q, ∀ z v, (∀ b, v b ≠ 0 → L.cl t b.1 ≠ none) →
    ∑ l, ‖Λ.M z l (𝒜.U (t + 1) v) - 𝒜.U (t + 1) (Λ.M z l v)‖ ^ 2 ≤ cn t ^ 2 * ‖v‖ ^ 2
  unset : ∀ t < 𝒜.q, ∀ z v, (∀ b, v b ≠ 0 → L.cl t b.1 = none) →
    ∑ l, ‖Λ.M z l (𝒜.U (t + 1) v) - 𝒜.U (t + 1) (Λ.M z l v)‖ ^ 2 ≤ cq ^ 2 * ‖v‖ ^ 2
theorem rest_c {p : A → Prop} {t : ℕ} (hp : L.Dep t p) (z : Pt) (S : Finset Val) (l : Lab) :
    pj (fun b => p b.1) (pj (fun b => b.2 z ∈ S) (Λ.rest L z l t))
      = Λ.Mt z (t + 1) l (pj (fun b => p b.1) (pj (fun b => b.2 z ∈ S) (asked L z (t + 1))))
        - Λ.Mt z t l (pj (fun b => p b.1) (pj (fun b => b.2 z ∈ S) (asked L z (t + 1)))) := by
  have cz : ∀ s x, pj (fun b => b.2 z ∈ S) (Λ.Mt z s l x) = Λ.Mt z s l (pj (fun b => b.2 z ∈ S) x) :=
    fun s => LinearMap.congr_fun (fr_comm (uA 𝒜 s) (run_comm (fun _ => pj_ctrl (fun g => g z ∈ S) _)
      (fun _ => pj_ctrl (fun g => g z ∈ S) _) _ _) (pj_comm _ _))
  have cp : ∀ s, t ≤ s → ∀ x, pj (fun b => p b.1) (Λ.Mt z s l x) = Λ.Mt z s l (pj (fun b => p b.1) x) :=
    fun s h => LinearMap.congr_fun (fr_comm (uA 𝒜 s) (L.At_comm h hp) (pj_comm _ _))
  simp only [rest, map_sub, cz, cp t le_rfl, cp (t + 1) (Nat.le_succ t)]
theorem jump_on {p : A → Prop} {t : ℕ} (hp : L.Dep t p) (ht : t < 𝒜.q) (z : Pt) {a : ℝ}
    (h : ∀ v, (∀ b, v b ≠ 0 → p b.1) → ∑ l, ‖Λ.M z l (𝒜.U (t + 1) v) - 𝒜.U (t + 1) (Λ.M z l v)‖ ^ 2 ≤ a * ‖v‖ ^ 2) (x) :
    ∑ l, ‖Λ.Mt z (t + 1) l (pj (fun b => p b.1) x) - Λ.Mt z t l (pj (fun b => p b.1) x)‖ ^ 2
      ≤ a * ‖pj (fun b => p b.1) x‖ ^ 2 := by
  have u : Uni (𝒜.U (t + 1)) := 𝒜.uniU _
  have a := uA 𝒜 (t + 1)
  have c := congrArg LinearMap.adjoint ((L.At_comm (Nat.le_succ t) hp).mul_right (L.step_c hp ht).2).eq
  simp only [adj_mul, sym_adj (pj_proj fun b : Bas A Pt Val => p b.1).sym] at c
  have := h ((𝒜.U (t + 1))† ((At 𝒜.U 𝒜.O 𝒜.q (t + 1))† (pj (fun b => p b.1) x))) fun b hb =>
    (pj_ne (q := fun b : Bas A Pt Val => p b.1) (x := (𝒜.U (t + 1))† ((At 𝒜.U 𝒜.O 𝒜.q (t + 1))† x)) fun e => hb ((congrArg (· b) (LinearMap.congr_fun c x)).trans e)).1
  generalize pj (fun b => p b.1) x = y at *
  rw [u.adj.norm, a.adj.norm] at this
  refine le_trans (le_of_eq (sum_congr rfl fun l _ => ?_)) this
  rw [Mt, Mt, At_step ht, fr_fr, fr_fr, fr_fix (A := 𝒜.O t) (D := Λ.M z l) (𝒜.uniO t) (Λ.query t ht z l),
    ← a.norm (_ - 𝒜.U (t + 1) _), map_sub, show 𝒜.U (t + 1) ((𝒜.U (t + 1))† _) = _ from LinearMap.congr_fun u.right _]
  rfl
theorem rest_free [Nonempty Val] {𝒵 : Finset Pt} {q Q : ℝ} {qc : ℕ} (B : L.Mean 𝒵 q qc Q) {cn : ℕ → ℝ} {cq : ℝ}
    (s : Λ.Split L cn cq) {S : Pt → Finset Val} {p : ℝ} (p0 : 0 ≤ p) (hp : ∀ z, ((S z).card : ℝ) ≤ p * Fintype.card Val) :
    ∑ z ∈ 𝒵, ∑ l, ‖pj (fun b => b.2 z ∈ S z) (∑ t ∈ range 𝒜.q, Λ.rest L z l t)‖ ^ 2
      ≤ (∑ t ∈ range 𝒜.q, cn t + d * cq) ^ 2 * (min 1 (2 * √p + p) * Q) := by
  have m0 : 0 ≤ min 1 (2 * √p + p) := le_min one_pos.le (by positivity)
  have g0 := mul_nonneg m0 B.Q0
  have ms := fun n T (hT : T ≤ 𝒜.q) => (sum_le_sum fun (z : 𝒵) (_ : z ∈ univ) => L.qu_mass (B.use z z.2) p0 (hp z) n T hT).trans
    ((mul_sum _ _ _).ge.trans (mul_le_mul_of_nonneg_left (le_trans (by
      rw [sum_coe_sort 𝒵 fun z => ∑ t ∈ range T, ‖It 𝒜 z t 𝒜.φ‖ ^ 2, sum_comm]
      exact sum_le_sum_of_subset_of_nonneg (range_subset_range.2 hT) fun _ _ _ => by positivity) B.all) m0))
  generalize min 1 (2 * √p + p) * Q = m at *
  have k := L.free_sum (fun t (x : 𝒵 × Lab) => pj (fun b => b.2 x.1 ∈ S x.1) (Λ.rest L x.1 x.2 t)) (fun t => cn t * √m)
    (aq := cq * √m) (fun t => mul_nonneg (s.c0 t) (Real.sqrt_nonneg _)) (mul_nonneg s.q0 (Real.sqrt_nonneg _))
    (fun t ht x b hb c => by
      have dp : L.Dep t fun a => ∃ n, d ≤ n ∧ L.Qu n t a := fun a a' e ⟨n, h, k⟩ => ⟨n, h, L.Qu_dep n t a a' e k⟩
      have e := Λ.rest_c L dp x.1 (S x.1) x.2
      rw [show asked L x.1 (t + 1) = Xt L x.1 (t + 1) 𝒜.φ from rfl, L.Xt_c dp _ (Nat.le_succ t), norm_eq_zero.1
        (pj_zero (v := 𝒜.φ) fun b hb ⟨n, h, k⟩ => (L.Qu_lt k (L.unset b hb) ht).not_ge h)] at e
      by_contra n
      exact hb (by simpa [pj_ap, show ∃ n, d ≤ n ∧ L.Qu n t b.1 from ⟨_, not_lt.1 n, c, rfl⟩] using congrArg (· b) e))
    (fun t ht => by
      rw [Fintype.sum_prod_type, mul_pow, Real.sq_sqrt g0]
      simp only [Λ.rest_c L (L.set_dep t)]
      refine (sum_le_sum fun (z : 𝒵) _ => Λ.jump_on L (L.set_dep t) ht z (s.set t ht z) _).trans ((mul_sum _ _ _).ge.trans
        (mul_le_mul_of_nonneg_left (le_trans (sum_le_sum fun z _ => ?_) (ms none (t + 1) ht)) (sq_nonneg _)))
      rw [pj_true (p := fun b : Bas A Pt Val => ∀ j ∈ (none : Option ℕ), L.Rn j (t + 1) b.1) fun _ _ h => nomatch h]
      exact ((pj_proj _).le _).trans (le_add_of_nonneg_left (by positivity)))
    fun n => by
      rw [mul_pow, Real.sq_sqrt g0]
      simp only [Fintype.sum_prod_type, fun t => Λ.rest_c L (L.Qu_dep n t)]
      refine (sum_le_sum fun t ht => sum_le_sum fun (z : 𝒵) _ => Λ.jump_on L (L.Qu_dep n t) (mem_range.1 ht) z
        (fun v h => s.unset t (mem_range.1 ht) z v fun b hb => (h b hb).1) _).trans ?_
      simp only [← mul_sum]
      refine mul_le_mul_of_nonneg_left (sum_comm.le.trans (le_trans (sum_le_sum fun z _ => ?_) (ms (some n) 𝒜.q le_rfl)))
        (sq_nonneg _)
      simp only [Option.mem_def, Option.some.injEq, exists_eq_left']
      exact le_add_of_nonneg_right (sq_nonneg _)
  rw [← sum_mul, ← mul_assoc, ← add_mul, mul_pow, Real.sq_sqrt g0, Fintype.sum_prod_type] at k
  rw [← sum_coe_sort]
  simpa only [map_sum] using k
theorem forksF [Nonempty Val] {rb e g p q Q : ℝ} {qc : ℕ} (hr : 0 < qc + rb) (hg : 0 < g) (e0 : 0 ≤ e) {𝒵 : Finset Pt}
    (B : L.Mean 𝒵 q qc Q) {cn : ℕ → ℝ} {cq : ℝ} (s : Λ.Split L cn cq) (hq : q ≤ d * g ^ 2) (ok : Pt → Lab → Finset Val) (hok : ∀ z l, (ok z l).Nonempty)
    (ok0 : Pt → Finset Val) (h0 : ∀ z l, ok z l ⊆ ok0 z) (p0 : 0 ≤ p) (hp : ∀ z, ((ok0 z).card : ℝ) ≤ p * Fintype.card Val)
    (acc : Pt → Lab → Bas A Pt Val → Prop) (shows : Pt → A → Prop)
    (hshow : ∀ a, ((𝒵.filter fun z => shows z a).card : ℝ) ≤ rb)
    (hz : ∀ z l b, acc z l b → shows z b.1 → b.2 z ∈ ok z l)
    {τ w : Pt → Lab → ℝ} {cb : ℝ} (t0 : ∀ z l, 0 < τ z l) (w0 : ∀ z l, 0 ≤ w z l) (w1 : ∀ z l, w z l ≤ cb) (c0 : 0 ≤ cb)
    (he : ∀ z l, w z l * (τ z l * dens (ok z) l) ≤ e) :
    ∑ z ∈ 𝒵, ∑ l, w z l * ev ((fw L hr hg z).filt (pj fun b => acc z l b ∧ shows z b.1) (cell z (avg (ok z l))) (τ z l))
      (Λ.M z l 𝒜.φ) ≤ e * (2 * d * g + √(qc + rb)) ^ 2
        + cb * ((∑ t ∈ range 𝒜.q, cn t + d * cq) ^ 2 * (min 1 (2 * √p + p) * Q)) := by
  have hsq := Real.sqrt_pos.2 hr
  have m0 : 0 ≤ min 1 (2 * √p + p) := le_min one_pos.le (by positivity)
  refine (Finset.sum_le_sum fun z hz' => Λ.site L hr hg (B.use z hz') (hok z) (t0 z) (w0 z) (w1 z) e0 (he z) (acc z)
    (shows z) (hz z) (h0 z)).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, sq (_ + _)]
  refine add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) e0)
    (mul_le_mul_of_nonneg_left (Λ.rest_free L B s p0 hp) c0)
  have cnt : ∀ (r : Pt → Bas A Pt Val → Prop) (k : ℝ), (∀ b, 𝒜.φ b ≠ 0 → ((𝒵.filter fun z => r z b).card : ℝ) ≤ k) →
      ∑ z ∈ 𝒵, ‖pj (r z) 𝒜.φ‖ ^ 2 ≤ k := fun r k h => by
    simp only [pj_norm]
    rw [Finset.sum_comm, ← mul_one k, ← 𝒜.φ_norm, reg_norm, Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    by_cases hb : 𝒜.φ b = 0
    · simp [hb]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (h b hb) (sq_nonneg _)
  have k1 := cnt (fun z b => ¬ L.No z 𝒜.q b.1) qc fun b hb => Nat.cast_le.2 (le_trans (Finset.card_le_card fun z h => by
    simpa [No] using h) (B.few b hb))
  have k3 := cnt (fun z b => shows z b.1) rb fun b _ => by convert hshow b.1
  have k2 : ∑ z ∈ 𝒵, ∑ n : Fin d, ∑ t : Fin 𝒜.q, ‖It 𝒜 z t (pj (fun b => L.Qu n t b.1) 𝒜.φ)‖ ^ 2 ≤ q := by
    refine le_trans ?_ (Finset.sum_comm.le.trans B.quant)
    refine Finset.sum_le_sum fun z _ => Finset.sum_comm.le.trans ?_
    rw [← Fin.sum_univ_eq_sum_range fun t => ‖It 𝒜 z t (pj (fun b => L.cl t b.1 = none) 𝒜.φ)‖ ^ 2]
    refine Finset.sum_le_sum fun t _ => le_trans (le_of_eq (Finset.sum_congr rfl fun n _ => ?_))
      ((pj_orth (p := fun (n : Fin d) (b : Bas A Pt Val) => L.Qu n t b.1)
        fun n n' b h k => Fin.ext (h.2.symm.trans k.2)).sum_le univ _)
    rw [L.It_c (L.Qu_dep n t), ← Module.End.mul_apply (pj _), pj_mul_of fun b h => h.1]
  simp only [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum]
  have k4 := div_le_div_of_nonneg_right (add_le_add k1 k3) hsq.le
  rw [Real.div_sqrt, add_div] at k4
  have k5 := (div_le_iff₀ hg).2 (k2.trans (hq.trans_eq (show d * g ^ 2 = d * g * g by ring)))
  linarith
theorem badF [Nonempty Val] {rb ϵ g p q Q : ℝ} {qc : ℕ} (hr : 0 < qc + rb) (hg : 0 < g) (hϵ : 0 ≤ ϵ) {𝒵 : Finset Pt} (B : L.Mean 𝒵 q qc Q)
    {cn : ℕ → ℝ} {cq : ℝ} (s : Λ.Split L cn cq)
    (hq : q ≤ d * g ^ 2) (shows : Pt → A → Prop) (hshow : ∀ a, ((𝒵.filter fun z => shows z a).card : ℝ) ≤ rb)
    (ok0 : Pt → Finset Val) (ne : ∀ z, (ok0 z).Nonempty) (p0 : 0 ≤ p) (hp : ∀ z, ((ok0 z).card : ℝ) ≤ p * Fintype.card Val)
    (Bad : Pt → Lab → Finset Val) (sub : ∀ z l, Bad z l ⊆ ok0 z) (hB : ∀ z l, ((Bad z l).card : ℝ) ≤ ϵ * Fintype.card Val) :
    ‖pj (fun b => ∃ z ∈ 𝒵, shows z b.1 ∧ b.2 z ∈ Bad z (Λ.lab z b)) 𝒜.φ‖ ^ 2
      ≤ ((2 * d * g + √(qc + rb)) * √ϵ + √((∑ t ∈ range 𝒜.q, cn t + d * cq) ^ 2 * (min 1 (2 * √p + p) * Q))) ^ 2 := by
  have hs := Real.sqrt_pos.2 hr
  have Q0 := B.Q0
  refine opt_tau (by positivity) hϵ (by positivity) fun τ hτ => ?_
  have cv : (0 : ℝ) < Fintype.card Val := by exact_mod_cast Fintype.card_pos
  have dp := fun z => QuantumRewinding.dens_pos (ne z)
  have k := Λ.forksF L hr hg hτ.le B s hq (fun z _ => ok0 z) (fun z _ => ne z) ok0 (fun _ _ => Subset.rfl) p0 hp
    (fun z _ b => b.2 z ∈ ok0 z) shows hshow (fun _ _ _ h _ => h) (τ := fun z _ => τ / QuantumRewinding.dens ok0 z) (w := fun _ _ => 1)
    (cb := 1) (fun z _ => div_pos hτ (dp z)) (fun _ _ => one_pos.le) (fun _ _ => le_rfl) one_pos.le
    fun z _ => ((one_mul _).trans (div_mul_cancel₀ _ (dp z).ne')).le
  simp only [one_mul] at k
  refine le_trans ?_ (mul_le_mul_of_nonneg_left k (by positivity))
  rw [← Finset.sum_coe_sort, ← Fintype.sum_prod_type', Finset.mul_sum]
  refine (pj_union (r := fun (x : 𝒵 × Lab) b =>
    (b.2 x.1 ∈ Bad x.1 x.2 ∧ b.2 x.1 ∈ ok0 x.1 ∧ shows x.1 b.1) ∧ Λ.lab x.1 b = x.2)
    (fun b ⟨z, hz, h1, h2⟩ => ⟨(⟨z, hz⟩, _), ⟨h2, sub _ _ h2, h1⟩, rfl⟩) _).trans (Finset.sum_le_sum fun x _ => ?_)
  have := bad_challenge (LayerBudget.fw_diag L hr hg x.1) x.1 (ne x.1) (Bad x.1 x.2) (ε := ϵ / QuantumRewinding.dens ok0 x.1)
    (div_pos hτ (dp x.1)) ((Nat.cast_le.2 (Finset.card_le_card inter_subset_right)).trans ((hB _ _).trans_eq (by
      have : (0 : ℝ) < (ok0 x.1).card := by exact_mod_cast (ne x.1).card_pos
      rw [QuantumRewinding.dens]; field_simp)))
    (fun b => b.2 x.1 ∈ ok0 x.1 ∧ shows x.1 b.1) (Λ.M x.1 x.2 𝒜.φ)
  rw [pj_mul, (pj_proj _).ev_eq, ev_smul, div_div_div_cancel_right₀ (dp x.1).ne'] at this
  rw [← pj_mul]; exact this
end Labels

end QueryEngine.LayerBudget
