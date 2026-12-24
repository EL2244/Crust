import QuantumRewinding.ClockForks
import QuantumEngine.ClockFilters
import QuantumEngine.QueryLayerForks
/-! The mass bound. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset
open QuantumRewinding hiding Flags
noncomputable section
namespace QueryEngine.LayerBudget

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

theorem zstep {Q Q' Z I : E →ₗ[ℂ] E} (hQ : Proj Q) (hQ' : Proj Q') (hZ : Proj Z) (hI : Proj I) {p : ℝ} (p0 : 0 ≤ p)
    (p1 : p ≤ 1) (e : Q * Z * Q = (p : ℂ) • Q) (e' : Q' * Z * Q' = (p : ℂ) • Q') (k : Q - Q' = (Q - Q') * I)
    (c : Commute Q I) (cz : Commute Z I) (x : E) : ‖Z ((1 - Q') x)‖ ^ 2 ≤ ‖Z ((1 - Q) x)‖ ^ 2 + 2 * √p * ‖I x‖ ^ 2 := by
  have k1 : (1 - Q') * (1 - I) = (1 - Q) * (1 - I) := by
    rw [← sub_eq_zero, ← sub_mul, sub_sub_sub_cancel_left, mul_sub, mul_one, ← k, sub_self]
  have c1 : Commute (Z * (1 - Q)) (1 - I) :=
    (Commute.one_right _).sub_right (cz.mul_left ((Commute.one_left _).sub_left c))
  have k2 : (1 - Q') * Z * (1 - Q') - (1 - Q) * Z * (1 - Q) = ((1 - Q') * Z * (1 - Q') - (1 - Q) * Z * (1 - Q)) * I := by
    rw [← sub_eq_zero, ← mul_one_sub, sub_mul, mul_assoc _ (1 - Q') (1 - I), k1, sub_eq_zero]
    calc _ = (1 - Q') * (Z * (1 - Q) * (1 - I)) := by noncomm_ring
      _ = (1 - Q) * (Z * (1 - Q) * (1 - I)) := by rw [c1.eq, ← mul_assoc, k1, mul_assoc]
      _ = _ := by noncomm_ring
  have sy := (hZ.pos.sandwich hQ'.compl.sym).sym.sub (hZ.pos.sandwich hQ.compl.sym).sym
  have k' := congrArg LinearMap.adjoint k2
  rw [adj_mul, sym_adj sy, sym_adj hI.sym] at k'
  have k3 := ev_comm hI (k'.symm.trans k2) x
  rw [← k'] at k3
  simp only [ev_sub, ev_sandwich hQ.compl.sym, ev_sandwich hQ'.compl.sym, hZ.ev_eq] at k3
  linarith [(abs_le.1 (zspan hQ hZ p0 p1 e (I x))).1, (abs_le.1 (zspan hQ' hZ p0 p1 e' (I x))).2]
/-- The triangle inequality with weights. -/
theorem wtri {ι : Type} [Fintype ι] (α : ι → ℝ) (α0 : ∀ i, 0 ≤ α i) (x y : ι → E) {a b : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b)
    (h : ∑ i, α i * ‖x i‖ ^ 2 ≤ a ^ 2) (k : ∑ i, α i * ‖y i‖ ^ 2 ≤ b ^ 2) : ∑ i, α i * ‖x i + y i‖ ^ 2 ≤ (a + b) ^ 2 := by
  have := tri (univ : Finset Bool) (fun t i => ((√(α i) : ℝ) : ℂ) • if t then x i else y i) (fun t => if t then a else b)
    (fun t _ => by split_ifs; exacts [a0, b0]) (fun t _ => by
      cases t
      · simpa only [Bool.false_eq_true, if_false, nsmul, Real.sq_sqrt (α0 _)] using k
      · simpa only [if_true, nsmul, Real.sq_sqrt (α0 _)] using h)
  simpa only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false, ← smul_add, nsmul, Real.sq_sqrt (α0 _)] using this
theorem capp {X Y : E →ₗ[ℂ] E} (c : Commute X Y) (x : E) : X (Y x) = Y (X x) := LinearMap.congr_fun c x

open Classical Flags
variable {A Pt Val : Type} [Fintype A] [Fintype Pt] [DecidableEq Pt] [Fintype Val] [DecidableEq Val]
  {𝒜 : Lay A Pt Val} {d : ℕ} (L : Flags 𝒜 d)
/-- Qu: query t+1 is one of the first d with unset flag.  pZ: the cell at z has a value in S. -/
def pQu (t : ℕ) : Sp A Pt Val →ₗ[ℂ] Sp A Pt Val := pj fun b => ∃ n : Fin d, L.Qu n t b.1
def pFi (z : Pt) (t : ℕ) : Sp A Pt Val →ₗ[ℂ] Sp A Pt Val := pj fun b => L.Fi z t b.1
def pNo (z : Pt) (t : ℕ) : Sp A Pt Val →ₗ[ℂ] Sp A Pt Val := pj fun b => L.No z t b.1
def pZ (z : Pt) (S : Finset Val) : Sp A Pt Val →ₗ[ℂ] Sp A Pt Val := pj fun b => b.2 z ∈ S
theorem Z_proj (z : Pt) (S : Finset Val) : Proj (pZ (A := A) z S) := pj_proj _
theorem No_proj (z : Pt) (t : ℕ) : Proj (pNo L z t) := pj_proj _
theorem Fi_proj (z : Pt) (t : ℕ) : Proj (pFi L z t) := pj_proj _
theorem It_proj (z : Pt) (t : ℕ) : Proj (It 𝒜 z t) := fr_proj (uA 𝒜 t) (pj_proj _)
theorem No_Z (z : Pt) (t : ℕ) (S : Finset Val) : Commute (pNo L z t) (pZ z S) := pj_comm _ _
theorem Fi_Z (z : Pt) (t : ℕ) (S : Finset Val) : Commute (pFi L z t) (pZ z S) := pj_comm _ _
theorem Qu_At {t t' : ℕ} (h : t ≤ t') : Commute (pQu L t) (At 𝒜.U 𝒜.O 𝒜.q t') :=
  L.At_comm (p := fun a => ∃ n : Fin d, L.Qu n t a) h fun a a' e ⟨n, k⟩ => ⟨n, L.Qu_dep _ _ a a' e k⟩
theorem Fi_At (z : Pt) {t t' : ℕ} (h : t ≤ t') : Commute (pFi L z t) (At 𝒜.U 𝒜.O 𝒜.q t') :=
  L.At_comm (p := L.Fi z t) h fun a a' e k => ⟨L.No_dep z t a a' (fun i hi => e i (by omega)) k.1, L.Hit_dep z t a a' e k.2⟩
theorem No_At (z : Pt) {t t' : ℕ} (h : t ≤ t' + 1) : Commute (pNo L z t) (At 𝒜.U 𝒜.O 𝒜.q t') :=
  L.At_comm (p := L.No z t) (t := t') le_rfl fun a a' e => L.No_dep z t a a' fun i hi => e i (by omega)
theorem Z_At (z : Pt) (S : Finset Val) (t : ℕ) : Commute (pZ z S) (At 𝒜.U 𝒜.O 𝒜.q t) :=
  run_comm (fun _ => pj_ctrl (fun g => g z ∈ S) _) (fun _ => pj_ctrl (fun g => g z ∈ S) _) _ _
theorem A_cell (p : A → Prop) (z : Pt) (m : Matrix Val Val ℂ) : Commute (pj fun b : Bas A Pt Val => p b.1) (cell z m) :=
  pj_cell_comm _ _ _ fun _ _ _ => Iff.rfl
theorem No_Q (z : Pt) {t s : ℕ} (h : t ≤ s + 1) : Commute (pNo L z t) (Qt 𝒜 z s) :=
  fr_comm (uA 𝒜 s) (No_At L z h) (A_cell (L.No z t) _ _)
theorem Fi_Q (z : Pt) (s : ℕ) : Commute (pFi L z s) (Qt 𝒜 z s) := fr_comm (uA 𝒜 s) (Fi_At L z le_rfl) (A_cell (L.Fi z s) _ _)
theorem No_split (z : Pt) (t : ℕ) : pNo L z t = pFi L z t + pNo L z (t + 1) := by
  rw [pNo, pj_split (fun b : Bas A Pt Val => L.No z t b.1) fun b => L.Hit z t b.1,
    pj_congr (p := fun b : Bas A Pt Val => L.No z t b.1 ∧ ¬ L.Hit z t b.1) (q := fun b => L.No z (t + 1) b.1)
      fun b => Nat.forall_lt_succ_right.symm]; rfl
theorem No_zero (z : Pt) : pNo L z 0 = 1 := pj_true fun _ i hi => absurd hi (Nat.not_lt_zero i)
theorem No_sum (z : Pt) (t : ℕ) : pNo L z t + ∑ s ∈ range t, pFi L z s = 1 := by
  induction t with
  | zero => simp [No_zero]
  | succ t ih => rw [sum_range_succ, ← ih, No_split L z t]; abel
theorem NF_orth (z : Pt) (t : ℕ) : Orth fun i : Option (Fin t) => i.elim (pNo L z t) fun s => pFi L z s := by
  have := pj_orth (p := fun (i : Option (Fin t)) (b : Bas A Pt Val) => i.elim (L.No z t b.1) fun s => L.Fi z s b.1)
    fun i j b h k => by
      cases i <;> cases j
      exacts [rfl, absurd k.2 (h _ (Fin.is_lt _)), absurd h.2 (k _ (Fin.is_lt _)),
        congrArg some (Fin.ext (L.Ev_uniq (τ := none) h k))]
  convert this using 2 with i
  cases i <;> rfl
theorem Qu_sum (n : ℕ) (y : Sp A Pt Val) : ∑ t ∈ range n, ‖pQu L t y‖ ^ 2 ≤ ((min d n : ℕ) : ℝ) * ‖y‖ ^ 2 := by
  rw [← Fin.sum_univ_eq_sum_range fun t => ‖pQu L t y‖ ^ 2]
  refine pj_count (fun (t : Fin n) (b : Bas A Pt Val) => ∃ m : Fin d, L.Qu m t b.1) (fun b => ?_) y
  refine Nat.cast_le.2 (le_min ?_ ((card_le_univ _).trans (by simp)))
  refine le_trans (card_le_card_of_injOn (fun t => ((range t.1).filter fun i => L.cl i b.1 = none).card) (fun t ht => ?_)
    fun t ht t' ht' e => ?_) (card_range d).le
  · simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at ht
    obtain ⟨m, k⟩ := ht
    exact mem_coe.2 (Finset.mem_range.2 (k.2.trans_lt m.2))
  · simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at ht ht'
    obtain ⟨m, k⟩ := ht
    obtain ⟨m', k'⟩ := ht'
    rcases lt_trichotomy t.1 t'.1 with l | l | l
    exacts [absurd (L.Qu_lt k (e.symm.trans k.2).le l) (lt_irrefl _), Fin.ext l,
      absurd (L.Qu_lt k' (e.trans k'.2).le l) (lt_irrefl _)]
/-- I_t No_{t+1} φ. -/
def Yt (z : Pt) (t : ℕ) : Sp A Pt Val := It 𝒜 z t (pNo L z (t + 1) 𝒜.φ)
theorem Qu_Y {z : Pt} (us : L.Use z) {t : ℕ} (ht : t < 𝒜.q) : pQu L t (Yt L z t) = Yt L z t := by
  rw [Yt, pNo, ← L.y_sum us ht, map_sum]
  exact sum_congr rfl fun n _ => LinearMap.congr_fun (pj_mul_of' fun b k => ⟨n, k⟩) _
theorem Y_sum {𝒵 : Finset Pt} (us : ∀ z ∈ 𝒵, L.Use z) {t k : ℕ} (ht : t < 𝒜.q) (h : ∀ a, (𝒵 ∩ 𝒜.asks t a).card ≤ k) :
    ∑ z ∈ 𝒵, ‖Yt L z t‖ ^ 2 ≤ k * ‖pj (fun b => L.cl t b.1 = none) 𝒜.φ‖ ^ 2 := by
  refine le_trans (sum_le_sum fun z hz => ?_) ((It_sum 𝒵 t h (pQu L t 𝒜.φ)).trans (mul_le_mul_of_nonneg_left
    ((pj_proj _).le_of (pj_proj _) (pj_mul_of' fun b ⟨_, k⟩ => k.1) _) (Nat.cast_nonneg _)))
  rw [← Qu_Y L (us z hz) ht, Yt, capp (X := pQu L t) (Y := It 𝒜 z t) (fr_comm (uA 𝒜 t) (Qu_At L le_rfl) (pj_comm _ _)),
    capp (X := pQu L t) (Y := pNo L z (t + 1)) (pj_comm _ _),
    ← capp (X := pNo L z (t + 1)) (Y := It 𝒜 z t) (fr_comm (uA 𝒜 t) (No_At L z le_rfl) (pj_comm _ _))]
  exact (pj_proj _).le _
theorem Y_tot {𝒵 : Finset Pt} {q qc Q : ℕ} {ϖ : ℕ → ℕ} (B : L.Bud 𝒵 q qc Q) (hw : ∀ t a, (𝒵 ∩ 𝒜.asks t a).card ≤ ϖ t) {t : ℕ}
    (ht : t ≤ 𝒜.q) : ∑ z : 𝒵, ∑ s ∈ range t, ‖Yt L z s‖ ^ 2 ≤ ((min q (∑ s ∈ range t, ϖ s) : ℕ) : ℝ) := by
  rw [Finset.sum_coe_sort 𝒵 fun z => ∑ s ∈ range t, ‖Yt L z s‖ ^ 2, sum_comm, Nat.cast_min]
  refine le_min ?_ ((sum_le_sum fun s hs => (Y_sum L B.use ((Finset.mem_range.1 hs).trans_le ht) (hw s)).trans
    (mul_le_of_le_one_right (Nat.cast_nonneg _) (((pj_proj _).le _).trans_eq 𝒜.φ_norm))).trans_eq (Nat.cast_sum _ _).symm)
  obtain ⟨wd, w1, -, w3⟩ := B.wd
  refine ((sum_le_sum fun s hs => Y_sum L B.use ((Finset.mem_range.1 hs).trans_le ht) (w1 s)).trans
    (sum_le_sum_of_subset_of_nonneg (range_subset_range.2 ht) fun _ _ _ => by positivity)).trans ?_
  simp only [pj_norm, Finset.mul_sum]
  rw [Finset.sum_comm, ← mul_one (q : ℝ), ← 𝒜.φ_norm, reg_norm, Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  by_cases hb : 𝒜.φ b = 0
  · simp [hb]
  simp only [mul_ite, mul_zero]
  rw [← Finset.sum_filter, ← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have := w3 b hb
  rw [← Nat.cast_sum]
  exact Nat.cast_le.2 (by convert this)
theorem Fi_tot {𝒵 : Finset Pt} {q qc Q : ℕ} (B : L.Bud 𝒵 q qc Q) {t : ℕ} (ht : t ≤ 𝒜.q) :
    ∑ z : 𝒵, ∑ s ∈ range t, ‖pFi L z s 𝒜.φ‖ ^ 2 ≤ qc := by
  have := pj_count (fun (x : 𝒵 × Fin t) (b : Bas A Pt Val) => L.Fi x.1 x.2 b.1 ∧ 𝒜.φ b ≠ 0) (c := qc) (fun b => by
    by_cases hb : 𝒜.φ b = 0
    · simp [hb]
    refine Nat.cast_le.2 (le_trans (card_le_card_of_injOn (fun x => x.1.1) (fun x hx => ?_) fun x hx y hy e => ?_) (B.few b hb))
    · simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hx ⊢
      exact ⟨x.1.2, x.2, x.2.2.trans_le ht, hx.1.2⟩
    · simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hx hy e
      exact Prod.ext (Subtype.ext e) (Fin.ext (L.Ev_uniq (τ := none) hx.1 (e ▸ hy.1)))) 𝒜.φ
  rw [𝒜.φ_norm, mul_one, Fintype.sum_prod_type] at this
  refine le_of_eq_of_le (sum_congr rfl fun z _ => ?_) this
  rw [← Fin.sum_univ_eq_sum_range fun s => ‖pFi L z s 𝒜.φ‖ ^ 2]
  exact sum_congr rfl fun s _ => by rw [pFi, pj_supp fun b hb => (and_iff_left hb).symm]
variable [Nonempty Val]
theorem Q_proj (z : Pt) (t : ℕ) : Proj (Qt 𝒜 z t) := fr_proj (uA 𝒜 t) (avg_proj z univ_nonempty)
theorem QZQ (z : Pt) (S : Finset Val) (t : ℕ) :
    Qt 𝒜 z t * pZ z S * Qt 𝒜 z t = ((S.card / Fintype.card Val : ℝ) : ℂ) • Qt 𝒜 z t := by
  rw [← fr_fix (uA 𝒜 t) (Z_At z S t), Qt, fr_mul (uA 𝒜 t), fr_mul (uA 𝒜 t), pZ, pj_cell, cell_mul, cell_mul, avg_diag,
    cell_smul, fr, fr, mul_smul_comm, smul_mul_assoc]
  congr 1; simp
theorem ZQ_le (z : Pt) (S : Finset Val) (t : ℕ) (x : Sp A Pt Val) :
    ‖pZ z S (Qt 𝒜 z t x)‖ ^ 2 ≤ S.card / Fintype.card Val * ‖x‖ ^ 2 := by
  rw [← (Z_proj z S).ev_eq, ← ev_sandwich (P := Qt 𝒜 z t) (Q_proj z t).sym, QZQ, ev_smul, (Q_proj z t).ev_eq]
  exact mul_le_mul_of_nonneg_left ((Q_proj z t).le x) (by positivity)
theorem drift (z : Pt) (S : Finset Val) : ∀ t ≤ 𝒜.q, ‖pNo L z t (pZ z S ((1 - Qt 𝒜 z t) 𝒜.φ))‖ ^ 2
    + ∑ s ∈ range t, ‖pFi L z s (pZ z S ((1 - Qt 𝒜 z s) 𝒜.φ))‖ ^ 2
    ≤ 2 * √(S.card / Fintype.card Val) * ∑ s ∈ range t, ‖Yt L z s‖ ^ 2 := by
  intro t ht
  induction t with
  | zero =>
    have := asked_zero L z
    rw [asked, ← pNo, No_zero] at this
    rw [show (1 - Qt 𝒜 z 0) 𝒜.φ = 0 from this]; simp
  | succ t ih =>
    have cv : (0 : ℝ) < Fintype.card Val := by exact_mod_cast Fintype.card_pos
    have mv : ∀ s, t ≤ s → pNo L z (t + 1) (pZ z S ((1 - Qt 𝒜 z s) 𝒜.φ)) = pZ z S ((1 - Qt 𝒜 z s) (pNo L z (t + 1) 𝒜.φ)) :=
      fun s hs => by
        rw [capp (No_Z L z _ S), capp ((Commute.one_right _).sub_right (No_Q L z (Nat.succ_le_succ hs)))]
    have st := zstep (p := S.card / Fintype.card Val) (Q_proj (𝒜 := 𝒜) z t) (Q_proj (𝒜 := 𝒜) z (t + 1)) (Z_proj z S) (It_proj (𝒜 := 𝒜) z t)
      (by positivity) ((div_le_one cv).2 (by exact_mod_cast card_le_univ S)) (QZQ z S t) (QZQ z S (t + 1))
      (fork_step 𝒜.uniU 𝒜.uniO (U := 𝒜.U) (O := 𝒜.O) ht (cell_ctrl z (avg univ) _) (𝒜.query_cell t z _))
      (fr_comm2 (uA 𝒜 t) (A_cell (fun a => z ∈ 𝒜.asks t a) _ _).symm) (fr_comm (uA 𝒜 t) (Z_At z S t) (pj_comm _ _))
      (pNo L z (t + 1) 𝒜.φ)
    have i := ih (by omega)
    rw [← (No_proj L z t).ev_eq, No_split, ev_add, (No_proj L z (t + 1)).ev_eq,
      (Fi_proj L z t).ev_eq, mv t le_rfl] at i
    rw [sum_range_succ, sum_range_succ, mv (t + 1) (by omega), mul_add, Yt.eq_def L z t]
    linarith
/-- The mass bound.  a z is the weight at z, S z the values with the zero bits, of density ς. -/
theorem mass {𝒵 : Finset Pt} {q qc Q : ℕ} {ϖ : ℕ → ℕ} (few : L.Bud 𝒵 q qc Q)
    (hw : ∀ t a, (𝒵 ∩ 𝒜.asks t a).card ≤ ϖ t) (S : Pt → Finset Val) (a : Pt → ℝ) (a0 : ∀ z, 0 ≤ a z)
    {A1 A2 : ℝ} (n1 : 0 ≤ A1) (n2 : 0 ≤ A2) (h1 : ∀ z ∈ 𝒵, a z * √(QuantumRewinding.dens S z) ≤ A1) (h2 : ∀ z ∈ 𝒵, a z * QuantumRewinding.dens S z ≤ A2)
    {t : ℕ} (ht : t ≤ 𝒜.q) :
    ∑ z : 𝒵, a z * ‖pZ z.1 (S z) (asked L z t)‖ ^ 2 ≤ (√(2 * ((min q (∑ s ∈ range t, ϖ s) : ℕ) : ℝ) * A1) + √(qc * A2)) ^ 2 := by
  have cF : ∀ z s x, pFi L z s (pZ z (S z) (Qt 𝒜 z s x)) = pZ z (S z) (Qt 𝒜 z s (pFi L z s x)) := fun z s x => by
    rw [capp (Fi_Z L z s _), capp (Fi_Q L z s)]
  have e : ∀ z, pZ z (S z) (asked L z t) = (∑ i : Option (Fin t), (i.elim (pNo L z t) fun s => pFi L z s)
      (pZ z (S z) ((1 - Qt 𝒜 z (i.elim t fun s => s)) 𝒜.φ))) + ∑ i : Option (Fin t), (i.elim (pNo L z t) fun s => pFi L z s)
      (i.elim 0 fun s => pZ z (S z) (Qt 𝒜 z s 𝒜.φ)) := fun z => by
    have s := LinearMap.congr_fun (No_sum L z t) (pZ z (S z) 𝒜.φ)
    rw [LinearMap.add_apply, LinearMap.sum_apply, ← Fin.sum_univ_eq_sum_range fun s => pFi L z s (pZ z (S z) 𝒜.φ),
      Module.End.one_apply] at s
    have c : pZ z (S z) (Qt 𝒜 z t (pNo L z t 𝒜.φ)) = pNo L z t (pZ z (S z) (Qt 𝒜 z t 𝒜.φ)) := by
      rw [capp (No_Z L z t _), capp (No_Q L z (Nat.le_succ t))]
    rw [asked, ← pNo, map_sub, c]
    simp only [Fintype.sum_option, Option.elim, LinearMap.sub_apply, Module.End.one_apply, map_sub, map_zero,
      sum_sub_distrib]
    nth_rw 1 [← s]; abel
  simp only [e]
  refine wtri _ (fun z => a0 _) _ _ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) ?_ ?_
  · rw [Real.sq_sqrt (by positivity)]
    refine (sum_le_sum (g := fun z : 𝒵 => 2 * A1 * ∑ s ∈ range t, ‖Yt L z s‖ ^ 2) fun z _ => ?_).trans ?_
    · rw [(NF_orth L z t).norm_mix, Fintype.sum_option]
      simp only [Option.elim]
      rw [Fin.sum_univ_eq_sum_range fun s => ‖pFi L z s (pZ z.1 (S z) ((1 - Qt 𝒜 z s) 𝒜.φ))‖ ^ 2]
      refine (mul_le_mul_of_nonneg_left (drift L z (S z) t ht) (a0 _)).trans ?_
      rw [← mul_assoc, mul_left_comm]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (h1 z z.2) two_pos.le) (by positivity)
    · rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left (Y_tot L few hw ht) (by positivity)).trans_eq (by ring)
  · rw [Real.sq_sqrt (by positivity)]
    refine (sum_le_sum (g := fun z : 𝒵 => A2 * ∑ s ∈ range t, ‖pFi L z s 𝒜.φ‖ ^ 2) fun z _ => ?_).trans ?_
    · rw [(NF_orth L z t).norm_mix, Fintype.sum_option]
      simp only [Option.elim, map_zero, norm_zero, zero_pow two_ne_zero, zero_add, cF]
      rw [← Fin.sum_univ_eq_sum_range fun s => ‖pFi L z s 𝒜.φ‖ ^ 2, mul_sum, mul_sum]
      refine sum_le_sum fun s _ => (mul_le_mul_of_nonneg_left (ZQ_le _ _ _ _) (a0 _)).trans ?_
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (h2 z z.2) (sq_nonneg _)
    · rw [← mul_sum, mul_comm]; exact mul_le_mul_of_nonneg_right (Fi_tot L few ht) n2

end QueryEngine.LayerBudget
