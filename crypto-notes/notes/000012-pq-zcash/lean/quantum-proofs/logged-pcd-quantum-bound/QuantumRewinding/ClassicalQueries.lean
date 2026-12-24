import QuantumRewinding.OracleCells
import QuantumRewinding.FillBoxes
/-! Classical queries. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset
noncomputable section
namespace QuantumRewinding

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

section mix
variable {ι : Type} [Fintype ι] {N W : ι → E →ₗ[ℂ] E}
/-- Σ N_i W_i: on the block N_i the frame is W_i. -/
def mix (N W : ι → E →ₗ[ℂ] E) : E →ₗ[ℂ] E := ∑ i, N i * W i
variable (o : Orth N) (c : ∀ i, N i * W i = W i * N i)
include o c
theorem mix_N (j : ι) : mix N W * N j = W j * N j := by
  rw [mix, Finset.sum_mul, Finset.sum_eq_single j (fun i _ ne => by rw [c, mul_assoc, o.orth _ _ ne, mul_zero]) (by simp),
    c, mul_assoc, (o.proj j).idem]
theorem mix_adj : (mix N W)† = mix N fun i => (W i)† := by
  rw [mix, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [c, adj_mul, sym_adj (o.proj i).sym]
theorem mix_uni (s : ∑ i, N i = 1) (u : ∀ i, Uni (W i)) : Uni (mix N W) := by
  have c' := fun i => comm_adj (o.proj i).sym (c i)
  constructor
  · rw [mix_adj o c, mix.eq_def N W, Finset.mul_sum, ← s]
    exact Finset.sum_congr rfl fun i _ => by rw [← mul_assoc, mix_N o c', ← c', mul_assoc, (u i).left, mul_one]
  · rw [mix_adj o c, mix.eq_def N fun i => (W i)†, Finset.mul_sum, ← s]
    exact Finset.sum_congr rfl fun i _ => by rw [← mul_assoc, mix_N o c, ← c, mul_assoc, (u i).right, mul_one]
theorem mix_fr {P : E →ₗ[ℂ] E} (j : ι) (k : N j * P = P * N j) (x : E) :
    fr (mix N W) P (N j x) = fr (W j) P (N j x) := by
  have c' := fun i => comm_adj (o.proj i).sym (c i)
  show (mix N W * P * (mix N W)† * N j) x = (W j * P * (W j)† * N j) x
  rw [mix_adj o c, mul_assoc, mix_N o c', mul_assoc (W j * P), ← c', ← mul_assoc, ← mul_assoc, mul_assoc _ P, mul_assoc _ P,
    ← k, ← mul_assoc, ← mul_assoc, mix_N o c]
end mix

theorem run_comm' {U O : ℕ → E →ₗ[ℂ] E} {D : E →ₗ[ℂ] E} (k : ℕ) : ∀ t,
    (∀ s, t ≤ s → s < t + k → Commute D (O s) ∧ Commute D (U (s + 1))) → Commute D (run U O t k) := by
  induction k with
  | zero => intro t _; exact Commute.one_right D
  | succ k ih =>
    intro t h
    exact (ih (t + 1) fun s a b => h s (by omega) (by omega)).mul_right
      ((h t le_rfl (by omega)).2.mul_right (h t le_rfl (by omega)).1)
section pj
open Classical
variable {B : Type} [Fintype B]
theorem pj_supp {p q : B → Prop} {x : Reg B ℂ} (h : ∀ b, x b ≠ 0 → (p b ↔ q b)) : pj p x = pj q x := by
  ext b; rw [pj_ap, pj_ap]
  by_cases e : x b = 0
  · simp [e]
  · simp [h b e]
theorem pj_split (p q : B → Prop) : pj p = pj (fun b => p b ∧ q b) + pj fun b => p b ∧ ¬ q b := by
  ext x b; simp only [LinearMap.add_apply, PiLp.add_apply, pj_ap]
  by_cases p b <;> by_cases q b <;> simp [*]
theorem com_dep {V : Type} [Fintype V] {X : Reg B ℂ →ₗ[ℂ] Reg B ℂ} (f : ℕ → B → V) (t : ℕ)
    (hc : ∀ i < t, ∀ v, Commute (pj fun b => f i b = v) X) {p : B → Prop}
    (hp : ∀ b b', (∀ i < t, f i b = f i b') → p b → p b') : Commute (pj p) X := by
  have a : ∀ (w : Fin t → V) (s : Finset (Fin t)), Commute (pj fun b => ∀ i ∈ s, f i b = w i) X := fun w s => by
    induction s using Finset.induction_on with
    | empty => rw [pj_true (by simp)]; exact Commute.one_left X
    | insert i s _ ih => simp only [Finset.forall_mem_insert, ← pj_mul]; exact (hc i i.2 _).mul_left ih
  rw [pj_congr (q := fun b => ∃ w ∈ univ.filter fun w : Fin t → V => ∃ b', (∀ i, f i.1 b' = w i) ∧ p b',
    ∀ i ∈ (univ : Finset (Fin t)), f i b = w i) fun b => ⟨fun h => ⟨fun i => f i b, mem_filter.2 ⟨mem_univ _, b,
      fun _ => rfl, h⟩, fun _ _ => rfl⟩, fun ⟨w, hw, e⟩ => by
        obtain ⟨b', e', h⟩ := (mem_filter.1 hw).2
        exact hp b' b (fun i hi => (e' ⟨i, hi⟩).trans (e ⟨i, hi⟩ (mem_univ _)).symm) h⟩,
    ← pj_sum _ fun w _ w' _ b e e' => funext fun i => (e i (mem_univ _)).symm.trans (e' i (mem_univ _))]
  exact Commute.sum_left _ _ _ fun w _ => a w univ
end pj

section flags
open Classical
variable {A Pt Val : Type} [Fintype A] [Fintype Pt] [DecidableEq Pt] [Fintype Val] [DecidableEq Val]
/-- Flags for an adversary with 𝒜.q queries in all.  cl t is the register of query t+1: none if the flag is unset,
some z if it is set and the address is z.  That query and all later operations are diagonal in it. -/
structure Flags (𝒜 : Adv A Pt Val) (q qc : ℕ) where
  cl : ℕ → A → Option Pt
  diag : ∀ i t, i ≤ t → t < 𝒜.q → ∀ v, Commute (pj fun b : Bas A Pt Val => cl i b.1 = v) (𝒜.O t) ∧
    Commute (pj fun b : Bas A Pt Val => cl i b.1 = v) (𝒜.U (t + 1))
  use : ∀ t a z, cl t a = some z → 𝒜.addr t a = z
  set : ∀ b, 𝒜.φ b ≠ 0 → ((range 𝒜.q).filter fun t => cl t b.1 ≠ none).card ≤ qc
  unset : ∀ b, 𝒜.φ b ≠ 0 → ((range 𝒜.q).filter fun t => cl t b.1 = none).card ≤ q

namespace Flags
variable {𝒜 : Adv A Pt Val} {q qc : ℕ} (L : Flags 𝒜 q qc)
def No (z : Pt) (t : ℕ) (a : A) : Prop := ∀ i < t, L.cl i a ≠ some z
def Fi (z : Pt) (t : ℕ) (a : A) : Prop := L.No z t a ∧ L.cl t a = some z
def Qu (n t : ℕ) (a : A) : Prop := L.cl t a = none ∧ ((range t).filter fun i => L.cl i a = none).card = n
/-- The event that names query t+1 in a frame, and the time to which the frame rewinds. -/
def Ev (z : Pt) : Option (Fin q × Bool) → ℕ → A → Prop
  | none => L.Fi z
  | some x => L.Qu x.1
def tm : Option (Fin q × Bool) → ℕ → ℕ
  | some (_, true), t => t + 1
  | _, t => t
def N (z : Pt) (τ : Option (Fin q × Bool)) (i : Option (Fin 𝒜.q)) : Sp A Pt Val →ₗ[ℂ] Sp A Pt Val :=
  pj fun b => i.elim (∀ t : Fin 𝒜.q, ¬ L.Ev z τ t b.1) fun t => L.Ev z τ t b.1
def W (𝒜 : Adv A Pt Val) (τ : Option (Fin q × Bool)) (i : Option (Fin 𝒜.q)) : Sp A Pt Val →ₗ[ℂ] Sp A Pt Val :=
  i.elim 1 fun t => At 𝒜.U 𝒜.O 𝒜.q (tm τ t)
theorem At_comm {p : A → Prop} {t t' : ℕ} (h : t ≤ t') (hp : ∀ a a', (∀ i < t + 1, L.cl i a = L.cl i a') → p a → p a') :
    Commute (pj fun b : Bas A Pt Val => p b.1) (At 𝒜.U 𝒜.O 𝒜.q t') :=
  com_dep (fun i b => L.cl i b.1) (t + 1) (fun i hi v => run_comm' _ _ fun s a b => L.diag i s (by omega) (by omega) v)
    fun b b' => hp b.1 b'.1
theorem No_dep (z : Pt) (t : ℕ) (a a' : A) (e : ∀ i < t, L.cl i a = L.cl i a') (h : L.No z t a) : L.No z t a' :=
  fun i hi => e i hi ▸ h i hi
theorem Qu_dep (n t : ℕ) (a a' : A) (e : ∀ i < t + 1, L.cl i a = L.cl i a') (h : L.Qu n t a) : L.Qu n t a' :=
  ⟨e t (by omega) ▸ h.1, by
    rw [← h.2]; congr 1
    exact Finset.filter_congr fun i hi => by rw [e i (by have := mem_range.1 hi; omega)]⟩
theorem Qu_lt {n n' t t' : ℕ} {a : A} (h : L.Qu n t a) (e : ((range t').filter fun i => L.cl i a = none).card ≤ n')
    (lt : t < t') : n < n' := by
  refine lt_of_lt_of_le (h.2 ▸ Finset.card_lt_card ⟨Finset.filter_subset_filter _ (range_subset_range.2 lt.le), fun s => ?_⟩) e
  simpa using (mem_filter.1 (s (mem_filter.2 ⟨mem_range.2 lt, h.1⟩))).1
theorem Ev_uniq {z : Pt} {τ : Option (Fin q × Bool)} {t t' : ℕ} {a : A} (h : L.Ev z τ t a) (h' : L.Ev z τ t' a) : t = t' := by
  rcases lt_trichotomy t t' with l | l | l
  · cases τ; exacts [absurd h.2 (h'.1 t l), absurd (L.Qu_lt h h'.2.le l) (lt_irrefl _)]
  · exact l
  · cases τ; exacts [absurd h'.2 (h.1 t' l), absurd (L.Qu_lt h' h.2.le l) (lt_irrefl _)]
theorem N_uq (z : Pt) (τ : Option (Fin q × Bool)) (i j : Option (Fin 𝒜.q)) (b : Bas A Pt Val)
    (h : i.elim (∀ t : Fin 𝒜.q, ¬ L.Ev z τ t b.1) fun t => L.Ev z τ t b.1)
    (k : j.elim (∀ t : Fin 𝒜.q, ¬ L.Ev z τ t b.1) fun t => L.Ev z τ t b.1) : i = j := by
  cases i <;> cases j
  exacts [rfl, absurd k (h _), absurd h (k _), congrArg some (Fin.ext (L.Ev_uniq h k))]
theorem N_orth (z : Pt) (τ : Option (Fin q × Bool)) : Orth (L.N z τ) := pj_orth (L.N_uq z τ)
theorem N_sum (z : Pt) (τ : Option (Fin q × Bool)) : ∑ i, L.N z τ i = 1 :=
  (pj_sum univ fun i _ j _ => L.N_uq z τ i j).trans (pj_true fun b => by
    by_cases h : ∃ t : Fin 𝒜.q, L.Ev z τ t b.1
    · exact ⟨some h.choose, mem_univ _, h.choose_spec⟩
    · exact ⟨none, mem_univ _, not_exists.1 h⟩)
theorem N_W (z : Pt) (τ : Option (Fin q × Bool)) (i : Option (Fin 𝒜.q)) : L.N z τ i * W 𝒜 τ i = W 𝒜 τ i * L.N z τ i := by
  cases i with
  | none => exact Commute.one_right _
  | some t =>
    refine L.At_comm (p := L.Ev z τ t) (t := t) (by rcases τ with _ | ⟨_, _ | _⟩ <;> simp [tm]) fun a a' e h => ?_
    cases τ
    exacts [⟨L.No_dep z t a a' (fun i hi => e i (by omega)) h.1, e t (by omega) ▸ h.2⟩, L.Qu_dep _ _ a a' e h]
theorem W_uni (τ : Option (Fin q × Bool)) (i : Option (Fin 𝒜.q)) : Uni (W 𝒜 τ i) := by
  cases i; exacts [Uni.one, run_uni 𝒜.uniU 𝒜.uniO _ _]
/-- The frames at the point z: * with weight √(q_c + r̄)/Λ, and two for each n < q with weight 1/Λ. -/
def frames {rb : ℝ} (hr : 0 < rb) (z : Pt) : Frames (Option (Fin q × Bool)) (Sp A Pt Val) where
  A τ := mix (L.N z τ) (W 𝒜 τ)
  w τ := τ.elim √(qc + rb) (fun _ => 1) / Lam q (qc + rb)
  uni τ := mix_uni (L.N_orth z τ) (L.N_W z τ) (L.N_sum z τ) (W_uni τ)
  pos τ := div_pos (by cases τ; exacts [Real.sqrt_pos.2 (by positivity), one_pos]) (Lam_pos q (by positivity))
  sum := by
    rw [← Finset.sum_div, div_eq_one_iff_eq (Lam_pos q (by positivity)).ne', Fintype.sum_option]
    simp [Lam]; ring
theorem frames_diag {rb : ℝ} (hr : 0 < rb) (z : Pt) : (L.frames hr z).Diag := fun g τ =>
  Commute.sum_right _ _ _ fun i _ => Commute.mul_right (pj_dg_comm _ _).symm (by
    cases i
    exacts [Commute.one_right _, run_comm (fun t => dg_ctrl g _) (fun t => dg_ctrl g _) _ _])

/-- I_(t+1): query t+1 asks z. -/
def It (𝒜 : Adv A Pt Val) (z : Pt) (t : ℕ) : Sp A Pt Val →ₗ[ℂ] Sp A Pt Val :=
  fr (At 𝒜.U 𝒜.O 𝒜.q t) (pj fun b => 𝒜.addr t b.1 = z)
def y (z : Pt) (n t : ℕ) : Sp A Pt Val :=
  pj (fun b => L.Qu n t b.1) (pj (fun b => L.No z (t + 1) b.1) (It 𝒜 z t (pj (fun b => L.Qu n t b.1) 𝒜.φ)))
theorem y_sum (z : Pt) {t : ℕ} (ht : t < 𝒜.q) :
    ∑ n : Fin q, L.y z n t = It 𝒜 z t (pj (fun b => L.No z (t + 1) b.1) 𝒜.φ) := by
  have u : Uni (At 𝒜.U 𝒜.O 𝒜.q t) := run_uni 𝒜.uniU 𝒜.uniO _ _
  have cN := L.At_comm (t' := t) le_rfl (L.No_dep z (t + 1))
  have cM := L.At_comm (t' := t) (p := fun a => L.No z (t + 1) a ∧ L.cl t a = none) le_rfl
    fun a a' e h => ⟨L.No_dep z _ a a' e h.1, e t (by omega) ▸ h.2⟩
  have e1 : ∀ n, L.y z n t = It 𝒜 z t (pj (fun b => L.No z (t + 1) b.1 ∧ L.Qu n t b.1) 𝒜.φ) := fun n => by
    have cQ := L.At_comm (t' := t) (p := fun a => L.Qu n t a ∧ L.No z (t + 1) a) le_rfl
      fun a a' e h => ⟨L.Qu_dep _ _ a a' e h.1, L.No_dep z _ a a' e h.2⟩
    rw [y, ← Module.End.mul_apply, pj_mul, ← Module.End.mul_apply, It, fr_comm u cQ (pj_comm _ _), Module.End.mul_apply,
      ← Module.End.mul_apply (pj _), pj_mul]
    congr 2; exact pj_congr fun b => by tauto
  have e2 : It 𝒜 z t * pj (fun b => L.No z (t + 1) b.1)
      = It 𝒜 z t * pj (fun b => L.No z (t + 1) b.1 ∧ L.cl t b.1 = none) := by
    rw [← fr_fix u cN, ← fr_fix u cM, It, fr_mul u, fr_mul u, pj_mul, pj_mul]
    congr 1
    refine pj_congr fun b => and_congr_right fun a => (and_iff_left_of_imp fun n => ?_).symm
    cases e : L.cl t b.1 with
    | none => rfl
    | some z' => exact absurd (by rw [e, ← L.use t _ _ e, a]) (n t (by omega))
  simp only [e1]
  rw [← map_sum, ← LinearMap.sum_apply, pj_sum univ (p := fun (n : Fin q) (b : Bas A Pt Val) =>
    L.No z (t + 1) b.1 ∧ L.Qu n t b.1) fun n _ n' _ b h k => Fin.ext (h.2.2.symm.trans k.2.2),
    ← Module.End.mul_apply _ (pj fun b : Bas A Pt Val => L.No z (t + 1) b.1), e2, Module.End.mul_apply]
  congr 1
  exact pj_supp fun b hb => ⟨fun ⟨_, _, h⟩ => ⟨h.1, h.2.1⟩, fun h =>
    ⟨⟨_, L.Qu_lt ⟨h.2, rfl⟩ (L.unset b hb) ht⟩, mem_univ _, h.1, h.2, rfl⟩⟩
theorem none_iff (z : Pt) (a : A) : (∀ t : Fin 𝒜.q, ¬ L.Fi z t a) ↔ L.No z 𝒜.q a := by
  refine ⟨fun h i => ?_, fun h t k => h t t.2 k.2⟩
  induction i using Nat.strong_induction_on with
  | _ i ih => exact fun hi e => h ⟨i, hi⟩ ⟨fun j hj => ih j hj (hj.trans hi), e⟩

theorem site {rb : ℝ} (hr : 0 < rb) (z : Pt) {S : Finset Val} (hS : S.Nonempty) {τ : ℝ} (hτ : 0 < τ)
    (acc : Bas A Pt Val → Prop) (sh : A → Prop) (hz : ∀ b, acc b → sh b.1 → b.2 z ∈ S) :
    ev ((L.frames hr z).filt (pj fun b => acc b ∧ sh b.1) (cell z (avg S)) τ) 𝒜.φ ≤
      τ * (S.card / Fintype.card Val) * (Lam q (qc + rb) *
        ((‖pj (fun b => ¬ L.No z 𝒜.q b.1) 𝒜.φ‖ ^ 2 / √(qc + rb)
          + 2 * ∑ n : Fin q, ∑ t : Fin 𝒜.q, ‖It 𝒜 z t (pj (fun b => L.Qu n t b.1) 𝒜.φ)‖ ^ 2)
        + ‖pj (fun b => sh b.1) 𝒜.φ‖ ^ 2 / √(qc + rb))) := by
  have : Nonempty Val := ⟨hS.choose⟩
  have cv : (0 : ℝ) < Fintype.card Val := by exact_mod_cast Fintype.card_pos
  have hL := Lam_pos q (show 0 < qc + rb by positivity)
  have hs := Real.sqrt_pos.2 (show 0 < qc + rb by positivity)
  set P : Sp A Pt Val →ₗ[ℂ] _ := cell z (avg univ) with hP
  set Q : ℕ → Sp A Pt Val →ₗ[ℂ] Sp A Pt Val := fun t => fr (At 𝒜.U 𝒜.O 𝒜.q t) P with hQ
  have cP : ∀ p : A → Prop, pj (fun b : Bas A Pt Val => p b.1) * P = P * pj (fun b => p b.1) := fun p =>
    pj_cell_comm _ _ _ fun _ _ _ => Iff.rfl
  have mf : ∀ τ i x, fr ((L.frames hr z).A τ) P (L.N z τ i x) = fr (W 𝒜 τ i) P (L.N z τ i x) := fun τ i x =>
    mix_fr (L.N_orth z τ) (L.N_W z τ) i (cP fun a => i.elim (∀ t : Fin 𝒜.q, ¬ L.Ev z τ t a) fun t => L.Ev z τ t a) x
  set v0 := pj (fun b : Bas A Pt Val => ¬ L.No z 𝒜.q b.1 ∨ sh b.1) 𝒜.φ with hv0
  have f0 : fr ((L.frames hr z).A none) P v0 = P (pj (fun b => sh b.1) (pj (fun b => L.No z 𝒜.q b.1) 𝒜.φ))
      + ∑ t : Fin 𝒜.q, Q t (pj (fun b => L.Fi z t b.1) 𝒜.φ) := by
    rw [show v0 = (∑ i, L.N z none i) v0 by rw [L.N_sum]; rfl, LinearMap.sum_apply, map_sum, Fintype.sum_option]
    simp only [mf]
    congr 1
    · simp only [W, Option.elim, fr, adj_one, one_mul, mul_one, N, hv0, ← Module.End.mul_apply (pj _), pj_mul, Ev, none_iff]
      congr 2; exact pj_congr fun b => by tauto
    · refine Finset.sum_congr rfl fun t _ => ?_
      rw [hv0, ← Module.End.mul_apply (L.N _ _ _), N, pj_mul_of fun b h => Or.inl fun k => k t t.2 h.2]; rfl
  have f1 : ∀ n e, fr ((L.frames hr z).A (some (n, e))) P (∑ t : Fin 𝒜.q, L.y z n t)
      = ∑ t : Fin 𝒜.q, Q (tm (some (n, e)) t) (L.y z n t) := fun n e => by
    rw [map_sum]; exact Finset.sum_congr rfl fun t _ => mf (some (n, e)) (some t) _
  have e0 : Q 0 𝒜.φ = 𝒜.φ := by
    have u : Uni (At 𝒜.U 𝒜.O 𝒜.q 0) := run_uni 𝒜.uniU 𝒜.uniO _ _
    show (At 𝒜.U 𝒜.O 𝒜.q 0 * P * (At 𝒜.U 𝒜.O 𝒜.q 0)† * At 𝒜.U 𝒜.O 𝒜.q 0 * 𝒜.U 0) 𝒜.init = _
    rw [mul_assoc _ _ (At 𝒜.U 𝒜.O 𝒜.q 0), u.left, mul_one, mul_assoc, show P * 𝒜.U 0 = 𝒜.U 0 * P from cell_ctrl _ _ _]
    simp only [Module.End.mul_apply, hP, 𝒜.init_unif, Adv.φ]
  have st : ∀ t : Fin 𝒜.q, Q t (pj (fun b => L.Fi z t b.1) 𝒜.φ)
      + ∑ n : Fin q, (Q t (L.y z n t) - Q (t + 1) (L.y z n t))
      = Q t (pj (fun b => L.No z t b.1) 𝒜.φ) - Q (t + 1) (pj (fun b => L.No z (t + 1) b.1) 𝒜.φ) := fun t => by
    have k := LinearMap.congr_fun (fork_step 𝒜.uniU 𝒜.uniO (U := 𝒜.U) (O := 𝒜.O) t.2 (cell_ctrl z (avg univ) _)
      (𝒜.query_cell t z _)) (pj (fun b => L.No z (t + 1) b.1) 𝒜.φ)
    rw [Finset.sum_sub_distrib, ← map_sum, ← map_sum, L.y_sum z t.2,
      pj_split (fun b : Bas A Pt Val => L.No z t b.1) fun b => L.cl t b.1 = some z,
      pj_congr (p := fun b : Bas A Pt Val => L.No z t b.1 ∧ ¬ L.cl t b.1 = some z) (q := fun b => L.No z (t + 1) b.1)
        fun b => Nat.forall_lt_succ_right.symm, LinearMap.add_apply, map_add, add_sub_assoc]
    exact congrArg _ k.symm
  have tel : 𝒜.φ = P (pj (fun b => L.No z 𝒜.q b.1) 𝒜.φ) + ∑ t : Fin 𝒜.q, (Q t (pj (fun b => L.Fi z t b.1) 𝒜.φ)
      + ∑ n : Fin q, (Q t (L.y z n t) - Q (t + 1) (L.y z n t))) := by
    simp only [st]
    rw [Fin.sum_univ_eq_sum_range (fun t => Q t (pj (fun b => L.No z t b.1) 𝒜.φ)
      - Q (t + 1) (pj (fun b => L.No z (t + 1) b.1) 𝒜.φ)),
      Finset.sum_range_sub' fun t => Q t (pj (fun b => L.No z t b.1) 𝒜.φ),
      pj_true (p := fun b : Bas A Pt Val => L.No z 0 b.1) fun b i hi => absurd hi (Nat.not_lt_zero i)]
    simp [hQ, At_end, fr, adj_one] at e0 ⊢
    exact e0.symm
  have h := (L.frames hr z).decomp (Pi := pj fun b => acc b ∧ sh b.1) (P := P) (Z := pj fun b => b.2 z ∈ S)
    (pj_proj _) (avg_proj z hS) hτ (p := S.card / Fintype.card Val) (pj_mul_of fun b k => hz b k.1 k.2)
    ((L.frames_diag hr z).pjc fun g => g z ∈ S) (avg_absorb _ hS) (dens_bound _ univ_nonempty _ (by simp [cv.ne'])) 𝒜.φ
    (fun τ => τ.elim v0 fun x => if x.2 then -∑ t : Fin 𝒜.q, L.y z x.1 t else ∑ t : Fin 𝒜.q, L.y z x.1 t) (by
      rw [Fintype.sum_option, Fintype.sum_prod_type]
      simp only [Option.elim, Fintype.sum_bool, if_true, Bool.false_eq_true, if_false, map_neg, f0, f1, tm]
      nth_rw 1 [tel]
      rw [add_assoc, map_add, map_add, ← Module.End.mul_apply P (pj fun b => sh b.1), ← cP, Module.End.mul_apply,
        ← Module.End.mul_apply (pj _) (pj fun b : Bas A Pt Val => sh b.1),
        pj_mul_of (p := fun b : Bas A Pt Val => acc b ∧ sh b.1) fun b k => k.2, Finset.sum_add_distrib,
        Finset.sum_comm]
      simp only [Finset.sum_sub_distrib (s := (univ : Finset (Fin 𝒜.q))), neg_add_eq_sub])
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hτ.le (div_nonneg (Nat.cast_nonneg _) cv.le)))
  have n0 := pj_le_or (p := fun b : Bas A Pt Val => ¬ L.No z 𝒜.q b.1 ∨ sh b.1) (fun b k => k) 𝒜.φ
  have n1 : ∀ n : Fin q, ‖∑ t : Fin 𝒜.q, L.y z n t‖ ^ 2
      ≤ ∑ t : Fin 𝒜.q, ‖It 𝒜 z t (pj (fun b => L.Qu n t b.1) 𝒜.φ)‖ ^ 2 := fun n =>
    ((pj_orth (p := fun (t : Fin 𝒜.q) (b : Bas A Pt Val) => L.Qu n t b.1) fun t t' b h k =>
      Fin.ext (L.Ev_uniq (z := z) (τ := some (n, true)) h k)).norm_mix _).trans_le
      (Finset.sum_le_sum fun t _ => ((pj_proj _).le _).trans ((pj_proj _).le _))
  have n2 := Finset.sum_le_sum fun n (_ : n ∈ univ) => n1 n
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  simp only [frames, Option.elim, Fintype.sum_bool, if_true, Bool.false_eq_true, if_false, norm_neg, div_div_eq_mul_div,
    div_one, Finset.sum_add_distrib, ← Finset.sum_mul]
  have n3 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right n0 hs.le) hL.le
  rw [add_div] at n3
  have n4 := mul_le_mul_of_nonneg_left n2 hL.le
  rw [mul_comm (‖v0‖ ^ 2), mul_div_assoc]
  linarith

/-- The fork bound with Λ = 2q + √(q_c + r̄). -/
theorem forks {rb τ0 : ℝ} (hr : 0 < rb) (hτ : 0 < τ0) (ok : Pt → Finset Val) (hok : ∀ z, (ok z).Nonempty)
    {Site : Type} [Fintype Site] (pt : Site → Pt) (s : Pt → ℝ)
    (hs : ∀ z, ((univ.filter fun β => pt β = z).card : ℝ) ≤ s z)
    (acc : Bas A Pt Val → Prop) (shows : Site → A → Prop)
    (hshow : ∀ a, ((univ.filter fun β => shows β a).card : ℝ) ≤ rb)
    (hz : ∀ β b, acc b → shows β b.1 → b.2 (pt β) ∈ ok (pt β)) :
    ∑ β, ev ((L.frames hr (pt β)).filt (pj fun b => acc b ∧ shows β b.1) (cell (pt β) (avg (ok (pt β))))
      (τ0 / (dens ok (pt β) * s (pt β)))) 𝒜.φ ≤ τ0 * Lam q (qc + rb) ^ 2 := by
  have r0 : 0 < qc + rb := by positivity
  have hL := Lam_pos q r0
  have hsq := Real.sqrt_pos.2 r0
  have s1 : ∀ β, 0 < s (pt β) := fun β => lt_of_lt_of_le (by
    exact_mod_cast Finset.card_pos.2 ⟨β, by simp⟩) (hs _)
  set a : Pt → ℝ := fun z => ‖pj (fun b => ¬ L.No z 𝒜.q b.1) 𝒜.φ‖ ^ 2 / √(qc + rb)
    + 2 * ∑ n : Fin q, ∑ t : Fin 𝒜.q, ‖It 𝒜 z t (pj (fun b => L.Qu n t b.1) 𝒜.φ)‖ ^ 2 with ha
  set c : Site → ℝ := fun β => ‖pj (fun b : Bas A Pt Val => shows β b.1) 𝒜.φ‖ ^ 2 / √(qc + rb) with hc
  refine (Finset.sum_le_sum (g := fun β => τ0 * Lam q (qc + rb) * ((a (pt β) + c β) / s (pt β))) fun β _ => ?_).trans ?_
  · have d0 := dens_pos (hok (pt β))
    have s0 := s1 β
    refine (L.site hr _ (hok _) (by positivity) acc (shows β) (hz β)).trans (le_of_eq ?_)
    show _ * dens ok (pt β) * (_ * (a (pt β) + c β)) = _
    field_simp
  rw [← Finset.mul_sum, sq, ← mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (sum_sites pt s (fun z => by convert hs z) a c (fun z => by positivity) (fun β => by positivity)).trans ?_
  have k1 : ∑ z, ‖pj (fun b => ¬ L.No z 𝒜.q b.1) 𝒜.φ‖ ^ 2 ≤ qc := by
    have := pj_count (fun z (b : Bas A Pt Val) => ¬ L.No z 𝒜.q b.1 ∧ 𝒜.φ b ≠ 0) (c := qc) (fun b => by
      by_cases hb : 𝒜.φ b = 0
      · simp [hb]
      refine Nat.cast_le.2 (le_trans ?_ ((Finset.card_image_le (f := fun t => 𝒜.addr t b.1)).trans (L.set b hb)))
      refine Finset.card_le_card fun z hz => ?_
      simp only [mem_filter, No, not_forall, not_not] at hz
      obtain ⟨-, ⟨i, hi, e⟩, -⟩ := hz
      exact mem_image.2 ⟨i, mem_filter.2 ⟨mem_range.2 hi, by simp [e]⟩, L.use _ _ _ e⟩) 𝒜.φ
    rw [𝒜.φ_norm, mul_one] at this
    exact le_of_eq_of_le (Finset.sum_congr rfl fun z _ => by rw [pj_supp fun b hb => (and_iff_left hb).symm]) this
  have k2 : ∑ z, ∑ n : Fin q, ∑ t : Fin 𝒜.q, ‖It 𝒜 z t (pj (fun b => L.Qu n t b.1) 𝒜.φ)‖ ^ 2 ≤ q := by
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun n _ => ?_).trans (by simp)
    rw [Finset.sum_comm, ← 𝒜.φ_norm]
    refine le_trans (Finset.sum_le_sum fun t _ => ?_)
      ((pj_orth (p := fun (t : Fin 𝒜.q) (b : Bas A Pt Val) => L.Qu n t b.1) fun t t' b h k =>
        Fin.ext (L.Ev_uniq (z := 𝒜.addr 0 b.1) (τ := some (n, true)) h k)).sum_le univ _)
    have u : Uni (At 𝒜.U 𝒜.O 𝒜.q t) := run_uni 𝒜.uniU 𝒜.uniO _ _
    simp only [It, fr_norm u]
    rw [← u.adj.norm]
    exact (pj_orth fun i j b h k => h.symm.trans k).sum_le _ _
  have k3 : ∑ β, ‖pj (fun b : Bas A Pt Val => shows β b.1) 𝒜.φ‖ ^ 2 ≤ rb := by
    simpa [𝒜.φ_norm] using pj_count (fun β (b : Bas A Pt Val) => shows β b.1) (fun b => hshow b.1) 𝒜.φ
  simp only [ha, hc, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum]
  have k4 := div_le_div_of_nonneg_right (add_le_add k1 k3) hsq.le
  rw [Real.div_sqrt, add_div] at k4
  rw [Lam]; linarith
end Flags
end flags

end QuantumRewinding
