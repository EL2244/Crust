import Common.Dist
import Common.Laws
open Common
noncomputable section
namespace MoulinMajority.Counted.Programs.Back
open Classical Finset
open scoped ENNReal
variable {α β σ : Type} {T : α → Prop} {p p' : PMF α} {c c' : ℝ≥0∞}

def Flat (p : PMF α) (T : α → Prop) (c : ℝ≥0∞) : Prop := ∀ x, p x = if T x then c else 0
theorem Flat.inv (h : Flat p T c) : c = (∑' x, if T x then (1 : ℝ≥0∞) else 0)⁻¹ := by
  refine ENNReal.eq_inv_of_mul_eq_one_left ?_
  rw [← p.tsum_coe, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun x => by rw [h x]; split_ifs <;> simp
theorem Flat.eq (h : Flat p T c) (h' : Flat p' T c') : p = p' :=
  PMF.ext fun x => by rw [h x, h' x, h.inv, h'.inv]
theorem Flat.exists (h : Flat p T c) : ∃ x, T x := by
  obtain ⟨x, hx⟩ := p.support_nonempty
  exact ⟨x, by_contra fun e => hx (by rw [h x, if_neg e])⟩
theorem Flat.congr {T' : α → Prop} (h : Flat p T c) (e : ∀ x, T x ↔ T' x) : Flat p T' c := fun x => by
  rw [h x]; exact if_congr (e x) rfl rfl
theorem Flat.given {_ : Fintype α} {_ : Nonempty α} (h : Flat p T c) : Common.given (unif α) T = p := by
  obtain ⟨x, hx⟩ := h.exists
  have e : ∃ x ∈ {x | T x}, x ∈ (unif α).support := ⟨x, hx, by simp⟩
  refine Flat.eq (c := (Fintype.card α : ℝ≥0∞)⁻¹ * (∑' x, ({x | T x} : Set α).indicator (unif α) x)⁻¹) (fun y => ?_) h
  rw [Common.given, dif_pos e, PMF.filter_apply]
  by_cases g : T y <;> simp [Set.indicator, g]
theorem given_none (h : ∀ x, ¬ T x) : given p T = p := dif_neg fun ⟨x, e, _⟩ => h x e

def walk {M : Type → Type _} [Monad M] (g : σ → M β) (d : σ → β → σ) : (n : ℕ) → σ → M (Fin n → β)
  | 0, _ => pure Fin.elim0
  | n + 1, s => do let b ← g s; let v ← walk g d n (d s b); pure (Fin.cons b v)
theorem cons_apply {n : ℕ} (q : PMF β) (f : β → PMF (Fin n → β)) (X : Fin (n + 1) → β) :
    (q.bind fun b => (f b).bind fun v => PMF.pure (Fin.cons b v : Fin (n + 1) → β)) X = q (X 0) * f (X 0) (Fin.tail X) := by
  rw [PMF.bind_apply, tsum_eq_single (X 0), PMF.bind_apply, tsum_eq_single (Fin.tail X)]
  · simp
  · intro v hv; rw [PMF.pure_apply, if_neg fun e => hv (by rw [e]; simp), mul_zero]
  · intro b hb
    rw [PMF.bind_apply, ENNReal.tsum_eq_zero.2 fun v => by rw [PMF.pure_apply, if_neg fun e => hb (by rw [e]; simp), mul_zero], mul_zero]
theorem walk_succ (g : σ → PMF β) (d : σ → β → σ) (n : ℕ) (s : σ) (X : Fin (n + 1) → β) :
    walk g d (n + 1) s X = g s (X 0) * walk g d n (d s (X 0)) (Fin.tail X) := cons_apply _ _ X
theorem walk_zero (g : σ → PMF β) (d : σ → β → σ) (s : σ) (X : Fin 0 → β) : walk g d 0 s X = 1 := by
  show PMF.pure _ X = 1
  rw [PMF.pure_apply, if_pos (Subsingleton.elim _ _)]
theorem flat_each : ∀ (n : ℕ) (f : Fin n → PMF α) (T : Fin n → α → Prop) (c : Fin n → ℝ≥0∞), (∀ i, Flat (f i) (T i) (c i)) →
    Flat (each n f) (fun X => ∀ i, T i (X i)) (∏ i, c i)
  | 0, _, _, _, _ => fun X => by
    show PMF.pure _ X = _
    rw [PMF.pure_apply, if_pos (Subsingleton.elim _ _), if_pos fun i => i.elim0]; simp
  | n + 1, f, T, c, h => fun X => by
    refine (cons_apply (f 0) (fun _ => each n fun i => f i.succ) X).trans ?_
    rw [h 0, flat_each n _ (fun i => T i.succ) (fun i => c i.succ) (fun i => h i.succ), Fin.prod_univ_succ]
    simp only [Fin.forall_fin_succ]
    by_cases a : T 0 (X 0) <;> by_cases b : ∀ i : Fin n, T i.succ (X i.succ) <;> simp [a, b, Fin.tail]

theorem Flat.lens {_ : Fintype β} {_ : Nonempty β} (h : Flat p T c) (get : β → α) (put : α → β → β)
    (h1 : ∀ a b, T a → get (put a b) = a) (h1' : ∀ u b, get (put (get u) b) = get u) (h2 : ∀ b, put (get b) b = b)
    (h3 : ∀ a a' b, put a (put a' b) = put a b) :
    ∃ c', Flat (p.bind fun a => (unif β).map (put a)) (fun b => T (get b)) c' := by
  have same (s s' : β) : #{u | s = put (get s) u} = #{u | s' = put (get s') u} := by
    have key (s s' u : β) (e : s = put (get s) u) : put (get (put (get u) s')) s = u := by rw [h1', e, h3, h2]
    refine card_bij' (fun u _ => put (get u) s') (fun u _ => put (get u) s) (fun u _ => ?_) (fun u _ => ?_)
      (fun u e => key _ _ _ (mem_filter.1 e).2) fun u e => key _ _ _ (mem_filter.1 e).2
    all_goals simp [h3, h2]
  let s₀ := Classical.arbitrary β
  refine ⟨c * (#{u | s₀ = put (get s₀) u} * (Fintype.card β : ℝ≥0∞)⁻¹), fun s => ?_⟩
  rw [PMF.bind_apply, tsum_eq_single (get s), h, PMF.map_apply, same s₀ s]
  · split_ifs
    · simp [tsum_fintype, ← sum_filter]
    · simp
  · intro a ha
    rw [h]; split_ifs with e
    · rw [PMF.map_apply, ENNReal.tsum_eq_zero.2 fun u => if_neg fun g => ha (by rw [g, h1 _ _ e]), mul_zero]
    · simp

def below (a : ℕ) : PMF ℕ := (unif (Fin (a - 1 + 1))).map Fin.val
theorem below_apply {a : ℕ} (h : a ≠ 0) (x : ℕ) : below a x = if x < a then (a : ℝ≥0∞)⁻¹ else 0 := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
  rw [below, PMF.map_apply]
  split_ifs with e
  · refine (tsum_eq_single (⟨x, e⟩ : Fin (a.succ - 1 + 1)) fun y hy => if_neg fun (g : x = y.val) => hy (Fin.ext g.symm)).trans ?_
    simp
  · exact ENNReal.tsum_eq_zero.2 fun y => if_neg fun (g : x = y.val) => e (g ▸ y.isLt)
theorem below_bind {a : ℕ} (h : a ≠ 0) (f : ℕ → PMF α) (y : α) : (below a).bind f y = (∑ u ∈ range a, f u y) * (a : ℝ≥0∞)⁻¹ := by
  rw [PMF.bind_apply, tsum_eq_sum (s := range a) fun u hu => by rw [below_apply h, if_neg (by simpa using hu), zero_mul], sum_mul]
  exact sum_congr rfl fun u hu => by rw [below_apply h, if_pos (by simpa using hu), mul_comm]
theorem below_map {a : ℕ} (h : a ≠ 0) (f : ℕ → α) (y : α) (s : Finset ℕ) (e : ∀ u, u < a ∧ y = f u ↔ u ∈ s) :
    (below a).map f y = #s * (a : ℝ≥0∞)⁻¹ := by
  rw [← PMF.bind_pure_comp, below_bind h]
  simp only [Function.comp, PMF.pure_apply, sum_boole]
  congr 3; ext u; simp [← e]
theorem flat_below {a : ℕ} (h : a ≠ 0) (f : ℕ → α) (g : α → ℕ) (e : ∀ y u, u < a ∧ y = f u ↔ T y ∧ u = g y) :
    Flat ((below a).map f) T (a : ℝ≥0∞)⁻¹ := fun y => by
  split_ifs with t
  · rw [below_map h f y {g y} fun u => by simp [e, t]]; simp
  · rw [below_map h f y ∅ fun u => by simp [e, t]]; simp

def seek (S : ℕ → ℕ) (n B x : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => let t := seek S n B x i; if S (min (t + 2 ^ (B - 1 - i)) n) ≤ x then min (t + 2 ^ (B - 1 - i)) n else t
theorem seek_spec {S : ℕ → ℕ} {n B x : ℕ} (h0 : S 0 ≤ x) (hx : x < S n) (hB : n ≤ 2 ^ B) : ∀ i ≤ B,
    S (seek S n B x i) ≤ x ∧ seek S n B x i < n ∧ x < S (min (seek S n B x i + 2 ^ (B - i)) n)
  | 0, _ => ⟨h0, Nat.pos_of_ne_zero fun e => by subst e; omega, by rwa [seek, zero_add, Nat.sub_zero, min_eq_right hB]⟩
  | i + 1, hi => by
    obtain ⟨a, b, c⟩ := seek_spec h0 hx hB i (by omega)
    have e : 2 ^ (B - i) = 2 ^ (B - 1 - i) + 2 ^ (B - 1 - i) := by
      rw [show B - i = B - 1 - i + 1 by omega, pow_succ]; omega
    rw [seek, show B - (i + 1) = B - 1 - i by omega]
    split_ifs with g
    · have : seek S n B x i + 2 ^ (B - 1 - i) < n := by
        by_contra k; rw [min_eq_right (by omega)] at g; omega
      rw [min_eq_left this.le] at g ⊢
      exact ⟨g, this, by rwa [add_assoc, ← e]⟩
    · exact ⟨a, b, by omega⟩
def choice (S : ℕ → ℕ) (l n B : ℕ) : PMF ℕ := (below (S n - S l)).map fun u => seek S n B (S l + u) B
theorem choice_apply {S : ℕ → ℕ} {l n B : ℕ} (hS : Monotone S) (h : S l < S n) (hB : n ≤ 2 ^ B) (t : ℕ) :
    choice S l n B t = if l ≤ t ∧ t < n then ((S (t + 1) - S t : ℕ) : ℝ≥0∞) * ((S n - S l : ℕ) : ℝ≥0∞)⁻¹ else 0 := by
  have key (u : ℕ) : u < S n - S l ∧ t = seek S n B (S l + u) B ↔ (l ≤ t ∧ t < n) ∧ S t ≤ S l + u ∧ S l + u < S (t + 1) := by
    have spec (hu : S l + u < S n) := seek_spec (S := S) (x := S l + u) ((hS (Nat.zero_le l)).trans (Nat.le_add_right ..)) hu hB B le_rfl
    simp only [Nat.sub_self, pow_zero] at spec
    constructor
    · rintro ⟨hu, rfl⟩
      obtain ⟨a, b, c⟩ := spec (by omega)
      rw [min_eq_left b] at c
      exact ⟨⟨Nat.le_of_lt_succ (hS.reflect_lt ((Nat.le_add_right ..).trans_lt c)), b⟩, a, c⟩
    · rintro ⟨⟨a, b⟩, c, d⟩
      have := hS (show t + 1 ≤ n from b)
      obtain ⟨a', b', c'⟩ := spec (by omega)
      rw [min_eq_left b'] at c'
      exact ⟨by omega, le_antisymm (Nat.le_of_lt_succ (hS.reflect_lt (c.trans_lt c'))) (Nat.le_of_lt_succ (hS.reflect_lt (a'.trans_lt d)))⟩
  rw [choice]
  split_ifs with g
  · have := hS g.1; have := hS (Nat.le_add_right t 1); have := hS (show t + 1 ≤ n from g.2)
    rw [below_map (by omega) _ t (Ico (S t - S l) (S (t + 1) - S l)) fun u => by rw [key, mem_Ico]; simp only [g, true_and, and_self]; omega, Nat.card_Ico]
    congr 2; omega
  · rw [below_map (by omega) _ t ∅ fun u => by simp [key, g]]; simp
end MoulinMajority.Counted.Programs.Back
