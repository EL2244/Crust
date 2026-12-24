import Ogive.Proof.Tables
import Ogive.Proof.Plan.ThreeChecks
/-! # The tables of a place as an affine map of the streams, and shifts of the streams that move one place alone -/
noncomputable section
namespace Ogive.Three.Proof.RowsStep
open Classical Function Common Three.Front
open Finset hiding image
variable {Γ : Setting}

def hidW (de : Fin 64 → Word) (m : Fin 64) : Word := fun e => if m < e then de m e else 0
def canW (dx : Fin 64 → Word) (m : Fin 64) : Word := fun e => if m < e then dx m e else if e = m then ∑ k with k < m, dx k e else 0
variable (s : ℕ) (p : Fin 3) (o : Fin 3 → Counts Γ) (b : Fin 3 → Fin 64 → Γ.ρ.Circle → ZMod 2)
/-- The linear part of tables. -/
def lin (k : Fin 3 → Masks Γ) : Tables Γ :=
  (below s fun m y => let v := o p m + o (p + 2) m + y + Γ.ρ.lo
      clip s m (b p m v • (hidW (k p).1 m + hidW (k (p + 2)).1 m) + b (p + 2) m v • hidW (k p).1 m + ((k p).2.2.1 m (some v) + (k (p + 2)).2.2.1 m (some v)) +
        canW (k p).2.1 m + (k p).2.2.2 m y),
    below s fun m => clip s m ((k (p + 2)).2.2.2 m (o p m) + ((k p).2.2.1 m none + (k (p + 2)).2.2.1 m none)))
theorem veiled_add (g : Fin 3) (x k : Masks Γ) (m e : Fin 64) : veiled g (x + k) m e = veiled g x m e + hidW k.1 m e := by
  unfold veiled hidW; split_ifs <;> simp
theorem cancel_add (x k : Masks Γ) (m e : Fin 64) : cancel (x + k) m e = cancel x m e + canW k.2.1 m e := by
  unfold cancel canW; split_ifs <;> simp [sum_add_distrib]
theorem tables_add (x k : Fin 3 → Masks Γ) : tables s p o b (x + k) = tables s p o b x + lin s p o b k := by
  refine Prod.ext (funext fun m => funext fun y => funext fun e => ?_) (funext fun m => funext fun e => ?_) <;> by_cases hm : m.val < s <;>
    by_cases he : m ≤ e ∧ e.val < s <;> simp [tables, lin, below, clip, hm, he, veiled_add, cancel_add] <;> ring
/-- The tables are cut to the stage. -/
def IsCut (h : Tables Γ) : Prop := ∀ m e : Fin 64, ¬ (m ≤ e ∧ e.val < s) → (∀ y, h.1 m y e = 0) ∧ h.2 m e = 0
theorem lt_of_in {s : ℕ} {m e : Fin 64} (he : m ≤ e ∧ e.val < s) : m.val < s := lt_of_le_of_lt he.1 he.2
theorem isCut_tables (x : Fin 3 → Masks Γ) : IsCut s (tables s p o b x) := fun m e he => by
  by_cases hm : m.val < s <;> simp [tables, below, clip, hm, he]
theorem isCut_lin (x : Fin 3 → Masks Γ) : IsCut s (lin s p o b x) := fun m e he => by
  by_cases hm : m.val < s <;> simp [lin, below, clip, hm, he]
theorem isCut_cut (x : Tables Γ) : IsCut s (cut s x) := fun m e he => by by_cases hm : m.val < s <;> simp [cut, below, clip, hm, he]
variable {s}
theorem IsCut.ext {h h' : Tables Γ} (c : IsCut s h) (c' : IsCut s h')
    (e : ∀ m e : Fin 64, m ≤ e ∧ e.val < s → (∀ y, h.1 m y e = h'.1 m y e) ∧ h.2 m e = h'.2 m e) : h = h' := by
  refine Prod.ext (funext fun m => funext fun y => funext fun i => ?_) (funext fun m => funext fun i => ?_) <;> by_cases he : m ≤ i ∧ i.val < s
  exacts [(e m i he).1 y, ((c m i he).1 y).trans ((c' m i he).1 y).symm, (e m i he).2, (c m i he).2.trans (c' m i he).2.symm]
theorem isCut_zero : IsCut s (0 : Tables Γ) := fun _ _ _ => ⟨fun _ => rfl, rfl⟩
theorem IsCut.sub {h h' : Tables Γ} (c : IsCut s h) (c' : IsCut s h') : IsCut s (h - h') := fun m e he => by
  simp [(c m e he).1, (c m e he).2, (c' m e he).1, (c' m e he).2]
theorem cut_add {h : Tables Γ} (c : IsCut s h) (x : Tables Γ) : cut s (x + h) = cut s x + h := by
  refine Prod.ext (funext fun m => funext fun y => funext fun e => ?_) (funext fun m => funext fun e => ?_) <;> by_cases he : m ≤ e ∧ e.val < s
  · simp [cut, below, clip, lt_of_in he, he]
  · by_cases hm : m.val < s <;> simp [cut, below, clip, hm, he, (c m e he).1]
  · simp [cut, below, clip, lt_of_in he, he]
  · by_cases hm : m.val < s <;> simp [cut, below, clip, hm, he, (c m e he).2]
theorem fin3 (p : Fin 3) : p + 1 ≠ p ∧ p + 2 ≠ p ∧ p + 2 ≠ p + 1 ∧ p + 1 + 2 = p ∧ p + 2 + 2 = p + 1 ∧ p + 1 + 1 = p + 2 ∧ p + 2 + 1 = p := by
  revert p; decide
theorem hidW_zero (m e : Fin 64) : hidW 0 m e = 0 := by simp [hidW]
theorem canW_zero (m e : Fin 64) : canW 0 m e = 0 := by simp [canW]
/-- The entries of the linear part inside the stage. -/
theorem lin_apply (k : Fin 3 → Masks Γ) {m e : Fin 64} (he : m ≤ e ∧ e.val < s) : (∀ y, (lin s p o b k).1 m y e =
    b p m (o p m + o (p + 2) m + y + Γ.ρ.lo) * (hidW (k p).1 m e + hidW (k (p + 2)).1 m e) + b (p + 2) m (o p m + o (p + 2) m + y + Γ.ρ.lo) * hidW (k p).1 m e +
      ((k p).2.2.1 m (some (o p m + o (p + 2) m + y + Γ.ρ.lo)) e + (k (p + 2)).2.2.1 m (some (o p m + o (p + 2) m + y + Γ.ρ.lo)) e) +
      canW (k p).2.1 m e + (k p).2.2.2 m y e) ∧
    (lin s p o b k).2 m e = (k (p + 2)).2.2.2 m (o p m) e + ((k p).2.2.1 m none e + (k (p + 2)).2.2.1 m none e) := by
  simp [lin, below, clip, lt_of_in he, he, mul_add]
/-- A place does not read the group that it lacks. -/
theorem lin_lacks (κ : Masks Γ) : lin s p o b (update 0 (p + 1) κ) = 0 := (isCut_lin s p o b _).ext isCut_zero fun m e he => by
  have := lin_apply p o b (update 0 (p + 1) κ) he
  simp only [update_of_ne (fin3 p).1.symm, update_of_ne (fin3 p).2.2.1, Pi.zero_apply, Prod.fst_zero, Prod.snd_zero, hidW_zero, canW_zero] at this
  simpa using this
/-- The rows η of one own group move the tables of a place to any value. -/
theorem lin_free {γ : Fin 3} (hγ : γ ≠ p + 1) {h : Tables Γ} (c : IsCut s h) : ∃ κ, lin s p o b (update 0 γ κ) = h := by
  refine ⟨(0, 0, fun m v => v.elim (h.2 m) fun v => h.1 m (v - (o p m + o (p + 2) m + Γ.ρ.lo)), 0), (isCut_lin s p o b _).ext c fun m e he => ?_⟩
  have e1 (y) : o p m + o (p + 2) m + y + Γ.ρ.lo - (o p m + o (p + 2) m + Γ.ρ.lo) = y := by ring
  obtain rfl | rfl : γ = p ∨ γ = p + 2 := (by decide : ∀ γ p : Fin 3, γ ≠ p + 1 → γ = p ∨ γ = p + 2) γ p hγ
  · simp [lin_apply γ o b _ he, hidW_zero, canW_zero, e1]
  · simp [lin_apply p o b _ he, hidW_zero, canW_zero, e1]
/-- Hiding bits and cancelling masks spread a family of words whose sum is zero up to the first pass. -/
theorem spread {first : Option ℕ} {bit : Fin 64 → ZMod 2} (hf : ∀ m : Fin 64, first = some m.val → bit m = 1) (D : Fin 64 → Word)
    (hD : ∀ m e : Fin 64, ¬ (m ≤ e ∧ e.val < s) → D m e = 0) (hW : ∀ e : Fin 64, e.val < s → (∀ m ∈ first, e.val ≤ m) → ∑ m, D m e = 0) :
    ∃ de dx : Fin 64 → Word, ∀ m e : Fin 64, m ≤ e ∧ e.val < s → bit m * hidW de m e + canW dx m e = D m e := by
  refine ⟨fun m e => if first = some m.val then ∑ m, D m e else 0, fun m e => D m e + bit m * if first = some m.val then ∑ m, D m e else 0, fun m e he => ?_⟩
  rcases he.1.lt_or_eq with lt | rfl
  · simp only [hidW, canW, if_pos lt]; rw [add_left_comm, two_zero, add_zero]
  have all : ∑ k, D k m = ∑ k with k < m, D k m + D m m := by
    rw [← sum_filter_add_sum_filter_not univ (· < m)]
    congr 1
    refine sum_eq_single_of_mem m (by simp) fun k hk ne => hD k m fun c => ne (le_antisymm c.1 (not_lt.1 (mem_filter.1 hk).2))
  simp only [hidW, canW, lt_irrefl, if_false, if_true, mul_zero, zero_add, sum_add_distrib]
  by_cases c : ∀ f ∈ first, m.val ≤ f
  · have z := hW m he.2 c
    simp only [z, ite_self, mul_zero, sum_const_zero, add_zero]
    rw [z] at all; linear_combination -all - D m m * two
  · obtain ⟨f, hf', lt⟩ : ∃ f, first = some f ∧ f < m.val := by simpa using c
    have one : (∑ x : Fin 64 with x < m, bit x * if first = some x.val then ∑ k, D k m else 0) = ∑ k, D k m := by
      rw [sum_eq_single_of_mem (⟨f, lt.trans m.2⟩ : Fin 64) (mem_filter.2 ⟨mem_univ _, lt⟩) fun k _ ne => by
        rw [if_neg fun c => ne (Fin.ext (Option.some.inj (c.symm.trans hf'))), mul_zero], if_pos hf', hf ⟨f, _⟩ hf', one_mul]
    rw [one, all]
    linear_combination (∑ k with k < m, D k m) * two
variable {first : Option ℕ} (hf : ∀ m : Fin 64, first = some m.val → ∑ g, b g m (∑ g, o g m + Γ.ρ.lo) = 1) {h : Tables Γ} (c : IsCut s h)
  (hW : ∀ e : Fin 64, e.val < s → (∀ m ∈ first, e.val ≤ m) → share p o h e = 0)
include hf c hW
theorem spread_share : ∃ de dx : Fin 64 → Word, ∀ m e : Fin 64, m ≤ e ∧ e.val < s →
    (∑ g, b g m (∑ g, o g m + Γ.ρ.lo)) * hidW de m e + canW dx m e = h.1 m (o (p + 1) m) e + h.2 m e :=
  spread hf (fun m => h.1 m (o (p + 1) m) + h.2 m) (fun m e he => by simp [(c m e he).1, (c m e he).2]) fun e he le => by
    simpa [share, Finset.sum_apply] using hW e he le
/-- The last place leads the hidden group. -/
theorem lin_leader : ∃ κ, lin s p o b (update 0 p κ) = h ∧ lin s (p + 1) o b (update 0 p κ) = 0 := by
  obtain ⟨de, dx, e⟩ := spread_share p o b hf c hW
  let ψ (m : Fin 64) (y : Γ.ρ.Circle) : Word := h.1 m y + (∑ g, b g m (o p m + o (p + 2) m + y + Γ.ρ.lo)) • hidW de m + canW dx m
  refine ⟨(de, dx, fun m v => v.elim (ψ m (o (p + 1) m)) fun v => b (p + 1) m v • hidW de m, ψ),
    (isCut_lin s p o b _).ext c fun m i he => ?_, (isCut_lin s _ o b _).ext isCut_zero fun m i he => ?_⟩
  · have := e m i he
    simp only [lin_apply p o b _ he, update_self, update_of_ne (fin3 p).2.1, Pi.zero_apply, Prod.fst_zero, Prod.snd_zero, hidW_zero, Option.elim, ψ,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, three_sum (o · m) p]
    refine ⟨fun y => ?_, by linear_combination this + h.1 m (o (p + 1) m) i * two⟩
    rw [← three_sum (fun g => b g m (o p m + o (p + 2) m + y + Γ.ρ.lo)) p]
    linear_combination ((b p m (o p m + o (p + 2) m + y + Γ.ρ.lo) + b (p + 2) m (o p m + o (p + 2) m + y + Γ.ρ.lo) +
      b (p + 1) m (o p m + o (p + 2) m + y + Γ.ρ.lo)) * hidW de m i + canW dx m i) * two
  · simp only [lin_apply (p + 1) o b _ he, (fin3 p).2.2.2.1, update_self, update_of_ne (fin3 p).1, Pi.zero_apply, Prod.fst_zero, Prod.snd_zero, hidW_zero,
      canW_zero, Option.elim, Pi.smul_apply, smul_eq_mul, zero_add, mul_zero, add_zero, two_zero, implies_true, and_self]
/-- The last place holds the hidden group, and the place p + 2 leads it. -/
theorem lin_holder : ∃ κ, lin s p o b (update 0 (p + 2) κ) = h ∧ lin s (p + 2) o b (update 0 (p + 2) κ) = 0 := by
  obtain ⟨de, dx, e⟩ := spread_share p o b hf c hW
  let η (m : Fin 64) (v : Γ.ρ.Circle) : Word := h.1 m (v - (o p m + o (p + 2) m + Γ.ρ.lo)) + b p m v • hidW de m
  refine ⟨(de, dx, fun m v => v.elim 0 (η m), fun m y => let v := o (p + 2) m + o (p + 1) m + y + Γ.ρ.lo
      (b (p + 2) m v + b (p + 1) m v) • hidW de m + η m v + canW dx m),
    (isCut_lin s p o b _).ext c fun m i he => ?_, (isCut_lin s _ o b _).ext isCut_zero fun m i he => ?_⟩
  · have := e m i he
    have e1 (y) : o p m + o (p + 2) m + y + Γ.ρ.lo - (o p m + o (p + 2) m + Γ.ρ.lo) = y := by ring
    have e2 : o (p + 2) m + o (p + 1) m + o p m + Γ.ρ.lo = ∑ g, o g m + Γ.ρ.lo := by rw [← three_sum (o · m) p]; ring
    have e3 : ∑ g, o g m + Γ.ρ.lo - (o p m + o (p + 2) m + Γ.ρ.lo) = o (p + 1) m := by rw [← three_sum (o · m) p]; ring
    rw [← three_sum (fun g => b g m (∑ g, o g m + Γ.ρ.lo)) p] at this
    simp only [lin_apply p o b _ he, update_self, update_of_ne (fin3 p).2.1.symm, Pi.zero_apply, Prod.fst_zero, Prod.snd_zero, hidW_zero, canW_zero,
      Option.elim, η, Pi.add_apply, Pi.smul_apply, smul_eq_mul, e1, e2, e3]
    exact ⟨fun y => by linear_combination b p m (o p m + o (p + 2) m + y + Γ.ρ.lo) * hidW de m i * two, by
      linear_combination this + h.1 m (o (p + 1) m) i * two⟩
  · simp only [lin_apply (p + 2) o b _ he, (fin3 p).2.2.2.2.1, update_self, update_of_ne (fin3 p).2.2.1.symm, Pi.zero_apply, Prod.fst_zero, Prod.snd_zero,
      hidW_zero, Option.elim, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_zero, and_true]
    intro y
    linear_combination ((b (p + 2) m (o (p + 2) m + o (p + 1) m + y + Γ.ρ.lo) + b (p + 1) m (o (p + 2) m + o (p + 1) m + y + Γ.ρ.lo)) * hidW de m i +
      η m (o (p + 2) m + o (p + 1) m + y + Γ.ρ.lo) i + canW dx m i) * two
end Ogive.Three.Proof.RowsStep
