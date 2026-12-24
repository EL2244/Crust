import Model.Lighter.Fun
import Model.PF.Filter
import Model.PF.Ko
/-! Collisions in the table of H, and what a step does to the table and to the list of used strings. -/
namespace Lighter
open Skel Skel.Dist Sig E2E Classical
attribute [local irreducible] unifNat draws prodF sumTo unif
set_option maxHeartbeats 40000
def Coll (τ : Table Bytes Y) : Prop := ∃ x x' y, x ≠ x' ∧ look τ x = some y ∧ look τ x' = some y
def tri : Nat → Nat → Nat
  | _, 0 => 0
  | L, N + 1 => L + tri (L + 1) N
theorem tri_mono_left : ∀ N L, tri L N ≤ tri (L + 1) N
  | 0, _ => Nat.le_refl _
  | N + 1, L => by have := tri_mono_left N (L + 1); simp only [tri]; omega
theorem tri_succ (L N : Nat) : tri L N ≤ tri L (N + 1) := by have := tri_mono_left N L; simp only [tri]; omega
theorem tri_mono (L : Nat) {N M : Nat} (h : N ≤ M) : tri L N ≤ tri L M := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (tri_succ ..)
theorem tri_eq : ∀ N L, 2 * tri L N + N = 2 * (L * N) + N * N
  | 0, _ => by simp [tri]
  | N + 1, L => by have := tri_eq N (L + 1); simp only [tri]; grind
noncomputable def pot (τ : Table Bytes Y) (N : Nat) : Rat := ind (decide (Coll τ)) + (tri τ.length N : Nat) * (1 / 2 ^ 512)
theorem p512 : (0 : Rat) ≤ 1 / 2 ^ 512 := by decide +kernel
theorem pot_mono (τ : Table Bytes Y) {N M : Nat} (h : N ≤ M) : pot τ N ≤ pot τ M := by
  have := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.2 (tri_mono τ.length h)) p512
  exact Rat.add_le_add_left.2 this
theorem pot_nonneg (τ : Table Bytes Y) (N : Nat) : 0 ≤ pot τ N :=
  Rat.add_nonneg (ind_nonneg _) (Rat.mul_nonneg Rat.natCast_nonneg p512)
theorem look_val {τ : Table Bytes Y} {x : Bytes} {y : Y} (h : look τ x = some y) : ∃ e ∈ τ, e.2 = y := by
  induction τ with
  | nil => cases h
  | cons e τ ih =>
    simp only [look] at h
    split at h
    · exact ⟨e, List.mem_cons_self, Option.some.inj h⟩
    · obtain ⟨e', a, b⟩ := ih h; exact ⟨e', List.mem_cons_of_mem _ a, b⟩
theorem coll_cons {τ : Table Bytes Y} {x : Bytes} {y : Y} (h : Coll ((x, y) :: τ)) : Coll τ ∨ ∃ e ∈ τ, e.2 = y := by
  obtain ⟨a, b, z, hab, ha, hb⟩ := h
  simp only [look] at ha hb
  split at ha <;> split at hb
  · rename_i u v; exact absurd (u.symm.trans v) hab
  · exact .inr (Option.some.inj ha ▸ look_val hb)
  · exact .inr (Option.some.inj hb ▸ look_val ha)
  · exact .inl ⟨a, b, z, hab, ha, hb⟩
theorem hit_le (τ : Table Bytes Y) : (unif (MM.univ Y)).E (fun y => ind (decide (∃ e ∈ τ, e.2 = y))) ≤ (τ.length : Nat) * (1 / 2 ^ 512) := by
  refine Rat.le_trans (E_le_lsum_of_cover _ τ (h := fun e y => ind (decide (y = e.2))) fun y _ => ?_) ?_
  · by_cases c : ∃ e ∈ τ, e.2 = y
    · obtain ⟨e, he, rfl⟩ := c
      refine Rat.le_trans (ind_le_one _) (Rat.le_trans ?_ (le_lsum_of_mem (fun _ _ => ind_nonneg _) he))
      simp [ind]
    · rw [decide_eq_false c]; exact lsum_nonneg fun _ _ => ind_nonneg _
  · rw [← lsum_const]
    exact lsum_le fun e _ => Rat.le_trans (le_of_eq' (E_congr _ fun y => by congr)) (PF.y_point e.2)
theorem ar_a {c a b t : Rat} (h : c ≤ a + b) : c + t ≤ a + t + b := by grind
theorem ar_b {x y a l t p : Rat} (h1 : x ≤ a + t * p) (h2 : y ≤ l * p) : x + y ≤ a + (l + t) * p := by grind
theorem ind_or {p q r : Prop} [Decidable p] [Decidable q] [Decidable r] (h : p → q ∨ r) : ind (decide p) ≤ ind (decide q) + ind (decide r) := by
  by_cases p <;> by_cases q <;> by_cases r <;> simp_all [ind] <;> decide +kernel
theorem pot_lazy (τ : Table Bytes Y) (x : Bytes) (N : Nat) : (lazy (MM.univ Y) τ x).E (fun r => pot r.2 N) ≤ pot τ (N + 1) := by
  cases h : look τ x with
  | some y => rw [E_lazy_some h]; exact pot_mono τ (Nat.le_succ N)
  | none =>
    rw [E_lazy_none h]
    have c0 : 0 ≤ ind (decide (Coll τ)) + (tri (τ.length + 1) N : Nat) * (1 / 2 ^ 512 : Rat) :=
      Rat.add_nonneg (ind_nonneg _) (Rat.mul_nonneg Rat.natCast_nonneg p512)
    refine Rat.le_trans (E_mono _ (g := fun y => (ind (decide (Coll τ)) + (tri (τ.length + 1) N : Nat) * (1 / 2 ^ 512))
      + ind (decide (∃ e ∈ τ, e.2 = y))) fun y => by unfold pot; rw [List.length_cons]; exact ar_a (ind_or coll_cons)) ?_
    rw [E_add, pot, tri, Rat.natCast_add]
    exact ar_b (E_le_const _ c0 fun _ _ => Rat.le_refl) (hit_le τ)
/-- A potential that each step respects bounds its value at the end. -/
theorem pot_run {Q A α σ : Type} {st : Step σ Q A} (c : Q → Nat) (Φ : σ → Nat → Rat) (h0 : ∀ s n, 0 ≤ Φ s n) (hm : ∀ s n m, n ≤ m → Φ s n ≤ Φ s m)
    (h : ∀ s q n, (st s q).E (fun r => Φ r.2 n) ≤ Φ s (n + c q)) (T : Prog Q A α) (N n : Nat) (hT : Prog.Budget c T n) (s : σ) :
    (T.run st s).E (fun r => Φ r.2 N) ≤ Φ s (N + n) := by
  induction T generalizing n s with
  | ret x => simp only [Prog.run, E_pure]; exact hm _ _ _ (Nat.le_add_right ..)
  | ask q k ih =>
    simp only [Prog.run, E_bind]
    refine Rat.le_trans (E_mono _ fun r => ih r.1 _ (hT.2 r.1) r.2) (Rat.le_trans (h s q _) (hm _ _ _ ?_))
    have := hT.1; omega
  | coin d k ih => simp only [Prog.run, E_bind]; exact E_le_const _ (h0 _ _) fun b hb => ih b n (hT b hb) s
def Ext (τ τ' : Table Bytes Y) : Prop := ∀ x y, look τ x = some y → look τ' x = some y
namespace Layer
theorem hashAll_budget : ∀ l : List Bytes, Prog.Budget (fun _ => 1) (hashAll l) l.length
  | [] => trivial
  | _ :: l => ⟨by simp, fun _ => Prog.Budget.bind (m := 0) (hashAll_budget l) fun _ => trivial⟩
end Layer
end Lighter
