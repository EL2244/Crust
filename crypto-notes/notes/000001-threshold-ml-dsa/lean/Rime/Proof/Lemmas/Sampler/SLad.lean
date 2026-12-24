import Rime.Proof.Lemmas.Sampler.SEx
import Rime.Proof.Lemmas.Sampler.SStmt

open scoped BigOperators Nat
open Finset

namespace Rime.Lemmas.Sampler.S
open Rime.Lemmas.Sampler

noncomputable def exW : List ℕ → (ℤ → ℝ) → ℝ
  | [], f => f 0
  | w :: ws, f => (exW ws f + exW ws fun u => f (w + u)) / 2

theorem sum_bits (ws : List ℕ) : ∀ (n : ℕ), ws.length = n → ∀ f : ℤ → ℝ,
    ∑ x : Fin n → Bool, f (wsum ws (extB x) 0 : ℕ) = 2 ^ n * exW ws f := by
  induction ws with
  | nil => intro n hn f; subst hn; simp [wsum, exW]
  | cons w ws ih =>
    intro n hn f
    rw [List.length_cons] at hn
    subst hn
    rw [sum_fun_succ, Fintype.sum_bool]
    have e1 : ∀ (b : Bool) (x : Fin ws.length → Bool),
        wsum (w :: ws) (extB (Fin.cons b x : Fin (ws.length + 1) → Bool)) 0 =
        (if b then w else 0) + wsum ws (extB x) 0 := by
      intro b x
      rw [wsum, extB_cons_zero, wsum_shift]
      congr 2
      funext r
      exact extB_cons_succ b x r
    simp only [e1, if_true, Bool.false_eq_true, if_false, zero_add, Nat.cast_add]
    rw [ih _ rfl f, ih _ rfl fun u => f (w + u), exW, pow_succ]
    ring

theorem exW_append (ws vs : List ℕ) : ∀ f : ℤ → ℝ,
    exW (ws ++ vs) f = exW ws fun u => exW vs fun v => f (u + v) := by
  induction ws with
  | nil => intro f; simp [exW]
  | cons w ws ih =>
    intro f
    simp only [List.cons_append, exW]
    rw [ih f, ih fun u => f (w + u)]
    simp only [add_assoc]

theorem exW_replicate (w : ℕ) : ∀ (a : ℕ) (f : ℤ → ℝ),
    exW (List.replicate a w) f = ∑ k ∈ range (a + 1), wB a k * f (w * (k : ℤ))
  | 0, f => by simp [exW, wB]
  | a + 1, f => by
    rw [List.replicate_succ, exW, exW_replicate w a, exW_replicate w a, Finset.sum_range_succ' _ (a + 1)]
    have h1 : ∀ k, wB (a + 1) (k + 1) = (wB a k + wB a (k + 1)) / 2 := by
      intro k; unfold wB; rw [Nat.choose_succ_succ', pow_succ]; push_cast; field_simp
    have h0 : wB (a + 1) 0 = wB a 0 / 2 := by unfold wB; simp [pow_succ]; field_simp
    have h2 : wB a (a + 1) = 0 := by unfold wB; simp
    have h3 : ∑ k ∈ range (a + 1), wB a k * f (w * (k : ℤ)) =
        ∑ k ∈ range (a + 1), wB a (k + 1) * f (w * ((k + 1 : ℕ) : ℤ)) + wB a 0 * f (w * ((0 : ℕ) : ℤ)) := by
      rw [← Finset.sum_range_succ' (fun k => wB a k * f (w * (k : ℤ))) (a + 1), Finset.sum_range_succ _ (a + 1),
        h2, zero_mul, add_zero]
    rw [h3]
    simp only [h1, h0]
    have h4 : ∀ k : ℕ, (w : ℤ) + w * (k : ℤ) = w * ((k + 1 : ℕ) : ℤ) := by intro k; push_cast; ring
    simp only [h4]
    have h5 : ∑ k ∈ range (a + 1), (wB a k + wB a (k + 1)) / 2 * f (w * ((k + 1 : ℕ) : ℤ)) =
        (∑ k ∈ range (a + 1), wB a k * f (w * ((k + 1 : ℕ) : ℤ)) +
          ∑ k ∈ range (a + 1), wB a (k + 1) * f (w * ((k + 1 : ℕ) : ℤ))) / 2 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [h5]; ring

theorem exW_flat (m : List ℕ) : ∀ (D : ℕ) (f : ℤ → ℝ),
    exW ((List.range D).flatMap fun l => List.replicate (m.getD l 0) (2 ^ l)) f = ex m 0 D f
  | 0, _ => rfl
  | D + 1, f => by
    rw [List.range_succ, List.flatMap_append, exW_append, exW_flat m D, ex_succ]
    congr 1
    funext u
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, exW_replicate, zero_add, smul_eq_mul]
    push_cast
    rfl

theorem sum_ladder (m : List ℕ) (f : ℤ → ℝ) :
    ∑ x : Fin m.sum → Bool, f (ladSum m (extB x)) = 2 ^ m.sum * ex m 0 m.length f := by
  simp only [ladSum_eq]
  rw [sum_bits (ladW m) _ (ladW_length m), ladW, exW_flat]

theorem ladEx : LadEx := by
  intro m z
  have h := sum_ladder m fun u => if u - half m = z then (1 : ℝ) else 0
  unfold Kz ladCount
  rw [div_eq_iff (by positivity), mul_comm, ← h, Finset.card_filter]
  push_cast
  rfl

end Rime.Lemmas.Sampler.S
