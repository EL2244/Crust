import Target.ShuffleDef
import Target.Mass
/-! One round of swap-or-not, seen from a signed weight on the places that no tracked point holds. -/
namespace MlDsa.Target.Sn
open Skel Skel.Dist Classical
open Problems (unifT)
open Problems.PF (unifT_inj)
open FinSum (FinT univ card)

theorem sum_inj {α : Type} [FinT α] (σ : α → α) (hi : ∀ a b, σ a = σ b → a = b) (g : α → Rat) :
    lsum (univ α) (fun a => g (σ a)) = lsum (univ α) g := by
  rw [lsum_eq_length_mul_unif, lsum_eq_length_mul_unif (univ α) g]
  exact congrArg _ (unifT_inj σ hi g)
theorem unif_fst {A B : Type} [FinT A] [FinT B] [Nonempty B] (G : A → Rat) : (unifT (A × B)).E (fun p => G p.1) = (unifT A).E G := by
  have e : (unifT (A × B)).E (fun p => G p.1) = (unifT A).E fun a => (unifT B).E fun _ => G a := by
    show (unif (FinSum.pairs (univ A) (univ B))).E _ = (unif (univ A)).E fun a => (unif (univ B)).E fun _ => G a
    simp only [E_unif, FinSum.length_pairs, lsum_mul_left]
    simp only [FinSum.pairs, lsum_flatMap, lsum_map, Rat.natCast_mul, Rat.inv_mul_rev]
    grind
  rw [e]
  exact E_congr _ fun a => by rw [E_const, mass_one, Rat.one_mul]
/-- A point of xs is at b. -/
def taken {α L : Type} (xs : List L) (g : L → α) (b : α) : Prop := ∃ x ∈ xs, g x = b
theorem count_le {α L : Type} {u : List α} (hu : u.Nodup) (xs : List L) (g : L → α) :
    lsum u (fun b => if taken xs g b then 1 else 0) ≤ xs.length := by
  induction xs with
  | nil => simp [taken, lsum_zero]
  | cons x xs ih =>
    have a : lsum u (fun b => if g x = b then (1 : Rat) else 0) ≤ 1 := by
      by_cases m : g x ∈ u
      · exact le_of_eq' (lsum_ite_eq hu m fun _ => 1)
      · rw [lsum_congr (g := fun _ => 0) fun b hb => if_neg fun e : g x = b => m (e ▸ hb), lsum_zero]; decide
    have b : lsum u (fun b => if taken (x :: xs) g b then (1 : Rat) else 0) ≤
        lsum u fun b => (if g x = b then 1 else 0) + if taken xs g b then 1 else 0 := lsum_le fun b _ => by
      have e : taken (x :: xs) g b ↔ g x = b ∨ taken xs g b := by simp [taken]
      by_cases p : g x = b <;> by_cases q : taken xs g b <;> simp [e, p, q] <;> decide +kernel
    rw [lsum_add] at b
    rw [List.length_cons, Rat.natCast_add]
    simp only [Rat.natCast_ofNat]
    grind

variable {n : Nat} [NeZero n] {L : Type}
def rep (K x : Fin n) : Fin n := if x ≤ K - x then K - x else x
theorem sub_sub (K x : Fin n) : K - (K - x) = x := by grind
theorem sub_inj (K : Fin n) (a b : Fin n) (h : K - a = K - b) : a = b := by rw [← sub_sub K a, h, sub_sub]
theorem rep_sub (K x : Fin n) : rep K (K - x) = rep K x := by
  unfold rep
  rw [sub_sub]
  by_cases a : x ≤ K - x <;> by_cases b : K - x ≤ x
  · rw [if_pos a, if_pos b]; exact Fin.le_antisymm a b
  · rw [if_pos a, if_neg b]
  · rw [if_neg a, if_pos b]
  · exact absurd (Fin.le_total x (K - x)) (not_or.2 ⟨a, b⟩)
theorem rep_mem (K x : Fin n) : rep K x = x ∨ rep K x = K - x := by unfold rep; split <;> simp
theorem swap_eq (x : Fin n) (ρ : Round n) : swapOr x ρ = if ρ.2 (rep ρ.1 x) then ρ.1 - x else x := rfl
theorem swap_mem (x : Fin n) (ρ : Round n) : swapOr x ρ = x ∨ swapOr x ρ = ρ.1 - x := by rw [swap_eq]; split <;> simp
theorem swap_swap (x : Fin n) (ρ : Round n) : swapOr (swapOr x ρ) ρ = x := by
  rw [swap_eq x]
  split
  · next h => rw [swap_eq, rep_sub, if_pos h, sub_sub]
  · next h => rw [swap_eq, if_neg h]
theorem swap_inj (ρ : Round n) (a b : Fin n) (h : swapOr a ρ = swapOr b ρ) : a = b := by rw [← swap_swap a ρ, h, swap_swap]

variable (xs : List L) (g : L → Fin n) (d : Fin n → Rat)
/-- The pair of a holds a tracked point. -/
def hit (K a : Fin n) : Prop := taken xs g a ∨ taken xs g (K - a)
theorem hit_sub (K a : Fin n) : hit xs g K (K - a) ↔ hit xs g K a := by unfold hit; rw [sub_sub]; exact Or.comm
theorem hit_swap (ρ : Round n) (a : Fin n) : hit xs g ρ.1 (swapOr a ρ) ↔ hit xs g ρ.1 a := by
  rcases swap_mem a ρ with e | e <;> rw [e]
  exact hit_sub ..
noncomputable def next (ρ : Round n) (a : Fin n) : Rat := if hit xs g ρ.1 a then d (swapOr a ρ) else (d a + d (ρ.1 - a)) / 2
theorem next_zero (hd : ∀ x ∈ xs, d (g x) = 0) (ρ : Round n) (x : L) (hx : x ∈ xs) : next xs g d ρ (swapOr (g x) ρ) = 0 := by
  rw [next, if_pos ((hit_swap ..).2 (.inl ⟨x, hx, rfl⟩)), swap_swap, hd x hx]
theorem sum_next (ρ : Round n) (ψ : Fin n → Rat) : lsum (univ (Fin n)) (fun a => next xs g d ρ a * ψ a) =
    lsum (univ (Fin n)) fun a => if hit xs g ρ.1 a then d a * ψ (swapOr a ρ) else d a * ((ψ a + ψ (ρ.1 - a)) / 2) := by
  have a := sum_inj (swapOr · ρ) (swap_inj ρ) fun a => if hit xs g ρ.1 a then d (swapOr a ρ) * ψ a else 0
  have b := sum_inj (ρ.1 - ·) (sub_inj ρ.1) fun a => if hit xs g ρ.1 a then 0 else d (ρ.1 - a) * ψ a / 2
  simp only [hit_swap, swap_swap, hit_sub, sub_sub] at a b
  rw [lsum_congr (g := fun a => (if hit xs g ρ.1 a then d (swapOr a ρ) * ψ a else 0) +
      ((if hit xs g ρ.1 a then 0 else d (ρ.1 - a) * ψ a / 2) + if hit xs g ρ.1 a then 0 else d a * ψ a / 2)) fun a _ => by
    unfold next; split <;> grind, lsum_add, lsum_add, ← a, ← b, ← lsum_add, ← lsum_add]
  exact lsum_congr fun a _ => by split <;> grind
theorem sum_same (ρ : Round n) : lsum (univ (Fin n)) (next xs g d ρ) = lsum (univ (Fin n)) d := by
  have := sum_next xs g d ρ fun _ => 1
  simp only [Rat.mul_one] at this
  rw [this]
  exact lsum_congr fun a _ => by split <;> grind

/-- The bit of the pair of a is flipped. -/
def flip (a : Fin n) (ρ : Round n) : Round n := (ρ.1, setAt ρ.2 (rep ρ.1 a) (!ρ.2 (rep ρ.1 a)))
theorem flip_flip (a : Fin n) (ρ : Round n) : flip a (flip a ρ) = ρ := by
  refine Prod.ext rfl (funext fun z => ?_)
  simp only [flip, setAt_self, setAt_setAt, Bool.not_not]
  unfold setAt
  split
  · next e => rw [e]
  · rfl
theorem flip_at (a : Fin n) (ρ : Round n) : swapOr a (flip a ρ) = ρ.1 - swapOr a ρ := by
  rw [swap_eq, swap_eq]
  simp only [flip, setAt_self]
  cases ρ.2 (rep ρ.1 a) <;> simp [sub_sub]
theorem flip_off {a : Fin n} {ρ : Round n} (h : ¬ hit xs g ρ.1 a) (x : L) (hx : x ∈ xs) : swapOr (g x) (flip a ρ) = swapOr (g x) ρ := by
  have k : (flip a ρ).2 (rep ρ.1 (g x)) = ρ.2 (rep ρ.1 (g x)) := setAt_ne _ _ fun e => h ?_
  · rw [swap_eq, swap_eq, show (flip a ρ).1 = ρ.1 from rfl, k]
  rcases rep_mem ρ.1 (g x) with p | p <;> rcases rep_mem ρ.1 a with q | q <;> rw [p, q] at e
  · exact .inl ⟨x, hx, e⟩
  · exact .inr ⟨x, hx, e⟩
  · exact .inr ⟨x, hx, by rw [← e, sub_sub]⟩
  · exact .inl ⟨x, hx, sub_inj _ _ _ e⟩
theorem round_mean {Ψ : (L → Fin n) → Fin n → Rat} (loc : ∀ π π' a, (∀ x ∈ xs, π x = π' x) → Ψ π a = Ψ π' a) :
    ((unifT (Round n)).E fun ρ => lsum (univ (Fin n)) fun a => d a * Ψ (fun x => swapOr (g x) ρ) (swapOr a ρ)) =
      (unifT (Round n)).E fun ρ => lsum (univ (Fin n)) fun a => next xs g d ρ a * Ψ (fun x => swapOr (g x) ρ) a := by
  simp only [sum_next]
  rw [E_lsum, E_lsum]
  refine lsum_congr fun a _ => ?_
  let X := fun ρ : Round n => if hit xs g ρ.1 a then 0 else d a * Ψ (fun x => swapOr (g x) ρ) (swapOr a ρ)
  have f := unifT_inj (flip a) (fun p q e => by rw [← flip_flip a p, e, flip_flip]) X
  have s : (unifT (Round n)).E (fun ρ => (1 / 2) * (X ρ + X (flip a ρ))) = (unifT (Round n)).E X := by
    rw [E_mul_left, E_add, f]; grind
  let Z := fun ρ : Round n => if hit xs g ρ.1 a then d a * Ψ (fun x => swapOr (g x) ρ) (swapOr a ρ) else 0
  rw [E_congr _ (g := fun ρ => Z ρ + X ρ) fun ρ => by simp only [X, Z]; split <;> simp, E_add, ← s, ← E_add]
  refine E_congr _ fun ρ => ?_
  simp only [X, Z, show (flip a ρ).1 = ρ.1 from rfl]
  split
  · grind
  · next h =>
    rw [flip_at, loc _ _ _ (flip_off xs g h)]
    rcases swap_mem a ρ with e | e <;> rw [e]
    · grind
    · rw [sub_sub]; grind
theorem last {v s w j m : Rat} (k : v * (w * s) ≤ v * (j * s)) :
    v * (s * ((m + 3 * w) / 4) + (m - w) * (s / 4)) ≤ (j + m) * (v * 2⁻¹) * s := by grind
theorem round_square (hd : ∀ x ∈ xs, d (g x) = 0) (h0 : lsum (univ (Fin n)) d = 0) :
    ((unifT (Round n)).E fun ρ => lsum (univ (Fin n)) fun a => next xs g d ρ a * next xs g d ρ a) ≤
      ((xs.length + n : Nat) : Rat) / (2 * n) * lsum (univ (Fin n)) fun a => d a * d a := by
  let i := fun b : Fin n => if taken xs g b then (1 : Rat) else 0
  let τ := fun a b : Fin n => d a * d a * i b + ((1 - i b) * (d a * d a) + (1 - i a) * (d b * d b) + 2 * (d a * d b)) / 4
  have z : ∀ a, taken xs g a → d a = 0 := fun a ⟨x, hx, e⟩ => e ▸ hd x hx
  have e : ∀ ρ : Round n, lsum (univ (Fin n)) (fun a => next xs g d ρ a * next xs g d ρ a) =
      lsum (univ (Fin n)) fun a => τ a (ρ.1 - a) := fun ρ => by
    have a := sum_inj (swapOr · ρ) (swap_inj ρ) fun a => if hit xs g ρ.1 a then d a * d a else 0
    simp only [hit_swap] at a
    rw [lsum_congr (g := fun a => (if hit xs g ρ.1 a then d (swapOr a ρ) * d (swapOr a ρ) else 0) +
        if hit xs g ρ.1 a then 0 else (d a + d (ρ.1 - a)) / 2 * ((d a + d (ρ.1 - a)) / 2)) fun a _ => by
      unfold next; split <;> grind, lsum_add, a, ← lsum_add]
    refine lsum_congr fun a _ => ?_
    simp only [τ, i, hit]
    by_cases p : taken xs g a <;> by_cases q : taken xs g (ρ.1 - a)
    · simp only [p, q, if_true, true_or, z _ p, z _ q]; grind
    · simp only [p, q, if_true, if_false, true_or, z _ p]; grind
    · simp only [p, q, if_true, if_false, or_true, z _ q]; grind
    · simp only [p, q, if_false, or_self]; grind
  have ln : ((univ (Fin n)).length : Rat) = n := congrArg _ (FinSum.card_fin n)
  have m : ∀ a, (unifT (Round n)).E (fun ρ => τ a (ρ.1 - a)) = (n : Rat)⁻¹ * lsum (univ (Fin n)) (τ a) := fun a => by
    rw [unif_fst fun K => τ a (K - a), unifT_inj (· - a) (fun p q h => by grind) (τ a)]
    unfold unifT
    rw [E_unif, ln]
  have t := count_le (FinSum.nodup_univ (α := Fin n)) xs g
  have s0 : 0 ≤ lsum (univ (Fin n)) fun a => d a * d a := lsum_nonneg fun a _ => by
    rcases Rat.le_total (a := 0) (b := d a) with h | h
    · exact Rat.mul_nonneg h h
    · have := Rat.mul_nonneg (a := -d a) (b := -d a) (by grind) (by grind); grind
  have r : ∀ a, lsum (univ (Fin n)) (τ a) = d a * d a * ((n + 3 * lsum (univ (Fin n)) i) / 4) +
      (1 - i a) * (lsum (univ (Fin n)) (fun b => d b * d b) / 4) := fun a => by
    rw [lsum_congr (g := fun b => d a * d a / 4 + (3 / 4 * (d a * d a) * i b + ((1 - i a) / 4 * (d b * d b) + d a / 2 * d b)))
      fun b _ => by simp only [τ]; grind, lsum_add, lsum_add, lsum_add, lsum_mul_left, lsum_mul_left, lsum_mul_left, h0, lsum_const, ln]
    grind
  simp only [e]
  rw [E_lsum, lsum_congr fun a _ => (m a).trans (congrArg _ (r a)), lsum_mul_left, lsum_add, lsum_mul_right, lsum_mul_right, lsum_sub,
    lsum_const, ln, Rat.natCast_add]
  have n0 : (0 : Rat) < n := Rat.natCast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne n))
  have k := Rat.mul_le_mul_of_nonneg_left (Rat.mul_le_mul_of_nonneg_right t s0) (Rat.le_of_lt (Rat.inv_pos.2 n0))
  rw [Rat.div_def _ (2 * n), Rat.inv_mul_rev, Rat.mul_one]
  exact last k
end MlDsa.Target.Sn
