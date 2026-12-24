import Basic.Finite
/-! Numberings that are computed in both directions: pairs, and strings of bytes in base 256. -/
namespace MlDsa.Target

/-- A numbering of α by the numbers below total. -/
class Ranked (α : Type) where
  total (α) : Nat
  rank : α → Nat
  unrank : Nat → α
  rank_lt : ∀ a, rank a < total
  unrank_rank : ∀ a, unrank (rank a) = a
  rank_unrank : ∀ i < total, rank (unrank i) = i
export Ranked (total rank unrank rank_lt unrank_rank rank_unrank)
theorem total_pos (α : Type) [Ranked α] : 0 < total α := Nat.zero_lt_of_lt (rank_lt (unrank 0 : α))
theorem card_total (α : Type) [Ranked α] [FinSum.FinT α] : FinSum.card α = total α := by
  have n : ((List.range (total α)).map (unrank : Nat → α)).Nodup := FinSum.nodup_map_of_injOn _ List.nodup_range fun a ha b hb e => by
    rw [← rank_unrank (α := α) a (List.mem_range.1 ha), e, rank_unrank b (List.mem_range.1 hb)]
  have a := FinSum.le_cnt_of_list (p := fun _ => True) n fun _ _ => trivial
  have b := FinSum.cnt_le_of_list (p := fun _ : α => True) ((List.range (total α)).map unrank) fun a _ =>
    List.mem_map.2 ⟨rank a, List.mem_range.2 (rank_lt a), unrank_rank a⟩
  rw [FinSum.cnt_true, List.length_map, List.length_range] at a b
  exact Nat.le_antisymm b a

instance (n : Nat) [NeZero n] : Ranked (Fin n) where
  total := n
  rank := Fin.val
  unrank := Fin.ofNat n
  rank_lt := Fin.isLt
  unrank_rank a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
  rank_unrank _ h := Nat.mod_eq_of_lt h
instance {α β : Type} [Ranked α] [Ranked β] : Ranked (α × β) where
  total := total α * total β
  rank x := rank x.1 + total α * rank x.2
  unrank i := (unrank (i % total α), unrank (i / total α))
  rank_lt x := by
    have a := rank_lt x.1
    have b := Nat.mul_le_mul_left (total α) (Nat.succ_le_of_lt (rank_lt x.2))
    rw [Nat.mul_succ] at b
    exact Nat.lt_of_lt_of_le (by omega) b
  unrank_rank x := by
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (total_pos α), Nat.mod_eq_of_lt (rank_lt _), Nat.div_eq_of_lt (rank_lt _),
      Nat.zero_add, unrank_rank, unrank_rank]
  rank_unrank i h := by
    rw [rank_unrank _ (Nat.mod_lt _ (total_pos α)), rank_unrank _ (Nat.div_lt_of_lt_mul h), Nat.mod_add_div]

/-- The number with the digits k in base 256. -/
def number : (n : Nat) → (Fin n → Fin 256) → Nat
  | 0, _ => 0
  | n + 1, k => k 0 + 256 * number n fun j => k j.succ
theorem number_lt (n k) : number n k < 256 ^ n := by
  induction n with
  | zero => exact Nat.one_pos
  | succ n ih => have := ih fun j => k j.succ; have := (k 0).isLt; rw [number, Nat.pow_succ]; omega
theorem digit_number (n k) (j : Fin n) : Fin.ofNat 256 (number n k / 256 ^ j.val) = k j := by
  induction n with
  | zero => exact j.elim0
  | succ n ih =>
    have := (k 0).isLt
    refine Fin.cases (Fin.ext ?_) (fun j => ?_) j
    · show number (n + 1) k / 256 ^ 0 % 256 = k 0
      rw [number]; omega
    · rw [Fin.val_succ, Nat.pow_succ', ← Nat.div_div_eq_div_mul, number, show (k 0 + 256 * number n fun j => k j.succ) / 256 =
        number n fun j => k j.succ by omega, ih]
theorem number_digit (n i) (h : i < 256 ^ n) : number n (fun j => .ofNat 256 (i / 256 ^ j.val)) = i := by
  induction n generalizing i with
  | zero => rw [number]; omega
  | succ n ih =>
    have := ih (i / 256) (by rw [Nat.pow_succ] at h; omega)
    simp only [Nat.div_div_eq_div_mul, ← Nat.pow_succ'] at this
    rw [number]
    simp only [Fin.val_succ, this]
    show i / 256 ^ 0 % 256 + _ = i
    omega
instance (n : Nat) : Ranked (Fin n → Fin 256) where
  total := 256 ^ n
  rank := number n
  unrank i j := .ofNat 256 (i / 256 ^ j.val)
  rank_lt := number_lt n
  unrank_rank k := funext (digit_number n k)
  rank_unrank := number_digit n
end MlDsa.Target
