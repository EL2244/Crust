import Rep3.Protocol.Tape
/-! A sum of hashes under fresh keys takes a given value with probability at most `2 / 2^128`. -/
namespace Faest.Rep3.Three.Tags
open List (range)

theorem never {α} [Enum α] {p : α → Prop} (h : ∀ a, ¬ p a) : avg (fun a => ind (p a)) = 0 :=
  (avg_congr fun a => ind_false (h a)).trans avg_zero

theorem affine {α} [Enum α] [Nonempty α] (sh : K → α → α) (inv : ∀ t a, sh t (sh t a) = a) (f g : α → K)
    (h : ∀ t a, f (sh t a) = f a + t * g a) (c) : avg (fun a => ind (f a = c)) ≤ avg (fun a => ind (g a = 0)) + 1 / 2 ^ 128 := by
  have e (t) : avg (fun a => ind (f a = c)) = avg fun a => ind (f a + t * g a = c) := by
    rw [← avg_inj (sh t) fun x y e => by rw [← inv t x, e, inv]]; simp only [h]
  rw [← avg_const (α := K) (avg fun a => ind (f a = c)), avg_congr e, avg_comm, ← avg_const (α := α) (1 / 2 ^ 128), ← avg_add]
  refine avg_mono fun a => ?_
  by_cases z : g a = 0
  · rw [ind_true z]; exact Rat.le_trans (avg_le fun _ => ind_le_one _) (by decide +kernel)
  · rw [ind_false z]
    refine Rat.le_trans (avg_ind_le_of_unique fun x y hx hy => ?_) (by rw [card_gf]; decide +kernel)
    exact (by grind : ∀ x y u v c : K, v ≠ 0 → u + x * v = c → u + y * v = c → x = y) _ _ _ _ _ z hx hy

theorem total_single {n k} (h : k < n) (x : K) : total (range n) (fun i => if i = k then x else 0) = x := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [total_range_succ]
    by_cases e : n = k
    · rw [total_eq_zero fun i m => ite_eq_right (by have := List.mem_range.1 m; omega)]; simp [e]
    · rw [ih (by omega)]; simp [e]

theorem hashes_rare {path : List Op} {j : Party} {B n s l : Nat} (hB : bitsRead path j ≤ B) (y : Nat → Bits) (hs : s < n)
    (need : (opAt path s).need j .keys = keySize (y s).length) (nz : element (y s) l ≠ 0) (c : K) :
    avg (fun τ : BitVec B => ind (total (range n) (fun r => hash (block path j τ.getLsbD r .keys) (y r)) = c)) ≤ 2 / 2 ^ 128 := by
  have hl : 128 * l < (y s).length := Nat.lt_of_not_le (nz ∘ element_of_le)
  obtain ⟨sh, inv, other, here⟩ : ∃ sh : Nat → K → BitVec B → BitVec B, (∀ k t τ, sh k t (sh k t τ) = τ) ∧
      (∀ k t τ r, r ≠ s → block path j (sh k t τ).getLsbD r .keys = block path j τ.getLsbD r .keys) ∧
      ∀ k, k < 16 + ((y s).length + 2047) / 2048 → ∀ t τ i,
        element (block path j (sh k t τ).getLsbD s .keys) i = element (block path j τ.getLsbD s .keys) i + if i = k then t else 0 := by
    refine ⟨fun k t => patch path j fun r _ =>
      if r = s then elements ((range (16 + ((y s).length + 2047) / 2048)).map fun i => if i = k then t else 0) else [],
      fun _ _ _ => patch_patch .., fun k t τ r h => block_patch_nil hB τ (ite_eq_right h), fun k hk t τ i => ?_⟩
    rw [block_patch hB, element_xor (by simp), ite_eq_left rfl, fit_self (by simp [need, keySize]), element_elements]
    congr 1
    generalize 16 + ((y s).length + 2047) / 2048 = N at hk
    by_cases h : i < N
    · simp [h]
    · simp [h, show i ≠ k by omega]
  let g (τ : BitVec B) : K := total (range (((y s).length + 127) / 128)) fun i =>
    if i / 16 = l / 16 then element (block path j τ.getLsbD s .keys) (i % 16) * element (y s) i else 0
  have inner := affine (sh (l % 16)) (inv _) g (fun _ => element (y s) l) (fun t τ => by
    rw [← total_single (show l < ((y s).length + 127) / 128 by omega) (t * _), ← total_add]
    refine total_congr fun i _ => ?_
    rw [here _ (by omega)]
    by_cases e : i = l
    · simp only [e, ite_true]; exact Lean.Grind.Semiring.right_distrib ..
    · by_cases d : i / 16 = l / 16
      · simp [e, d, show i % 16 ≠ l % 16 by omega]
      · simp [e, d]) 0
  rw [never fun _ => nz] at inner
  refine Rat.le_trans (affine (sh (16 + l / 16)) (inv _) _ g (fun t τ => ?_) c) (Rat.le_trans (Rat.add_le_add_right.2 inner) (by decide +kernel))
  rw [← total_single hs (t * _), ← total_add]
  refine total_congr fun r _ => ?_
  by_cases e : r = s
  · rw [ite_eq_left e, e, mul_total, hash, hash, ← total_add]
    refine total_congr fun i _ => ?_
    rw [here _ (by omega), here _ (by omega), ite_eq_right (show ¬ i % 16 = 16 + l / 16 by omega)]
    by_cases d : i / 16 = l / 16 <;> simp [d, Lean.Grind.Semiring.right_distrib, Lean.Grind.Semiring.mul_assoc]
  · simp [other _ _ _ _ e, e]

end Faest.Rep3.Three.Tags
