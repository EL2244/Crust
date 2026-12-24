import Refine.Ogive.Statement.Circuit
/-! # The set bits of a product

The products of a list of wires read the set bits of their numbers among 16 places. The lists of a kit have at most 16 wires. -/
namespace Refine.Ogive.Counters
open Make

/-- `mono`, with the set bits read among n places. -/
def monoUnder (n : ℕ) (x : List ℕ) : Make (List ℕ) := (List.range' 1 (2 ^ x.length - 1)).foldlM (fun m s => do
  let b := (List.range n).filter s.testBit
  let u := ((b.take (b.length / 2)).map (2 ^ ·)).sum
  pure (m ++ [← if u = 0 then pure x[b.head!]! else dot [(m[u]!, m[s - u]!)]])) [0]
theorem foldlM_congr {α : Type} {f g : α → ℕ → Make α} : ∀ (l : List ℕ) (a : α), (∀ s ∈ l, ∀ a, f a s = g a s) → l.foldlM f a = l.foldlM g a
  | [], _, _ => rfl
  | s :: l, a, h => by
    rw [List.foldlM_cons, List.foldlM_cons, h s List.mem_cons_self]
    exact congrArg _ (funext fun b => foldlM_congr l b fun t ht => h t (List.mem_cons_of_mem _ ht))
theorem foldlM_length {α : Type} (len : α → ℕ) {f : α → ℕ → Make α} (h : ∀ a s c, len (f a s c).1 = len a + 1) :
    ∀ (l : List ℕ) (a : α) c, len (l.foldlM f a c).1 = len a + l.length
  | [], _, _ => rfl
  | s :: l, a, c => (foldlM_length len h l (f a s c).1 (f a s c).2).trans (by rw [h, List.length_cons]; omega)
theorem each_length {α : Type} (b : ℕ) (f : ℕ → Make α) (c) : (each 0 b f c).1.length = b :=
  (foldlM_length List.length (fun _ _ _ => List.length_append) _ _ c).trans (by simp)
theorem add_length (x y : List ℕ) (out : Bool) (c) : (add x y out c).1.1.length = 1 + (x.length - 1) :=
  (foldlM_length (fun z : List ℕ × ℕ => z.1.length) (fun a s c => by
    dsimp only; split_ifs <;> exact List.length_append) _ _ _).trans (by simp)

/-- **Set bits.** On at most 16 wires, each longer search gives the same products. On each row the random index, the masked number and its sum with
another number have at most 16 wires. -/
theorem setBits_same : (∀ x : List ℕ, x.length ≤ 16 → ∀ k, monoUnder (16 + k) x = mono x) ∧
    ∀ ρ ∈ rows, ∀ c, (each 0 ρ.g (fun _ => rand) c).1.length ≤ 16 ∧ (masked ρ.bits c).1.length ≤ 16 ∧
      ∀ e c', (add (masked ρ.bits c).1 e true c').1.1.length ≤ 16 := by
  refine ⟨fun x hx k => foldlM_congr _ _ fun s hs m => ?_, fun ρ hρ c => ?_⟩
  · have h : s < 2 ^ 16 := by
      have := (List.mem_range'_1.1 hs).2; have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hx; have := Nat.two_pow_pos x.length; omega
    have e : (List.range (16 + k)).filter s.testBit = setBits s := by
      rw [setBits, List.range_add, List.filter_append, List.append_right_eq_self, List.filter_eq_nil_iff]
      intro i hi
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hi
      simp [Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right 16 j)))]
    rw [e]
  · obtain ⟨a, b⟩ := (by decide : ∀ ρ ∈ rows, ρ.g ≤ 16 ∧ ρ.bits ≤ 16) ρ hρ
    have r : (each 0 ρ.bits (fun _ => rand) c).1.length = ρ.bits := each_length _ _ c
    have m : (masked ρ.bits c).1.length ≤ 16 :=
      (congrArg (· + 1) (add_length ((each 0 ρ.bits (fun _ => rand) c).1.drop 1) _ false _)).trans_le (by rw [List.length_drop, r]; omega)
    exact ⟨(each_length _ _ c).trans_le a, m, fun e c' => (add_length _ e true c').trans_le (by omega)⟩
end Refine.Ogive.Counters
