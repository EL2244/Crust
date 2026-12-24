import Caller.Binds
import Caller.Relay
import CallerProg.Text
/-! The proof of Binds. -/
namespace Threshold.Caller
open CCode

theorem word_inj : ∀ {a b r s : Bytes}, 32 ∉ a → 32 ∉ b → a ++ 32 :: r = b ++ 32 :: s → a = b ∧ r = s
  | [], [], _, _, _, _, h => ⟨rfl, (List.cons.inj h).2⟩
  | [], _ :: _, _, _, _, k, h => absurd ((List.cons.inj h).1 ▸ List.mem_cons_self) k
  | _ :: _, [], _, _, k, _, h => absurd ((List.cons.inj h).1 ▸ List.mem_cons_self) k
  | _ :: _, _ :: _, _, _, k, k', h => by
    obtain ⟨rfl, g⟩ := List.cons.inj h
    obtain ⟨rfl, u⟩ := word_inj (fun m => k (List.mem_cons_of_mem _ m)) (fun m => k' (List.mem_cons_of_mem _ m)) g
    exact ⟨rfl, u⟩
theorem hex_inj : ∀ {a b : Bytes}, (∀ v ∈ a, v < 256) → (∀ v ∈ b, v < 256) → hex a = hex b → a = b
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h | _ :: _, [], _, _, h => by cases h
  | x :: a, y :: b, k, k', h => by
    have hx := k x List.mem_cons_self
    have hy := k' y List.mem_cons_self
    simp only [hex, List.flatMap_cons, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.cons.injEq] at h
    obtain ⟨h1, h2, h⟩ := h
    rw [hex_inj (fun v m => k v (List.mem_cons_of_mem _ m)) (fun v m => k' v (List.mem_cons_of_mem _ m)) h, show x = y by
      split at h1 <;> split at h1 <;> split at h2 <;> split at h2 <;> omega]
theorem hex_word {a : Bytes} : 32 ∉ hex a := fun m => by
  simp only [hex, List.mem_flatMap, List.mem_map] at m
  obtain ⟨_, -, d, -, e⟩ := m; split at e <;> omega
theorem dec_word {x : Nat} : 32 ∉ dec x := fun m => by have := dec_digit x _ m; omega
theorem binds : Binds := by
  rintro ⟨e, d, o, t, a, b, k⟩ ⟨e', d', o', t', a', b', k'⟩ mk ⟨he, ht, hk⟩ ⟨he', ht', hk'⟩ h inj
  simp only [Named.Apart, Named.hashed, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append, List.zip_cons_cons, List.forall_mem_cons] at inj
  obtain ⟨l, a0, a1, a2, a3, b0, b1, b2, b3, -⟩ := inj
  have l := l h
  have side : ∀ {y y' : Bytes × Bytes}, (sha3 y.1 = sha3 y'.1 → y.1 = y'.1) → (sha3 y.2 = sha3 y'.2 → y.2 = y'.2) →
      (sha3 (sha3 y.1 ++ sha3 y.2) = sha3 (sha3 y'.1 ++ sha3 y'.2) → sha3 y.1 ++ sha3 y.2 = sha3 y'.1 ++ sha3 y'.2) →
      (sha3 (mk ++ word y.1 y.2) = sha3 (mk ++ word y'.1 y'.2) → mk ++ word y.1 y.2 = mk ++ word y'.1 y'.2) →
      hex (marked mk (word y.1 y.2)) = hex (marked mk (word y'.1 y'.2)) → y = y' := fun i0 i1 i2 i3 q =>
    have := List.append_inj (i2 (List.append_cancel_left (i3 (hex_inj (sha3_bytes _) (sha3_bytes _) q)))) (by simp [length_sha3])
    Prod.ext (i0 this.1) (i1 this.2)
  have kind : ∀ e : Nat, 32 ∉ str (if e = 1 then "keygen" else if e = 3 then "leave" else "join") := fun e => by
    repeat' split
    all_goals decide
  have name : ∀ (e : Nat) (t : Bytes), 32 ∉ if e = 1 then str "-" else hex (t.take 64) := fun e t => by
    split
    · decide
    · exact hex_word
  simp only [Named.line, approval, join, show str " " = [32] by decide, List.intercalate, List.intersperse_cons₂, List.intersperse_single, List.flatten_cons,
    List.flatten_nil, List.append_assoc, List.cons_append, List.nil_append] at l
  obtain ⟨l1, l⟩ := word_inj (kind _) (kind _) l
  obtain ⟨l2, l⟩ := word_inj dec_word dec_word l
  obtain ⟨l3, l⟩ := word_inj dec_word dec_word l
  obtain ⟨l4, l⟩ := word_inj (name _ _) (name _ _) l
  obtain ⟨l5, l⟩ := word_inj hex_word hex_word l
  obtain ⟨l6, l⟩ := word_inj hex_word hex_word l
  obtain ⟨l7, -⟩ := word_inj hex_word hex_word l
  obtain rfl : e = e' := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he he'
    rcases he with rfl | rfl | rfl <;> rcases he' with rfl | rfl | rfl <;> first | rfl | exact absurd l1 (by decide)
  refine ⟨rfl, dec_inj l2, dec_inj l3, hex_inj hk hk' l7, fun n => ?_, fun n => ?_⟩
  · rw [if_neg n, if_neg n] at l4 l6
    exact ⟨hex_inj (fun v m => ht v (List.mem_of_mem_take m)) (fun v m => ht' v (List.mem_of_mem_take m)) l4, side b0 b1 b2 b3 l6⟩
  · rw [if_neg n, if_neg n] at l5
    exact side a0 a1 a2 a3 l5
end Threshold.Caller
