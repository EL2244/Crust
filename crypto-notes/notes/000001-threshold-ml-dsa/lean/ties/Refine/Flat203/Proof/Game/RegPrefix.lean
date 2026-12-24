import Refine.Flat203.Proof.Game.RegCells
/-! # No frame of the registered form begins another -/
noncomputable section
namespace Refine.Registration
open Aggregate.Iop Aggregate.Iop.Compile Refine.Flat
open Aggregate.Registered (Coins In)
open Aggregate.Iop.Fields (K)
open Common (Bytes)
open Refine.Aggregate (pad begun_eq bytesOf bytesOf_length le le_length ofLe ofLe_le words_lt zeros)

/-- The length of the bytes after the head, from the number of the label and the head. -/
def bodyLength (i : Fin 7) (head : Bytes) : ℕ :=
  if i.val ≤ 1 then 8 * ofLe head else if i = 2 then 8 * ofLe (head.take 4) else if i.val ≤ 4 then 8 * ofLe (head.drop 6)
  else if i = 5 then 8 * (8 + zeros (ofLe (head.take 4)) + ofLe (head.take 4)) + 4 else 8
/-- The bytes are a label, a key, a head and a body of the length that label and head give. -/
def Shaped (tag : String) (x : Bytes) : Prop := ∃ i key head body, x = label tag i ++ (key ++ (head ++ body)) ∧
  key.length = 64 ∧ head.length = 8 ∧ body.length = bodyLength i head

variable {tag : String}
theorem Shaped.eq (ht : Tagged tag) {x y : Bytes} (hx : Shaped tag x) (hy : Shaped tag y) (h : x <+: y) : x = y := by
  obtain ⟨i, k, a, b, rfl, h1, h2, h3⟩ := hx
  obtain ⟨i', k', a', b', rfl, h1', h2', h3'⟩ := hy
  obtain ⟨t, e⟩ := h
  have l := (labels ht).1
  simp only [List.append_assoc] at e
  obtain ⟨e₁, f₁⟩ := List.append_inj e (by rw [l, l])
  obtain ⟨e₂, f₂⟩ := List.append_inj f₁ (h1.trans h1'.symm)
  obtain ⟨e₃, f₃⟩ := List.append_inj f₂ (h2.trans h2'.symm)
  have e₀ := (labels ht).2 e₁
  have := congrArg List.length f₃
  rw [List.length_append, h3, h3', e₀, e₃] at this
  obtain rfl : t = [] := List.length_eq_zero_iff.1 (by omega)
  rw [e₀, e₂, e₃, ← f₃, List.append_nil]

theorem ofLe_small {n x : ℕ} (h : x < 256 ^ n) : ofLe (le n x) = x := by rw [ofLe_le, Nat.mod_eq_of_lt h]
theorem key_length (k : Fin 8 → Word) : (bytesOf (List.ofFn k)).length = 64 := by simp
theorem tree_shaped (k) (x w : ℕ) (a b : Fin 256) (body : List Word) (hw : w < 2 ^ 16) (hb : body.length = w) :
    Shaped tag (onTree tag k ++ le 4 x ++ [a, b] ++ le 2 w ++ bytesOf body) := by
  have e : ofLe ((le 4 x ++ ([a, b] ++ le 2 w)).drop 6) = w := by
    rw [← List.append_assoc, List.drop_left' (by simp), ofLe_small (by omega)]
  rcases k with k | k
  · exact ⟨3, _, le 4 x ++ ([a, b] ++ le 2 w), bytesOf body, by simp only [onTree, begun_eq, List.append_assoc]; rfl, key_length k,
      by simp, by rw [bodyLength, if_neg (by decide), if_neg (by decide), if_pos (by decide), e, bytesOf_length, hb]⟩
  · exact ⟨4, _, le 4 x ++ ([a, b] ++ le 2 w), bytesOf body, by simp only [onTree, begun_eq, List.append_assoc]; rfl, key_length k,
      by simp, by rw [bodyLength, if_neg (by decide), if_neg (by decide), if_pos (by decide), e, bytesOf_length, hb]⟩

variable {E : Type} [Field E] [Algebra K E] [Fintype E] {c : Coins E} [Fact (c.hw ≤ 8)]
theorem frame_shaped {z : In c ⊕ (Fin 8 → Fin 256)} (j : ℕ) (h : 0 < (cells c tag).withStreams.width z) :
    Shaped tag ((cells c tag).withStreams.frame z j) := by
  have hw : c.hw ≤ 8 := Fact.out
  rcases z with ⟨_ | k, ⟨t, x, row⟩ | ⟨p, a, b⟩ | w | ⟨cls, i, cv, m⟩⟩ | α
  · exact absurd h (lt_irrefl 0)
  · exact absurd h (lt_irrefl 0)
  · have := words_lt w
    have e : ofLe (le 8 w.1.tail.length) = w.1.tail.length := ofLe_small (by rw [List.length_tail]; omega)
    by_cases h0 : w.1.head? = some 0
    · exact ⟨0, _, le 8 w.1.tail.length, bytesOf w.1.tail,
        by simp only [Framing.withStreams, cells, if_pos h0, begun_eq, List.append_assoc]; rfl, key_length 0, by simp,
        by rw [bodyLength, if_pos (by decide), e, bytesOf_length]⟩
    · exact ⟨1, _, le 8 w.1.tail.length, bytesOf w.1.tail,
        by simp only [Framing.withStreams, cells, if_neg h0, begun_eq, List.append_assoc]; rfl, key_length 0, by simp,
        by rw [bodyLength, if_pos (by decide), e, bytesOf_length]⟩
  · have := words_lt m
    exact ⟨2, _, le 4 m.1.length ++ [0, 0, cls, 0], bytesOf m.1,
      by simp only [Framing.withStreams, cells, begun_eq, List.append_assoc]; rfl, key_length 0, by simp,
      by rw [bodyLength, if_neg (by decide), if_pos rfl, List.take_left' (by simp), ofLe_small (by omega), bytesOf_length]⟩
  · have hr : row.1.length < 2 ^ 16 := by
      by_contra hn
      rcases k with k | k <;> exact absurd (h.trans_eq (if_neg hn)) (lt_irrefl 0)
    rcases k with k | k <;> exact tree_shaped _ _ _ _ _ _ hr rfl
  · rcases k with k | k <;> exact tree_shaped _ _ _ _ _ _ (by omega) (by
      rw [List.length_append, List.length_ofFn, List.length_ofFn]; exact (Nat.two_mul _).symm)
  · rcases k with k | k <;> exact absurd h (lt_irrefl 0)
  · rcases k with k | k
    · have := words_lt m
      exact ⟨5, _, le 4 m.1.length ++ (le 2 i ++ [cls, 0]),
        bytesOf (List.ofFn cv ++ List.replicate (zeros m.1.length) 0 ++ m.1) ++ le 4 j,
        by simp only [Framing.withStreams, cells, begun_eq, List.append_assoc]; rfl, key_length k, by simp,
        by rw [bodyLength, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl, List.take_left' (by simp),
          ofLe_small (by omega)]; simp only [List.length_append, bytesOf_length, le_length, List.length_ofFn, List.length_replicate]⟩
    · exact absurd h (lt_irrefl 0)
  · exact ⟨6, _, le 4 j ++ le 4 1, List.ofFn α, by simp only [Framing.withStreams, begun_eq, List.append_assoc]; rfl,
      key_length 0, by simp, by simp [bodyLength]⟩

theorem cells_prefix (ht : Tagged tag) {z z' : In c ⊕ (Fin 8 → Fin 256)} {j j' : ℕ} (h : 0 < (cells c tag).withStreams.width z)
    (h' : 0 < (cells c tag).withStreams.width z')
    (e : (cells c tag).withStreams.frame z j <+: (cells c tag).withStreams.frame z' j') :
    (cells c tag).withStreams.frame z j = (cells c tag).withStreams.frame z' j' :=
  (frame_shaped j h).eq ht (frame_shaped j' h') e

end Refine.Registration
