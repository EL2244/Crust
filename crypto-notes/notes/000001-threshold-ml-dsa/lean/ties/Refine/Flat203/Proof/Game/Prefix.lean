import Refine.Flat203.Proof.Game.Cells
import Refine.Flat203.Proof.Game.RegPrefix
/-! # No frame on held keys begins another -/
noncomputable section
namespace Refine.Flat203
open Aggregate.Iop Aggregate.Iop.Compile Refine.Flat
open Common (Bytes)
open Refine.Aggregate (pad begun_eq bytesOf bytesOf_length le le_length ofLe ofLe_le words_lt zeros)
open Refine.Registration (bodyLength ofLe_small key_length)

def lab : Fin 7 → Bytes := ![pad "aggregate/flat-name", pad "aggregate/flat-keys", pad "aggregate/flat-203-key",
  pad "aggregate/flat-203-tree", pad "unused", pad "aggregate/flat-203-round", pad "aggregate/flat-pair"]
theorem lab_len : ∀ i, (lab i).length = 64 := by decide
theorem lab_inj : ∀ i j, lab i = lab j → i = j := by decide
def Sh (x : Bytes) : Prop := ∃ i key head body, x = lab i ++ (key ++ (head ++ body)) ∧
  key.length = 64 ∧ head.length = 8 ∧ body.length = bodyLength i head
theorem Sh.eq {x y : Bytes} (hx : Sh x) (hy : Sh y) (h : x <+: y) : x = y := by
  obtain ⟨i, k, a, b, rfl, h1, h2, h3⟩ := hx
  obtain ⟨i', k', a', b', rfl, h1', h2', h3'⟩ := hy
  obtain ⟨t, e⟩ := h
  simp only [List.append_assoc] at e
  obtain ⟨e₁, f₁⟩ := List.append_inj e (by rw [lab_len, lab_len])
  obtain ⟨e₂, f₂⟩ := List.append_inj f₁ (h1.trans h1'.symm)
  obtain ⟨e₃, f₃⟩ := List.append_inj f₂ (h2.trans h2'.symm)
  have e₀ := lab_inj _ _ e₁
  have := congrArg List.length f₃
  rw [List.length_append, h3, h3', e₀, e₃] at this
  obtain rfl : t = [] := List.length_eq_zero_iff.1 (by omega)
  rw [e₀, e₂, e₃, ← f₃, List.append_nil]
theorem tree_sh (k : Fin 8 → Word) (x w : ℕ) (a b : Fin 256) (body : List Word) (hw : w < 2 ^ 16) (hb : body.length = w) :
    Sh (Refine.Aggregate.begun "aggregate/flat-203-tree" k ++ le 4 x ++ [a, b] ++ le 2 w ++ bytesOf body) := by
  have e : ofLe ((le 4 x ++ ([a, b] ++ le 2 w)).drop 6) = w := by
    rw [← List.append_assoc, List.drop_left' (by simp), ofLe_small (by omega)]
  exact ⟨3, _, le 4 x ++ ([a, b] ++ le 2 w), bytesOf body, by simp only [begun_eq, List.append_assoc]; rfl, key_length k,
      by simp, by rw [bodyLength, if_neg (by decide), if_neg (by decide), if_pos (by decide), e, bytesOf_length, hb]⟩
theorem frame_sh {z : In ⊕ (Fin 8 → Fin 256)} (j : ℕ) (h : 0 < cells.withStreams.width z) :
    Sh (cells.withStreams.frame z j) := by
  rcases z with ⟨_ | k, ⟨t, x, row⟩ | ⟨p, a, b⟩ | ⟨_ | nm, w⟩ | ⟨cls, i, cv, m⟩⟩ | α
  · exact absurd h (lt_irrefl 0)
  · exact absurd h (lt_irrefl 0)
  · have := words_lt w
    exact ⟨0, _, le 8 w.1.length, bytesOf w.1, by simp only [Framing.withStreams, cells, Framing.named, begun_eq, List.append_assoc]; rfl,
      key_length 0, by simp, by rw [bodyLength, if_pos (by decide), ofLe_small (by omega), bytesOf_length]⟩
  · have := words_lt w
    exact ⟨1, _, le 8 w.1.length, bytesOf w.1, by simp only [Framing.withStreams, cells, Framing.named, begun_eq, List.append_assoc]; rfl,
      key_length nm, by simp, by rw [bodyLength, if_pos (by decide), ofLe_small (by omega), bytesOf_length]⟩
  · have := words_lt m
    exact ⟨2, _, le 4 m.1.length ++ [0, 0, cls, 0], bytesOf m.1,
      by simp only [Framing.withStreams, cells, Framing.named, unnamed, rounds, begun_eq, List.append_assoc]; rfl, key_length 0, by simp,
      by rw [bodyLength, if_neg (by decide), if_pos rfl, List.take_left' (by simp), ofLe_small (by omega), bytesOf_length]⟩
  · have hr : row.1.length < 2 ^ 16 := by
      by_contra hn
      exact absurd (h.trans_eq (if_neg hn)) (lt_irrefl 0)
    exact tree_sh _ _ _ _ _ _ hr rfl
  · have := tree_sh k p.index 12 p.height p.tree (List.ofFn a ++ List.ofFn b) (by omega) (by
      rw [List.length_append, List.length_ofFn, List.length_ofFn]; rfl)
    have e : le 2 12 = [12, 0] := by decide
    rw [e] at this
    simpa only [Framing.withStreams, cells, Framing.named, unnamed, rounds, List.append_assoc, List.cons_append, List.nil_append] using this
  · exact absurd h (lt_irrefl 0)
  · exact absurd h (lt_irrefl 0)
  · have := words_lt m
    exact ⟨5, _, le 4 m.1.length ++ (le 2 i ++ [cls, 0]),
      bytesOf (List.ofFn cv ++ List.replicate (zeros m.1.length) 0 ++ m.1) ++ le 4 j,
      by simp only [Framing.withStreams, cells, Framing.named, unnamed, rounds, begun_eq, List.append_assoc]; rfl, key_length k, by simp,
      by rw [bodyLength, if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos rfl, List.take_left' (by simp),
        ofLe_small (by omega)]; simp only [List.length_append, bytesOf_length, le_length, List.length_ofFn, List.length_replicate]⟩
  · exact ⟨6, _, le 4 j ++ le 4 1, List.ofFn α, by simp only [Framing.withStreams, begun_eq, List.append_assoc]; rfl,
      key_length 0, by simp, by simp [bodyLength]⟩
/-- No frame on held keys is a proper prefix of another. -/
theorem held_prefix_free {z z' j j'} (h : 0 < cells.withStreams.width z) (h' : 0 < cells.withStreams.width z')
    (e : cells.withStreams.frame z j <+: cells.withStreams.frame z' j') :
    cells.withStreams.frame z j = cells.withStreams.frame z' j' := (frame_sh j h).eq (frame_sh j' h') e
end Refine.Flat203
