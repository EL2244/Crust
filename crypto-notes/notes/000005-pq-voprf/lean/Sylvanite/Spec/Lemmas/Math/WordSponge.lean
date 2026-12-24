import Sylvanite.Spec.Lemmas.Math.Hash
/-! The SHAKE256 sponge on messages of whole words, one word at a time. -/
namespace Sylvanite.Hash
open Fips202

/-- A block is the first 17 words of the state after the last permutation of the absorbing phase. -/
theorem shakeBlock_eq (m : List Byte) (i : Fin 17) :
    shakeBlock m i = (absorbed 136 0x1f#8 m).getD i 0 := by
  rw [← wordAt_bytes]
  have hi := i.2
  have : shake256 m 136 = (bytes (absorbed 136 0x1f#8 m)).take 136 := by
    simp [shake256_eq, sponge, squeeze, bytes, bytesOfState]
  simp only [shakeBlock, wordAt, this]
  rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]

def xorW (s : List Word) (p : ℕ) (w : Word) : List Word := s.set p (s.getD p 0 ^^^ w)

/-- The state when the message so far is the words `m`. -/
def midW (m : List Word) : List Word := mid 136 (bytes m)

theorem midW_len (m : List Word) : (midW m).length = 25 := length_mid (by omega) _

theorem xorBlock_word (s b : List Word) (w : Word) (h : b.length < s.length) :
    xorBlock s (bytes (b ++ [w])) = xorW (xorBlock s (bytes b)) b.length w := by
  apply ext_getD 0#64
  · simp [xorW, length_xorBlock]
  · intro k hk
    rw [length_xorBlock] at hk
    have e (x : List Word) (j) (hj : j < s.length) :
        (xorBlock s (bytes x)).getD j 0#64 = s.getD j 0#64 ^^^ x.getD j 0 := by
      rw [getD_xorBlock _ _ _ hj, ← wordAt_bytes]; rfl
    unfold xorW
    rw [getD_set, e _ _ hk]
    split_ifs with c
    · obtain ⟨rfl, -⟩ := c
      have := e b _ h
      simp only [BitVec.ofNat_eq_ofNat] at this ⊢
      rw [this, getD_append_ge _ le_rfl, getD_of_ge _ (le_refl b.length)]
      simp
    · rw [e _ _ hk]
      rw [length_xorBlock] at c
      rcases Nat.lt_or_gt_of_ne (show b.length ≠ k from fun x => c ⟨x, h⟩) with l | l
      · rw [getD_of_ge (l := b) _ (by omega), getD_of_ge (l := b ++ [w]) _ (by simp; omega)]
      · rw [getD_append_lt _ l]

theorem midW_nil : midW [] = zeroState := mid_nil 136

theorem midW_snoc (m : List Word) (w : Word) :
    midW (m ++ [w]) = if m.length % 17 + 1 = 17 then keccakF (xorW (midW m) (m.length % 17) w)
      else xorW (midW m) (m.length % 17) w := by
  obtain ⟨P, b, rfl, hP, hb⟩ : ∃ P b : List Word, m = P ++ b ∧ 17 ∣ P.length ∧ b.length < 17 :=
    ⟨m.take (17 * (m.length / 17)), m.drop (17 * (m.length / 17)), by simp,
      ⟨m.length / 17, by rw [List.length_take]; omega⟩, by rw [List.length_drop]; omega⟩
  have hd : 136 ∣ (bytes P).length := by rw [length_bytes]; omega
  have hm : (P ++ b).length % 17 = b.length := by rw [List.length_append]; omega
  have hl : (mid 136 (bytes P)).length = 25 := midW_len P
  rw [hm]
  unfold midW
  rw [List.append_assoc, bytes_append P, bytes_append P,
    mid_rest (by omega) _ (bytes b) hd (by rw [length_bytes]; omega), ← xorBlock_word _ _ _ (by omega)]
  split_ifs with c
  · rw [mid_block (by omega) _ _ hd (by rw [length_bytes]; simp; omega)]; rfl
  · rw [mid_rest (by omega) _ _ hd (by rw [length_bytes]; simp; omega)]

/-- The state before the last permutation. -/
def padW (m : List Word) : List Word :=
  xorW (xorW (midW m) (m.length % 17) 0x1f#64) 16 0x8000000000000000#64

theorem shakeBlock_words (m : List Word) (i : Fin 17) :
    shakeBlock (bytes m) i = (keccakF (padW m)).getD i 0 := by
  rw [shakeBlock_eq, absorbed_eq (by omega) (by omega) _ (by decide), length_bytes]
  have h1 : 8 * m.length % 136 / 8 = m.length % 17 := by omega
  have h2 : 8 * m.length % 136 % 8 = 0 := by omega
  simp only [xorByte, h1, h2]
  rfl

/-- A message of fewer than 16 words fits one block. -/
theorem padW_short (m : List Word) (h : m.length < 16) : padW m =
    ((m ++ List.replicate (25 - m.length) 0).set m.length 0x1f#64).set 16 0x8000000000000000#64 := by
  have mid (m : List Word) (h : m.length < 16) : midW m = m ++ List.replicate (25 - m.length) 0 := by
    induction m using List.reverseRecOn with
    | nil => simp [midW_nil, zeroState]
    | append_singleton m w ih =>
      simp only [List.length_append, List.length_singleton] at h ⊢
      rw [midW_snoc, Nat.mod_eq_of_lt (by omega), if_neg (by omega), ih (by omega), xorW,
        show 25 - m.length = 25 - (m.length + 1) + 1 by omega, List.replicate_succ]
      simp
  have z (k) (hk : m.length ≤ k) : (m ++ List.replicate (25 - m.length) (0 : Word)).getD k 0 = 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hk, List.getElem?_replicate]; split <;> rfl
  rw [padW, mid m h, Nat.mod_eq_of_lt (by omega), xorW, xorW, z _ le_rfl, List.getD_eq_getElem?_getD,
    List.getElem?_set_ne (by omega), ← List.getD_eq_getElem?_getD, z _ (by omega)]
  simp

end Sylvanite.Hash
