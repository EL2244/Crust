import NistP.GoSmall.Words.DerRuns
/-! # Signatures in DER -/
namespace NistP.GoSmall.Words.Der
open NistP.Edge

/-- The slice p has the bytes l. -/
def Slice (m : Mem) (p : Ptr) (l : Bytes) : Prop := m.Holds p l ∧ p.hi = p.off + l.length

/-- Given n zeros and, apart from them, the bytes x, the call ends, writes y over the first zeros and nothing else, and returns the length of y. -/
def Fills (P : Program) (f : String) (n : ℕ) (x y : Bytes) : Prop := y.length ≤ n ∧
  ∀ X m q p, Slice m q (zeros n) → m.opened q.blk → Slice m p x → q.apart n p x.length →
    Ran P X f [.ptr q, .ptr p] m (.int y.length) (m.write q (bytes (y ++ zeros (n - y.length))))

theorem room {m q n} (h : Slice m q (zeros n)) (o : m.opened q.blk) : m.room q n 1 = true ∧ q.hi = q.off + n :=
  ⟨(Mem.room_iff ..).2 ⟨by simpa [zeros] using h.1.1, o⟩, by simpa [zeros] using h.2⟩

/-- STATUS: `readDER` takes exactly the signatures in DER whose numbers fit, whatever bytes it is given. -/
theorem read {size} (h : size ≤ 66) (der : Bytes) (l : der.length < 2 ^ 63) : Fills text "readDER" (2 * size) der (Der.raw size der) := by
  rw [raw_eq h, text_eq]
  refine ⟨by split <;> simp [two_mul], fun X m q p a o b ap => ?_⟩
  have := read_ran (X := X) b.1 b.2 l h (room a o).1 a.1 (room a o).2 ap
  split <;> rename_i c <;> simp only [c, if_true, if_false] at this <;> simpa [zeros, two_mul] using this

/-- STATUS: `writeDER` writes the signature in DER over 2·size + 9 zero bytes (`Fills`). -/
theorem write {size} (h : size ≤ 66) (r s : Bytes) (lr : r.length = size) (ls : s.length = size) :
    Fills text "writeDER" (2 * size + 9) (r ++ s) (Der.signature (beNat r) (beNat s)) := by
  refine ⟨length_signature (lr ▸ beNat_lt r) (ls ▸ beNat_lt s) h, fun X m q p a o b ap => ?_⟩
  have l : (r ++ s).length = 2 * size := by simp [lr, ls, two_mul]
  have := write_ran (X := X) b.1 lr ls (l ▸ b.2) h (room a o).1 (room a o).2 (l ▸ ap)
  rwa [back a.1, ← text_eq] at this

end NistP.GoSmall.Words.Der
