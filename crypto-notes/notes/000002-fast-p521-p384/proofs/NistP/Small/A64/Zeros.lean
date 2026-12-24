import NistP.Small.A64.Sides
import NistP.Small.Words.Signed
/-! # Words of zeros are the element zero -/
namespace NistP.Small.A64

theorem zero_signed {S : Signed} {p c} (h : S.lo c ≤ 0 ∧ 0 ≤ S.hi c) : (S.format p).rep c (.replicate S.limbs 0) 0 :=
  ⟨⟨by simp, fun i hi => by simpa [hi] using h⟩, by
    rw [Signed.value, List.sum_eq_zero fun _ m => by obtain ⟨i, hi, rfl⟩ := List.mem_map.1 m; simp [List.mem_range.1 hi], Int.cast_zero]⟩
theorem terms_pos (c : ℕ) : 0 ≤ terms c := by unfold terms; split_ifs <;> decide
theorem zero384s (c : ℕ) (_ : c < 9) : sve384.rep c (.replicate 8 0) 0 := zero_signed (S := signed384) (by have := terms_pos c; simp only [signed384]; split <;> omega)
theorem zero384 (c : ℕ) (_ : c < 9) : neon384.rep c (.replicate 8 0) 0 := zero384s c ‹_›
theorem zero521s (c : ℕ) (_ : c < 9) : sve521.rep c (.replicate 9 0) 0 := zero_signed (S := signed521) (by have := terms_pos c; simp only [signed521]; omega)
theorem zero521 (c : ℕ) (h : c < 9) : neon521.rep c (.replicate 9 0) 0 := by
  have z : halves521.rep 0 (.replicate 9 0) 0 := ⟨⟨rfl, by decide +kernel⟩, by rw [show value29 (.replicate 9 0) = 0 by decide +kernel]; rfl⟩
  unfold neon521; dsimp only; rw [if_neg h.ne, if_neg (by omega)]
  split_ifs <;> first | exact z | exact ⟨rfl, by decide +kernel, (congrArg Int.cast (by decide +kernel)).trans Int.cast_zero⟩
theorem zero384w (c : ℕ) (h : c < 9) : words384.rep c (.replicate 6 0) 0 := by
  simp only [words384, if_neg h.ne]; exact (⟨⟨rfl, by decide +kernel, by decide +kernel⟩, Nat.cast_zero⟩ : format384.rep 0 (.replicate 6 0) 0)

/-- SET makes zeros of zero. -/
theorem set_zero {p L} {X : Format p} {D} {F : Isa.Calls} {f : Isa.Fn} {x} (n : f.nIn = 9) (e : f.eval F (.replicate 9 0) = .replicate L 0) (z : X.rep 5 (.replicate L 0) 0) :
    Lane.Holds X D x ((List.range L).map ((f.eval F x).getD · 0)) ⟨"", [], [.elem 5 (List.range L) (.num 0)], (List.range 9).map (·, 0)⟩ := fun fx => by
  refine Lane.plain ?_ fx
  rintro _ - _ (_ | ⟨_, ⟨⟩⟩)
  have w : words x (List.range f.nIn) = .replicate 9 0 := by
    rw [n]; exact (List.map_congr_left fun i hi => fx (i, 0) (List.mem_map_of_mem hi)).trans (by simp)
  simp only [Out.Holds, Expr.value, Nat.cast_zero, words_range fun _ => List.mem_range.1]
  rw [← eval_first f x, show (List.range f.nIn).map (x.getD · 0) = .replicate 9 0 from w, e, show words (.replicate L 0) (List.range L) = .replicate L 0 from Cert.Inv.range_map_getD (by simp)]
  exact z

end NistP.Small.A64
