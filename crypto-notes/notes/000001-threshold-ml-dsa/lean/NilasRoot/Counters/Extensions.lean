import NilasRoot.Statement.X509
/-! # The count of extensions

The reader looks for subjectAltName among at most as many extensions as there are bytes. No extension is shorter than one byte. -/
namespace NilasRoot.X509.Counters
open Common

theorem length_le {x y : Bytes} {n : ℕ} (h : length x = some (n, y)) : y.length ≤ x.length := by
  unfold length at h
  repeat' split at h
  all_goals simp_all
  all_goals omega
theorem element_lt {tag : Fin 256} {x e rest : Bytes} (h : element tag x = some (e, rest)) : rest.length < x.length := by
  cases x with
  | nil => cases h
  | cons t x =>
    simp only [element, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨n, y⟩, l, h⟩ := h
    have := length_le l
    dsimp only at h
    split at h
    · cases h; simp; omega
    · cases h
theorem altName_reach : ∀ n n' (data : Bytes), data.length ≤ n → data.length ≤ n' → altName n data = altName n' data := by
  intro n
  induction n with
  | zero => intro n' data a _; obtain rfl : data = [] := by simpa using a
            simp [altName]
  | succ n ih =>
    intro n' data a b
    cases data with
    | nil => simp [altName]
    | cons t x =>
      obtain ⟨n', rfl⟩ : ∃ k, n' = k + 1 := ⟨n' - 1, by simp at b; omega⟩
      rw [altName, altName] <;> try simp
      rcases e : element 0x30 (t :: x) with _ | ⟨v, rest⟩
      · rfl
      · have := element_lt e
        simp only [Option.bind_some, ih n' rest (by omega) (by omega)]
/-- **The name among the extensions** is the same at each count from the length in bytes on. -/
theorem altName_same (data : Bytes) (n : ℕ) (l : data.length ≤ n) : altName data.length data = altName n data :=
  altName_reach _ _ _ le_rfl l
end NilasRoot.X509.Counters
