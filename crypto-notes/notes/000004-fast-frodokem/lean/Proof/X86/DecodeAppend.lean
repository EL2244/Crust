import Proof.X86.Step

/-!
# The decoder and the bytes that it leaves

The decoder reads one byte after another, so more bytes at the end change only what it leaves.
-/

namespace FrodoAsm.X86

theorem computed_eq {α : Type} (n : Nat) (f : Nat → α) : computed n f = f n := by
  cases n <;> rfl

theorem reader.run_append {d : reader} {l r : List (BitVec 8)} {i : instruction}
    (h : d.run l = some (i, r)) (t : List (BitVec 8)) : d.run (l ++ t) = some (i, r ++ t) := by
  induction d generalizing l with
  | done j => cases h; rfl
  | fail => cases h
  | next k ih =>
    obtain _ | ⟨b, l⟩ := l
    · cases h
    · simp only [List.cons_append, reader.run, computed_eq] at h ⊢
      exact ih _ h

theorem decode_append {l r : List (BitVec 8)} {i : instruction} (h : decode l = some (i, r))
    (t : List (BitVec 8)) : decode (l ++ t) = some (i, r ++ t) :=
  let ⟨h1, h2⟩ := Option.filter_eq_some_iff.1 h
  Option.filter_eq_some_iff.2 ⟨reader.run_append h1 t, h2⟩

theorem decodes_to_of_decode {l : List (BitVec 8)} {i : instruction}
    (h : decode l = some (i, [])) : decodes_to l i where
  decode t := decode_append h t
  prefixes := List.all_eq_true.2 fun k hk => by
    split
    next j e =>
      have := decode_append e (l.drop k)
      rw [List.take_append_drop, h] at this
      have := congrArg (fun r => r.2.length) (Option.some.inj this)
      have := List.mem_range.1 hk
      simp at *
      omega
    next => rfl

theorem decodes_to.admitted {l : List (BitVec 8)} {i : instruction} (h : decodes_to l i) :
    admitted i = true :=
  (Option.filter_eq_some_iff.1 (h.decode [])).2

theorem decodes_to_ret : decodes_to [0xc3] RET :=
  decodes_to_of_decode (by decide +kernel)

end FrodoAsm.X86
