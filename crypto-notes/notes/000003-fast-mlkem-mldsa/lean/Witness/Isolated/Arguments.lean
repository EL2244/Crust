import Witness.Isolated.Values
/-! # The pointers and lengths that the calls of the claim `hashing` get -/
set_option synthInstance.maxSize 100000
namespace PQ.Isolated.Arguments
open NistP.Edge Controls Api Api.Claims Spec Hashes
open Values (right squeeze)

c_program code "narrow:domain narrow:cpu narrow:calls" "arguments.c"

/-- The right functions, with the function `g` of arguments.c in the place of `f`. -/
def with_ (f g : String) : Program := { right with funcs := (code.funcs.lookup ("fastpq_" ++ g)).toList.map (f, ·) ++ right.funcs }

/-- The four calls end with another byte than that of the standard. -/
noncomputable def errs (P : Program) : Bool :=
  let next (f a) (o : Out) := o.bind fun _ _ m _ => ran (x86 P) (over digest) f a m
  valid (over digest).P (taking [.scratch 256, .input 1, .input 1, .output 1] fun _ => True).sig toHash &&
    match next squeeze [.ptr (whole 0 256), .ptr (whole 3 1), .int 1] <| next absorb [.ptr (whole 0 256), .ptr (whole 2 1), .int 1] <|
      next absorb [.ptr (whole 0 256), .ptr (whole 1 1), .int 1] <|
        big Text.init (over digest).X (over digest).Λ 60 (.call first.1 [.int 0, .ptr (whole 0 256)]) #[] toHash.mem with
    | .ends _ _ m _ => Fast.hashed 144 6 [1, 2] 1 (m.read (whole 3 1) 1 ≠ cells ·)
    | _ => false

theorem not_hashing {P} (h : errs P = true) : ¬Values.HashesAt P Text.init := fun s => by
  rw [errs, Bool.and_eq_true] at h
  obtain ⟨_, _, _, _, _, _, _, _, r₁, r₂, r₃, r₄, out⟩ := s (by decide) (by decide) (by decide) (by decide) (valid_ok h.1 trivial)
  have k := h.2
  rcases big_of r₁ 60 with r₁ | r₁ <;> rw [r₁] at k
  · cases k
  rcases ran_of r₂ with r₂ | r₂ <;> simp only [Out.bind, show ran _ _ absorb [_, _, .int 1] _ = _ from r₂] at k
  · cases k
  rcases ran_of r₃ with r₃ | r₃ <;> simp only [show ran _ _ absorb [_, _, .int 1] _ = _ from r₃] at k
  · cases k
  rcases ran_of r₄ with r₄ | r₄ <;> simp only [show ran _ _ squeeze [_, _, .int 1] _ = _ from r₄] at k
  · cases k
  · rw [Fast.hashed_eq (by decide)] at k; rw [Sha3.output_eq (by decide)] at out; exact absurd out (of_decide_eq_true k)

theorem lowers_first : ¬Values.HashesAt (with_ absorb "lowers_first") Text.init := not_hashing (by decide +kernel)
theorem raises_second : ¬Values.HashesAt (with_ absorb "raises_second") Text.init := not_hashing (by decide +kernel)
theorem long_first : ¬Values.HashesAt (with_ absorb "long_first") Text.init := not_hashing (by decide +kernel)
theorem long_second : ¬Values.HashesAt (with_ absorb "long_second") Text.init := not_hashing (by decide +kernel)
theorem long_output : ¬Values.HashesAt (with_ squeeze "long_output") Text.init := not_hashing (by decide +kernel)

end PQ.Isolated.Arguments
