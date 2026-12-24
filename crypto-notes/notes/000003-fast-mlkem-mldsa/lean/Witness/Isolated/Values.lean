import Witness.Isolated.Hashes
/-! # The values that the four calls of the claim `hashing` return -/
set_option synthInstance.maxSize 100000
namespace PQ.Isolated.Values
open NistP.Edge Controls Api Api.Claims Spec Hashes

c_program valued "narrow:domain narrow:cpu narrow:calls" "values.c"

variable {A : Arch} {B : Below} {P : Program} {X : Outside} {Λ : Leak} {f : String} {m : Mem}

/-- `P` with the function `g` of values.c in the place of `f`. -/
def taking_place (P : Program) (f g : String) : Program := { P with funcs := (valued.funcs.lookup ("fastpq_" ++ g)).toList.map (f, ·) ++ P.funcs }

def squeeze := "fastpq_sha3_squeeze"
def right : Program := (absorbing "appends").text

abbrev HashesAt (P init : Program) : Prop := Sha3.Hashes (x86 P) (over digest) 0 init on
  [[first, toHash.mem, whole 0 256, whole 1 1, whole 2 1, whole 3 1, ([1] : Bytes), ([2] : Bytes), 1]]

instance (priority := 50) {φ : Val → Prop} [∀ v, Shown (φ v)] : Shown (∃ v, φ v) := .among [.unset, .int 1]

instance {g h k a b c d s u v w} {φ : Mem → Prop} [∀ m, Shown (φ m)] : Shown (∃ m₁ m₂ m₃ m₄ l₁ l₂ l₃ l₄,
    Ev P X Λ (.call f a) #[] m (.ok [s]) #[] m₁ l₁ ∧ Runs A B g b m₁ u m₂ l₂ ∧ Runs A B h c m₂ v m₃ l₃ ∧ Runs A B k d m₃ w m₄ l₄ ∧ φ m₄) :=
  Shown.of (p := ∃ t m₁ l₁, Ev P X Λ (.call f a) #[] m (.ok [t]) #[] m₁ l₁ ∧ t = s ∧ ∃ t m₂ l₂, Runs A B g b m₁ t m₂ l₂ ∧ t = u ∧
      ∃ t m₃ l₃, Runs A B h c m₂ t m₃ l₃ ∧ t = v ∧ ∃ t m₄ l₄, Runs A B k d m₃ t m₄ l₄ ∧ t = w ∧ φ m₄)
    fun ⟨_, _, _, r₁, e₁, _, _, _, r₂, e₂, _, _, _, r₃, e₃, _, _, _, r₄, e₄, h⟩ => ⟨_, _, _, _, _, _, _, _, e₁ ▸ r₁, e₂ ▸ r₂, e₃ ▸ r₃, e₄ ▸ r₄, h⟩

/-- One of the four calls returns a value. -/
noncomputable def returnsValue (P init : Program) : Bool :=
  let next (f a) (k : Mem → Bool) (m : Mem) : Bool := match ran (x86 P) (over digest) f a m with
    | .ends e _ m _ => e ≠ .ok [.unset] || k m
    | _ => false
  valid (over digest).P (taking [.scratch 256, .input 1, .input 1, .output 1] fun _ => True).sig toHash &&
    match big init (over digest).X (over digest).Λ 60 (.call first.1 [.int 0, .ptr (whole 0 256)]) #[] toHash.mem with
    | .ends e _ m _ => e ≠ .ok [.unset] || (next absorb [.ptr (whole 0 256), .ptr (whole 1 1), .int 1] <| next absorb [.ptr (whole 0 256), .ptr (whole 2 1), .int 1] <|
        next squeeze [.ptr (whole 0 256), .ptr (whole 3 1), .int 1] fun _ => false) m
    | _ => false

theorem not_hashing {P init} (h : returnsValue P init = true) : ¬HashesAt P init := fun s => by
  rw [returnsValue, Bool.and_eq_true] at h
  obtain ⟨_, _, _, _, _, _, _, _, r₁, r₂, r₃, r₄, -⟩ := s (by decide) (by decide) (by decide) (by decide) (valid_ok h.1 trivial)
  have k := h.2
  rcases big_of r₁ 60 with r₁ | r₁ <;> rw [r₁] at k
  · cases k
  rcases ran_of r₂ with r₂ | r₂ <;> simp only [show ran _ _ absorb [_, _, .int 1] _ = _ from r₂] at k
  · simp at k
  rcases ran_of r₃ with r₃ | r₃ <;> simp only [show ran _ _ absorb [_, _, .int 1] _ = _ from r₃] at k
  · simp at k
  rcases ran_of r₄ with r₄ | r₄ <;> simp only [show ran _ _ squeeze [_, _, .int 1] _ = _ from r₄] at k <;> simp at k

theorem starts : ¬HashesAt right (taking_place Text.init first.1 "starts") := not_hashing (by decide +kernel)
theorem absorbs_first : ¬HashesAt (taking_place right absorb "first") Text.init := not_hashing (by decide +kernel)
theorem absorbs_second : ¬HashesAt (taking_place right absorb "second") Text.init := not_hashing (by decide +kernel)
theorem squeezes : ¬HashesAt (taking_place right squeeze "squeezes") Text.init := not_hashing (by decide +kernel)
theorem twin : HashesAt right Text.init := by shown

end PQ.Isolated.Values
