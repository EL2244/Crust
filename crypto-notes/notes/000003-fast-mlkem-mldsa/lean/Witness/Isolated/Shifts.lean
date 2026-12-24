import Witness.Isolated.Values
/-! # The layout of a new hash state, and the pointers to the state and to the output in the claim `hashing` -/
set_option synthInstance.maxSize 100000
namespace PQ.Isolated.Shifts
open NistP.Edge Controls Api Api.Claims Spec Hashes
open Values (right squeeze)
open PQ.Top (word)

c_program shifted "narrow:domain narrow:cpu narrow:calls" "shifts.c"

/-! ## Layout -/

theorem cpu_last : ¬StartsAt shifted "fastpq_cpu_last" := not_started (by decide +kernel)
theorem state_last : ¬StartsAt shifted "fastpq_state_last" := not_started (by decide +kernel)
theorem old_lane : ¬StartsAt shifted "fastpq_old_lane" := not_started (by decide +kernel)
theorem old_flag : ¬StartsAt shifted "fastpq_old_flag" := not_started (by decide +kernel)

/-- The object lies at the start of 320 bytes. -/
def roomy : Case := ⟨key (.replicate 320 (.byte 9)), [.int 0x1000001, .ptr ⟨0, 0, 320, 0⟩], [word 0x1000001]⟩

def StartsInRoom (f : String) : Prop := Steady shifted below.X below.Λ f (Sha3.starting (136, 6)) on [[roomy.mem, roomy.args, roomy.ins]]

instance {f} : Shown (StartsInRoom f) := by
  delta StartsInRoom; exact .among ((returns shifted below.X below.Λ f roomy.args roomy.mem).map fun o _ _ _ => o.2.2)

theorem beyond : ¬StartsInRoom "fastpq_beyond" := fun ⟨_, t⟩ => by
  have h : (valid shifted (Sha3.starting (136, 6)).sig roomy &&
      misses (Sha3.starting (136, 6)) roomy (call shifted below.X below.Λ "fastpq_beyond" roomy)) = true := by decide +kernel
  rw [Bool.and_eq_true] at h
  obtain ⟨a, b, d, e, g⟩ := valid_ok h.1 (show Keccak.little (word 0x1000001) < _ by decide)
  obtain ⟨v, m', _, r, -, d⟩ := t a b d e g
  rcases big_of r 60 with r | r <;> simp [call, r, misses, done_of (c := roomy) d] at h

/-! ## Pointers -/

/-- `P` with the functions of shifts.c, and `g` among them in the place of `f`. -/
def with_ (P : Program) (f g : String) : Program :=
  { P with funcs := (shifted.funcs.lookup ("fastpq_" ++ g)).toList.map (f, ·) ++ P.funcs ++ shifted.funcs }

/-- As `toHash`, with the right byte in the place of the output. -/
def filled : Case := { toHash with mem := toHash.mem.write (whole 3 1) [.byte 77] }

abbrev HashesAt (P init : Program) : Prop := Sha3.Hashes (x86 P) (over digest) 0 init on
  [[first, filled.mem, whole 0 256, whole 1 1, whole 2 1, whole 3 1, ([1] : Bytes), ([2] : Bytes), 1]]

/-- The four calls end with another byte than that of the standard. -/
noncomputable def errs (P init : Program) : Bool :=
  let next (f a) (o : Out) := o.bind fun _ _ m _ => ran (x86 P) (over digest) f a m
  valid (over digest).P (taking [.scratch 256, .input 1, .input 1, .output 1] fun _ => True).sig filled &&
    match next squeeze [.ptr (whole 0 256), .ptr (whole 3 1), .int 1] <| next absorb [.ptr (whole 0 256), .ptr (whole 2 1), .int 1] <|
      next absorb [.ptr (whole 0 256), .ptr (whole 1 1), .int 1] <|
        big init (over digest).X (over digest).Λ 60 (.call first.1 [.int 0, .ptr (whole 0 256)]) #[] filled.mem with
    | .ends _ _ m _ => Fast.hashed 144 6 [1, 2] 1 (m.read (whole 3 1) 1 ≠ cells ·)
    | _ => false

theorem not_hashing {P init} (h : errs P init = true) : ¬HashesAt P init := fun s => by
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

theorem starts : ¬HashesAt right (with_ Text.init first.1 "starts") := not_hashing (by decide +kernel)
theorem absorbs_first : ¬HashesAt (with_ right absorb "first") Text.init := not_hashing (by decide +kernel)
theorem absorbs_second : ¬HashesAt (with_ right absorb "second") Text.init := not_hashing (by decide +kernel)
theorem squeezes : ¬HashesAt (with_ right squeeze "squeezes") Text.init := not_hashing (by decide +kernel)
theorem spoils : ¬HashesAt (with_ right squeeze "spoils") Text.init := not_hashing (by decide +kernel)
theorem over_first : ¬HashesAt (with_ right squeeze "over_first") Text.init := not_hashing (by decide +kernel)
theorem into_state : ¬HashesAt (with_ right squeeze "into_state") Text.init := not_hashing (by decide +kernel)
theorem finishes : HashesAt (with_ right squeeze "finishes") Text.init := by shown

/-- The two strings exchanged. -/
def swapped : Mem := (filled.mem.write (whole 1 1) [.byte 2]).write (whole 2 1) [.byte 1]

macro_rules | `(tactic| deny) => `(tactic| first | exact fun h => h fun _ _ _ _ _ => ⟨swapped, by shown⟩ | fail)

theorem prepends : ¬HashesAt (absorbing "prepends").text Text.init := not_hashing (by decide +kernel)
theorem twin : HashesAt right Text.init := by shown

end PQ.Isolated.Shifts
