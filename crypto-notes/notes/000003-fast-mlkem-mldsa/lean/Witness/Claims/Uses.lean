import Witness.Claims.Outer
/-! # The statements on prepared keys refuse functions that lose the key -/
namespace PQ.Api.Claims
open NistP.Edge Controls
open Spec.Keccak (little)

/-- A copy of the key, which is one byte. -/
abbrev copying : Meaning where
  sig := { a64 := false, params := [.output 1, .input 1], status := true }
  pre i := i.length = 1
  post i o := o[0]! = i[0]! ∧ little o[1]! = 1

abbrev showing (f : String) : Use := ⟨f, copying, 1, 0⟩

instance (f k n i o) : Decidable (((showing f).at k n).post i o) := inferInstanceAs (Decidable (_ ∧ _))
instance (f k n i) : Decidable (((showing f).at k n).fails i) := by dsimp only [Use.at]; infer_instance

def block (l : List Cell) : Block := ⟨l.toArray, true, 64, none, 0⟩
def whole (b n : Nat) : Ptr := ⟨b, 0, n, 0⟩
def toShow (c : List Cell) : Case := ⟨#[block [.unset], block c], [.ptr (whole 0 1), .ptr (whole 1 64)], []⟩

/-- With the cells `c` as prepared key, `f` does not give `key`. -/
def loses (f : String) (c : List Cell) (key : Bytes) : Bool :=
  c.length = 64 && (toShow c).mem.read (whole 1 64) 64 = c && valid below.P ((showing f).at key 64).sig (toShow c) &&
    misses ((showing f).at key 64) (toShow c) (run (x86 text) f (toShow c).args (toShow c).mem)

theorem not_standing {f c key} (h : loses f c key = true) : ¬StandsFor (x86 text) below c key (showing f) := fun s => by
  simp only [loses, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨len, rd⟩, v⟩, h⟩ := h
  rw [StandsFor, len] at s
  obtain ⟨_, _, _, r, g⟩ := s _ _ _ _ _ (like_refl _) (valid_ok v rfl) rfl rd
  rcases runs r with r | r <;> simp [r, misses, done_of (c := toShow c) g] at h

def kept (b : UInt8) : List Cell := .replicate 32 (.byte 0) ++ .byte b :: .replicate 31 (.byte 0)

theorem standing_faults : ∀ f ∈ ["fastpq_hides", "fastpq_balks", "fastpq_erases"], ¬StandsFor (x86 text) below (kept 7) [7] (showing f) :=
  fun f h => not_standing (by revert f; decide +kernel)

theorem other_key : ¬StandsFor (x86 text) below (kept 7) [8] (showing "fastpq_show") := not_standing (by decide +kernel)

def toKeep : Case := ⟨#[block (.replicate 64 .unset), block [.byte 7]], [.ptr (whole 0 64), .ptr (whole 1 1)], [[7]]⟩

def unprepared (f : String) : Bool :=
  valid below.P (taking [.scratch 64, .input 1] fun _ => True).sig toKeep && match run (x86 text) f (.int 1 :: toKeep.args) toKeep.mem with
    | .more => false
    | .ends _ _ m _ => loses "fastpq_show" (m.read (whole 0 64) 64) [7]
    | .stuck => true

theorem lose : ¬Prepares (x86 text) below 1 "fastpq_lose" 64 1 (fun _ => True) [showing "fastpq_show"] := fun s => by
  have h : unprepared "fastpq_lose" = true := by decide +kernel
  rw [unprepared, Bool.and_eq_true] at h
  obtain ⟨_, _, _, r, k⟩ := s toKeep.mem _ _ [7] (valid_ok h.1 trivial)
  rcases runs r with r | r <;> simp only [toKeep] at h r <;> rw [r] at h
  · cases h.2
  · exact not_standing h.2 (k _ (.head _))

def toPair : Case :=
  ⟨#[block [.unset], block (.replicate 64 .unset), block [.byte 7]], [.ptr (whole 0 1), .ptr (whole 1 64), .ptr (whole 2 1)], [[7]]⟩

def unpaired (f : String) : Bool :=
  valid below.P (taking [.output 1, .scratch 64, .input 1] fun _ => True).sig toPair &&
    match run (x86 text) f (.int 1 :: toPair.args) toPair.mem with
    | .more => false
    | .ends e _ m _ => e = .ok [.int 0] || m.read (whole 0 1) 1 ≠ cells [7] || loses "fastpq_show" (m.read (whole 1 64) 64) [7]
    | .stuck => true

/-- Both keys are the seed. -/
theorem pairing_faults : ∀ f ∈ ["fastpq_gives_up", "fastpq_other_public", "fastpq_other_private"],
    ¬Generates (x86 text) below 1 f 1 64 1 (fun _ => True) (fun _ => False) (fun ξ pk sk => pk = ξ ∧ sk = ξ) [showing "fastpq_show"] := fun f hf s => by
  have h : unpaired f = true := by clear s; revert f; decide +kernel
  rw [unpaired, Bool.and_eq_true] at h
  obtain ⟨_, _, _, r, ⟨-, k⟩ | ⟨ne, _, _, ⟨rfl, rfl⟩, pk, k⟩⟩ := s toPair.mem _ _ _ [7] (valid_ok h.1 trivial)
  · exact k
  rcases runs r with r | r <;> simp only [toPair] at h r <;> rw [r] at h
  · cases h.2
  · exact not_standing (by simpa [ne, pk] using h.2) (k _ (.head _))

theorem kept_twins : (loses "fastpq_show" (kept 7) [7] || unprepared "fastpq_keep" || unpaired "fastpq_pair") = false ∧
    (run (x86 text) "fastpq_pair" (.int 1 :: toPair.args) toPair.mem matches .ends ..) = true := by decide +kernel

end PQ.Api.Claims
