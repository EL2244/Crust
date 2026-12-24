import Meta.Num
import Sylvanite.Proof.Math.Tokens.Records
/-! With a constant function in place of the MAC, the stored-records game is won with certainty. -/
namespace Sylvanite.Tok.RecordsToy
open Final.Model Client
variable {Q : Type} {R : Q → Type} {M : Final.Model Q R}

def key : Entry := ⟨0, [1], 0, 100000⟩

def lib : Lib where
  Cons := Unit
  consUri _ := []
  current _ _ _ := some key
  list _ _ _ := .ok ()
  readOffers _ := []
  readTimes _ := some []
  writeTimes _ := []
  sha b := b
  bare b := b
  allows _ _ := false
  entryOk _ := true
  keyPath _ := []
  params _ := List.replicate num(digestBytes) 0
  split _ _ _ := .error .malformed
  respMedia _ := []

def cfg (_ : ℕ) : Config lib :=
  ⟨⟨0, 1, false, 0, 0, 0, 0, 0⟩, [], [], [1], [], none, [⟨[], []⟩], 1, 0, 1, 0, true⟩

abbrev O := modelObjects cfg Unit Unit Unit
def zeros : Bytes := List.replicate num(digestBytes) 0

/-- Refill, answer the read of the key record with zero bytes, and let the tag be checked. -/
def attack : O.Adv M Unit := do
  let _ ← call (RG := fun _ => O.Act) (0, some (.begin 1 [0] [] 0))
  let _ ← call (RG := fun _ => O.Act) (0, some (.got (.bytes [])))
  let _ ← call (RG := fun _ => O.Act) (0, some (.got (.bytes [])))
  let _ ← call (RG := fun _ => O.Act) (0, some (.got (.flag true)))
  let _ ← call (RG := fun _ => O.Act) (0, some (.got (.bytes zeros)))
  let _ ← call (RG := fun _ => O.Act) (0, none)
  pure ()

def final : O.Log := [(0, .got (.flag true)), (0, .got (.bytes zeros)), (0, .got (.flag true)), (0, .got (.bytes [])),
  (0, .got (.bytes [])), (0, .begin 1 [0] [] 0)]

theorem broken : O.Broken lib final := by
  refine ⟨final, 0, List.suffix_refl _, .inl ⟨[1], rfl, ?_⟩⟩
  rintro ⟨j, x, r, h, h', -⟩
  simp only [final, List.suffix_cons_iff, List.cons.injEq, List.suffix_nil, reduceCtorEq,
    or_false] at h
  rcases h with ⟨⟨rfl, -⟩, rfl⟩ | ⟨⟨rfl, -⟩, rfl⟩ | ⟨⟨rfl, -⟩, rfl⟩ | ⟨⟨rfl, -⟩, rfl⟩ | ⟨⟨rfl, -⟩, rfl⟩ | ⟨⟨rfl, -⟩, rfl⟩ <;>
    cases h'

theorem serve_attack (k : Bytes) : serve (M := M) (holder (fun _ _ => pure zeros) k) (O.forger cfg attack) {} =
    pure (((), final), ⟨[], true⟩) := rfl

theorem wins : O.recordsAdv (M := M) cfg (fun _ _ => pure zeros) attack = 1 := by
  have : withMac (M := M) (fun _ _ => pure zeros) (O.forger cfg attack) = PMF.pure (((), final), ⟨[], true⟩) := by
    simp only [withMac, serve_attack]
    simp [Final.Model.run, PMF.pure_map]
  rw [Objects.recordsAdv, this]
  simp [broken]

end Sylvanite.Tok.RecordsToy
