import Isa.IR
/-!
# Bits of concatenated slices

Recodings that only move bits are checked bit by bit: `catBit l j` names the source of bit `j`.
-/
namespace Isa

def catBit : List Slice → Nat → Option (Atom × Nat)
  | [], _ => none
  | s :: r, j => if j < s.len then some (s.src, s.lo + j) else catBit r (j - s.len)

def srcBit (σ : Nat → W) : Option (Atom × Nat) → Bool
  | some (a, p) => (a.eval σ).toNat.testBit p
  | none => false

theorem catNat_testBit (σ : Nat → W) : ∀ (l : List Slice) (j : Nat), (catNat σ l).testBit j = srcBit σ (catBit l j)
  | [], j => by simp [catNat, catBit, srcBit]
  | s :: r, j => by
    rw [catNat, Nat.add_comm, Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (Nat.two_pow_pos _)), catBit]
    split
    · rename_i h; simp [srcBit, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, h]
    · exact catNat_testBit σ r _

theorem catEval_testBit (σ : Nat → W) (l : List Slice) {j : Nat} (h : j < 64) :
    (catEval σ l).toNat.testBit j = srcBit σ (catBit l j) := by
  rw [catEval, BitVec.toNat_ofNat, Nat.testBit_mod_two_pow, catNat_testBit]; simp [h]

/-- Bit `j` of an atom, followed through one concatenation: `defs` lists nodes with their slices. -/
def atomBit (defs : List (Nat × List Slice)) (a : Atom) (j : Nat) : Option (Atom × Nat) :=
  match a with
  | .c _ => some (a, j)
  | .n i => match defs.lookup i with
    | some l => catBit l j
    | none => some (a, j)

/-- The concatenations of a body. -/
def catDefs : Nat → List Stmt → List (Nat × List Slice)
  | _, [] => []
  | i, .cat l :: r => (i, l) :: catDefs (i + 1) r
  | i, s :: r => catDefs (i + s.width) r

theorem catDefs_sat {F : Calls} {σ : Nat → W} : ∀ {body : List Stmt} {i : Nat}, Sat F σ i body →
    ∀ k l, (catDefs i body).lookup k = some l → σ k = catEval σ l
  | [], _, _, _, _, h => by simp [catDefs] at h
  | s :: r, i, hs, k, l, h => by
    cases s with
    | cat l' =>
      simp only [catDefs, List.lookup_cons] at h
      split at h
      · rename_i e; cases h; rw [beq_iff_eq.1 e]; exact hs.1
      · exact catDefs_sat hs.2 k l h
    | op | sel | app | assert => exact catDefs_sat hs.2 k l (by simpa [catDefs] using h)

theorem atomBit_eq {F : Calls} {σ : Nat → W} {body : List Stmt} {i : Nat} (hs : Sat F σ i body) (a : Atom) {j : Nat}
    (h : j < 64) : (a.eval σ).toNat.testBit j = srcBit σ (atomBit (catDefs i body) a j) := by
  cases a with
  | c v => rfl
  | n k =>
    unfold atomBit
    simp only
    split
    · rename_i l hl; rw [Atom.eval, catDefs_sat hs k l hl, catEval_testBit σ l h]
    · rfl

/-- Constant bits in normal form: `none` for 0 and bit 0 of the word 1 for 1. -/
def normBit : Option (Atom × Nat) → Option (Atom × Nat)
  | some (.c v, p) => if v.toNat.testBit p then some (.c 1, 0) else none
  | x => x

theorem srcBit_norm (σ : Nat → W) (x : Option (Atom × Nat)) : srcBit σ (normBit x) = srcBit σ x := by
  match x with
  | none => rfl
  | some (.n _, _) => rfl
  | some (.c v, p) => simp only [normBit]; split <;> simp_all [srcBit, Atom.eval]

end Isa
