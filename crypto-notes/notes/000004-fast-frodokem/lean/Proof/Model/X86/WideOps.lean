import Proof.Model.X86.Instruction
import Proof.Model.X86.Lanes

/-!
# Vector registers of 512 bits by their lanes of 128 bits

The values that the vector instructions of `Proof/Model/X86/WideStep.lean` leave in a whole register.
An instruction that works in each lane of 128 bits alone leaves `wmap1`, `wmap2` or `wmap3` of a
function of lanes, at the length `sz` of its operands, with zeros above that length. `zlane x l` is
lane `l` of a register, and the lemmas give it for each value at a lane below `wlanes sz`.
-/

namespace FrodoAsm.X86

/-- The lanes of 128 bits of a length. -/
def wlanes : vec_width → Nat
  | V512 => 4
  | V256 => 2
  | V128 => 1

/-- Lane `l` of 128 bits of a register. -/
def zlane (x : BitVec 512) (l : Nat) : BitVec 128 := bits_at x (128 * l) 128

/-- The register whose lanes below the length are those of `f`, and whose other lanes are zero. -/
def wjoin (sz : vec_width) (f : Nat → BitVec 128) : BitVec 512 :=
  match sz with
  | V512 => glue (glue (f 3) (f 2) : BitVec 256) (glue (f 1) (f 0) : BitVec 256)
  | V256 => zero_ext (glue (f 1) (f 0) : BitVec 256)
  | V128 => zero_ext (f 0)

/-- `f` of each lane of a register. -/
def wmap1 (sz : vec_width) (f : BitVec 128 → BitVec 128) (x : BitVec 512) : BitVec 512 :=
  wjoin sz fun l => f (zlane x l)

/-- `f` of each lane of two registers. -/
def wmap2 (sz : vec_width) (f : BitVec 128 → BitVec 128 → BitVec 128) (x y : BitVec 512) :
    BitVec 512 :=
  wjoin sz fun l => f (zlane x l) (zlane y l)

/-- `f` of each lane of three registers. -/
def wmap3 (sz : vec_width) (f : BitVec 128 → BitVec 128 → BitVec 128 → BitVec 128)
    (x y z : BitVec 512) : BitVec 512 :=
  wjoin sz fun l => f (zlane x l) (zlane y l) (zlane z l)

/-- The lanes of a register below the length. -/
def wlow (sz : vec_width) (x : BitVec 512) : BitVec 512 := wjoin sz (zlane x)

/-- `f` of lane 0 of a register in each lane. -/
def wdup (sz : vec_width) (f : BitVec 128 → BitVec 128) (x : BitVec 512) : BitVec 512 :=
  wjoin sz fun _ => f (zlane x 0)

theorem getLsbD_zlane (x : BitVec 512) (l i : Nat) :
    (zlane x l).getLsbD i = (decide (i < 128) && x.getLsbD (128 * l + i)) := by
  simp only [zlane, bits_at, BitVec.setWidth_eq, BitVec.getLsbD_extractLsb']

theorem getLsbD_wjoin (sz : vec_width) (f : Nat → BitVec 128) (i : Nat) :
    (wjoin sz f).getLsbD i = (decide (i / 128 < wlanes sz) && (f (i / 128)).getLsbD (i % 128)) := by
  have hq : i / 128 = 0 ∨ i / 128 = 1 ∨ i / 128 = 2 ∨ i / 128 = 3 ∨ 4 ≤ i / 128 := by omega
  have out : ∀ (x : BitVec 128) (j : Nat), 128 ≤ j → x.getLsbD j = false := fun x j h =>
    BitVec.getLsbD_of_ge x j h
  cases sz <;>
    simp only [wjoin, wlanes, glue, zero_ext, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_append] <;>
    rcases hq with h | h | h | h | h
  all_goals first
    | (have e : i % 128 = i := by omega
       have b : i < 128 := by omega
       have c : i < 256 := by omega
       have d : i < 512 := by omega
       simp [h, e, b, c, d]; done)
    | (have e : i % 128 = i - 128 := by omega
       have b : ¬i < 128 := by omega
       have c : i < 256 := by omega
       have d : i < 512 := by omega
       simp [h, e, b, c, d, out _ i (by omega)]; done)
    | (have e : i % 128 = i - 256 := by omega
       have b : i - 256 < 128 := by omega
       have b' : i - 256 < 256 := by omega
       have c : ¬i < 256 := by omega
       have d : i < 512 := by omega
       simp [h, e, b, b', c, d, out _ i (by omega)]; done)
    | (have e : i % 128 = i - 256 - 128 := by omega
       have b : ¬i - 256 < 128 := by omega
       have b' : i - 256 < 256 := by omega
       have c : ¬i < 256 := by omega
       have d : i < 512 := by omega
       simp [h, e, b, b', c, d, out _ i (by omega)]; done)
    | (have d : ¬i < 512 := by omega
       have c4 : ¬i / 128 < 4 := by omega
       have c2 : ¬i / 128 < 2 := by omega
       have c1 : ¬i / 128 < 1 := by omega
       simp only [d, c4, c2, c1, decide_false, Bool.false_and])

/-- A lane of `wjoin` below the length. -/
theorem zlane_wjoin {sz : vec_width} {l : Nat} (h : l < wlanes sz) (f : Nat → BitVec 128) :
    zlane (wjoin sz f) l = f l := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h1 : (128 * l + i) / 128 = l := by omega
  have h2 : (128 * l + i) % 128 = i := by omega
  simp only [getLsbD_zlane, getLsbD_wjoin, h1, h2, h, hi, decide_true, Bool.true_and]

/-- A lane of `wjoin` above the length. -/
theorem zlane_wjoin_above {sz : vec_width} {l : Nat} (h : wlanes sz ≤ l) (f : Nat → BitVec 128) :
    zlane (wjoin sz f) l = 0#128 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h1 : ¬(128 * l + i) / 128 < wlanes sz := by omega
  simp only [getLsbD_zlane, getLsbD_wjoin, h1, decide_false, Bool.false_and, Bool.and_false,
    BitVec.getLsbD_zero]

/-- Registers with the same four lanes are equal. -/
theorem eq_of_zlane {x y : BitVec 512} (h : ∀ l : Nat, l < 4 → zlane x l = zlane y l) : x = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h1 := congrArg (fun v : BitVec 128 => v.getLsbD (i % 128)) (h (i / 128) (by omega))
  have h2 : i % 128 < 128 := Nat.mod_lt _ (by decide)
  have h3 : 128 * (i / 128) + i % 128 = i := Nat.div_add_mod i 128
  simpa only [getLsbD_zlane, h2, h3, decide_true, Bool.true_and] using h1

section lanes
variable {sz : vec_width} {l : Nat} (h : l < wlanes sz)
include h

theorem zlane_wmap1 (f : BitVec 128 → BitVec 128) (x : BitVec 512) :
    zlane (wmap1 sz f x) l = f (zlane x l) := zlane_wjoin h _

theorem zlane_wmap2 (f : BitVec 128 → BitVec 128 → BitVec 128) (x y : BitVec 512) :
    zlane (wmap2 sz f x y) l = f (zlane x l) (zlane y l) := zlane_wjoin h _

theorem zlane_wmap3 (f : BitVec 128 → BitVec 128 → BitVec 128 → BitVec 128) (x y z : BitVec 512) :
    zlane (wmap3 sz f x y z) l = f (zlane x l) (zlane y l) (zlane z l) := zlane_wjoin h _

theorem zlane_wlow (x : BitVec 512) : zlane (wlow sz x) l = zlane x l := zlane_wjoin h _

theorem zlane_wdup (f : BitVec 128 → BitVec 128) (x : BitVec 512) :
    zlane (wdup sz f x) l = f (zlane x 0) := zlane_wjoin h _

end lanes

/-- The four lanes of a register are the register. -/
theorem wlow_512 (x : BitVec 512) : wlow V512 x = x :=
  eq_of_zlane fun _ hl => zlane_wlow (sz := V512) hl x

/-- A lane of a word under zeros is its field there. -/
theorem zlane_zx {n : Nat} (x : BitVec n) {l : Nat} (hl : l < 4) :
    zlane (zero_ext x) l = bits_at x (128 * l) 128 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h1 : 128 * l + i < 512 := by omega
  simp only [getLsbD_zlane, zero_ext, bits_at, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_extractLsb', hi, h1, decide_true, Bool.true_and]

/-- A lane of a repetition of a word whose width divides 128. -/
theorem zlane_duplicate {n : Nat} (x : BitVec n) (hn : 128 % n = 0) {l : Nat} (hl : l < 4) :
    zlane (replicate_to x) l = replicate_to x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h1 : 128 * l + i < 512 := by omega
  have h2 : (128 * l + i) % n = i % n := by
    rw [Nat.add_mod, Nat.mul_mod, hn, Nat.zero_mul, Nat.zero_mod, Nat.zero_add, Nat.mod_mod]
  simp only [getLsbD_zlane, getLsbD_replicate_to, hi, h1, h2, decide_true,
    Bool.true_and]

end FrodoAsm.X86
