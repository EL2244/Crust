import NistP.Small.Meaning
import NistP.Small.Check.Split
import NistP.Spec.Params
/-! # Formats in limbs (part of the statements) -/
namespace NistP.Small
open Isa (W)

/-- The lowest bit of each limb, the most that it may hold, and a bound of the whole. -/
structure Class where
  at' : List ℕ
  most : List ℕ
  below : Option ℕ := none
  deriving DecidableEq

def wsum (at' : List ℕ) (l : List W) : ℕ := ((at'.zip l).map fun e => 2 ^ e.1 * e.2.toNat).sum

def Class.Fits (c : Class) (l : List W) : Prop :=
  l.length = c.most.length ∧ (∀ e ∈ l.zip c.most, e.1.toNat ≤ e.2) ∧ ∀ b ∈ c.below, wsum c.at' l < b

def Class.le (c d : Class) : Bool :=
  c.at' == d.at' && c.most.length == d.most.length && (c.most.zip d.most).all (fun e => e.1 ≤ e.2) && d.below.all fun b => c.below.any (· ≤ b)

theorem Class.Fits.mono {c d : Class} (h : c.le d) {l} (f : c.Fits l) : d.Fits l := by
  simp only [Class.le, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨a, n⟩, m⟩, b⟩ := h
  refine ⟨f.1.trans n, fun e he => ?_, fun x hx => ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    have h1 : i < l.length ∧ i < c.most.length := by have := f.1; simp at hi; omega
    have h2 : i < d.most.length := by omega
    have := f.2.1 (l[i]'h1.1, c.most[i]'h1.2) (List.mem_iff_getElem.2 ⟨i, by simp; omega, by simp⟩)
    have := m (c.most[i]'h1.2, d.most[i]) (List.mem_iff_getElem.2 ⟨i, by simp; omega, by simp⟩)
    simp at *; omega
  · rw [Option.mem_def.1 hx] at b
    obtain ⟨y, hy, le⟩ := (Option.any_eq_true _ _).1 (show c.below.any (· ≤ x) = true from b)
    exact a ▸ (f.2.2 y hy).trans_le (of_decide_eq_true le)

/-- Elements by classes; data of kind k is half of a table of k entries, of class 0, whose limb j of entry i is word place k i j. -/
def limbFormat (p : ℕ) (cls : ℕ → Class) (place : ℕ → ℕ → ℕ → ℕ) : Format p where
  le c d := (cls c).le (cls d)
  rep c l v := (cls c).Fits l ∧ (wsum (cls c).at' l : ZMod p) = v
  is k l t := t.length ≤ k ∧ ∀ i < t.length, let e := words l ((List.range (cls 0).most.length).map (place k i))
    (cls 0).Fits e ∧ (wsum (cls 0).at' e : ZMod p) = (t.getD i 0 : ℕ)
  rep_mono h r := ⟨r.1.mono h, by
    simp only [Class.le, Bool.and_eq_true, beq_iff_eq] at h; rw [← h.1.1.1]; exact r.2⟩

/-- In groups of four entries, limb by limb (words.h). -/
def inFours (limbs _k i j : ℕ) : ℕ := (i / 4 * limbs + j) * 4 + i % 4

/-- p521.c: class w ≥ 1 is the weight w, class 0 has limbs within their widths. -/
def class521 (w : ℕ) : Class :=
  ⟨(List.range 9).map (58 * ·), if w = 0 then .replicate 8 (2 ^ 58 - 1) ++ [2 ^ 57 - 1] else .replicate 8 (w * (2 ^ 58 + 2 ^ 14)) ++ [w * (2 ^ 57 + 2 ^ 13)], none⟩
/-- p384.c: one class. -/
def class384 (_ : ℕ) : Class := ⟨(List.range 6).map (64 * ·), .replicate 6 (2 ^ 64 - 1), some params384.p⟩

def format521 : Format params521.p := limbFormat _ class521 (inFours 9)
def format384 : Format params384.p := limbFormat _ class384 (inFours 6)

/-- Entry i of half a table in groups of eight entries, half by half (c/neon.c) -/
def eighth (limbs : ℕ) (t : List W) (i : ℕ) : List W := (List.range limbs).map fun j =>
  .ofNat 64 ((t.getD (eightAt limbs i j) 0).toNat / 2 ^ (32 * (i % 2)) % 2 ^ 32 + 2 ^ 32 * ((t.getD (eightAt limbs i j + 4) 0).toNat / 2 ^ (32 * (i % 2)) % 2 ^ 32))
/-- Data of kind k is half of a table of k such entries. -/
def Tabled {p : ℕ} (limbs : ℕ) (rep : List W → ZMod p → Prop) (k : ℕ) (l : List W) (t : List ℕ) : Prop := t.length ≤ k ∧ ∀ i < t.length, rep (eighth limbs l i) (t.getD i 0 : ℕ)

/-! ## Signed words (gen/sve.go) -/

/-- Limb i stands at bit bits·i, and lies from lo c to hi c in the class c. -/
structure Signed where
  (bits limbs : ℕ)
  (lo hi : ℕ → ℤ)

namespace Signed
variable (S : Signed)

def Fits (c : ℕ) (l : List W) : Prop := l.length = S.limbs ∧ ∀ i < S.limbs, S.lo c ≤ (l.getD i 0).toInt ∧ (l.getD i 0).toInt ≤ S.hi c
def value (l : List W) : ℤ := ((List.range S.limbs).map fun i => 2 ^ (S.bits * i) * (l.getD i 0).toInt).sum

/-- Tables have entries of class 0. -/
def format (p : ℕ) : Format p where
  le c d := S.lo d ≤ S.lo c && S.hi c ≤ S.hi d
  rep c l v := S.Fits c l ∧ (S.value l : ZMod p) = v
  is := Tabled S.limbs fun l v => S.Fits 0 l ∧ (S.value l : ZMod p) = v
  rep_mono h r := by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨⟨r.1.1, fun i hi => ⟨h.1.trans (r.1.2 i hi).1, (r.1.2 i hi).2.trans h.2⟩⟩, r.2⟩
end Signed

/-- How many loose elements a class may be the sum of -/
def terms (c : ℕ) : ℤ := if c = 4 then 2 else if c = 3 then 3 else if c = 5 then 0 else 1
/-- The classes 0 and 8 are what products and sums give, 4 is what PLUS and MINUS give, and 5 is zero. -/
def signed384 : Signed := ⟨48, 8, fun c => if c = 0 ∨ c = 8 then -2 ^ 44 else -5 * 2 ^ 46 * terms c, fun c => if c = 0 ∨ c = 8 then 17 * 2 ^ 44 else 5 * 2 ^ 46 * terms c⟩
def signed521 : Signed := ⟨58, 9, fun c => -(2 ^ 57 + 128) * terms c, fun c => (2 ^ 57 + 128) * terms c⟩
def sve384 : Format params384.p := signed384.format _
def neon384 : Format params384.p := sve384
/-- The class 9 is that of TWICE, which works on the limbs of sve384. -/
def words384 : Format params384.p where
  le c d := (c == 9) == (d == 9) && format384.le c d
  rep c := if c = 9 then sve384.rep 8 else format384.rep c
  is := Tabled 6 (format384.rep 0)
  rep_mono {c d} _ _ h r := by
    simp only [Bool.and_eq_true, beq_iff_eq, beq_eq_beq] at h
    by_cases e : c = 9
    · simpa only [e, h.1.1 e] using r
    · rw [if_neg e] at r; rw [if_neg (mt h.1.2 e)]; exact format384.rep_mono h.2 r
def sve521 : Format params521.p := signed521.format _

end NistP.Small
