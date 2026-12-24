import NistP.Cores.Common.Spec
import NistP.Spec.Module
import NistP.Cert.Shell.Facts
import NistP.Cert.Shell.Basic
/-!
# Sides of arithmetic specifications in terms of limb lists
-/
namespace NistP.Arith
open Isa NistP.Shell NistP.Cores

theorem dec_unsigned (w : W) : dec 0 w = w.toNat := by
  have := w.isLt; unfold dec; omega

/-- All words are read as unsigned numbers. -/
def Ranges.unsigned (rs : Ranges) : Bool := rs.all (·.2.lo == 0)

theorem Ranges.int_unsigned {rs : Ranges} (h : rs.unsigned = true) (x : List W) {i : Nat} (hi : i < vbase) :
    rs.int x i = (x.getD i 0).toNat := by
  have : (rs.get i).lo = 0 := by
    unfold Ranges.get
    cases e : rs.lookup i with
    | none => rfl
    | some r =>
      obtain ⟨l, t, rfl, -⟩ := List.lookup_eq_some_iff.1 e
      simpa using List.all_eq_true.1 h (i, r) (by simp)
  rw [Ranges.int_lt _ _ hi, this, dec_unsigned]

/-- Words from `s` on with the weights `c`, `c 2^k`, `c 2^(2k)`, .. -/
def limbsFrom (k : Nat) : Int → Nat → Nat → Fe
  | _, _, 0 => []
  | c, s, n + 1 => (s, c) :: limbsFrom k (c * 2 ^ k) (s + 1) n

theorem val_limbsFrom {rs : Ranges} (h : rs.unsigned = true) (x : List W) (k : Nat) (c : Int) (s n : Nat)
    (hs : s + n ≤ vbase) :
    (limbsFrom k c s n).val rs x = c * (val k (sub x s n) : Nat) := by
  induction n generalizing c s with
  | zero => simp [limbsFrom, Fe.val, sub, seg, val]
  | succ n ih =>
    have := ih (c * 2 ^ k) (s + 1) (by omega)
    simp only [limbsFrom, Fe.val, sub, seg, val, Ranges.int_unsigned h x (show s < vbase by omega)] at this ⊢
    rw [this]; push_cast; ring

/-- The elements of the side are runs `(k, s, n)` of `n` words from `s` on in radix `2^k`. -/
def Side.runs (d : Side) (l : List (Nat × Nat × Nat)) : Bool :=
  d.words.unsigned && l.all (fun r => r.2.1 + r.2.2 ≤ vbase) && d.elems == l.map fun r => limbsFrom r.1 1 r.2.1 r.2.2

theorem Side.res_runs {d : Side} (l : List (Nat × Nat × Nat)) (h : d.runs l = true) (m : Nat) (x : List W) :
    d.res m x = l.map fun r => ((val r.1 (sub x r.2.1 r.2.2) : Nat) : ZMod m) := by
  simp only [Side.runs, Bool.and_eq_true, beq_iff_eq] at h
  simp only [Side.res, Side.vals, h.2, List.map_map]
  exact List.map_congr_left fun r hr => by
    simp [val_limbsFrom h.1.1 x _ _ _ _ (of_decide_eq_true (List.all_eq_true.1 h.1.2 r hr))]

/-- Upper bounds of the words from `s` on. -/
def UpTo (x : List W) : Nat → List Nat → Prop
  | _, [] => True
  | s, b :: r => (x.getD s 0).toNat ≤ b ∧ UpTo x (s + 1) r

def Side.gives (d : Side) : Nat → List Nat → Bool
  | _, [] => true
  | s, b :: r => (d.words.any (·.1 == s) && (d.words.get s).hi ≤ b && s < vbase) && d.gives (s + 1) r

theorem Side.InRange.upTo {d : Side} {x : List W} (h : d.InRange x) (s : Nat) (b : List Nat)
    (hc : (d.words.unsigned && d.gives s b) = true) : UpTo x s b := by
  simp only [Bool.and_eq_true] at hc
  obtain ⟨hu, hc⟩ := hc
  induction b generalizing s with
  | nil => trivial
  | cons b r ih =>
    simp only [Side.gives, Bool.and_eq_true, List.any_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨e, he, rfl⟩, h2⟩, h4⟩, h3⟩ := hc
    have := h.1 e he
    rw [Ranges.int_unsigned hu x h4] at this
    exact ⟨by omega, ih _ h3⟩

def lookupRun (i : Nat) : List (Nat × List Nat) → Nat
  | [] => 2 ^ 64 - 1
  | (s, b) :: r => if s ≤ i ∧ i - s < b.length then b.getD (i - s) 0 else lookupRun i r

theorem UpTo.get {x : List W} {s b} (h : UpTo x s b) {j} (hj : j < b.length) : (x.getD (s + j) 0).toNat ≤ b.getD j 0 := by
  induction b generalizing s j with
  | nil => simp at hj
  | cons b r ih =>
    cases j with
    | zero => exact h.1
    | succ j => simpa [Nat.add_assoc, Nat.add_comm 1 j] using ih h.2 (j := j) (by simpa using hj)

theorem le_lookupRun {x : List W} {l : List (Nat × List Nat)} (h : ∀ e ∈ l, UpTo x e.1 e.2) (i : Nat) :
    (x.getD i 0).toNat ≤ lookupRun i l := by
  induction l with
  | nil => have := (x.getD i 0).isLt; simp only [lookupRun]; omega
  | cons e r ih =>
    obtain ⟨s, b⟩ := e
    unfold lookupRun
    split
    · rename_i c
      have := (h (s, b) (by simp)).get c.2
      rwa [show s + (i - s) = i by omega] at this
    · exact ih fun e he => h e (by simp [he])

/-- The ranges of the words of a side follow from upper bounds of runs of words. -/
theorem Side.words_of_upTo {d : Side} {x : List W} (l : List (Nat × List Nat)) (h : ∀ e ∈ l, UpTo x e.1 e.2)
    (hc : (d.words.unsigned && d.words.all fun e => (lookupRun e.1 l : Int) ≤ (d.words.get e.1).hi ∧ e.1 < vbase) = true) :
    ∀ e ∈ d.words, d.words.int x e.1 ≤ (d.words.get e.1).hi := by
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
  intro e he
  have h1 := hc.2 e he
  have h2 := le_lookupRun h e.1
  rw [Ranges.int_unsigned hc.1 x h1.2]; omega

theorem nothing {α : Type} {p : α → Prop} : ∀ e ∈ ([] : List α), p e := fun _ h => nomatch h

def sumRuns (rs : Ranges) (l : List (Fe × Rng)) (q : List (Nat × Nat × Nat × Rng)) : Bool :=
  rs.unsigned && q.all (fun r => r.2.1 + r.2.2.1 ≤ vbase) && l == q.map fun r => (limbsFrom r.1 1 r.2.1 r.2.2.1, r.2.2.2)

theorem sum_runs {rs : Ranges} {x : List W} {l : List (Fe × Rng)} (q : List (Nat × Nat × Nat × Rng))
    (hc : sumRuns rs l q = true) :
    (∀ e ∈ l, e.2.lo ≤ e.1.val rs x ∧ e.1.val rs x ≤ e.2.hi) ↔
      ∀ r ∈ q, r.2.2.2.lo ≤ (val r.1 (sub x r.2.1 r.2.2.1) : Nat) ∧ (val r.1 (sub x r.2.1 r.2.2.1) : Nat) ≤ r.2.2.2.hi := by
  simp only [sumRuns, Bool.and_eq_true, beq_iff_eq] at hc
  simp only [hc.2, List.forall_mem_map]
  refine forall₂_congr fun r hr => ?_
  rw [val_limbsFrom hc.1.1 x _ _ _ _ (of_decide_eq_true (List.all_eq_true.1 hc.1.2 r hr)), one_mul]

theorem scalar_val (C : Curve) {k : Nat} (h : k < C.n) (P : C.Point) : (k : C.F).val • P = (k : C.S) • P := by
  rw [ZMod.val_cast_of_lt (h.trans C.n_lt_p), Curve.natCast_smul]

theorem pos_of_cast {n k : Nat} (h : (k : ZMod n) ≠ 0) : 1 ≤ k := by
  rcases k with _ | k
  · simp at h
  · omega

/-- The function that only calls function number `f`. -/
def wrap (f k n : Nat) : Fn := ⟨k, [.app f ((List.range k).map .n) n], (List.range n).map fun j => .n (k + j)⟩

theorem wrap_eval (F : Calls) (f k n : Nat) (x : List W) :
    (wrap f k n).eval F x = Net.pad n (F.fn f (Net.pad k x)) := by
  have hs := ((wrap f k n).nodes_sat F x (by simp [wrap, wfBody, Stmt.atoms, Atom.lt])).1
  have hi : ((List.range k).map Atom.n).map (·.eval ((wrap f k n).nodes F.fn x)) = Net.pad k x := by
    simp only [List.map_map, Net.pad]
    exact List.map_congr_left fun j hj => (wrap f k n).nodes_in F x j (List.mem_range.1 hj)
  simp only [Stmt.Sat, hi] at hs
  show ((List.range n).map fun j => Atom.n (k + j)).map _ = _
  simp only [List.map_map, Net.pad]
  exact List.map_congr_left fun j hj => hs j (List.mem_range.1 hj)

theorem sub_pad {n o k : Nat} (h : o + k ≤ n) (x : List W) : sub (Net.pad n x) o k = sub x o k :=
  seg_congr fun j hj => (Net.pad_getD (by omega) x).symm

end NistP.Arith
