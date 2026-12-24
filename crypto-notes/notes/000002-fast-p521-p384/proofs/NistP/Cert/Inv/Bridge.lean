import Mathlib.Tactic
import NistP.Cert.Inv.PortableCheck
/-!
# From arithmetic specifications to statements about integers in limbs
-/
namespace NistP.Cert.Inv
open Isa NistP.Arith

/-- Word `i` read as a signed and as an unsigned integer. -/
def sAt (x : List W) (i : Nat) : Int := (x.getD i 0).toInt
def uAt (x : List W) (i : Nat) : Int := (x.getD i 0).toNat

/-- The number with the `n` limbs `v s, v (s+1), ..` of `b` bits. -/
def num (b : Nat) (v : Nat → Int) (s : Nat) : Nat → Int
  | 0 => 0
  | n + 1 => num b v s n + v (s + n) * 2 ^ (b * n)

theorem num_congr {b s s' n : Nat} {v v' : Nat → Int} (h : ∀ i, i < n → v (s + i) = v' (s' + i)) :
    num b v s n = num b v' s' n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [num]; rw [ih fun i hi => h i (by omega), h n (by omega)]

theorem num_bounds {b s n : Nat} {v : Nat → Int} (h : ∀ i, i < n → 0 ≤ v (s + i) ∧ v (s + i) < 2 ^ b) :
    0 ≤ num b v s n ∧ num b v s n < 2 ^ (b * n) := by
  induction n with
  | zero => simp [num]
  | succ n ih =>
    obtain ⟨a, c⟩ := ih fun i hi => h i (by omega)
    obtain ⟨d, e⟩ := h n (by omega)
    have hp : (0 : Int) < 2 ^ (b * n) := by positivity
    simp only [num, Nat.mul_succ, pow_add]
    constructor <;> nlinarith

theorem num_two {b s n : Nat} {v : Nat → Int} :
    ∃ r, num b v s (n + 2) = v s + 2 ^ b * v (s + 1) + 2 ^ (2 * b) * r := by
  induction n with
  | zero => exact ⟨0, by simp [num]; ring⟩
  | succ n ih =>
    obtain ⟨r, h⟩ := ih
    refine ⟨r + v (s + (n + 2)) * 2 ^ (b * n), ?_⟩
    rw [num, h]; ring

def valWith (v : Nat → Int) : Fe → Int
  | [] => 0
  | (i, c) :: r => c * v i + valWith v r

theorem val_eq (rs : Ranges) (x : List W) (fe : Fe) : fe.val rs x = valWith (rs.int x) fe := by
  induction fe with
  | nil => rfl
  | cons a r ih => simp [Fe.val, valWith, ih]

theorem valWith_append (v : Nat → Int) (a b : Fe) : valWith v (a ++ b) = valWith v a + valWith v b := by
  induction a with
  | nil => simp [valWith]
  | cons e r ih => simp [valWith, ih, add_assoc]

theorem valWith_limbs (v : Nat → Int) (b s n : Nat) (c : Int) : valWith v (limbs b s n c) = c * num b v s n := by
  induction n with
  | zero => simp [limbs, valWith, num]
  | succ n ih =>
    simp only [limbs, List.range_succ, List.map_append, valWith_append] at ih ⊢
    rw [ih]; simp [valWith, num]; ring

/-- Every index has one range, inside the signed words. -/
def signedOk (rs : Ranges) : Bool :=
  rs.all fun e => decide (e.1 < vbase) && rs.get e.1 == e.2 && decide (-2 ^ 63 ≤ e.2.lo) && decide (e.2.lo ≤ e.2.hi) && decide (e.2.hi < 2 ^ 63)

theorem dec_le_iff {lo hi : Int} (w : W) (h1 : -2 ^ 63 ≤ lo) (h0 : lo ≤ hi) (h2 : hi < 2 ^ 63) :
    (dec lo w ≤ hi ↔ lo ≤ w.toInt ∧ w.toInt ≤ hi) ∧ (lo ≤ w.toInt → dec lo w = w.toInt) := by
  have := w.isLt
  rw [BitVec.toInt_eq_toNat_cond]
  unfold dec
  split <;> omega

/-- The words lie in their ranges, read as signed integers. -/
def Within (rs : Ranges) (x : List W) : Prop := ∀ e ∈ rs, e.2.lo ≤ sAt x e.1 ∧ sAt x e.1 ≤ e.2.hi

theorem within_iff {rs : Ranges} (h : signedOk rs = true) (x : List W) :
    (∀ e ∈ rs, rs.int x e.1 ≤ (rs.get e.1).hi) ↔ Within rs x := by
  refine forall₂_congr fun e he => ?_
  have := List.all_eq_true.mp h e he
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
  rw [Ranges.int_lt _ _ this.1.1.1.1, this.1.1.1.2]
  exact (dec_le_iff _ this.1.1.2 this.1.2 this.2).1

/-- The integer that a word stands for: signed if it has a range, else unsigned. -/
def at' (rs : Ranges) (x : List W) (i : Nat) : Int :=
  if i < vbase then if (rs.lookup i).isSome then sAt x i else uAt x i else rs.int x i

theorem mem_of_lookup {rs : Ranges} {i : Nat} {r : Rng} (h : rs.lookup i = some r) : (i, r) ∈ rs := by
  induction rs with
  | nil => simp at h
  | cons a t ih =>
    obtain ⟨j, q⟩ := a
    by_cases e : i = j
    · subst e; simp at h; simp [h]
    · have : (i == j) = false := by simpa using e
      simp only [List.lookup, this] at h
      exact List.mem_cons_of_mem _ (ih h)

theorem int_eq {rs : Ranges} (h : signedOk rs = true) {x : List W} (hx : Within rs x) : rs.int x = at' rs x := by
  funext i
  unfold at'
  split
  case isFalse => rfl
  rename_i hi
  rw [Ranges.int_lt _ _ hi]
  unfold Ranges.get
  cases hl : rs.lookup i with
  | none =>
    have := (x.getD i 0).isLt
    simp only [Option.getD_none, Rng.full, dec, uAt, Option.isSome_none, Bool.false_eq_true, ite_false]
    omega
  | some r =>
    have m := mem_of_lookup hl
    have := List.all_eq_true.mp h _ m
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
    simp only [Option.getD_some, Option.isSome_some, ite_true]
    exact (dec_le_iff _ this.1.1.2 this.1.2 this.2).2 (hx _ m).1

/-- All (or none) of the indices of an element have a range. -/
def allRanged (rs : Ranges) (fe : Fe) : Bool := fe.all fun e => decide (e.1 < vbase) && (rs.lookup e.1).isSome
def noneRanged (rs : Ranges) (fe : Fe) : Bool := fe.all fun e => decide (e.1 < vbase) && !(rs.lookup e.1).isSome

theorem valWith_congr {v v' : Nat → Int} {fe : Fe} (h : ∀ e ∈ fe, v e.1 = v' e.1) : valWith v fe = valWith v' fe := by
  induction fe with
  | nil => rfl
  | cons a r ih =>
    simp only [valWith]
    rw [h a (by simp), ih fun e he => h e (by simp [he])]

theorem valWith_signed {rs : Ranges} {fe : Fe} (x : List W) (h : allRanged rs fe = true) :
    valWith (at' rs x) fe = valWith (sAt x) fe :=
  valWith_congr fun e he => by
    have := List.all_eq_true.mp h e he
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    simp [at', this]

theorem valWith_unsigned {rs : Ranges} {fe : Fe} (x : List W) (h : noneRanged rs fe = true) :
    valWith (at' rs x) fe = valWith (uAt x) fe :=
  valWith_congr fun e he => by
    have := List.all_eq_true.mp h e he
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at this
    simp [at', this]

/-- What a specification without assumed sums says, in terms of signed and unsigned readings. -/
theorem Spec.useRel {s : Spec} {f : List W → List W} {P : List W → Prop} (h : s.Holds f P)
    (hi : signedOk s.inp.words = true) (ho : signedOk s.out.words = true) (hs : s.inp.sums = [])
    {x : List W} (hx : Within s.inp.words x)
    (hr : ∀ e ∈ s.inp.rels, e.2.lo ≤ relVal (at' s.inp.words x) e.1 ∧ relVal (at' s.inp.words x) e.1 ≤ e.2.hi)
    (hd : s.inp.dvds = [] := by rfl) :
    Within s.out.words (f x) ∧
    (∀ e ∈ s.out.sums, e.2.lo ≤ valWith (at' s.out.words (f x)) e.1 ∧ valWith (at' s.out.words (f x)) e.1 ≤ e.2.hi) ∧
    Congr s.m (s.out.elems.map (valWith (at' s.out.words (f x))))
      (s.prog.eval (s.inp.elems.map (valWith (at' s.inp.words x)))) := by
  obtain ⟨-, ⟨a, b, -⟩, c⟩ := h x ⟨(within_iff hi x).2 hx, by simp [hs], by rwa [int_eq hi hx], by simp [hd]⟩
  have a' := (within_iff ho _).1 a
  refine ⟨a', ?_, ?_⟩
  · simpa only [val_eq, int_eq ho a'] using b
  · have e1 : s.out.vals (f x) = s.out.elems.map (valWith (at' s.out.words (f x))) := by
      simp only [Side.vals, val_eq, int_eq ho a']
    have e2 : s.inp.vals x = s.inp.elems.map (valWith (at' s.inp.words x)) := by
      simp only [Side.vals, val_eq, int_eq hi hx]
    rwa [e1, e2] at c

theorem Spec.use {s : Spec} {f : List W → List W} {P : List W → Prop} (h : s.Holds f P)
    (hi : signedOk s.inp.words = true) (ho : signedOk s.out.words = true) (hs : s.inp.sums = []) (hr : s.inp.rels = [])
    {x : List W} (hx : Within s.inp.words x) (hd : s.inp.dvds = [] := by rfl) :
    Within s.out.words (f x) ∧
    (∀ e ∈ s.out.sums, e.2.lo ≤ valWith (at' s.out.words (f x)) e.1 ∧ valWith (at' s.out.words (f x)) e.1 ≤ e.2.hi) ∧
    Congr s.m (s.out.elems.map (valWith (at' s.out.words (f x))))
      (s.prog.eval (s.inp.elems.map (valWith (at' s.inp.words x)))) :=
  Spec.useRel h hi ho hs hx (by simp [hr]) hd

/-- The limbs below the top are in `[0, 2^60)`. -/
def Low (x : List W) (s n : Nat) : Prop := ∀ i, i < n - 1 → 0 ≤ sAt x (s + i) ∧ sAt x (s + i) < 2 ^ 60

theorem within_append {a b : Ranges} {x : List W} : Within (a ++ b) x ↔ Within a x ∧ Within b x :=
  List.forall_mem_append

theorem within_limbs {x : List W} {s n : Nat} {T : Int} :
    Within (limbRanges s n T) x ↔ Low x s n ∧ |sAt x (s + (n - 1))| ≤ T := by
  simp only [limbRanges, within_append, abs_le]
  refine and_congr ?_ (by simp [Within])
  simp only [Within, List.forall_mem_map, List.mem_range, Low]
  refine forall₂_congr fun i _ => ?_
  omega

theorem top_le {x : List W} {s n : Nat} {B : Int} (hn : 0 < n) (h : Low x s n) (hB : |num 60 (sAt x) s n| ≤ B) :
    |sAt x (s + (n - 1))| ≤ B / 2 ^ (60 * (n - 1)) + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨a, b⟩ := num_bounds (b := 60) h
  simp only [Nat.add_sub_cancel, num] at *
  have hp : (0 : Int) < 2 ^ (60 * k) := by positivity
  have e := Int.mul_ediv_add_emod B (2 ^ (60 * k))
  have l := Int.emod_lt_of_pos B hp
  rw [abs_le] at hB ⊢
  constructor <;> nlinarith

/-! ## A function with further statements and outputs -/

theorem sat_append {F : Calls} {σ : Nat → W} {a b : List Stmt} : ∀ {i : Nat}, Sat F σ i (a ++ b) → Sat F σ i a := by
  induction a with
  | nil => intro _ _; trivial
  | cons s r ih => intro i h; exact ⟨h.1, ih h.2⟩

theorem range_map_getD {x : List W} {n : Nat} (h : x.length = n) : (List.range n).map (x.getD · 0) = x := by
  subst h
  apply List.ext_getElem
  · simp
  · intro i _ h; simp [h]

theorem Extends.eval {F : Calls} {h h' : Fn} (e : Extends h h' = true) {x : List W} (hx : x.length = h.nIn) :
    h.eval F x = (h'.eval F x).take h.outs.length := by
  simp only [Extends, Bool.and_eq_true, beq_iff_eq] at e
  obtain ⟨⟨⟨⟨w, w'⟩, n⟩, b⟩, o⟩ := e
  have s := h'.nodes_sat F x (by simp only [Fn.wf, Bool.and_eq_true] at w'; exact w'.1)
  rw [← List.take_append_drop h.body.length h'.body, b, n] at s
  have := h.eval_of_sat w (sat_append s)
  have e : (List.range h.nIn).map (h'.nodes F.fn x) = x := by
    rw [← range_map_getD hx]
    apply List.map_congr_left
    intro i hi
    rw [h'.nodes_in F _ i (by simpa [n] using hi), range_map_getD hx]
  rw [e] at this
  rw [this, Fn.eval, ← List.map_take, o]

/-- `f` maps the `w` words of a number below `m` to those of its inverse modulo `m`, and zero to zero. -/
def Inverts (m w : Nat) (f : List W → List W) : Prop :=
  ∀ x, num 64 (uAt x) 0 w < m →
    num 64 (uAt (f x)) 0 w < m ∧
    (Int.gcd m (num 64 (uAt x) 0 w) = 1 → (m : Int) ∣ num 64 (uAt (f x)) 0 w * num 64 (uAt x) 0 w - 1) ∧
    (num 64 (uAt x) 0 w = 0 → num 64 (uAt (f x)) 0 w = 0)

end NistP.Cert.Inv
