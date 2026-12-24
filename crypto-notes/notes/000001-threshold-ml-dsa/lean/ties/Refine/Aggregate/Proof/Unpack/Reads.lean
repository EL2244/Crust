import Refine.Aggregate.Proof.Unpack.Coder
import Refine.Aggregate.Proof.Unpack.Values
/-! # The head, the values and the patterns of a packed list

Once the reads are known, a state of the decoder is the count of reads so far. Each test follows one function of the decoder on these counts and compares
its result with a table. -/

namespace Refine.Aggregate.Unpack

open Packed Packed.Dec Aggregate.Iop.Fidelity Aggregate.Iop.Fidelity.Kernel Aggregate.Iop.Fidelity.Kernel.Files
open Aggregate.Iop.Fidelity.Tie (Limbs)

local notation:10 "force_as " T " or_else " z " case_on " n " giving " k => @Nat.rec (fun _ => T) z (fun m _ => k m) (Nat.succ n)
local notation:10 "bool_as " T " case_on " c " if_yes " a " if_no " b => @Bool.rec (fun _ => T) b a c
local notation:35 a " and_then " b:34 => @Bool.rec (fun _ => Bool) false b a

/-- The reads, and what the decoder makes of them. -/
structure Tabs where
  num : Nat → Nat
  N : Nat
  kv : Nat → Nat
  nK : Nat
  co : Nat → Nat
  nC : Nat
  pat : Nat → Ents
  nP : Nat
  rows : Nat → List (List Nat)
  sets : List (List Nat)
  term : Nat → Nat
  M : Nat
  (ord back : Nat → Nat)

variable (T : Tabs)

noncomputable section

def rdK (c i : Nat) (κ : Nat → Nat → Bool) : Bool :=
  Nat.blt i T.N and_then (force_as Bool or_else false case_on T.num i giving fun w =>
    Nat.beq (Nat.mod w (nat_lit 64)) c and_then (force_as Bool or_else false case_on Nat.div w (nat_lit 64) giving fun x =>
      force_as Bool or_else false case_on Nat.succ i giving κ x))

def zK (c i : Nat) (κ : Int → Nat → Bool) : Bool :=
  rdK T c i fun x j => lit (x / 2) fun h => cond (Nat.beq (x % 2) 0) (κ (.ofNat h) j) (κ (.negSucc h) j)

def eq3 (a b : Nat × Nat × Nat) : Bool := Nat.beq a.1 b.1 && (Nat.beq a.2.1 b.2.1 && Nat.beq a.2.2 b.2.2)
def eq4 (a b : Limbs) : Bool := Nat.beq a.1 b.1 && eq3 a.2 b.2

def typeK (dims : List (Nat × Nat × Nat)) (k i : Nat) (κ : Nat → Bool) : Bool :=
  rdK T 0 i fun a i => rdK T 0 i fun b i => rdK T 0 i fun c j => eq3 (a, b, c) (dims.getD k (0, 0, 0)) && κ j

def kvK (k i : Nat) (κ : Nat → Bool) : Bool :=
  rdK T 1 i fun f i => rdK T 2 i fun x j =>
    cond (Nat.beq f 0) (Nat.beq x (T.kv k)) (Nat.blt x 64 && cond (Nat.beq f 1) (Nat.beq (2 ^ x) (T.kv k))
      (Nat.beq f 2 && Nat.beq (cantorL.getD x 0) (T.kv k))) && κ j

def kvAt (i : Nat) : Nat := cond (Nat.blt i T.nK) (T.kv i) 0

def limbK (i : Nat) (κ : Nat → Nat → Bool) : Bool :=
  rdK T 5 i fun r j => lit (cond (Nat.beq r 0) 0 (kvAt T (r - 1))) fun x => κ x j

def coefK (k i : Nat) (κ : Nat → Bool) : Bool :=
  rdK T 4 i fun l i => cond (Nat.blt l 4) (rdK T 5 i fun x j => eq4 (atLimb l (kvAt T x)) (unp (T.co k)) && κ j)
    (limbK T i fun a i => limbK T i fun b i => limbK T i fun c i => limbK T i fun d j => eq4 (a, b, c, d) (unp (T.co k)) && κ j)

def coAt (i : Nat) : Nat := cond (Nat.beq i 0) 1 (cond (Nat.blt (i - 1) T.nC) (T.co (i - 1)) 0)

def takeK (c n : Nat) : Ents → (Ents → Bool) → Bool
  | [], _ => false
  | e :: r, κ => Nat.beq c e.1 && (Nat.beq n e.2 && κ r)

def spreadK (c n l : Nat) (rest : Ents) (κ : Ents → Bool) : Bool := Nat.blt l 4 && takeK (c + l) (nmul n (2 ^ (64 * l))) rest κ

def madeK (c l a z j : Nat) (rest : Ents) (κ : Ents → Bool) : Bool :=
  Nat.blt (z + j) 64 && lit (uEnt a (z + j)) fun u => takeK (c + j) (nmul (2 ^ (64 * l)) u) rest κ

def itemK (_ : Nat) (w : Ents × Nat) (κ : Ents × Nat → Bool) : Bool :=
  rdK T 7 w.2 fun r i => lit (r / 256) fun pay => lit (r % 64) fun c =>
    cond (Nat.beq (r / 64 % 4) 0) (takeK c (coAt T pay) w.1 fun rest => κ (rest, i))
      (cond (Nat.beq (r / 64 % 4) 1)
        (lit (coAt T pay) fun n => Nat.blt n (2 ^ 256) && loopK (spreadK c n) 4 0 w.1 fun rest => κ (rest, i))
        (rdK T 8 i fun n j => lit (pay % 4) fun l => lit (pay / 4 % 64) fun a => lit (pay / 256) fun z =>
          loopK (madeK c l a z) n 0 w.1 fun rest => κ (rest, j)))

def patK (k i : Nat) (κ : Nat → Bool) : Bool :=
  rdK T 6 i fun n i => loopK (itemK T) n 0 (T.pat k, i) fun w => w.1.isEmpty && nest (κ w.2)

end

theorem eq3_eq {a b} (h : eq3 a b = true) : a = b := by
  simp only [eq3, Bool.and_eq_true, Nat.beq_eq] at h
  exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)

theorem eq4_eq {a b} (h : eq4 a b = true) : a = b := by
  rw [eq4, Bool.and_eq_true, Nat.beq_eq] at h
  exact Prod.ext h.1 (eq3_eq h.2)

theorem beq_false {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := Bool.eq_false_iff.2 fun c => h (Nat.eq_of_beq_eq_true c)
theorem blt_false {a b : Nat} (h : ¬ a < b) : Nat.blt a b = false := Bool.eq_false_iff.2 fun c => h (of_blt c)

variable {T} {s : Cd}

theorem rd (g : Good T.num s T.N) {c i κ} (h : rdK T c i κ = true) :
    ∃ x j, v c (at' T.num s i) = (x, at' T.num s j) ∧ κ x j = true := by
  obtain ⟨h₁, h'⟩ := and_then_iff.1 h
  obtain ⟨h₂, h₃⟩ := and_then_iff.1 h'
  obtain rfl : T.num i % 64 = c := Nat.eq_of_beq_eq_true h₂
  exact ⟨_, i + 1, Prod.ext (g i (of_blt h₁)) (at'_succ _ _ _).symm, h₃⟩

theorem rz (g : Good T.num s T.N) {c i κ} (h : zK T c i κ = true) :
    ∃ x j, z c (at' T.num s i) = (x, at' T.num s j) ∧ κ x j = true := by
  obtain ⟨x, j, e, h⟩ := rd g h
  rw [lit_eq] at h
  by_cases c : x % 2 = 0
  · rw [c] at h; exact ⟨_, j, by simp only [z, e, if_pos c]; rfl, h⟩
  · rw [beq_false c] at h
    exact ⟨_, j, by simp only [z, e, if_neg c, Prod.mk.injEq, and_true]; omega, h⟩

/-- The test `item` shows that f returns entry k of the table. -/
def Returns {α : Type} (T : Tabs) (s : Cd) (item : Nat → Nat → (Nat → Bool) → Bool) (f : Cd → α × Cd) (ψ : Nat → α) : Prop :=
  ∀ k i κ, item k i κ = true → ∃ j, f (at' T.num s i) = (ψ k, at' T.num s j) ∧ κ j = true

def manyStep {α : Type} (f : Cd → α × Cd) (_ : Nat) (t : Array α × Cd) : Array α × Cd := (t.1.push (f t.2).1, (f t.2).2)

def Tabbed {α : Type} (T : Tabs) (s : Cd) (ψ : Nat → α) (k i : Nat) (t : Array α × Cd) : Prop := t = (tab ψ k, at' T.num s i)

theorem Returns.follows {α : Type} {item} {f : Cd → α × Cd} {ψ} (h : Returns T s item f ψ) :
    Follows item (manyStep f) (Tabbed T s ψ) := by
  rintro k i _ κ rfl e
  obtain ⟨j, r, e⟩ := h k i κ e
  exact ⟨j, by simp only [Tabbed, manyStep, r, tab_push], e⟩

/-- A count on the channel ch and that many items, in one test. -/
theorem Returns.counted {α : Type} {item} {f : Cd → α × Cd} {ψ} (g : Good T.num s T.N) (h : Returns T s item f ψ) {ch i n j}
    (e : rdK T ch i (fun x i => Nat.beq x n && loopK item n 0 i (Nat.beq j)) = true) :
    counted ch f (at' T.num s i) = (tab ψ n, at' T.num s j) := by
  obtain ⟨x, i', r, e⟩ := rd g e
  rw [Bool.and_eq_true, Nat.beq_eq] at e
  obtain ⟨j', r', e'⟩ := loop_sim h.follows n 0 i' (#[], at' T.num s i') _ rfl e.2
  rw [Nat.zero_add, ← Nat.eq_of_beq_eq_true e'] at r'
  rw [Dec.counted, r, e.1]
  exact r'

variable (g : Good T.num s T.N)
include g

theorem type_returns (dims) : Returns T s (typeK T dims) readType fun k => dims.getD k (0, 0, 0) := fun k i κ h => by
  obtain ⟨a, _, e₁, h⟩ := rd g h
  obtain ⟨b, _, e₂, h⟩ := rd g h
  obtain ⟨c, j, e₃, h⟩ := rd g h
  rw [Bool.and_eq_true] at h
  exact ⟨j, by simp only [readType, e₁, e₂, e₃, eq3_eq h.1], h.2⟩

theorem kv_returns : Returns T s (kvK T) (readK cantor) T.kv := fun k i κ h => by
  obtain ⟨f, _, e₁, h⟩ := rd g h
  obtain ⟨x, j, e₂, h⟩ := rd g h
  rw [Bool.and_eq_true] at h
  refine ⟨j, ?_, h.2⟩
  have h := h.1
  simp only [readK, e₁, e₂, cantor_eq, Prod.mk.injEq, and_true]
  simp only [Bool.cond_eq_ite, Nat.beq_eq] at h
  split_ifs at h ⊢ with a b c <;> simp_all

theorem limb_sim {i κ} (h : limbK T i κ = true) :
    ∃ x j, readLimb (tab T.kv T.nK) (at' T.num s i) = (x, at' T.num s j) ∧ κ x j = true := by
  obtain ⟨r, j, e, h⟩ := rd g h
  exact ⟨_, j, by simp only [readLimb, e, tab_getD, kvAt, Bool.cond_eq_ite, Nat.beq_eq], h⟩

theorem coef_returns : Returns T s (coefK T) (readCoef (tab T.kv T.nK)) fun k => unp (T.co k) := fun k i κ h => by
  obtain ⟨l, i', e, h⟩ := rd g h
  by_cases c : l < 4
  · rw [blt_of c, cond_true] at h
    obtain ⟨x, j, e', h⟩ := rd g h
    rw [Bool.and_eq_true] at h
    exact ⟨j, by simp only [readCoef, e, e', if_pos c, tab_getD, ← eq4_eq h.1, kvAt], h.2⟩
  · rw [blt_false c, cond_false] at h
    obtain ⟨a, _, e₁, h⟩ := limb_sim g h
    obtain ⟨b, _, e₂, h⟩ := limb_sim g h
    obtain ⟨c', _, e₃, h⟩ := limb_sim g h
    obtain ⟨d, j, e₄, h⟩ := limb_sim g h
    rw [Bool.and_eq_true] at h
    exact ⟨j, by simp only [readCoef, readLimbs, e, e₁, e₂, e₃, e₄, if_neg c, eq4_eq h.1], h.2⟩

omit g

/-- The coefficients and the patterns as the decoder holds them. -/
def coefs (T : Tabs) : Array Limbs := tab (fun k => unp (T.co k)) T.nC
def pe (e : Nat × Nat) : Nat × Limbs := (e.1, unp e.2)
def pattern (T : Tabs) (k : Nat) : Pattern := ((T.pat k).map pe).toArray

theorem coefAt_eq (i : Nat) : coefAt (coefs T) i = unp (coAt T i) := by
  rw [coefAt, coAt, coefs, tab_getD]
  by_cases c : i = 0
  · rw [if_pos c, c]; exact (by decide +kernel : (1, 0, 0, 0) = unp 1)
  · rw [if_neg c, beq_false c, cond_false]
    cases Nat.blt (i - 1) T.nC
    · exact (by decide +kernel : (0, 0, 0, 0) = unp 0)
    · rfl

def Left (F : List (Nat × Limbs)) (_ : Nat) (rest : Ents) (items : Pattern) : Prop := items.toList ++ rest.map pe = F

theorem take_sim {F k k' c n rest items κ} (r : Left F k rest items) (h : takeK c n rest κ = true) :
    ∃ rest', Left F k' rest' (items.push (c, unp n)) ∧ κ rest' = true := by
  rcases rest with _ | ⟨e, rest⟩
  · exact Bool.noConfusion h
  simp only [takeK, Bool.and_eq_true, Nat.beq_eq] at h
  exact ⟨rest, by rw [← r, h.1, h.2.1]; simp [Left, pe], h.2.2⟩

include g in
theorem item_follows (F) : Follows (itemK T) (readItem (coefs T))
    fun k w t => Left F k w.1 t.1 ∧ t.2 = at' T.num s w.2 := by
  rintro k ⟨rest, i⟩ ⟨items, _⟩ κ ⟨r, rfl⟩ h
  obtain ⟨x, i', e, h⟩ := rd g h
  simp only [lit_eq] at h
  simp only [readItem, e, coefAt_eq]
  by_cases a : x / 64 % 4 = 0
  · rw [a] at h; rw [if_pos a]
    obtain ⟨rest', r', h⟩ := take_sim (k' := k + 1) r h
    exact ⟨(rest', i'), ⟨r', rfl⟩, h⟩
  rw [beq_false a, cond_false] at h; rw [if_neg a]
  by_cases b : x / 64 % 4 = 1
  · rw [b] at h; rw [if_pos b]
    replace h : (Nat.blt _ _ && _) = true := h
    rw [Bool.and_eq_true, Nat.blt_eq] at h
    obtain ⟨rest', r', h'⟩ := loop_sim (Rel := Left F) (step := fun l t => t.push (x % 64 + l, mulL (unp (coAt T (x / 256))) (atLimb l 1)))
      (fun l w t κ r e => by
        rw [spreadK, Bool.and_eq_true, Nat.blt_eq] at e
        dsimp only
        rw [(atLimb_one l e.1).1, mulL_unp h.1 (atLimb_one l e.1).2]
        exact take_sim r e.2) 4 0 _ _ _ r h.2
    exact ⟨(rest', i'), ⟨r', rfl⟩, h'⟩
  rw [beq_false b, cond_false] at h; rw [if_neg b]
  obtain ⟨n, j, e', h⟩ := rd g h
  have l4 := atLimb_one (x / 256 % 4) (Nat.mod_lt _ (by decide))
  obtain ⟨rest', r', h'⟩ := loop_sim (Rel := Left F) (step := fun j t => t.push (x % 64 + j,
      mulK (atLimb (x / 256 % 4) 1) (frobInv (2 ^ (x / 256 / 256 + j)) (x / 256 / 4 % 64)))) (fun j w t κ r e => by
    rw [madeK, Bool.and_eq_true, Nat.blt_eq, lit_eq] at e
    have f := frobInv_eq e.1 (Nat.mod_lt (x / 256 / 4) (show 0 < 64 by decide))
    dsimp only
    rw [l4.1, f.1, mulK_unp l4.2 f.2]
    exact take_sim r e.2) n 0 _ _ _ r h
  exact ⟨(rest', j), ⟨by simp only [e']; exact r', by simp only [e']⟩, h'⟩

include g in
theorem pat_returns : Returns T s (patK T) (readPattern (coefs T)) (pattern T) := fun k i κ h => by
  obtain ⟨n, i', e, h⟩ := rd g h
  obtain ⟨w, ⟨r, r'⟩, h⟩ := loop_sim (item_follows g ((T.pat k).map pe)) n 0 (T.pat k, i') (#[], at' T.num s i') _ ⟨rfl, rfl⟩ h
  rw [Bool.and_eq_true, List.isEmpty_iff, nest_eq] at h
  rw [Left, h.1, List.map_nil, List.append_nil] at r
  refine ⟨w.2, ?_, h.2⟩
  simp only [readPattern, e]
  exact Prod.ext (by rw [pattern, ← r]) r'

end Refine.Aggregate.Unpack
