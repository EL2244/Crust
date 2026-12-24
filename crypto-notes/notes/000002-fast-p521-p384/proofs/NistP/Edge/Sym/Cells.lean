import NistP.Word.Norm
/-!
# The elements of an object: a tree of intervals

Runs of consecutive nodes and of equal elements are single leaves, so that whole memories are copied in a few steps.
-/
namespace NistP.Edge.Sym
open Isa Isa.Sym

def top : Nat := 18446744073709551615

/-- A word with a bound; `weak` is a second, weaker bound that only guides choices. -/
structure Num where
  v : SV
  most : Nat
  weak : Nat
  deriving DecidableEq, Inhabited, Repr

inductive Cells where
  | nil
  | same (a : Num)
  | run (up down most : Nat)            -- element k is node k + up - down
  | split (p : Nat) (l r : Cells)       -- the elements below p, and the others
  deriving Inhabited

namespace Cells

def get : Cells → Nat → Option Num
  | nil, _ => none
  | same a, _ => some a
  | run u d x, k => some ⟨.n (Nat.sub (Nat.add k u) d), x, top⟩
  | split p l r, k => bif Nat.ble p k then r.get k else l.get k

@[simp] theorem get_nil (k : Nat) : nil.get k = none := rfl
theorem get_split (p l r k) : (split p l r).get k = if p ≤ k then r.get k else l.get k := by
  simp only [get, cond_eq_ite, Nat.ble_eq]

section
variable (src : Nat → Nat → Cells) (i j : Nat)

/-- The leaf x on lo ≤ k < hi, halved until the parts lie inside or outside of i ≤ k < j; depth is the number of halvings. -/
def cut (x : Cells) : (depth lo hi : Nat) → Cells
  | 0, _, _ => split i x (split j (src i j) x)
  | n + 1, lo, hi =>
    bif Nat.ble j lo || Nat.ble hi i then x else bif Nat.ble i lo && Nat.ble hi j then src lo hi else
      split (Nat.div (Nat.add lo hi) 2) (cut x n lo (Nat.div (Nat.add lo hi) 2)) (cut x n (Nat.div (Nat.add lo hi) 2) hi)

def far : Nat := 18446744073709551616

def cutLeaf (x : Cells) (lo hi : Nat) : Cells :=
  bif Nat.beq hi far then split (Nat.shiftLeft 8 (Nat.log2 j)) (cut src i j x (Nat.add (Nat.log2 j) 5) lo (Nat.shiftLeft 8 (Nat.log2 j))) x
  else cut src i j x (Nat.add (Nat.log2 (Nat.sub hi lo)) 3) lo hi

def put : Cells → (lo hi : Nat) → Cells
  | split p l r, lo, hi =>
    bif Nat.ble j p then split p (put l lo p) r else bif Nat.ble p i then split p l (put r p hi)
    else bif Nat.ble i lo && Nat.ble hi j then src lo hi else split p (put l lo p) (put r p hi)
  | x, lo, hi => cutLeaf src i j x lo hi

/-- The elements i ≤ k < j are taken from src, which gives a tree for each part lo ≤ k < hi. -/
def write (c : Cells) : Cells := bif Nat.ble j i then c else bif Nat.blt j far then put src i j c 0 far else split i c (split j (src i j) c)

variable {src i j} {f : Nat → Option Num} (h : ∀ lo hi k, i ≤ lo → lo ≤ k → k < hi → hi ≤ j → (src lo hi).get k = f k)
include h

theorem get_exact (x : Cells) (k) : (split i x (split j (src i j) x)).get k = if i ≤ k ∧ k < j then f k else x.get k := by
  simp only [get_split]
  by_cases a : i ≤ k <;> by_cases b : j ≤ k <;> simp [a, b, show (k < j) = ¬ j ≤ k by simp]
  exact h _ _ _ (Nat.le_refl _) a (by omega) (Nat.le_refl _)

theorem get_cut (x : Cells) : ∀ n lo hi k, lo ≤ k → k < hi → (cut src i j x n lo hi).get k = if i ≤ k ∧ k < j then f k else x.get k
  | 0, _, _, k, _, _ => get_exact h x k
  | n + 1, lo, hi, k, a, b => by
    simp only [cut, cond_eq_ite, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq]
    split
    · rw [if_neg (by omega)]
    · split
      · rw [if_pos (by omega)]; exact h _ _ _ (by omega) a b (by omega)
      · rw [get_split]; split
        · exact get_cut x n _ _ k ‹_› b
        · exact get_cut x n _ _ k a (by omega)

theorem get_cutLeaf (x : Cells) {lo hi k} (a : lo ≤ k) (b : k < hi ∨ j < hi ∧ hi = far) :
    (cutLeaf src i j x lo hi).get k = if i ≤ k ∧ k < j then f k else x.get k := by
  simp only [cutLeaf, cond_eq_ite, Nat.beq_eq]
  split
  · rw [get_split]; split
    · rename_i c
      have : j < 2 ^ (j.log2 + 1) := Nat.lt_log2_self
      have e : Nat.shiftLeft 8 j.log2 = 8 * 2 ^ j.log2 := Nat.shiftLeft_eq _ _
      rw [if_neg (by rw [Nat.pow_succ] at this; omega)]
    · exact get_cut h x _ _ _ k a (by omega)
  · exact get_cut h x _ _ _ k a (by omega)

theorem get_put : ∀ (c : Cells) lo hi k, lo ≤ k → (k < hi ∨ j < hi ∧ hi = far) →
    (put src i j c lo hi).get k = if i ≤ k ∧ k < j then f k else c.get k
  | nil, _, _, _, a, b | same _, _, _, _, a, b | run .., _, _, _, a, b => get_cutLeaf h _ a b
  | split p l r, lo, hi, k, a, b => by
    have il := get_put l lo p k a
    have ir := fun a => get_put r p hi k a b
    simp only [put, cond_eq_ite, Bool.and_eq_true, Nat.ble_eq]
    by_cases c : p ≤ k
    · split
      · simp only [get_split, c, if_true]; rw [if_neg (by omega)]
      · split
        · simp only [get_split, c, if_true, ir c]
        · split
          · rw [if_pos (by omega)]; exact h _ _ _ (by omega) a (by omega) (by omega)
          · simp only [get_split, c, if_true, ir c]
    · split
      · simp only [get_split, c, if_false, il (.inl (by omega))]
      · split
        · simp only [get_split, c, if_false]; rw [if_neg (by omega)]
        · split
          · rw [if_pos (by omega)]; exact h _ _ _ (by omega) a (by omega) (by omega)
          · simp only [get_split, c, if_false, il (.inl (by omega))]

theorem get_write (c : Cells) (k) : (write src i j c).get k = if i ≤ k ∧ k < j then f k else c.get k := by
  simp only [write, cond_eq_ite, Nat.blt_eq, Nat.ble_eq]
  split
  · rw [if_neg (by omega)]
  split
  · exact get_put h c 0 far k (Nat.zero_le _) (.inr ⟨‹_›, rfl⟩)
  · exact get_exact h c k
end

/-- A leaf on i ≤ k < j. -/
def lay (c : Cells) (i j : Nat) (x : Cells) : Cells := write (fun _ _ => x) i j c

theorem get_lay (c x : Cells) (i j k) : (c.lay i j x).get k = if i ≤ k ∧ k < j then x.get k else c.get k :=
  get_write (f := x.get) (fun _ _ _ _ _ _ _ => rfl) c k

def setAt (k : Nat) (a : Num) : Cells → (lo hi : Nat) → Cells
  | split p l r, lo, hi => bif Nat.ble p k then split p l (setAt k a r p hi) else split p (setAt k a l lo p) r
  | x, lo, hi => bif Nat.beq lo k && Nat.beq hi (Nat.succ k) then same a else cutLeaf (fun _ _ => same a) k (Nat.succ k) x lo hi

def set (c : Cells) (k : Nat) (a : Num) : Cells := bif Nat.blt (Nat.succ k) far then setAt k a c 0 far else c.lay k (Nat.succ k) (same a)

theorem get_setAt {i a} : ∀ (c : Cells) lo hi k, lo ≤ k → (k < hi ∨ i + 1 < hi ∧ hi = far) → (setAt i a c lo hi).get k = if k = i then some a else c.get k
  | nil, lo, hi, k, x, y | same _, lo, hi, k, x, y | run .., lo, hi, k, x, y => by
    simp only [setAt, cond_eq_ite, Bool.and_eq_true, Nat.beq_eq]
    split
    · rw [if_pos (by omega)]; rfl
    · rw [get_cutLeaf (f := fun _ => some a) (fun _ _ _ _ _ _ _ => rfl) _ x y]
      congr 1; apply propext; omega
  | split p l r, lo, hi, k, x, y => by
    have il := get_setAt (i := i) (a := a) l lo p k x
    have ir := fun x => get_setAt (i := i) (a := a) r p hi k x y
    simp only [setAt, cond_eq_ite, Nat.ble_eq]
    by_cases c : p ≤ k <;> split <;> simp only [get_split, c, if_true, if_false]
    · exact ir c
    · rw [if_neg (by omega)]
    · rw [if_neg (by omega)]
    · exact il (.inl (by omega))

@[simp] theorem get_set (c : Cells) (i k : Nat) (a : Num) : (c.set i a).get k = if k = i then some a else c.get k := by
  simp only [set, cond_eq_ite, Nat.blt_eq]
  split
  · exact get_setAt c 0 far k (Nat.zero_le _) (.inr ⟨‹_›, rfl⟩)
  · rw [get_lay]; congr 1; apply propext; omega

/-! ## From and to lists -/

def copies (a : Num) : Nat → List Num → List Num
  | 0, l => l
  | n + 1, l => copies a n (a :: l)

def nodes (u d x lo : Nat) : Nat → List Num → List Num
  | 0, l => l
  | n + 1, l => nodes u d x lo n (⟨.n (Nat.sub (Nat.add (Nat.add lo n) u) d), x, top⟩ :: l)

/-- The elements lo ≤ k < hi, before l. -/
def list : Cells → (lo hi : Nat) → List Num → Option (List Num)
  | nil, lo, hi, l => bif Nat.blt lo hi then none else some l
  | same a, lo, hi, l => some (copies a (Nat.sub hi lo) l)
  | run u d x, lo, hi, l => some (nodes u d x lo (Nat.sub hi lo) l)
  | split p a b, lo, hi, l =>
    bif Nat.ble hi p then a.list lo hi l else bif Nat.ble p lo then b.list lo hi l else
      match b.list p hi l with
      | some l => a.list lo p l
      | none => none

theorem copies_eq (a) : ∀ n l, copies a n l = .replicate n a ++ l
  | 0, _ => rfl
  | n + 1, l => by rw [copies, copies_eq a n, List.replicate_succ', List.append_assoc]; rfl

theorem nodes_eq (u d x lo) : ∀ n l, nodes u d x lo n l = (List.range n).map (fun t => ⟨.n (lo + t + u - d), x, top⟩) ++ l
  | 0, _ => rfl
  | n + 1, l => by rw [nodes, nodes_eq u d x lo n, List.range_succ, List.map_append, List.append_assoc]; rfl

theorem list_some : ∀ {c : Cells} {lo hi l r}, c.list lo hi l = some r → ∃ y, r = y ++ l ∧ y.length = hi - lo ∧ ∀ t a, y[t]? = some a → c.get (lo + t) = some a
  | nil, lo, hi, l, r, e => by
    simp only [list, cond_eq_ite, Nat.blt_eq] at e
    split at e <;> cases e
    exact ⟨[], rfl, by simp; omega, by simp⟩
  | same a, _, _, _, _, e => by
    cases e
    exact ⟨_, copies_eq .., by simp, fun t b h => by rw [List.getElem?_replicate] at h; split at h <;> cases h; rfl⟩
  | run .., _, _, _, _, e => by
    cases e
    refine ⟨_, nodes_eq .., by simp, fun t b h => ?_⟩
    simp only [List.getElem?_map, Option.map_eq_some_iff] at h
    obtain ⟨s, h, rfl⟩ := h
    obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.1 h
    simp [get]
  | split p a b, lo, hi, l, r, e => by
    simp only [list, cond_eq_ite, Nat.ble_eq] at e
    split at e
    · obtain ⟨y, e1, e2, e3⟩ := list_some e
      exact ⟨y, e1, e2, fun t x h => by have := (List.getElem?_eq_some_iff.1 h).1; rw [get_split, if_neg (by omega)]; exact e3 t x h⟩
    · split at e
      · obtain ⟨y, e1, e2, e3⟩ := list_some e
        exact ⟨y, e1, e2, fun t x h => by rw [get_split, if_pos (by omega)]; exact e3 t x h⟩
      · split at e
        · rename_i m em
          obtain ⟨y, rfl, e2, e3⟩ := list_some em
          obtain ⟨z, rfl, f2, f3⟩ := list_some e
          refine ⟨z ++ y, by simp, by simp; omega, fun t x h => ?_⟩
          rw [List.getElem?_append] at h
          rw [get_split]
          split at h
          · rw [if_neg (by omega)]; exact f3 t x h
          · rw [if_pos (by omega), ← e3 _ x h]; congr 1; omega
        · cases e

/-- b is element n of the run that begins with a. -/
def follows (a : Num) (n : Nat) (b : Num) : Bool :=
  match a.v, b.v with
  | .n x, .n y => Nat.beq y (Nat.add x n) && Nat.beq a.most b.most && Nat.beq a.weak top && Nat.beq b.weak top
  | .c x, .c y => Nat.beq x.toNat y.toNat && Nat.beq a.most b.most && Nat.beq a.weak b.weak
  | _, _ => false

def leaf (a : Num) (i : Nat) : Cells :=
  match a.v with
  | .n x => run (Nat.sub x i) (Nat.sub i x) a.most
  | _ => same a

def flush (c : Cells) (i : Nat) (a : Num) (n : Nat) : Cells := bif Nat.beq n 1 then c.set i a else c.lay i (Nat.add i n) (leaf a i)

/-- a, at place i, begins a run of n elements so far. -/
def setRun (c : Cells) (i : Nat) (a : Num) (n : Nat) : List Num → Cells
  | [] => c.flush i a n
  | b :: r => bif follows a n b then setRun c i a (Nat.succ n) r else setRun (c.flush i a n) (Nat.add i n) b 1 r

def setList (c : Cells) (i : Nat) : List Num → Cells
  | [] => c
  | a :: r => c.setRun i a 1 r

theorem leaf_follows {a n b i} (h : follows a n b = true) : (leaf a i).get (i + n) = some b ∧ (leaf a i).get i = some a := by
  obtain ⟨av, am, aw⟩ := a
  obtain ⟨bv, bm, bw⟩ := b
  unfold follows at h
  split at h <;> simp only [Bool.and_eq_true, Nat.beq_eq, reduceCtorEq] at h
  · rename_i x y e1 e2
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := h
    cases e1; cases e2
    simp only [leaf, get, Nat.add_eq, Nat.sub_eq, Option.some.injEq, Num.mk.injEq, SV.n.injEq, and_true]; omega
  · rename_i x y e1 e2
    obtain ⟨⟨e, rfl⟩, rfl⟩ := h
    cases e1; cases e2; cases BitVec.eq_of_toNat_eq e
    exact ⟨rfl, rfl⟩

theorem get_setRun : ∀ (r y : List Num) (c : Cells) (i a k), y[0]? = some a → (y.length = 1 ∨ ∀ t b, y[t]? = some b → (leaf a i).get (i + t) = some b) →
    (setRun c i a y.length r).get k = if i ≤ k ∧ k < i + (y ++ r).length then (y ++ r)[k - i]? else c.get k := by
  have fl (y : List Num) (c : Cells) (i a k) (h0 : y[0]? = some a) (h : y.length = 1 ∨ ∀ t b, y[t]? = some b → (leaf a i).get (i + t) = some b) :
      (c.flush i a y.length).get k = if i ≤ k ∧ k < i + y.length then y[k - i]? else c.get k := by
    simp only [flush, cond_eq_ite, Nat.beq_eq, Nat.add_eq]
    split
    · rename_i e
      rw [get_set, e]
      by_cases q : k = i
      · simp [q, h0]
      · rw [if_neg q, if_neg (by omega)]
    · rw [get_lay]
      split
      · rename_i n q
        have := h.resolve_left n (k - i) _ (List.getElem?_eq_getElem (by omega))
        rw [show i + (k - i) = k by omega] at this
        rw [this, List.getElem?_eq_getElem]
      · rfl
  intro r
  induction r with
  | nil => intro y c i a k h0 h; simpa [setRun] using fl y c i a k h0 h
  | cons b r ih =>
    intro y c i a k h0 h
    have pos : 0 < y.length := (List.getElem?_eq_some_iff.1 h0).1
    simp only [setRun, cond_eq_ite]
    split
    · rename_i f
      have := ih (y ++ [b]) c i a k (by rw [List.getElem?_append_left pos]; exact h0) (.inr fun t z e => by
        rw [List.getElem?_append] at e
        split at e
        · rcases h with h | h
          · obtain rfl : t = 0 := by omega
            rw [h0] at e; cases e; exact (leaf_follows f).2
          · exact h t z e
        · obtain rfl : t = y.length := by have := (List.getElem?_eq_some_iff.1 e).1; simp at this; omega
          simp at e; cases e; exact (leaf_follows f).1)
      simpa using this
    · have := ih [b] (c.flush i a y.length) (i + y.length) b k rfl (.inl rfl)
      simp only [List.length_singleton, Nat.add_eq] at this ⊢
      rw [this, fl y c i a k h0 h]
      simp only [List.length_append, List.length_cons, List.length_nil, List.singleton_append]
      by_cases p : i + y.length ≤ k
      · by_cases q : k < i + y.length + (r.length + 1)
        · rw [if_pos (by omega), if_pos (by omega), List.getElem?_append_right (by omega)]; congr 1; omega
        · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      · rw [if_neg (by omega)]
        by_cases q : i ≤ k
        · rw [if_pos (by omega), if_pos (by omega), List.getElem?_append_left (by omega)]
        · rw [if_neg (by omega), if_neg (by omega)]

theorem get_setList (c : Cells) (i : Nat) (l : List Num) (k) : (c.setList i l).get k = if i ≤ k ∧ k < i + l.length then l[k - i]? else c.get k := by
  cases l with
  | nil => simp [setList]; omega
  | cons a r => simpa [setList] using get_setRun r [a] c i a k rfl (.inl rfl)

/-! ## Copies -/

/-- All elements lo ≤ k < hi are there. -/
def full : Cells → (lo hi : Nat) → Bool
  | nil, lo, hi => Nat.ble hi lo
  | split p a b, lo, hi => bif Nat.ble hi p then a.full lo hi else bif Nat.ble p lo then b.full lo hi else a.full lo p && b.full p hi
  | _, _, _ => true

theorem full_some : ∀ {c : Cells} {lo hi}, c.full lo hi = true → ∀ k, lo ≤ k → k < hi → (c.get k).isSome
  | nil, _, _, e, k, a, b => by simp [full] at e; omega
  | same _, _, _, _, _, _, _ | run .., _, _, _, _, _, _ => rfl
  | split p x y, lo, hi, e, k, a, b => by
    simp only [full, cond_eq_ite, Nat.ble_eq, Bool.and_eq_true] at e
    rw [get_split]
    split at e
    · rw [if_neg (by omega)]; exact full_some e k a b
    · split at e
      · rw [if_pos (by omega)]; exact full_some e k a b
      · simp only [Bool.and_eq_true] at e
        split
        · exact full_some e.2 k ‹_› b
        · exact full_some e.1 k a (by omega)

/-- The elements lo ≤ k < hi, moved from place `was` to place `to`. -/
def moved (to was : Nat) : Cells → (lo hi : Nat) → Cells
  | run u d x, _, _ => run (Nat.sub (Nat.add was u) (Nat.add to d)) (Nat.sub (Nat.add to d) (Nat.add was u)) x
  | split p a b, lo, hi =>
    bif Nat.ble hi p then moved to was a lo hi else bif Nat.ble p lo then moved to was b lo hi
    else split (Nat.add (Nat.sub p was) to) (moved to was a lo p) (moved to was b p hi)
  | x, _, _ => x

theorem get_moved {to was} : ∀ (c : Cells) lo hi k, was ≤ lo → lo ≤ k → k < hi → (moved to was c lo hi).get (k - was + to) = c.get k
  | nil, _, _, _, _, _, _ | same _, _, _, _, _, _, _ => rfl
  | run u d x, lo, hi, k, w, a, b => by simp only [moved, get, Nat.add_eq, Nat.sub_eq, Option.some.injEq, Num.mk.injEq, SV.n.injEq, and_true]; omega
  | split p x y, lo, hi, k, w, a, b => by
    simp only [moved, cond_eq_ite, Nat.ble_eq, Nat.add_eq, Nat.sub_eq]
    split
    · rw [get_split, if_neg (by omega)]; exact get_moved x lo hi k w a b
    · split
      · rw [get_split, if_pos (by omega)]; exact get_moved y lo hi k w a b
      · simp only [get_split]
        by_cases q : p ≤ k
        · rw [if_pos (by omega), if_pos q]; exact get_moved y p hi k (by omega) q b
        · rw [if_neg (by omega), if_neg q]; exact get_moved x lo p k w a (by omega)

/-- n elements of s from place `was` on come to place `to` of c. -/
def paste (c : Cells) (to : Nat) (s : Cells) (was n : Nat) : Cells :=
  write (fun lo hi => moved to was s (Nat.add (Nat.sub lo to) was) (Nat.add (Nat.sub hi to) was)) to (Nat.add to n) c

theorem get_paste (c s : Cells) (to was n k) : (c.paste to s was n).get k = if to ≤ k ∧ k < to + n then s.get (k - to + was) else c.get k :=
  get_write (f := fun k => s.get (k - to + was)) (fun lo hi k a b c d => by
    have := get_moved (to := to) (was := was) s (lo - to + was) (hi - to + was) (k - to + was) (by omega) (by omega) (by omega)
    rwa [show k - to + was - was + to = k by omega] at this) c k

/-- The part that holds lo ≤ k < hi. -/
def part : Cells → (lo hi : Nat) → Cells
  | split p a b, lo, hi => bif Nat.ble hi p then a.part lo hi else bif Nat.ble p lo then b.part lo hi else split p a b
  | x, _, _ => x

theorem get_part : ∀ (c : Cells) {lo hi k}, lo ≤ k → k < hi → (c.part lo hi).get k = c.get k
  | nil, _, _, _, _, _ | same _, _, _, _, _, _ | run .., _, _, _, _, _ => rfl
  | split p x y, lo, hi, k, a, b => by
    simp only [part, cond_eq_ite, Nat.ble_eq]
    split
    · rw [get_split, if_neg (by omega)]; exact get_part x a b
    · split
      · rw [get_split, if_pos (by omega)]; exact get_part y a b
      · rfl

def equal : Cells → Cells → Bool
  | same a, same b => a == b
  | run u d x, run v e y => Nat.beq u v && Nat.beq d e && Nat.beq x y
  | _, _ => false

theorem eq_of_equal {a b : Cells} (h : equal a b = true) : a = b := by
  unfold equal at h
  split at h <;> simp_all

end Cells
end NistP.Edge.Sym
