import Refine.Mqom.Spec.Rounds
import Refine.Mqom.Proof.Pairs
import Selection.Proof.Threshold.Algebra
/-! The algebra of answer.rs -/
namespace Refine.Mqom.Rounds
open Faest hiding Params PK
open Selection Selection.Mqom Faest.Thr.Shamir Selection.Thr
variable {n : Nat}

def ticketOf (signers : List (Fin n)) (s : Vector K (4 + n + n + n)) : List K :=
  tab 4 (s.getD · 0) ++ signers.flatMap fun j : Fin n =>
    [s.getD (4 + j) 0, s.getD (4 + j + n) 0, s.getD (4 + j + n + n) 0]

theorem pick_ticketRows (l : List (Fin n)) (s : Vector K (4 + n + n + n)) : pick (ticketRows l) s = ticketOf l s := by
  simp [pick, ticketRows, ticketOf, tab, List.map_flatMap]

theorem inverse_one {m : Nat} : (1 : GF m).inverse = 1 := by
  unfold GF.inverse
  induction m - 1 with
  | zero => rfl
  | succ k ih => rw [Nat.repeat, ih, GF.mul_one, GF.mul_one]

theorem inverse_mul {m : Nat} (a b : GF m) : (a * b).inverse = a.inverse * b.inverse := by
  unfold GF.inverse
  induction m - 1 with
  | zero => exact (GF.mul_one _).symm
  | succ k ih => simp only [Nat.repeat, ih]; grind

def vanishing (l : List K) (p a : K) : K := prodL l fun x => if x = p then 1 else a + x

theorem vanishing_concat (l : List K) (x p a : K) :
    vanishing (l ++ [x]) p a = vanishing l p a * if x = p then 1 else a + x := by
  unfold vanishing
  induction l with
  | nil => exact GF.mul_comm ..
  | cons y l ih => rw [List.cons_append, prodL_cons, prodL_cons, ih, GF.mul_assoc]

theorem lagrange_zero (l : List K) (p : K) : vanishing l p 0 * (vanishing l p p).inverse =
    prodL l fun x => if x = p then 1 else x * (x + p).inverse := by
  unfold vanishing
  induction l with
  | nil => exact (GF.one_mul _).trans inverse_one
  | cons y l ih =>
    simp only [prodL_cons, inverse_mul, ← ih]
    split
    · simp only [inverse_one, GF.one_mul]
    · rw [GF.add_comm p y]; grind

def pointOf (i : Nat) : K := ⟨.ofNat _ (i + 1)⟩

theorem pointOf_inj {i j : Nat} (hi : i < 256) (hj : j < 256) : pointOf i = pointOf j ↔ i = j := by
  refine ⟨fun h => ?_, congrArg _⟩
  have := congrArg (·.val.toNat) h
  simp only [pointOf, BitVec.toNat_ofNat] at this
  omega

theorem weight_points (p : Fin n → Bool) (i : Fin n) (hi : i.val < 256) (h : ∀ j, p j → j.val < 256) :
    (prodL (((List.finRange n).filter p).map (pointOf ·.val)) fun x =>
      if x = pointOf i then 1 else x * (x + pointOf i).inverse) =
    GF.prodOver fun j : Fin n => if j ∈ (List.finRange n).filter p ∧ j ≠ i then
      pointOf j * (pointOf j + pointOf i).inverse else 1 := by
  rw [prodL, List.foldr_map]
  refine (prodL_filter _ p fun j => if pointOf j = pointOf i then 1 else pointOf j * (pointOf j + pointOf i).inverse).trans
    (congrArg (prodL _) (funext fun j => ?_))
  by_cases c : p j
  · by_cases e : j = i <;> simp [c, e, pointOf_inj (h j c) hi, Fin.val_inj]
  · simp [c]

theorem tab_triples {α β : Type} (l : List α) (a b c : α → K) (f : K → K → K → β) :
    (tab l.length fun i => f ((l.flatMap fun j => [a j, b j, c j]).getD (3 * i) 0)
      ((l.flatMap fun j => [a j, b j, c j]).getD (3 * i + 1) 0) ((l.flatMap fun j => [a j, b j, c j]).getD (3 * i + 2) 0)) =
    l.map fun j => f (a j) (b j) (c j) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons, ← ih]
    simp [tab, List.range_succ_eq_map, Nat.mul_succ, Function.comp_def]

def evalList (c : List K) (u v : K) : List K := c.take 4 ++ tab ((c.length - 4) / 3) fun i =>
  c.getD (4 + 3 * i) 0 + (c.getD (4 + 3 * i + 1) 0 * u + c.getD (4 + 3 * i + 2) 0 * v)

theorem evalList_ticket (l : List (Fin n)) (s : Vector K (4 + n + n + n)) (u v : K) :
    evalList (ticketOf l s) u v = wordOf l (.ofFn fun j =>
      s[j.val] + if j.val < 4 then 0 else u * s[j.val + n] + v * s[j.val + n + n]) := by
  have e (T : List K) (i) : (tab 4 (s.getD · 0) ++ T).getD (4 + i) 0 = T.getD i 0 := by
    simp [List.getElem?_append_right]
  have hl : ((ticketOf l s).length - 4) / 3 = l.length := by
    rw [ticketOf, List.length_append, length_flatMap' (k := 3) _ _ fun _ _ => rfl, length_tab]; omega
  rw [evalList, hl, ticketOf, List.take_left' (length_tab ..), wordOf]
  simp only [Nat.add_assoc 4, e]
  rw [tab_triples l _ _ _ fun x y z => x + (y * u + z * v)]
  congr 1
  · exact List.map_congr_left fun i hi => by
      have : i < 4 := by simpa using hi
      simp [Vector.getD, this, show i < 4 + n by omega, show i < 4 + n + n + n by omega, GF.add_zero]
  · exact List.map_congr_left fun j _ => by
      have := j.isLt
      simp [Vector.getD, ← Nat.add_assoc, show 4 + j.val < 4 + n + n + n by omega,
        show 4 + j.val + n < 4 + n + n + n by omega, GF.mul_comm u, GF.mul_comm v]

theorem wordOf_eq (l : List (Fin n)) (w : Vector K (4 + n)) : wordOf l w =
    ((List.finRange 4).map (Fin.castAdd n) ++ l.map (Fin.natAdd 4)).map (w[·]) := by
  simp [wordOf, tab, List.range_succ, List.finRange_succ, Vector.getD, show ∀ i, i < 4 → i < 4 + n by omega]

theorem length_wordOf (l : List (Fin n)) (w) : (wordOf l w).length = 4 + l.length := by simp [wordOf]
theorem wordOf_map (l : List (Fin n)) (w) (f : K → K) : wordOf l (w.map f) = (wordOf l w).map f := by
  simp only [wordOf_eq, map_get, List.map_map, Function.comp_def]
theorem wordOf_plus (l : List (Fin n)) (v w) :
    wordOf l (plus v w) = List.zipWith (· + ·) (wordOf l v) (wordOf l w) := by
  simp only [wordOf_eq, plus_get, List.zipWith_map, List.zipWith_self]

/-- Adds the blocks to the places `k`, `k + 1`, … of `v`, in a circle. -/
def addAt (v : List K) (k : Nat) : List K → List K
  | [] => v
  | a :: m => addAt (v.set (k % v.length) (v.getD (k % v.length) 0 + a)) (k + 1) m

theorem addAt_append (p q w rest : List K) (e : Nat) {L : Nat} (h : q.length = w.length) (hL : p.length + q.length = L) :
    addAt (p ++ q) (L * e + p.length) (w ++ rest) = addAt (p ++ List.zipWith (· + ·) q w) (L * (e + 1)) rest := by
  induction w generalizing p q with
  | nil =>
    obtain rfl := List.eq_nil_of_length_eq_zero h
    simp [← hL, Nat.mul_succ]
  | cons a w ih =>
    obtain _ | ⟨b, q⟩ := q
    · cases h
    have hm : (L * e + p.length) % (p ++ b :: q).length = p.length := by
      rw [List.length_append, hL, Nat.mul_add_mod, Nat.mod_eq_of_lt (by simp at hL; omega)]
    have := ih (p ++ [b + a]) q (by simpa using h) (by simp at hL ⊢; omega)
    rw [List.cons_append, addAt, hm]
    simpa [Nat.add_assoc] using this

theorem foldr_plus {k : Nat} (l : List (Vector K k)) (v w) : l.foldr plus (plus v w) = plus w (l.foldr plus v) := by
  induction l with
  | nil => exact plus_comm ..
  | cons a l ih => exact vext fun i => by simp only [List.foldr_cons, ih, plus_get]; grind

theorem addAt_masks (l : List (Fin n)) (masks : List (Vector K (4 + n))) (v) (e : Nat) :
    addAt (wordOf l v) ((4 + l.length) * e) (masks.flatMap (wordOf l)) = wordOf l (masks.foldr plus v) := by
  induction masks generalizing v e with
  | nil => rfl
  | cons a masks ih =>
    have := addAt_append [] (wordOf l v) (wordOf l a) (masks.flatMap (wordOf l)) e (L := 4 + l.length)
      (by simp [length_wordOf]) (by simp [length_wordOf])
    rw [List.flatMap_cons, List.foldr_cons, ← foldr_plus, ← ih _ (e + 1), wordOf_plus]
    exact this

end Refine.Mqom.Rounds
