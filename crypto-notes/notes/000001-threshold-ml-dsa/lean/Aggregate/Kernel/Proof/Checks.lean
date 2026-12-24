import Aggregate.Kernel.Proof.ProductDefs

namespace Aggregate.Iop.Fidelity.Kernel

class Ck (R : Type) where
  plain : Nat → Lc R → Lc R → Lc R → Bool
  grp : Nat → List (Lc R × Lc R) → Lc R → Bool
  lin : Nat → Lc R → Bool
  unit : Nat → Bool
  and : Nat → Bool

@[reducible] def Chk.ck (K : Chk) : Ck Q := ⟨K.plain, K.grp, K.lin, K.unit, K.and⟩

variable {R : Type}

@[reducible] def st (pend : List (Lc R)) (nP nG nL w u n : Nat) (bad : Bool) : Sh R :=
  ⟨[], [], [], pend, [], [], nP, nG, nL, w, u, n, bad⟩

def dead : Sh R := ⟨[], [], [], [], [], [], 0, 0, 0, 0, 0, 0, true⟩

def lenFrom {α : Type} : List α → Nat → Nat
  | [], n => n
  | _ :: l, n => lit (Nat.succ n) (lenFrom l)

def len {α : Type} (l : List α) : Nat := lenFrom l 0

theorem len_eq {α : Type} (l : List α) : len l = l.length := by
  have : ∀ n, lenFrom l n = n + l.length := by
    induction l with
    | nil => intro n; rfl
    | cons a l ih => intro n; exact (ih (n + 1)).trans (by simp; omega)
  exact (this 0).trans (Nat.zero_add _)

def blocks {α : Type} (w : Nat) : Nat → List α → List (List α)
  | 0, _ => []
  | k + 1, g => g.take w :: blocks w k (g.drop w)

theorem blocks_eq {α : Type} (w k : Nat) (g : List α) :
    blocks w k g = (List.range k).map fun i => (g.drop (w * i)).take w := by
  induction k generalizing g with
  | zero => rfl
  | succ k ih =>
    rw [blocks, ih, List.range_succ_eq_map, List.map_cons, List.map_map]
    refine congrArg _ (List.map_congr_left fun i _ => ?_)
    simp only [Function.comp, List.drop_drop, Nat.succ_eq_add_one, Nat.mul_add, Nat.mul_one, Nat.add_comm]

def quads {α : Type} (z : α) : Nat → List α → List α → List α → List α → List (α × α × α × α)
  | 0, _, _, _, _ => []
  | n + 1, a, b, c, d => (a.headD z, b.headD z, c.headD z, d.headD z) :: quads z n a.tail b.tail c.tail d.tail

theorem quads_eq {α : Type} (z : α) (n : Nat) (a b c d : List α) :
    quads z n a b c d = (List.range n).map fun i => (a.getD i z, b.getD i z, c.getD i z, d.getD i z) := by
  induction n generalizing a b c d with
  | zero => rfl
  | succ n ih =>
    rw [quads, ih, List.range_succ_eq_map, List.map_cons, List.map_map]
    simp [List.headD_eq_head?_getD, List.head?_eq_getElem?, Function.comp_def]

def inOrder {α : Type} (e : Nat) : List (List α × Nat) → Nat → Bool
  | [], _ => true
  | (w, a) :: r, pos => cond (Nat.ble pos a) (lit (Nat.add a w.length) fun q => cond (Nat.ble q e) (inOrder e r q) false) false

def laid {α : Type} (z : α) (e : Nat) : List (List α × Nat) → Nat → List α
  | [], pos => List.replicate (Nat.sub e pos) z
  | (w, a) :: r, pos => List.replicate (Nat.sub a pos) z ++ (w ++ lit (Nat.add a w.length) (laid z e r))

theorem laid_eq {α : Type} (z : α) (e : Nat) (l : List (List α × Nat)) (done : List α)
    (h : inOrder e l done.length = true) :
    l.foldl (fun v x => v.take x.2 ++ x.1 ++ v.drop (x.2 + x.1.length)) (done ++ List.replicate (e - done.length) z) =
      done ++ laid z e l done.length := by
  induction l generalizing done with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨w, a⟩ := x
    simp only [inOrder, lit, Bool.cond_eq_ite, Nat.ble_eq, Nat.add_eq] at h
    split at h
    next h1 =>
      split at h
      next h2 =>
        have hl : (done ++ List.replicate (a - done.length) z ++ w).length = a + w.length := by simp; omega
        have := ih (done ++ List.replicate (a - done.length) z ++ w) (hl ▸ h)
        rw [hl] at this
        rw [List.foldl_cons, List.take_append, List.drop_append, List.take_of_length_le h1,
          List.drop_of_length_le (by omega), List.take_replicate, List.drop_replicate, List.nil_append,
          show min (a - done.length) (e - done.length) = a - done.length by omega,
          show e - done.length - (a + w.length - done.length) = e - (a + w.length) by omega, this]
        simp only [laid, lit, List.append_assoc, Nat.add_eq, Nat.sub_eq]
      next => cases h
    next => cases h

end Aggregate.Iop.Fidelity.Kernel
