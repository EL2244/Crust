import Aggregate.Circuit.Proof.Slot.Free

open Aggregate.Circuit.Compact

namespace Aggregate.Circuit.Rounds.Circ.Slot

open Aggregate.Circuit.Rounds.Circ Aggregate.Circuit.Rounds.Circ.Ball8

def termEq : Term → Term → Bool
  | .rot j m r, .rot j' m' r' => Nat.beq j j' && Nat.beq m.toNat m'.toNat && Nat.beq r r'
  | .spread j b m, .spread j' b' m' => Nat.beq j j' && Nat.beq b b' && Nat.beq m.toNat m'.toNat
  | _, _ => false

def listEq {α : Type} (f : α → α → Bool) : List α → List α → Bool
  | [], [] => true
  | a :: l, b :: k => f a b && listEq f l k
  | _, _ => false

def exprEq (a b : WordExpr) : Bool := listEq termEq a.terms b.terms && Nat.beq a.konst.toNat b.konst.toNat

def andEq (x y : AndW) : Bool :=
  exprEq x.1 y.1 && exprEq x.2.1 y.2.1 && exprEq x.2.2.1 y.2.2.1 && Nat.beq x.2.2.2.toNat y.2.2.2.toNat

theorem listEq_eq {α : Type} {f : α → α → Bool} (hf : ∀ a b, f a b = true → a = b) :
    ∀ l k : List α, listEq f l k = true → l = k
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [listEq] at h
  | _ :: _, [], h => by simp [listEq] at h
  | a :: l, b :: k, h => by
      simp only [listEq, Bool.and_eq_true] at h
      rw [hf a b h.1, listEq_eq hf l k h.2]

theorem termEq_eq : ∀ a b, termEq a b = true → a = b
  | .rot j m r, .rot j' m' r', h => by
      simp only [termEq, Bool.and_eq_true, Nat.beq_eq] at h
      rw [h.1.1, BitVec.eq_of_toNat_eq h.1.2, h.2]
  | .spread j b m, .spread j' b' m', h => by
      simp only [termEq, Bool.and_eq_true, Nat.beq_eq] at h
      rw [h.1.1, h.1.2, BitVec.eq_of_toNat_eq h.2]
  | .rot .., .spread .., h => by simp [termEq] at h
  | .spread .., .rot .., h => by simp [termEq] at h

theorem exprEq_eq : ∀ a b, exprEq a b = true → a = b
  | ⟨t, k⟩, ⟨t', k'⟩, h => by
      simp only [exprEq, Bool.and_eq_true, Nat.beq_eq] at h
      rw [listEq_eq termEq_eq t t' h.1, BitVec.eq_of_toNat_eq h.2]

theorem andEq_eq : ∀ x y, andEq x y = true → x = y
  | (a, b, c, m), (a', b', c', m'), h => by
      simp only [andEq, Bool.and_eq_true, Nat.beq_eq] at h
      rw [exprEq_eq _ _ h.1.1.1, exprEq_eq _ _ h.1.1.2, exprEq_eq _ _ h.1.2, BitVec.eq_of_toNat_eq h.2]

def fullF (c : Cx) (m : W) : (ℕ × W × ℕ) × Cx := ((fwF c.nx, m, 0), { c with nx := c.nx + 1 })

theorem full_eq : Cx.full = fullF := by
  funext c m
  unfold Cx.full Cx.word fullF
  rw [fw_eq]

def on49 : W := low 49
def pW (b : ℕ) : ℕ := 240 + b
def qW (k : ℕ) : ℕ := fwF (if k = 0 then 506 else if k = 1 then 507 else if k = 2 then 488 else 489)
def hiW (h : ℕ) : ℕ := fwF (if h < 12 then (if h % 4 < 3 then 490 + 3 * (h / 4) + h % 4 else 499 + h / 4) else 502 + h % 4)
def s1W (x : ℕ) : ℕ := fwF (508 + x)
def loW (grp : ℕ) : ℕ := fwF (511 + grp)
def prW (w grp : ℕ) : ℕ := fwF (536 + 25 * w + grp)

def xorL (l : List WordExpr) : WordExpr := l.foldl (· ^^^ ·) (kc 0)

def oh (k x : ℕ) : WordExpr := onehot2 (wd (pW (2 * k))) (wd (pW (2 * k + 1))) (qW k) x on49
def dW (j : ℕ) (m : W) (a b r : WordExpr) : AndW := pushW a b (view j m 0 ^^^ r) m
def qAnd (k : ℕ) : AndW := dW (qW k) on49 (wd (pW (2 * k))) (wd (pW (2 * k + 1))) (kc 0)
def hiAnd (x y : ℕ) : AndW := dW (hiW (x + 4 * y)) on49 (oh 2 x) (oh 3 y) (kc 0)
def hiRow (y : ℕ) : AndW := dW (hiW (3 + 4 * y)) on49 (kc 0) (kc 0)
  (oh 3 y ^^^ wd (hiW (4 * y)) ^^^ wd (hiW (1 + 4 * y)) ^^^ wd (hiW (2 + 4 * y)))
def hiCol (x : ℕ) : AndW := dW (hiW (x + 12)) on49 (kc 0) (kc 0)
  (oh 2 x ^^^ wd (hiW x) ^^^ wd (hiW (x + 4)) ^^^ wd (hiW (x + 8)))
def s1And (x : ℕ) : AndW := dW (s1W x) on49 (oh 0 x) (wd (pW 8)) (kc 0)
def s1E (x : ℕ) : WordExpr :=
  if x < 3 then view (s1W x) on49 0
  else wd (pW 8) ^^^ view (s1W 0) on49 0 ^^^ view (s1W 1) on49 0 ^^^ view (s1W 2) on49 0
def ohS (x sg : ℕ) : WordExpr := if sg = 1 then s1E x else oh 0 x ^^^ s1E x

def grpSteps (grp : ℕ) : List (ℕ × ℕ) := if grp < 24 then [(2 * grp, 0), (2 * grp + 1, 2)] else [(48, 0)]
def mxM (x sg : ℕ) : W := 0x0004000400040004#64 <<< (4 * x + sg)
def myM (y : ℕ) : W := 0xcccc#64 <<< (16 * y)
def loA (grp : ℕ) : WordExpr := xorL ((grpSteps grp).flatMap fun tr =>
  (List.range 8).map fun k => spreadExpr (ohS (k / 2) (k % 2)) tr.1 ((mxM (k / 2) (k % 2)).rotateLeft tr.2))
def loB (grp : ℕ) : WordExpr := xorL ((grpSteps grp).flatMap fun tr =>
  (List.range 4).map fun y => spreadExpr (oh 1 y) tr.1 ((myM y).rotateLeft tr.2))
def loM (grp : ℕ) : W := if grp < 24 then ones else uMask
def loAnd (grp : ℕ) : AndW := dW (loW grp) (loM grp) (loA grp) (loB grp) (kc 0)
def prA (w grp : ℕ) : WordExpr := xorL ((grpSteps grp).map fun tr => sp (hiW w) tr.1 (uMask.rotateLeft tr.2))
def prAnd (w grp : ℕ) : AndW :=
  dW (prW w grp) ones (prA w grp) (wd (loW grp)) (if grp = 0 then kc 0 else wd (prW w (grp - 1)))
def tgE (w : ℕ) : WordExpr := (wd (cBase + w)).mask uMask ^^^
  (((wd (prW w 24)).mask uMask).rot 0 ^^^ ((wd (prW w 24)).mask (uMask.rotateLeft 2)).rot (-2))
def linAnd (k : ℕ) : AndW := pushW (kc 0) (kc 0) (tgE (2 * k) ^^^ (tgE (2 * k + 1)).rot 2) ones

def decodeList : List AndW :=
  [qAnd 2, qAnd 3] ++ ((List.range 9).map fun i => hiAnd (i % 3) (i / 3)) ++ (List.range 3).map hiRow ++
  (List.range 4).map hiCol ++ [qAnd 0, qAnd 1] ++ (List.range 3).map s1And ++ (List.range 25).map loAnd ++
  ((List.range 16).flatMap fun w => (List.range 25).map (prAnd w) ++
    (if 2 ≤ w ∧ w % 2 = 0 then [linAnd (w / 2 - 1)] else [])) ++ [linAnd 7]

theorem decodeAnds_of (d : Cx → Cx) (h1 : decode = d) (h2 : (d ⟨[], b3First, none, none⟩).ands = decodeList) :
    decodeAnds = decodeList := by
  rw [decodeAnds, h1]
  exact h2

theorem decodeAnds_eq : decodeAnds = decodeList := by
  apply decodeAnds_of
  · delta decode
    rw [full_eq]
  · exact listEq_eq andEq_eq _ _ (by decide +kernel)

end Aggregate.Circuit.Rounds.Circ.Slot
