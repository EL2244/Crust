import Refine.Mqom.Proof.TreeLevels
import Selection.Proof.Mqom.Line
/-! Sums over the leaves, by the bits of the Gray code. -/
namespace Refine.Mqom
open Faest hiding Params
open Selection Selection.Mqom
variable {P : Params} {α : Type} {d : Nat}

def gray (i : Nat) : Nat := i ^^^ i >>> 1

/-! ## Folding -/

def upTo (g : Nat → K) : Nat → K
  | 0 => 0
  | n + 1 => upTo g n + g n

theorem upTo_congr {g g' : Nat → K} {n : Nat} (h : ∀ j < n, g j = g' j) : upTo g n = upTo g' n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [upTo, upTo, ih fun j hj => h j (by omega), h n (by omega)]

theorem upTo_add (g : Nat → K) (m n : Nat) : upTo g (m + n) = upTo g m + upTo (fun j => g (j + m)) n := by
  induction n with
  | zero => exact (GF.add_zero _).symm
  | succ n ih => rw [← Nat.add_assoc, upTo, upTo, ih, Nat.add_comm n, GF.add_assoc]

theorem total_eq_upTo (t : Tree α d) (F : Nat → α → K) : t.total F = upTo (fun j => F j (t.get j)) (2 ^ d) := by
  induction t generalizing F with
  | leaf a => exact (GF.zero_add _).symm
  | node l r il ir =>
    rw [Tree.total, il, ir, Nat.pow_succ, Nat.mul_two, upTo_add]
    congr 1 <;> refine upTo_congr fun j hj => ?_
    · rw [Tree.get_node_left _ _ hj]
    · rw [Tree.get_node_right _ _ hj]

/-- The sum of the `g j` for `j < k` with `c j ≠ c k`. -/
def apart (c : Nat → Bool) (g : Nat → K) (k : Nat) : K := upTo (fun j => if c j != c k then g j else 0) k

theorem apart_succ (c g k) : apart c g (k + 1) = apart c g k + if c k != c (k + 1) then upTo g (k + 1) else 0 := by
  have (n) (a : Bool) : upTo (fun j => if c j != !a then g j else 0) n =
      upTo (fun j => if c j != a then g j else 0) n + upTo g n := by
    induction n with
    | zero => exact (GF.add_zero _).symm
    | succ n ih => simp only [upTo, ih]; cases c n <;> cases a <;> simp <;> grind
  unfold apart
  by_cases h : c (k + 1) = c k
  · simp [upTo, h]
  · rw [upTo, upTo, Bool.eq_not_of_ne h, this]; simp; grind

/-- From `k` to `k + 1`, cyclically, the Gray code changes in one bit. -/
theorem gray_succ {w : Nat} (hw : w = 32 ∨ w = 64) (hd : d = 8 ∨ d = 11) : ∀ k < 2 ^ d,
    gray ((k + 1) % 2 ^ d) = gray k ^^^ 2 ^ min ((List.range w).findIdx (k + 1).testBit) (d - 1) := by
  rcases hw with rfl | rfl <;> rcases hd with rfl | rfl <;> decide +kernel

/-- Entry `b` of the folds after `k` leaves. -/
def folded (d : Nat) (g : Nat → K) (k b : Nat) : K := apart (fun j => (gray (j % 2 ^ d)).testBit b) g k

theorem folded_succ {w k bit : Nat} (hw : w = 32 ∨ w = 64) (hd : d = 8 ∨ d = 11) (hk : k < 2 ^ d)
    (h : bit = min ((List.range w).findIdx (k + 1).testBit) (d - 1)) (g b) :
    folded d g (k + 1) b = if bit = b then folded d g k b + upTo g (k + 1) else folded d g k b := by
  rw [folded, apart_succ, gray_succ hw hd k hk, Nat.mod_eq_of_lt hk, ← h, Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases e : bit = b <;> simp [folded, e, GF.add_zero]

theorem folded_all (t : Tree α d) (g : α → K) (b : Nat) : folded d (fun j => g (t.get j)) (2 ^ d) b =
    t.total fun i s => if (i ^^^ i >>> 1).testBit b then g s else 0 := by
  rw [total_eq_upTo]
  exact upTo_congr fun j hj => by simp [Nat.mod_eq_of_lt hj, gray]

/-! ## Lines -/

theorem leaves_congr {M : Type} [Add M] (t : Tree α d) {F G : Nat → α → M} (h : ∀ i < 2 ^ d, ∀ a, F i a = G i a) :
    t.total F = t.total G := by
  induction t generalizing F G with
  | leaf a => exact h 0 (by decide) a
  | node l r il ir =>
    rw [Tree.total, Tree.total, il fun i hi => h i (by omega), ir fun i hi => h _ (by omega)]

theorem total_hom {φ : K → K → L P} (h : ∀ a b a' b', φ (a + a') (b + b') = φ a b + φ a' b') (t : Tree α d)
    (F G : Nat → α → K) : φ (t.total F) (t.total G) = t.total fun i a => φ (F i a) (G i a) := by
  induction t generalizing F G <;> simp [Tree.total, *]

theorem total_const (t : Tree α d) (g : α → K) : (t.total fun _ a => g a) = (t.map g).sum := by
  induction t <;> simp [Tree.total, Tree.map, Tree.sum, *]

/-- The low `k` bits of the point of leaf `i`. -/
def omegaBelow (k i : Nat) : L P := ⟨.ofNat _ (gray i % 2 ^ k)⟩

theorem omegaBelow_succ (k i : Nat) :
    (omegaBelow (k + 1) i : L P) = omegaBelow k i + if (gray i).testBit k then ⟨.ofNat _ (2 ^ k)⟩ else 0 := by
  refine L.ext (bv_ext fun j _ => ?_)
  split <;> simp [omegaBelow, BitVec.getLsbD_ofNat, Nat.testBit_mod_two_pow, Nat.testBit_two_pow] <;> grind

theorem omegaBelow_eq {i : Nat} (hi : i < 2 ^ d) : (omegaBelow d i : L P) = omega i := by
  rw [omegaBelow, gray, Nat.mod_eq_of_lt (Nat.xor_lt_two_pow hi (by omega))]; rfl

/-- The sum of `φ` over the leaves, weighted by the low `k` bits of their points. -/
def weighted (φ : K → K → L P) (t : Tree α d) (g g' : α → K) (k : Nat) : L P :=
  t.total fun i s => omegaBelow k i * φ (g s) (g' s)

variable {φ : K → K → L P} (t : Tree α d) (g g' : α → K)

theorem weighted_zero : weighted φ t g g' 0 = 0 := by
  have : ∀ i, (omegaBelow 0 i : L P) = 0 := fun i => by simp [omegaBelow, Nat.mod_one]; rfl
  simp only [weighted, this]
  rw [Tree.total_mul, L.zero_mul]

theorem weighted_succ (h : ∀ a b a' b', φ (a + a') (b + b') = φ a b + φ a' b') (k : Nat) :
    weighted φ t g g' (k + 1) = weighted φ t g g' k + ⟨.ofNat _ (2 ^ k)⟩ *
      φ (t.total fun i s => if (gray i).testBit k then g s else 0)
        (t.total fun i s => if (gray i).testBit k then g' s else 0) := by
  have h0 := h 0 0 0 0
  rw [GF.add_zero, L.add_self] at h0
  rw [total_hom h, ← Tree.total_mul, weighted, weighted, ← Tree.total_add]
  refine leaves_congr t fun i _ s => ?_
  rw [omegaBelow_succ]; split <;> grind

theorem weighted_eq : weighted φ t g g' d = t.total fun i s => omega i * φ (g s) (g' s) :=
  leaves_congr t fun i hi s => by rw [omegaBelow_eq hi]

theorem elem_add (u v : K) (c : Nat) : (elem (u + v).val c : L P) = elem u.val c + elem v.val c :=
  L.ext (extract_xor ..)

theorem maskShare_eq (h : P.tail = 128) (u v : K) : maskShare P u v = v :=
  GF.ext (bv_ext fun i hi => by rw [bit_maskShare _ _ hi]; simp [h])

variable (t : Tree Leaf P.ell) (k : Nat)

/-- `x₀` and `u₀`, from the low `k` bits of the points. -/
def xBelow : Vector (L P) P.n := .ofFn fun c => weighted (coord · · c) t (·.seed) (·.w) k
def uBelow : Vector (L P) P.eta := .ofFn fun c => weighted (fun _ v => elem v.val c) t (·.w) (·.v) k

theorem xBelow_succ : xBelow t (k + 1) = xBelow t k + scale ⟨.ofNat _ (2 ^ k)⟩ (solution
    #v[t.total fun i s => if (gray i).testBit k then s.seed else 0,
      t.total fun i s => if (gray i).testBit k then s.w else 0]) := by
  ext c hc : 1
  simp only [xBelow, scale, solution, Vector.getElem_add, Vector.getElem_map, Vector.getElem_ofFn]
  exact weighted_succ _ _ _ (fun _ _ _ _ => coord_add ..) k

theorem uBelow_succ : uBelow t (k + 1) = uBelow t k + scale ⟨.ofNat _ (2 ^ k)⟩
    (.ofFn fun c => elem (t.total fun i s => if (gray i).testBit k then s.v else 0).val c) := by
  ext c hc : 1
  simp only [uBelow, scale, Vector.getElem_add, Vector.getElem_map, Vector.getElem_ofFn]
  exact weighted_succ (φ := fun _ v => elem v.val c) _ _ _ (fun _ _ _ _ => elem_add ..) k

theorem xBelow_zero (c : Nat) : (xBelow t 0).getD c 0 = 0 := by
  simp [xBelow, weighted_zero, Vector.getD, Array.getElem?_ofFn]; split <;> rfl
theorem pack_uBelow_zero : (⟨pack (uBelow t 0) 128⟩ : K) = 0 := GF.ext <| bv_ext fun i _ => by
  simp [uBelow, pack, weighted_zero, Vector.getD, Array.getElem?_ofFn]; split <;> simp
theorem xBelow_all : xBelow t P.ell = x₀ t := by simp only [xBelow, weighted_eq, x₀]
theorem uBelow_all (h : P.tail = 128) : uBelow t P.ell = u₀ t := by simp only [uBelow, weighted_eq, u₀, maskShare_eq h]
theorem u₁_eq (h : P.tail = 128) : u₁ t = .ofFn fun c => elem (t.map (·.v)).sum.val c := by
  simp only [u₁, maskShare_eq h, ← total_const]
  exact congrArg _ (funext fun c =>
    (total_hom (φ := fun _ v => elem v.val c) (fun _ _ _ _ => elem_add ..) t (fun _ _ => 0) _).symm)

end Refine.Mqom
