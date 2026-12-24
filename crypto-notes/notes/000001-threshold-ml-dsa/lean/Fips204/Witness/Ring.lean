import Fips204.Proof.Correct
import Fips204.Witness.Keccak
/-! # Polynomials as natural numbers

A polynomial is held as one natural number with 24 bits for each coefficient, on which the kernel computes fast. P reads such a
number as an element of the ring, and each operation here is shown to compute its counterpart in the standard. -/
namespace Fips204.Twin
open Finset Pack
variable {β : Type} {n : ℕ}

/-- Digit i of N in base 2^c. -/
def dig (c N i : ℕ) : ℕ := Nat.mod (Nat.shiftRight N (Nat.mul c i)) (Nat.pow 2 c)
theorem dig_eq (c N i : ℕ) : dig c N i = N / 2 ^ (c * i) % 2 ^ c := congrArg (· % 2 ^ c) (Nat.shiftRight_eq_div_pow N _)
/-- The number with the digits f 0 to f (m - 1). -/
noncomputable def mk (c : ℕ) (f : ℕ → ℕ) (m : ℕ) : ℕ :=
  (m.rec id fun i r a => r (Nat.add (Nat.shiftLeft a c) (f i)) : ℕ → ℕ) 0
theorem mk_eq (c f m) : mk c f m = joined c f m := by
  have all (a : ℕ) : (m.rec id fun i r a => r (Nat.add (Nat.shiftLeft a c) (f i)) : ℕ → ℕ) a = a * 2 ^ (c * m) + joined c f m := by
    induction m generalizing a with
    | zero => simp [joined]
    | succ m ih => refine (ih (a <<< c + f m)).trans ?_; rw [joined_succ, Nat.shiftLeft_eq]; ring
  rw [mk, all, zero_mul, zero_add]
noncomputable def mkq (f : ℕ → ℕ) : ℕ := mk 24 (fun x => Nat.mod (f x) 8380417) 256
def P (N : ℕ) : Rq := Vector.ofFn fun j => (dig 24 N j : Fq)
theorem P_get (N : ℕ) (j : Fin 256) : (P N).get j = (dig 24 N j : Fq) := by simp [P, Vector.get_eq_getElem]
theorem P_getElem (N j : ℕ) (h : j < 256) : (P N)[j] = (dig 24 N j : Fq) := by simp [P]
theorem dig_mkq (f : ℕ → ℕ) {j : ℕ} (h : j < 256) : (dig 24 (mkq f) j : Fq) = f j := by
  rw [dig_eq, mkq, mk_eq, joined_digit (v := fun x => Nat.mod (f x) 8380417) (fun i _ => (Nat.mod_lt _ (by decide)).trans (by decide)) h]
  exact ZMod.natCast_mod _ 8380417
theorem minus : ((8380416 : ℕ) : Fq) = -1 := by decide +kernel
/-- The reduced coefficient. -/
def val (N j : ℕ) : ℕ := Nat.mod (dig 24 N j) 8380417
theorem val_eq (N j : ℕ) (h : j < 256) : (P N)[j].val = val N j := by rw [P_getElem, ZMod.val_natCast]; rfl

noncomputable def force (l : List ℕ) : (List ℕ → β) → β :=
  l.rec (fun k => k []) fun a _ r k => now a fun x => r fun u => k (x :: u)
theorem force_eq (l : List ℕ) (k : List ℕ → β) : force l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih => exact (now_eq a fun x => force l fun u => k (x :: u)).trans (ih fun u => k (a :: u))
def cut (n : ℕ) (f : ℕ → ℕ) (i : ℕ) : ℕ := ((List.range n).map f).getD i 0
theorem cut_eq (f : ℕ → ℕ) {i : ℕ} (h : i < n) : cut n f i = f i := by simp [cut, List.getD_eq_getElem?_getD, h]
/-- Evaluates f below n once. -/
noncomputable def tab (n : ℕ) (f : ℕ → ℕ) (k : (ℕ → ℕ) → β) : β := force ((List.range n).map f) fun l => k (l.getD · 0)
theorem tab_eq (f : ℕ → ℕ) (k : (ℕ → ℕ) → β) : tab n f k = k (cut n f) := force_eq _ _
noncomputable def allN (n : ℕ) (f : ℕ → Bool) : Bool := n.rec true fun i r => f i && r
theorem allN_iff (f : ℕ → Bool) : allN n f = true ↔ ∀ i < n, f i = true := by
  induction n with
  | zero => simp [allN]
  | succ n ih => rw [Nat.forall_lt_succ_right, ← ih, and_comm]; exact Bool.and_eq_true_iff
def V (n : ℕ) (f : ℕ → ℕ) : Vector Rq n := Vector.ofFn fun i => P (f i)
theorem V_cut (f : ℕ → ℕ) : V n (cut n f) = V n f := Vector.ext fun i h => by simp [V, cut_eq f h]
theorem V_get (f : ℕ → ℕ) (i : ℕ) (h : i < n) : (V n f)[i] = P (f i) := by simp [V]

/-! ## Sums, products and transforms -/

noncomputable def map2 (f : ℕ → ℕ → ℕ) (a b : ℕ) : ℕ := now a fun a => now b fun b => mkq fun x => f (dig 24 a x) (dig 24 b x)
theorem P_map2 {f : ℕ → ℕ → ℕ} {g : Fq → Fq → Fq} (h : ∀ x y, (f x y : Fq) = g x y) (a b : ℕ) :
    P (map2 f a b) = Vector.zipWith g (P a) (P b) := Vector.ext fun j hj => by
  rw [map2, now_eq, now_eq, Vector.getElem_zipWith, P_getElem, P_getElem, P_getElem, dig_mkq _ hj, h]
noncomputable def addN : ℕ → ℕ → ℕ := map2 Nat.add
noncomputable def subN : ℕ → ℕ → ℕ := map2 fun x y => Nat.add x (Nat.mul 8380416 y)
noncomputable def mulN : ℕ → ℕ → ℕ := map2 Nat.mul
theorem V_add (f g : ℕ → ℕ) : V n (fun i => addN (f i) (g i)) = add (V n f) (V n g) := Vector.ext fun i h => by
  simp only [add, Vector.getElem_zipWith, V_get]; exact P_map2 (fun x y => Nat.cast_add x y) _ _
theorem V_sub (f g : ℕ → ℕ) : V n (fun i => subN (f i) (g i)) = sub (V n f) (V n g) := Vector.ext fun i h => by
  simp only [sub, Vector.getElem_zipWith, V_get]
  exact P_map2 (fun x y => by rw [Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul, minus]; ring) _ _
theorem V_mul (c : ℕ) (f : ℕ → ℕ) : V n (fun i => mulN c (f i)) = scalarVectorNTT (P c) (V n f) := Vector.ext fun i h => by
  simp only [scalarVectorNTT, multiplyNTT, Vector.getElem_map, V_get]; exact P_map2 (fun x y => Nat.cast_mul x y) _ _

noncomputable def zetasN : ℕ := mkq fun m => 1753 ^ Ntt.brv m
theorem zetasN_eq {m : ℕ} (h : m < 256) : (dig 24 zetasN m : Fq) = Ntt.zetas m := by rw [zetasN, dig_mkq _ h, Ntt.zetas]; simp
noncomputable def fwdN (Z len w : ℕ) : ℕ := now w fun w => mkq fun x => now (dig 24 Z (128 / len + x / (2 * len))) fun z =>
  cond (Nat.blt (x % (2 * len)) len) (Nat.add (dig 24 w x) (Nat.mul z (dig 24 w (x + len))))
    (Nat.add (dig 24 w (x - len)) (Nat.mul 8380416 (Nat.mul z (dig 24 w x))))
noncomputable def invN (Z len w : ℕ) : ℕ := now w fun w => mkq fun x =>
  cond (Nat.blt (x % (2 * len)) len) (Nat.add (dig 24 w x) (dig 24 w (x + len)))
    (Nat.mul (dig 24 Z (256 / len - 1 - x / (2 * len))) (Nat.add (dig 24 w x) (Nat.mul 8380416 (dig 24 w (x - len)))))
def fn (w x : ℕ) : Fq := dig 24 w x
theorem fwdN_eq {len : ℕ} (h : len ∈ Ntt.lens) (w : ℕ) {i : ℕ} (hi : i < 256) :
    Ntt.blockEval len (fn (fwdN zetasN len w)) i = Ntt.blockEval (2 * len) (fn w) i := by
  rw [← Ntt.blockEval_fwd h _ hi]
  refine Ntt.blockEval_congr (List.mem_cons_of_mem _ h) (fun x hx => ?_) hi
  have k : 128 / len + x / (2 * len) < 256 := by
    rcases Ntt.mem_lens h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  rw [fn, fwdN, now_eq, dig_mkq _ hx, now_eq, Ntt.fwd, ← zetasN_eq k]
  simp only [Bool.cond_eq_ite, Nat.blt_eq, Nat.add_eq, Nat.mul_eq, fn]
  split_ifs <;> push_cast
  · rfl
  · rw [show (8380416 : Fq) = -1 from minus]; ring
theorem invN_eq {len : ℕ} (h : len ∈ Ntt.lens) (w : ℕ) {i : ℕ} (hi : i < 256) :
    Ntt.blockEval (2 * len) (fn (invN zetasN len w)) i = 2 * Ntt.blockEval len (fn w) i := by
  rw [← Ntt.blockEval_inv h _ hi]
  refine Ntt.blockEval_congr (s := 2 * len)
    (by rcases Ntt.mem_lens h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide) (fun x hx => ?_) hi
  have k : 256 / len - 1 - x / (2 * len) < 256 := by
    rcases Ntt.mem_lens h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  rw [fn, invN, now_eq, dig_mkq _ hx, Ntt.inv, ← zetasN_eq k]
  simp only [Bool.cond_eq_ite, Nat.blt_eq, Nat.add_eq, Nat.mul_eq, fn]
  split_ifs <;> push_cast
  · rfl
  · rw [show (8380416 : Fq) = -1 from minus]; ring
noncomputable def nttN (Z w : ℕ) : ℕ :=
  fwdN Z 1 (fwdN Z 2 (fwdN Z 4 (fwdN Z 8 (fwdN Z 16 (fwdN Z 32 (fwdN Z 64 (fwdN Z 128 w)))))))
noncomputable def inttN (Z w : ℕ) : ℕ :=
  now (invN Z 128 (invN Z 64 (invN Z 32 (invN Z 16 (invN Z 8 (invN Z 4 (invN Z 2 (invN Z 1 w)))))))) fun u =>
    mkq fun x => Nat.mul 8347681 (dig 24 u x)
theorem P_fn (w : ℕ) : (P w).get = fun k : Fin 256 => fn w k := funext (P_get w)
theorem P_ntt (w : ℕ) : P (nttN zetasN w) = ntt (P w) := get_ext (funext fun i => by
  have hi := i.isLt
  rw [ntt_get, P_fn w, ← Ntt.blockEval_all, P_get, ← fn, ← Ntt.blockEval_one (fn _), nttN, fwdN_eq (by decide) _ hi,
    fwdN_eq (by decide) _ hi, fwdN_eq (by decide) _ hi, fwdN_eq (by decide) _ hi, fwdN_eq (by decide) _ hi,
    fwdN_eq (by decide) _ hi, fwdN_eq (by decide) _ hi, fwdN_eq (by decide) _ hi])
theorem P_intt (w : ℕ) : P (inttN zetasN w) = intt (P w) := get_ext (by
  rw [intt_get, inttN, now_eq]
  generalize hu : invN _ 128 _ = u
  have e : (P (mkq fun x => Nat.mul 8347681 (dig 24 u x))).get = fun k : Fin 256 => 8347681 * fn u k :=
    funext fun k => by rw [P_get, dig_mkq _ k.isLt, Nat.mul_eq, Nat.cast_mul]; rfl
  rw [e]
  refine Ntt.intt_of_blocks (c := 256) (fun i => ?_) (by decide +kernel)
  have hi := i.isLt
  rw [← hu]
  refine (invN_eq (len := 128) (by decide) _ hi).trans ?_
  rw [invN_eq (len := 64) (by decide) _ hi, invN_eq (len := 32) (by decide) _ hi, invN_eq (len := 16) (by decide) _ hi,
    invN_eq (len := 8) (by decide) _ hi, invN_eq (len := 4) (by decide) _ hi, invN_eq (len := 2) (by decide) _ hi,
    invN_eq (len := 1) (by decide) _ hi, Ntt.blockEval_one, P_get, fn]
  ring)
theorem V_ntt (f : ℕ → ℕ) : V n (fun i => nttN zetasN (f i)) = (V n f).map ntt := Vector.ext fun i h => by simp [V_get, P_ntt]
theorem V_intt (f : ℕ → ℕ) : V n (fun i => inttN zetasN (f i)) = (V n f).map intt := Vector.ext fun i h => by simp [V_get, P_intt]

/-- A matrix with l columns, row by row. -/
def M (k l : ℕ) (A : ℕ → ℕ) : Vector (Vector Rq l) k := Vector.ofFn fun r => V l fun s => A (l * r + s)
noncomputable def dot (a y : ℕ → ℕ) (m : ℕ) : ℕ := m.rec 0 fun s r => addN r (mulN (a s) (y s))
theorem P_dot (a y : ℕ → ℕ) (m : ℕ) : (P (dot a y m)).get = ∑ s ∈ range m, (P (a s)).get * (P (y s)).get := by
  induction m with
  | zero => funext j; simp [dot, P_get, dig_eq]
  | succ m ih =>
    rw [sum_range_succ, ← ih, ← multiplyNTT_get]
    show (P (addN (dot a y m) (mulN (a m) (y m)))).get = _
    rw [addN, P_map2 (f := Nat.add) (fun x y => Nat.cast_add x y), mulN, P_map2 (f := Nat.mul) (fun x y => Nat.cast_mul x y), multiplyNTT]
    exact funext fun _ => Vector.getElem_zipWith ..
theorem V_dot (k l : ℕ) (A y : ℕ → ℕ) : V k (fun r => dot (fun s => A (l * r + s)) y l) = matrixVectorNTT (M k l A) (V l y) :=
  Vector.ext fun r h => get_ext (by
    rw [matrix_get, V_get, P_dot, ← Fin.sum_univ_eq_sum_range fun s => (P (A (l * r + s))).get * (P (y s)).get]
    simp [M, V_get])

end Fips204.Twin
