import Frm.Box
namespace Frm.Lss
open Lean.Grind
variable {K M X O ι κ : Type} [CommRing K]

def ksum (l : List ι) (f : ι → K) : K := l.foldr (fun i a => f i + a) 0
theorem ksum_lsum (l : List ι) (f : ι → K) : ksum l f = Arith.lsum l f := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (f a + ·) ih
section
variable [Mod K M]
def msum (K : Type) [CommRing K] [Mod K M] (l : List ι) (f : ι → M) : M := l.foldr (fun i a => f i + a) 0
theorem msum_cons (i : ι) (l : List ι) (f : ι → M) : msum K (i :: l) f = f i + msum K l f := rfl
theorem madd_zero (a : M) : a + 0 = a := by rw [Mod.add_comm (K := K), Mod.zero_add (K := K)]
theorem smul_zero (r : K) : Mod.smul r (0 : M) = 0 := by
  rw [← Mod.zero_smul (K := K) (0 : M), ← Mod.mul_smul, show r * 0 = 0 by grind]
theorem add_neg (a : M) : a + Mod.smul (-1 : K) a = 0 := by
  conv => lhs; arg 1; rw [← Mod.one_smul (K := K) a]
  rw [← Mod.add_smul, show (1 : K) + -1 = 0 by grind, Mod.zero_smul]
theorem add_cancel {a b c : M} (h : a + c = b + c) : a = b := by
  have := congrArg (· + Mod.smul (-1 : K) c) h
  simp only [Mod.add_assoc (K := K), add_neg, madd_zero (K := K)] at this
  exact this
theorem add4 (a b c d : M) : a + b + (c + d) = a + c + (b + d) := by
  rw [Mod.add_assoc (K := K), Mod.add_assoc (K := K), ← Mod.add_assoc (K := K) b, Mod.add_comm (K := K) b c, Mod.add_assoc (K := K)]
theorem msum_congr {l : List ι} {f g : ι → M} (h : ∀ i ∈ l, f i = g i) : msum K l f = msum K l g := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [msum_cons, msum_cons, h i (List.mem_cons_self ..), ih fun j hj => h j (List.mem_cons_of_mem _ hj)]
theorem msum_zero (l : List ι) : msum K l (fun _ => (0 : M)) = 0 := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [msum_cons, ih, Mod.zero_add (K := K)]
theorem msum_add (l : List ι) (f g : ι → M) : msum K l (fun i => f i + g i) = msum K l f + msum K l g := by
  induction l with
  | nil => exact (Mod.zero_add (K := K) _).symm
  | cons i l ih => rw [msum_cons, msum_cons, msum_cons, ih, add4 (K := K)]
theorem smul_msum (r : K) (l : List ι) (f : ι → M) : Mod.smul r (msum K l f) = msum K l fun i => Mod.smul r (f i) := by
  induction l with
  | nil => exact smul_zero r
  | cons i l ih => rw [msum_cons, msum_cons, Mod.smul_add, ih]
theorem ksum_smul (l : List ι) (f : ι → K) (x : M) : Mod.smul (ksum l f) x = msum K l fun i => Mod.smul (f i) x := by
  induction l with
  | nil => exact Mod.zero_smul x
  | cons i l ih => rw [msum_cons, ← ih, ← Mod.add_smul]; rfl
theorem msum_swap (l : List ι) (l' : List κ) (f : ι → κ → M) :
    msum K l (fun i => msum K l' (f i)) = msum K l' fun j => msum K l fun i => f i j := by
  induction l with
  | nil => exact (msum_zero l').symm
  | cons i l ih => rw [msum_cons, ih, ← msum_add]; rfl
end

section lin
variable [Mod K X] [Mod K O] {G : List Nat} {φ : (Nat → X) → O} (h : Lin K G φ)
include h
theorem _root_.Frm.Lin.zero : φ (fun _ => 0) = 0 := by
  have := h.lin (fun _ => 0) (fun _ => 0) 1
  simp only [Mod.one_smul, Mod.zero_add (K := K)] at this
  exact (add_cancel (K := K) (c := φ fun _ => 0) (this.symm.trans (Mod.zero_add (K := K) _).symm))
theorem _root_.Frm.Lin.add (a b : Nat → X) : φ (fun g => a g + b g) = φ a + φ b := by
  have := h.lin a b 1; simpa only [Mod.one_smul] using this
theorem _root_.Frm.Lin.smul (r : K) (b : Nat → X) : φ (fun g => Mod.smul r (b g)) = Mod.smul r (φ b) := by
  have := h.lin (fun _ => 0) b r; simpa only [h.zero, Mod.zero_add (K := K)] using this
theorem _root_.Frm.Lin.msum (l : List ι) (c : ι → K) (y : ι → Nat → X) :
    φ (fun g => msum K l fun j => Mod.smul (c j) (y j g)) = msum K l fun j => Mod.smul (c j) (φ (y j)) := by
  induction l with
  | nil => exact h.zero
  | cons j l ih => simp only [msum_cons]; rw [h.add, h.smul, ih]
end lin

end Frm.Lss
