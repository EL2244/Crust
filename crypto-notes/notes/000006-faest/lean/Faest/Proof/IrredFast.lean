import Faest.Proof.Irred
/-! A kernel-friendly evaluation of the Ben-Or test. -/
namespace Faest

/-- Horner's rule over the bits of the last argument, which ends when they are used up. -/
noncomputable def fmulAux (a f : Nat) : Nat → Nat :=
  Nat.rec (fun _ => 0) (fun _ ih b => Nat.rec 0 (fun n _ =>
    Nat.xor (Nat.mul a (Nat.mod (Nat.succ n) 2)) (Nat.mul (ih (Nat.div (Nat.succ n) 2)) 2)) b) f

noncomputable def fmul (a b : Nat) : Nat := fmulAux a b b

noncomputable def force {α : Type} (x : Nat) (k : Nat → α) : α := Nat.rec (k 0) (fun n _ => k (Nat.succ n)) x

theorem force_eq {α : Type} (x : Nat) (k : Nat → α) : force x k = k x := by cases x <;> rfl

theorem fmulAux_eq (a f b : Nat) (h : b ≤ f) : fmulAux a f b = clmul a b := by
  induction f generalizing b with
  | zero => rw [Nat.le_zero.1 h, clmul_zero]; rfl
  | succ f ih =>
    cases b with
    | zero => rw [clmul_zero]; rfl
    | succ n =>
      show a * ((n + 1) % 2) ^^^ fmulAux a f ((n + 1) / 2) * 2 = _
      rw [ih _ (by omega), clmul_rec a (n + 1), Nat.shiftLeft_eq]
      congr 1
      split
      · next e => rw [e, Nat.mul_one]
      · next e => rw [show (n + 1) % 2 = 0 by omega, Nat.mul_zero]

theorem fmul_eq (a b : Nat) : fmul a b = clmul a b := fmulAux_eq a b b (Nat.le_refl b)

noncomputable def fred (n t r : Nat) : Nat :=
  force r fun r => force (Nat.shiftRight r n) fun h => Nat.xor (Nat.mod r (Nat.pow 2 n)) (fmul h t)

theorem fred_cong (n t r : Nat) : Cong (2 ^ n ^^^ t) (fred n t r) r := by
  refine ⟨r >>> n, ?_⟩
  rw [fred, force_eq, force_eq, fmul_eq, clmul_xor_right, clmul_two_pow]
  show (r % 2 ^ n ^^^ clmul (r >>> n) t) ^^^ r = _
  apply Nat.eq_of_testBit_eq; intro i
  simp only [Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  by_cases h : i < n
  · have : ¬ n ≤ i := by omega
    simp [h, this]
    cases r.testBit i <;> simp
  · have h' : n ≤ i := by omega
    simp [h, h', Nat.add_sub_cancel' h']
    cases r.testBit i <;> simp

noncomputable def fmm (n t a b : Nat) : Nat := fred n t (fred n t (fmul a b))

theorem fmm_cong (n t a b : Nat) : Cong (2 ^ n ^^^ t) (fmm n t a b) (clmul a b) := by
  rw [← fmul_eq]; exact (fred_cong _ _ _).trans (fred_cong _ _ _)

noncomputable def floop (n t inv : Nat) (f : Nat) : Nat → Nat → Nat :=
  Nat.rec (fun _ acc => fmm n t acc inv)
    (fun _ rec x acc => force (fmm n t x x) fun x' => force (Nat.xor x' 2) fun y =>
      force (fmm n t acc y) fun acc' => rec x' acc') f

theorem floop_cong (n t inv : Nat) (hm : 2 ^ n ^^^ t ≠ 0) (f d x acc : Nat)
    (hx : Cong (2 ^ n ^^^ t) x (benOr (2 ^ n ^^^ t) d).1)
    (ha : Cong (2 ^ n ^^^ t) acc (benOr (2 ^ n ^^^ t) d).2) :
    Cong (2 ^ n ^^^ t) (floop n t inv f x acc) (clmul (benOr (2 ^ n ^^^ t) (d + f)).2 inv) := by
  induction f generalizing d x acc with
  | zero => exact (fmm_cong _ _ _ _).trans (ha.mul_right _)
  | succ f ih =>
    have e : floop n t inv (f + 1) x acc =
        floop n t inv f (fmm n t x x) (fmm n t acc (fmm n t x x ^^^ 2)) := by
      show (force (fmm n t x x) fun x' => force (Nat.xor x' 2) fun y =>
        force (fmm n t acc y) fun acc' => floop n t inv f x' acc') = _
      rw [force_eq, force_eq, force_eq]; rfl
    rw [e, show d + (f + 1) = d + 1 + f by omega]
    have h1 : Cong (2 ^ n ^^^ t) (fmm n t x x) (benOr (2 ^ n ^^^ t) (d + 1)).1 :=
      (fmm_cong _ _ _ _).trans ((hx.mul hx).trans (Cong.pmod hm _).symm)
    exact ih (d + 1) _ _ h1
      ((fmm_cong _ _ _ _).trans ((ha.mul (h1.xor (Cong.refl _ 2))).trans (Cong.pmod hm _).symm))

theorem isField_of_floop {n : Nat} (t inv : Nat) (hn : 0 < n) (ht : modulus n = 2 ^ n ^^^ t)
    (h : floop n t inv (n / 2) 2 1 = 1) : GF.IsField n := by
  have hm := modulus_ne_zero n
  refine isField_of_benOr hn inv (pmod_unique hm ?_ ?_)
  · have := floop_cong n t inv (ht ▸ hm) (n / 2) 0 2 1 (Cong.refl _ _) (Cong.refl _ _)
    rw [h, Nat.zero_add, ← ht] at this; exact this.symm
  · rw [log2_modulus]; exact Nat.one_lt_two_pow (by omega)

end Faest
