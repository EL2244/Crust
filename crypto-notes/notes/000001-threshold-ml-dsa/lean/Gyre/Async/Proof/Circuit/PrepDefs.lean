import Gyre.Async.Proof.Arith.PrepDefs
import Gyre.Async.Proof.Circuit.Plan
open Gyre.Async.Arith Common Common.Coin

noncomputable section
namespace Gyre.Async.Circuit.Prep
open Classical Finset
open Gyre.Async.Arith.Prepare (num ones factor Seen cons noise numOf)

variable {S : Type} [AddCommGroup S] [Module Fq S] [One S]

def tail (xi lam : Vec 5 S) (x u r4 r23 : Vec 6 S) (ub b : ℕ → Vec 6 S) : Circ S (Option (Ready S)) := do
  let d ← reveal (x - r23)
  pure (some ⟨xi, lam, x, ← rounding d u r4 ub b, d⟩)

def keep (A : Arith.Mat) (bit coef : ℕ → S) (slot : ℕ → ℕ) : Circ S (Option (Ready S)) :=
  let y : Vec 5 S := fun c => num bit (23 * slot c + 3) 20 - const 523776
  let lam : Vec 5 S := fun c => coef c + 9 • num bit (65090 + 6 * c) 6 - const 284
  let lam' : Vec 6 S := fun c => coef (1280 + c) + 9 • bit (72770 + c) - const 5
  let u : Vec 6 S := fun c => num bit (74306 + 4 * c) 4
  tail (fun c => num bit (23 * slot c) 23) lam (16 • (A.app (y - lam) + lam' + const 261880) + u) u
    (fun c => num bit (23 * slot (1280 + c)) 4) (fun c => num bit (23 * slot (1280 + c)) 23)
    (fun i c => bit (74306 + 4 * c + i)) fun i c => bit (23 * slot (1280 + c) + i)

def tests (A : Arith.Mat) (bit coef : ℕ → S) (f : Fin 5660 → S) : Circ S (Option (Ready S)) :=
  multiply (n := 2830) (fun s => nth f (2 * s)) (fun s => nth f (2 * s + 1)) 0 >>= fun test =>
    (passing 2816 fun s => ¬ IsSquare (test s)).elim (pure none) (keep A bit coef)
def tritAt (t t2 : Fin 5635 → S) (cube : Fin 5635 → Fq) (j : ℕ) : S :=
  (1898495 : Fq)⁻¹ • ((nth cube j ^ 1862315)⁻¹ • nth t j - (nth cube j ^ 1862315)⁻¹ ^ 2 • nth t2 j)
def slots (A : Arith.Mat) (t t2 : Fin 5635 → S) (bit : ℕ → S) : Circ S (Option (Ready S)) :=
  fresh 2830 >>= fun g => fresh 5660 >>= fun l' =>
    multiply (Fin.append (fun i : Fin 5660 => nth g (i / 2)) t) (Fin.append (factor bit) t2) (Fin.append l' 0) >>= fun two =>
      (passing 5632 fun i : Fin 5635 => two (.natAdd _ i) ≠ 0).elim (pure none) fun third =>
        tests A bit (fun c => 3 • tritAt t t2 (fun i => two (.natAdd _ i)) (third (2 * c)) +
          tritAt t t2 (fun i => two (.natAdd _ i)) (third (2 * c + 1))) fun i => two (.castAdd _ i) • (1 : S) + l' i

theorem prepare_eq (A : Arith.Mat) : prepare (S := S) A = fresh 80453 >>= fun a => fresh 5635 >>= fun t => fresh 5635 >>= fun l =>
    multiply (Fin.append a t) (Fin.append a t) (Fin.append 0 l) >>= fun one =>
      (passing 80450 fun i : Fin 80453 => one (.castAdd _ i) ≠ 0).elim (pure none) fun place =>
        slots A t (fun i => one (.natAdd _ i) • (1 : S) + l i) fun i =>
          (2 : Fq)⁻¹ • (1 + (root (nth (fun i : Fin 80453 => one (.castAdd _ i)) (place i)))⁻¹ • nth a (place i)) := by
  unfold prepare slots tests
  generalize @passing = pass
  revert pass
  as_aux_lemma =>
    refine fun pass => bind_congr fun a => bind_congr fun t => bind_congr fun l => bind_congr fun one => ?_
    dsimp only
    rcases pass 80450 fun i : Fin 80453 => one (.castAdd _ i) ≠ 0 with _ | place
    · rfl
    refine bind_congr fun g => bind_congr fun l' => bind_congr fun two => ?_
    rcases pass 5632 fun i : Fin 5635 => two (.natAdd _ i) ≠ 0 with _ | third
    · rfl
    refine bind_congr fun test => ?_
    cases pass 2816 fun s => ¬ IsSquare (test s) <;> rfl

def paired (b : ℕ → Vec 6 Fq) : ℕ → ℕ → Vec 6 Fq
  | 0 => 0
  | j + 1 => Function.update (paired b j) j (b (2 * j + 10) * b (2 * j + 9))

theorem paired_apply (b : ℕ → Vec 6 Fq) {n j : ℕ} (h : j < n) : paired b n j = b (2 * j + 10) * b (2 * j + 9) := by
  induction n with
  | zero => omega
  | succ n ih =>
    unfold paired
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
    · rw [Function.update_of_ne (by omega), ih h]
    · rw [Function.update_self]

def tailNoise (d : Vec 6 Fq) : Coin.P (List (List Fq)) := (List.ofFn d :: ·) <$> noise^[24] (pure [])

def last (A : Arith.Mat) (lam : Vec 5 Fq) (lam' : Vec 6 Fq) (u : Vec 6 (ZMod 16)) (xi : Vec 5 ℕ) (R : Vec 6 ℕ) : Coin.P Seen :=
  let y : Vec 5 Fq := fun c => (xi c / 8 : ℕ) - 523776
  let x : Vec 6 Fq := 16 • (A.app (y - lam) + lam' + const 261880) + fun c => ((u c).val : Fq)
  let d : Vec 6 Fq := x - fun c => (R c : Fq)
  tailNoise d >>= fun l => pure (l, some ⟨fun c => xi c, lam, x,
    rounded d (fun c => ((u c).val : Fq)) (fun c => ((R c % 16 : ℕ) : Fq))
      (fun i c => ((u c).val / 2 ^ i % 2 : ℕ)) (fun i c => (R c / 2 ^ i % 2 : ℕ)), d⟩)

abbrev Rest := Vec 5 (Fin (63 + 1)) × Vec 6 (Fin (1 + 1)) × Vec 6 (ZMod 16)
abbrev Nines := Vec 5 (Fin (8 + 1)) × Vec 6 (Fin (8 + 1))
structure Fits (bit : ℕ → Fq) (β : Fin 2830 → Fin 23 → Fin 2) (ρ : Rest) : Prop where
  slot : ∀ (s : Fin 2830) (i : Fin 23), bit (23 * s + i) = (β s i).val
  lam : ∀ c : Fin (5 * 256), ∀ j < 6, bit (65090 + 6 * c + j) = ((ρ.1 c).val / 2 ^ j % 2 : ℕ)
  lam' : ∀ c : Fin (6 * 256), bit (72770 + c) = ((ρ.2.1 c).val : ℕ)
  u : ∀ c : Fin (6 * 256), ∀ j < 4, bit (74306 + 4 * c + j) = ((ρ.2.2 c).val / 2 ^ j % 2 : ℕ)
structure Digits (coef : ℕ → Fq) (δ : Nines) : Prop where
  lam : ∀ c : Fin (5 * 256), coef c = ((-4 + (δ.1 c).val : ℤ) : Fq)
  lam' : ∀ c : Fin (6 * 256), coef (1280 + c) = ((-4 + (δ.2 c).val : ℤ) : Fq)
def after (A : Arith.Mat) (ρ : Rest) (δ : Nines) (γ : Fin 2816 → Fin 23 → Fin 2) : Coin.P Seen :=
  last A (fun c => ((-288 + ((δ.1 c).val + 9 * (ρ.1 c).val : ℕ) : ℤ) : Fq))
    (fun c => ((-9 + ((δ.2 c).val + 9 * (ρ.2.1 c).val : ℕ) : ℤ) : Fq)) ρ.2.2
    (fun c => numOf (γ ⟨c, by omega⟩)) fun c => numOf (γ ⟨1280 + c, by omega⟩)
def tested (A : Arith.Mat) (ρ : Rest) (δ : Nines) (r : (Fin 2830 → Fq) × Option (Fin 2816 → Fin 23 → Fin 2)) : Coin.P Seen :=
  Prepare.cons (List.ofFn r.1) (r.2.elim (pure ([], none)) (after A ρ δ))

end Gyre.Async.Circuit.Prep
