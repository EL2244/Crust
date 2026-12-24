import Gyre.Unfiltered.Proof.Plan
open Common Common.Coin

noncomputable section
namespace Gyre.Unfiltered.Prepare
open Classical Finset

variable {S : Type} [AddCommGroup S] [Module Fq S] [One S]

def num (bit : ℕ → S) (i len : ℕ) : S := ∑ j ∈ range len, 2 ^ j • bit (i + j)
def ones (bit : ℕ → S) (i len : ℕ) : S := ∑ j ∈ range len, bit (i + j)
def factor (bit : ℕ → S) (i : Fin 5660) : S := ones bit (23 * (i / 2) + 13) 10 +
  if i.val % 2 = 0 then const 296 else const 941781 + (const 13 - ones bit (23 * (i / 2)) 13)

def tail (xi lam : Vec 5 S) (x u r4 r23 : Vec 6 S) (ub b : ℕ → Vec 6 S) : Circ S (Option (Ready S)) := do
  let p0 ← differ (ub 0) (b 0); let p1 ← differ (ub 1) (b 1); let p2 ← differ (ub 2) (b 2); let p3 ← differ (ub 3) (b 3)
  let hi ← product (b 22) (b 21); let mid ← product (b 20) (b 19)
  let d ← reveal (x - r23)
  let inner ← product (two (fun c h => h = th (d c) / 2 % 4) (b 20) (b 19) mid)
    fun c => if th (d c) % 2 = 0 then 1 else b 18 c
  let outer ← product (two (fun c h => h = th (d c) / 8) (b 22) (b 21) hi)
    (two (fun c h => th (d c) / 2 % 4 < h) (b 20) (b 19) mid + inner)
  let wrap := two (fun c h => th (d c) / 8 < h) (b 22) (b 21) hi + outer
  let b1 ← borrow p1 (ub 1) (b 1) (← borrow p0 (ub 0) (b 0) (1 - wrap))
  let b3 ← borrow p3 (ub 3) (b 3) (← borrow p2 (ub 2) (b 2) b1)
  pure (some ⟨xi, lam, x, u - r4 + wrap + 16 • b3, d⟩)

def keep (A : Mat) (bit : ℕ → S) (slot : ℕ → ℕ) : Circ S (Option (Ready S)) :=
  let y : Vec 5 S := fun c => num bit (23 * slot c + 3) 20 - const 523776
  let lam : Vec 5 S := fun c => num bit (65090 + 5 * c) 5 - const 16
  let lam' : Vec 6 S := fun c => num bit (71490 + 7 * c) 7 - const 64
  let u : Vec 6 S := fun c => num bit (82242 + 4 * c) 4
  tail (fun c => num bit (23 * slot c) 23) lam (16 • (A.app (y - lam) + lam' + const 253696) + u) u
    (fun c => num bit (23 * slot (1280 + c)) 4) (fun c => num bit (23 * slot (1280 + c)) 23)
    (fun i c => bit (82242 + 4 * c + i)) fun i c => bit (23 * slot (1280 + c) + i)

def slots (A : Mat) (bit : ℕ → S) : Circ S (Option (Ready S)) :=
  fresh 2830 >>= fun a => product (n := 5660) (fun i => nth a (i / 2)) (factor bit) >>= fun f =>
    multiply (n := 2830) (fun s => nth f (2 * s)) (fun s => nth f (2 * s + 1)) 0 >>= fun test =>
      (passing 2816 fun s => ¬ IsSquare (test s)).elim (pure none) (keep A bit)

theorem prepare_eq (A : Mat) : prepare (S := S) A = fresh 88389 >>= fun a => multiply a a 0 >>= fun square =>
    (passing 88386 (square · ≠ 0)).elim (pure none) fun place =>
      slots A fun i => (2 : Fq)⁻¹ • (1 + (root (nth square (place i)))⁻¹ • nth a (place i)) := by
  unfold prepare
  refine bind_congr fun a => bind_congr fun square => ?_
  generalize passing 88386 (square · ≠ 0) = o
  cases o with
  | none => rfl
  | some place =>
    show _ = slots A _
    unfold slots
    refine bind_congr fun a' => bind_congr fun f => bind_congr fun test => ?_
    generalize passing 2816 (fun s => ¬ IsSquare (test s)) = o
    cases o <;> rfl

def carried (u r4 d : Vec 6 Fq) (ub b : ℕ → Vec 6 Fq) : Vec 6 Fq :=
  let p (i : ℕ) := ub i + b i - 2 • (ub i * b i)
  let inner := two (fun c h => h = th (d c) / 2 % 4) (b 20) (b 19) (b 20 * b 19) *
    fun c => if th (d c) % 2 = 0 then 1 else b 18 c
  let outer := two (fun c h => h = th (d c) / 8) (b 22) (b 21) (b 22 * b 21) *
    (two (fun c h => th (d c) / 2 % 4 < h) (b 20) (b 19) (b 20 * b 19) + inner)
  let wrap := two (fun c h => th (d c) / 8 < h) (b 22) (b 21) (b 22 * b 21) + outer
  let B (i : ℕ) (last : Vec 6 Fq) := (2 : Fq)⁻¹ • (p i - ub i + b i) + (1 - p i) * last
  u - r4 + wrap + 16 • B 3 (B 2 (B 1 (B 0 (1 - wrap))))

theorem carried_eq (h : Carry) (d R : Vec 6 Fq) (u : Vec 6 (ZMod 16)) :
    carried (fun c => ((u c).val : Fq)) (fun c => (((R c).val % 16 : ℕ) : Fq)) d
      (fun i c => ((u c).val / 2 ^ i % 2 : ℕ)) (fun i c => ((R c).val / 2 ^ i % 2 : ℕ))
      = digits d (w1Of d (d + R) u) + 1 := h d R u

abbrev Seen := List (List Fq) × Option (Ready Fq)
def cons {α : Type} (v : List Fq) (p : Coin.P (List (List Fq) × α)) : Coin.P (List (List Fq) × α) :=
  (fun r => (v :: r.1, r.2)) <$> p
def noise (N : Coin.P (List (List Fq))) : Coin.P (List (List Fq)) :=
  Coin.unif (Vec 6 Fq) >>= fun g => (List.ofFn g :: ·) <$> N
def tailNoise (d : Vec 6 Fq) : Coin.P (List (List Fq)) :=
  noise <| noise <| noise <| noise <| noise <| noise <| (List.ofFn d :: ·) <$>
    (noise <| noise <| noise <| noise <| noise <| noise <| pure [])

def last (A : Mat) (lam : Vec 5 Fq) (lam' : Vec 6 Fq) (u : Vec 6 (ZMod 16)) (xi : Vec 5 ℕ) (R : Vec 6 ℕ) : Coin.P Seen :=
  let y : Vec 5 Fq := fun c => (xi c / 8 : ℕ) - 523776
  let x : Vec 6 Fq := 16 • (A.app (y - lam) + lam' + const 253696) + fun c => ((u c).val : Fq)
  let d : Vec 6 Fq := x - fun c => (R c : Fq)
  tailNoise d >>= fun l => pure (l, some ⟨fun c => xi c, lam, x,
    carried (fun c => ((u c).val : Fq)) (fun c => ((R c % 16 : ℕ) : Fq)) d
      (fun i c => ((u c).val / 2 ^ i % 2 : ℕ)) (fun i c => (R c / 2 ^ i % 2 : ℕ)), d⟩)

abbrev Rest := Vec 5 (Fin (31 + 1)) × Vec 6 (Fin (127 + 1)) × Vec 6 (ZMod 16)
structure Fits (bit : ℕ → Fq) (β : Fin 2830 → Fin 23 → Fin 2) (ρ : Rest) : Prop where
  slot : ∀ (s : Fin 2830) (i : Fin 23), bit (23 * s + i) = (β s i).val
  lam : ∀ c : Fin (5 * 256), ∀ j < 5, bit (65090 + 5 * c + j) = ((ρ.1 c).val / 2 ^ j % 2 : ℕ)
  lam' : ∀ c : Fin (6 * 256), ∀ j < 7, bit (71490 + 7 * c + j) = ((ρ.2.1 c).val / 2 ^ j % 2 : ℕ)
  u : ∀ c : Fin (6 * 256), ∀ j < 4, bit (82242 + 4 * c + j) = ((ρ.2.2 c).val / 2 ^ j % 2 : ℕ)
def numOf (β : Fin 23 → Fin 2) : ℕ := finFunctionFinEquiv β
def after (A : Mat) (ρ : Rest) (γ : Fin 2816 → Fin 23 → Fin 2) : Coin.P Seen :=
  last A (fun c => ((-16 + (ρ.1 c).val : ℤ) : Fq)) (fun c => ((-64 + (ρ.2.1 c).val : ℤ) : Fq)) ρ.2.2
    (fun c => numOf (γ ⟨c, by omega⟩)) fun c => numOf (γ ⟨1280 + c, by omega⟩)
def tested (A : Mat) (ρ : Rest) (r : (Fin 2830 → Fq) × Option (Fin 2816 → Fin 23 → Fin 2)) : Coin.P Seen :=
  cons (List.ofFn r.1) (r.2.elim (pure ([], none)) (after A ρ))

end Gyre.Unfiltered.Prepare
