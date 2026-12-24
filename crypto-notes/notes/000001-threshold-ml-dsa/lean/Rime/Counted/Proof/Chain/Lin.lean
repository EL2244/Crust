import Rime.Counted.Proof.Chain.Close
import Rime.Counted.Proof.Chain.Lat
import Rime.Counted.Proof.Chain.Piece
open Cost
noncomputable section
set_option synthInstance.maxSize 2000
set_option linter.unusedVariables false
set_option exponentiation.threshold 1100
set_option maxRecDepth 8000
namespace Rime.Counted
open Common Cost.Val Rime.Keygen
open Rime
open Common (Bytes Mat Vec Fq Out Pair Prog unif call sample)
open Rime.Model (Keys)
open Rime.Shake (Hash Ans Signs marker relabel forger lift moveString)
open Cost.Data (code)
open Cost.Chain (onto)
open Rime.Counted.Library.Programs (split asking atop nothing port tuple Routes Resends Tagged port_tagged below pieces)
open scoped ENNReal
open Finset (range)
variable (x : Caps) (y : Prices)

def atom : ℕ → ℕ
  | 0 => 1 | 1 => y.γ | 2 => y.κ₀ | 3 => y.κ₁ | 4 => y.κ₂ | 5 => y.μ | 6 => y.ψ | 7 => y.g | 8 => y.ζ | 9 => y.bit | 10 => x.B
  | 11 => x.B * y.bit | 12 => x.B * x.B | 13 => x.b | 14 => x.b * y.g | 15 => x.b * x.lam * y.bit | _ => 0
abbrev Lin := ℕ → ℕ
namespace Lin
@[irreducible] def «at» (l : Lin) : ℕ := ∑ i ∈ range 16, l i * atom x y i
def one (j n : ℕ) : Lin := fun i => if i = j then n else 0
def plus (l l' : Lin) : Lin := fun i => l i + l' i
def scale (n : ℕ) (l : Lin) : Lin := fun i => n * l i
def sup (l l' : Lin) : Lin := fun i => max (l i) (l' i)
def add (l : Lin) (n : ℕ) : Lin := l.plus (one 0 n)
def fold (l : Lin) : Lin := fun i => if i = 0 then l 0 + l 9 else if i = 7 then l 7 + (l 9 + 1087) / 1088 else if i = 9 then 0 else l i
variable {x y} {l l' : Lin} {j n : ℕ}
theorem at_one (h : j < 16) : (one j n).at x y = n * atom x y j := by simp [«at», one, h]
theorem at_plus : (l.plus l').at x y = l.at x y + l'.at x y := by simp only [«at», plus, add_mul, Finset.sum_add_distrib]
theorem at_scale : (scale n l).at x y = n * l.at x y := by simp only [«at», scale, Finset.mul_sum, mul_assoc]
theorem at_add : (l.add n).at x y = l.at x y + n := by rw [add, at_plus, at_one (by omega)]; simp [atom]
theorem at_zero : (one 0 0).at x y = 0 := by rw [at_one (by omega), zero_mul]
theorem at_le (h : ∀ i < 16, l i ≤ l' i) : l.at x y ≤ l'.at x y := by
  unfold «at»
  exact Finset.sum_le_sum fun i m => Nat.mul_le_mul_right _ (h i (Finset.mem_range.1 m))
theorem left_le : l.at x y ≤ (l.sup l').at x y := at_le fun _ _ => le_max_left ..
theorem right_le : l'.at x y ≤ (l.sup l').at x y := at_le fun _ _ => le_max_right ..
theorem bit_le (y : Prices) (n : ℕ) : n * y.bit ≤ n + (n + 1087) / 1088 * y.g := by
  have a : n * (y.g / 1088) ≤ (n + 1087) / 1088 * 1088 * (y.g / 1088) := Nat.mul_le_mul_right _ (by omega)
  have b := Nat.mul_le_mul_left ((n + 1087) / 1088) (Nat.mul_div_le y.g 1088)
  rw [Prices.bit, Nat.mul_add, Nat.mul_assoc] at *; omega
theorem le_fold : l.at x y ≤ l.fold.at x y := by
  have := bit_le y (l 9)
  simp only [«at», fold, Finset.sum_range_succ, Finset.sum_range_zero, atom]
  norm_num [add_mul]; omega
end Lin
open Rime.Counted.Lin

structure Lins where (call big cell op req : Lin := one 0 0) (b₀ b₁ : ℕ := 0)
def wide : ℕ := spare + 2 ^ 14
def Lins.at (l : Lins) : Fees :=
  afford y (x.B + wide) (l.call.at x y) (l.big.at x y) (l.cell.at x y) (l.b₀ + l.b₁ * y.bit) (l.op.at x y) (l.req.at x y)
def βL : Lin := (one 10 1).add wide
def Price.on (p : Price) (l : Lins) : Lin := ((((((((((Lin.scale p.β βL).add p.a).plus (Lin.scale p.ψ ((one 6 1).add 814))).plus
  (Lin.scale p.μ ((one 5 1).add 37894))).plus (Lin.scale p.γ ((one 1 1).add 2))).plus (Lin.scale p.call l.call)).plus (Lin.scale p.big l.big)).plus
  (Lin.scale p.cell l.cell)).plus (Lin.scale p.bit ((one 9 l.b₁).add l.b₀))).plus
  (Lin.scale p.long ((Lin.scale l.b₀ βL).plus (Lin.scale l.b₁ ((one 11 1).plus (one 9 wide)))))).plus ((Lin.scale p.op l.op).plus (Lin.scale p.req l.req))
def Rates.on (r : Rates) (l : Lins) : Lins :=
  ⟨r.call.on l, r.big.on l, l.cell, r.op.on l, r.req.on l, r.bit₀ + r.bit₁ * l.b₀, r.bit₁ * l.b₁⟩
def wayL (r : Rates) (c : Price) (l : Lins) : Lins := { r.on l with cell := c.on l, op := one 0 0, req := one 0 0 }
def Lins.up (n : ℕ) (l : Lins) : Lins := { l with call := l.call.add n, big := l.big.add n, op := l.op.add n, req := l.req.add n }
def Lins.sup (l l' : Lins) : Lins := ⟨l.call.sup l'.call, l.big.sup l'.big, l.cell.sup l'.cell, l.op.sup l'.op, l.req.sup l'.req,
  max l.b₀ l'.b₀, max l.b₁ l'.b₁⟩
def Lins.again (a b : ℕ) (l : Lins) : Lins :=
  { l with call := l.call.add 100, big := l.big.add 100, op := (l.op.plus βL).add a, req := (l.req.plus βL).add b, b₀ := l.b₀ + 1 }
variable {x y} {l l' : Lins}
theorem at_β : βL.at x y = x.B + wide := by rw [βL, at_add, at_one (by omega), one_mul]; rfl
theorem Price.on_at (p : Price) (l : Lins) : (p.on l).at x y = p.at (l.at x y) := by
  simp (disch := omega) only [Price.on, at_plus, at_scale, at_add, at_β, at_one, Price.at, Lins.at, afford, atom]; ring
theorem Rates.on_at (r : Rates) (l : Lins) : (r.on l).at x y = r.at (l.at x y) := by
  simp only [Rates.on, Rates.at, Lins.at, afford, Price.on_at, Fees.mk.injEq, true_and, and_true]
  constructor <;> ring
theorem wayL_at (r : Rates) (c : Price) (l : Lins) : (wayL r c l).at x y = way r c (l.at x y) := by
  rw [way, ← Rates.on_at, ← Price.on_at]
  simp only [wayL, Lins.at, afford, at_zero]
theorem Lins.up_at (n : ℕ) (l : Lins) : (l.up n).at x y = lifted n (l.at x y) := by simp only [Lins.up, Lins.at, afford, lifted, at_add]
theorem Lins.left (l l' : Lins) : Raised 0 (l.at x y) ((l.sup l').at x y) :=
  ⟨rfl, left_le, left_le, left_le, Nat.add_le_add (le_max_left ..) (Nat.mul_le_mul_right _ (le_max_left ..)), left_le, left_le⟩
theorem Lins.right (l l' : Lins) : Raised 0 (l'.at x y) ((l.sup l').at x y) :=
  ⟨rfl, right_le, right_le, right_le, Nat.add_le_add (le_max_right ..) (Nat.mul_le_mul_right _ (le_max_right ..)), right_le, right_le⟩
theorem Lins.resent {a b : ℕ} (ha : 100 ≤ a) (hb : 91 ≤ b) (l l' : Lins) :
    Resent (x.B + wide + a) (x.B + wide + b) (l.at x y) ((l'.sup (l.again a b)).at x y) := by
  have h := l'.right (x := x) (y := y) (l.again a b)
  obtain ⟨-, h1, h2, h3, h4, h5, h6⟩ := h
  have : 2 ^ 14 ≤ wide := Nat.le_add_left ..
  simp only [Lins.again, Lins.at, afford, at_add, at_plus, at_β] at *
  refine ⟨⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> dsimp only <;> omega
theorem Lins.lends {D : Val → PMF ℤ} (H : Hyps x D) (i : ℕ) (l : Lins) : Lends (library x D y i) x (l.at x y) :=
  lends_of H (afford_ok y (by have := H.caps; unfold wide spare; omega) ..) i
theorem Lins.gauss {D : Val → PMF ℤ} (H : Hyps x D) (i : ℕ) (l : Lins) : Gauss (library x D y i) x x.ε (l.at x y) :=
  gauss_of H (afford_ok y (by have := H.caps; unfold wide spare; omega) ..) i le_rfl
def tollL (p : ℕ) : Lins := { call := one 7 8, big := one 7 p, cell := one 7 1, req := one 8 1, b₁ := 1 }
theorem tollL_tolls {D : Val → PMF ℤ} {i p : ℕ} (hp : perms x 1 .all ≤ p) : Tolls (library x D y i) ((tollL p).at x y) := by
  refine tolls_env hp ?_ ?_ ?_ ?_ <;> simp (disch := omega) only [tollL, Lins.at, afford, at_one, atom] <;> omega
theorem tollL_req (p : ℕ) : ((tollL p).at x y).req = y.ζ := by simp (disch := omega) only [tollL, Lins.at, afford, at_one, atom, one_mul]

def Lins.Plain (l : Lins) : Prop := ∀ i < 16, i ≠ 0 ∧ i ≠ 7 → l.call.fold i = 0
instance : Decidable l.Plain := by unfold Lins.Plain; infer_instance
def Uses.on (n : Uses) (l : Lins) : Lin := (((one 2 n.key).plus (one 3 n.sign)).plus (one 4 n.verify)).plus
  (Lin.scale n.calls (((one 13 (l.call.fold 0)).plus (one 14 (l.call.fold 7))).plus (one 15 (l.b₀ + l.b₁))))
theorem Uses.le_on (n : Uses) (h : l.Plain) : n.at x (dues y) (l.at x y) ≤ (n.on l).at x y := by
  have a : l.call.at x y ≤ l.call.fold 0 + l.call.fold 7 * y.g := le_fold.trans (by
    simp (disch := omega) only [Lin.at, Finset.sum_range_succ, Finset.sum_range_zero, h _, atom]; omega)
  have b : l.b₀ + l.b₁ * y.bit ≤ (l.b₀ + l.b₁) * y.bit := by
    have := Nat.mul_le_mul_left l.b₀ (show 1 ≤ y.bit from Nat.le_add_left ..); rw [add_mul]; omega
  have c := Nat.mul_le_mul_left n.calls (Nat.mul_le_mul_left x.b (Nat.add_le_add a (Nat.mul_le_mul_right x.lam b)))
  simp (disch := omega) only [Uses.on, Uses.at, dues, hashFee, Lins.at, afford, at_plus, at_scale, at_one, atom]
  exact Nat.add_le_add_left (c.trans_eq (by ring)) _
def squareL (q : ℕ) : Lin := Lin.scale ((q + 63) / 64) (((one 12 1).plus (one 10 (2 * wide))).add (wide * wide))
theorem le_square (q : ℕ) : q * ((x.B + wide) / 8) ^ 2 ≤ (squareL q).at x y := by
  have a := Nat.pow_le_pow_left (Nat.mul_div_le (x.B + wide) 8) 2
  have b := Nat.mul_le_mul_right (((x.B + wide) / 8) ^ 2) (show q ≤ (q + 63) / 64 * 64 by omega)
  simp (disch := omega) only [squareL, at_plus, at_scale, at_add, at_one, atom]
  refine b.trans ((Nat.mul_assoc ..).trans_le (Nat.mul_le_mul_left _ (le_trans (le_of_eq (by ring)) (a.trans_eq (by ring)))))
def markL' (n : Uses) (q : ℕ) (l : Lins) : Lin := (n.on l).plus (squareL q)
theorem marking_le (n : Uses) (q : ℕ) (h : l.Plain) : n.at x (dues y) (l.at x y) + q * ((l.at x y).β / 8) ^ 2 ≤ (markL' n q l).at x y := by
  rw [markL', at_plus]; exact Nat.add_le_add (n.le_on h) (le_square q)

def serving (x : Caps) (k w : ℕ) : ℕ := k * (x.b * (x.lam + w))
def serveL (k w : ℕ) : Lin := (one 15 k).plus (one 13 (k * w))
theorem le_serve (k w : ℕ) : serving x k w ≤ (serveL k w).at x y := by
  have := Nat.mul_le_mul_left (k * (x.b * x.lam)) (show 1 ≤ y.bit from Nat.le_add_left ..)
  simp (disch := omega) only [serving, serveL, at_plus, at_one, atom]
  exact le_trans (le_of_eq (by ring)) ((Nat.add_le_add_right this (k * w * x.b)).trans_eq (by ring))
def Price.Below (p' p : Price) (k : ℕ) : Prop := ∀ φ, p'.at φ ≤ p.at φ + k

def Covers (c : ℕ → ℕ) (f e a : Lin) : Prop := ∀ i < 16, (f.fold i ≤ if i = 9 then 0 else c (20 + i)) ∧
  e.fold i ≤ (if i < 9 then c (8 + i) else 0) + 2 * (if i = 9 then 0 else c (20 + i)) ∧ a.fold i ≤ if i < 9 then c (36 + i) else 0
instance {c f e a} : Decidable (Covers c f e a) := by unfold Covers; infer_instance
theorem Covers.own {c : ℕ → ℕ} {f e a : Lin} (h : Covers c f e a) : x.N * f.at x y + e.at x y + attempts x * a.at x y ≤ ownSteps x y c := by
  let m : Lin := fun i => if i = 9 then 0 else c (20 + i)
  let o : Lin := fun i => if i < 9 then c (8 + i) else 0
  let t : Lin := fun i => if i < 9 then c (36 + i) else 0
  have e₀ : ownSteps x y c = o.at x y + (x.N + 2) * m.at x y + attempts x * t.at x y := by
    simp only [Lin.at, Finset.sum_range_succ, Finset.sum_range_zero]
    simp only [ownSteps, priced, attempts, atom, m, o, t, Prices.bit]
    norm_num; ring
  have h1 := Nat.mul_le_mul_left x.N (le_fold.trans (at_le (x := x) (y := y) (l' := m) fun i l => (h i l).1))
  have h2 := le_fold.trans (at_le (x := x) (y := y) (l' := o.plus (Lin.scale 2 m)) fun i l => (h i l).2.1)
  have h3 := Nat.mul_le_mul_left (attempts x) (le_fold.trans (at_le (x := x) (y := y) (l' := t) fun i l => (h i l).2.2))
  rw [at_plus, at_scale] at h2
  rw [e₀, add_mul]; omega
theorem Lins.β_at (l : Lins) : (l.at x y).β = x.B + wide := rfl
attribute [irreducible] Lin.one Lin.plus Lin.scale Lin.sup Lin.add Lin.fold βL Price.on Uses.on squareL markL' serveL
end Rime.Counted
