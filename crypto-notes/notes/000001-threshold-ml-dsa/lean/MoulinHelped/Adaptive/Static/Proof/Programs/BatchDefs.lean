-- Counterpart under static corruption: `MoulinHelped.Proof.Programs.BatchDefs`.
import MoulinHelped.Adaptive.Static.Proof.Programs.Plan
open Moulin MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset Shared.Games Moulin.Proof
open Moulin.Engine (nth)

def progSignAt (y : Vals) (v : Dealt) (n : ℕ) : Fp := read v (signsOf y n)
def isOne (x : Fp) : Bool := decide (x = 1)
def blockOf (E : ℕ → Fp) (b : ℕ) : Block :=
  (fun g => isOne (E (247808 * b + 236544 + g)),
    fun g => (fun i => isOne (E (247808 * b + 11264 * i + g)), fun i => isOne (E (247808 * b + 11264 * (14 + i) + g))))
def bitAt (K : ℕ) (E : ℕ → Fp) (i j : ℕ) : Bool := isOne (E (61952 * K + 764 * i + j))
def numAt (K : ℕ) (E : ℕ → Fp) (i j n : ℕ) : ℕ := ∑ l ∈ range n, 2 ^ l * (bitAt K E i (j + l)).toNat
def coinOf (K : ℕ) (E : ℕ → Fp) (i : ℕ) : Coin :=
  (fun u => ⟨numAt K E i (46 * u) 46 % 2 ^ 46, Nat.mod_lt _ (by positivity)⟩, fun j => bitAt K E i (552 + j))
def gateVal (K : ℕ) (E : ℕ → Fp) (k : ℕ) : ℕ := numAt K E (k / 2) (676 + 44 * (k % 2)) 44
def tellOf (ys : List (List Fp)) (b g : ℕ) : Fp := (ys.getD 1 []).getD (11264 * b + g) 0
def goodOf (ys : List (List Fp)) (k : ℕ) : Fp := (ys.getD 6 []).getD k 0
def selOf (ys : List (List Fp)) (i : ℕ) : Option ℕ := [2 * i, 2 * i + 1].find? (goodOf ys · = 1)
def toldOf (K : ℕ) (ys : List (List Fp)) (τ : ℕ) : Prop := τ < K ∧ (selOf ys τ).isSome
def zOf (K : ℕ) (ys : List (List Fp)) (E : ℕ → Fp) : Fin 8 → Block × (Fin 4 → Coin × Fp) := fun j =>
  (blockOf E j, fun i => (coinOf K E (4 * j + i), (((selOf ys (4 * j + i)).elim 0 (gateVal K E) : ℕ) : Fp)))
def mOf (K : ℕ) (v : Dealt) (k : ℕ) : Fp := if k < 2816 then v true (5632 * K + k) else 0
def batchFirst (r : Row) (told : ℕ → Prop) (m : ℕ → Fp) (z : Fin 8 → Block × (Fin 4 → Coin × Fp)) : Output → ℕ → Fp :=
  let x (τ : ℕ) : ℕ → Fp := flat (modP (Proof.slice (z (.ofNat 8 (τ / 4))).1.nonce (.ofNat 4 τ)))
  let u (τ : ℕ) := (z (.ofNat 8 (τ / 4))).2 (.ofNat 4 τ)
  fun
  | .keyMask, k => m k
  | .nonce τ, k => if told τ then x τ k else 0
  | .cross τ, k => if told τ then below 256 (fun k => ∑ b ∈ range 11, scaleOf r b * slot (x τ) b k * slot m b (255 - k)) k else 0
  | .noise τ, k => if told τ then (match k with | 0 => ((u τ).1.gn : Fp) + (u τ).2 | j + 1 => hotOf (u τ).2 j) else 0
  | _, _ => 0
def CondB (K : ℕ) (live : ℕ → ℕ) (ys : List (List Fp)) (E : ℕ → Fp) (v : Dealt) : Prop :=
  (∀ b < K / 4, ∀ g < 11264, tellOf ys b g = (Block.nonce (blockOf E b) (.ofNat 11264 g) : Fp) -
    v true (2816 * live (4 * b + g / 2816) + g % 2816)) ∧
  ∀ k < 2 * K, goodOf ys k = if gateVal K E k < Moulin.P then 1 else 0

def SemBatch : Prop := ∀ (r : Row) (y : Vals) (K : ℕ) (live : ℕ → ℕ) (v : Dealt), 4 ≤ K → K ≤ 32 → 4 ∣ K →
  (∀ i, live i < 2 * K) → (batchProgram r (cell true) (signsOf y) K live).Sem v fun ys P out =>
    (∀ n < 62716 * K, progSignAt y v n = 1 ∨ progSignAt y v n = -1) → (∀ k < 2 * K, goodOf ys k = 0 ∨ goodOf ys k = 1) ∧ (∀ τ, (out.revealed τ).isSome ↔ toldOf K ys τ) ∧
    (P ↔ CondB K live ys (progSignAt y v) v) ∧
    (P → ∀ x k, read v (out.shared x k) = withSpare (4 + 1284 * K) (spareOf (6130 * K + 2816) (4 + 1284 * K) v)
      (batchFirst r (toldOf K ys) (mOf K v) (zOf K ys (progSignAt y v))) x k)
end MoulinHelped.Adaptive
