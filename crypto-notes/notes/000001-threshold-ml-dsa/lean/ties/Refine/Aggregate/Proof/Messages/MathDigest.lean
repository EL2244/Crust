import Refine.Aggregate.Proof.Rounds.MathLane
namespace Refine.Aggregate.Math.Sponge
open Refine.Aggregate.Math.Keccak

def ivM (salt : List Lane) : State := Vector.ofFn fun l =>
  if 17 ≤ l.val ∧ l.val < 23 then salt.getD (l.val - 17) 0
  else if l.val = 23 then .ofNat 64 (1 + 0x29 * 2 ^ 16)
  else if l.val = 24 then salt.getD 6 0 else 0
def msgM (code : List Lane) : List Lane := .ofNat 64 code.length :: code
def blockM (code : List Lane) (t i : ℕ) : Lane := (msgM code).getD (16 * t + i) 0
def fillM (code : List Lane) (t : ℕ) (A : State) : State := Vector.ofFn fun l =>
  if l.val < 16 then blockM code t l.val else if l.val = 16 then 0 else lane A l.val
def stateM (salt code : List Lane) : ℕ → State
  | 0 => ivM salt
  | t + 1 => keccakP 12 (fillM code t (stateM salt code t))
def callsM (len : ℕ) : ℕ := len / 16 + 1
def digestM (salt code : List Lane) : List Lane := (List.range 7).map (lane (stateM salt code (callsM code.length)))

theorem lane_ivM (salt : List Lane) (l : ℕ) (h : l < 25) : lane (ivM salt) l =
    if 17 ≤ l ∧ l < 23 then salt.getD (l - 17) 0
    else if l = 23 then .ofNat 64 (1 + 0x29 * 2 ^ 16)
    else if l = 24 then salt.getD 6 0 else 0 := lane_ofFn _ l h
theorem lane_fillM (code : List Lane) (t : ℕ) (A : State) (l : ℕ) (h : l < 25) : lane (fillM code t A) l =
    if l < 16 then blockM code t l else if l = 16 then 0 else lane A l := lane_ofFn _ l h
theorem eq_fillM {code : List Lane} {t : ℕ} {A B : State} (h0 : ∀ l < 16, lane B l = blockM code t l)
    (h1 : lane B 16 = 0) (h2 : ∀ l, 16 < l → l < 25 → lane B l = lane A l) : B = fillM code t A :=
  lane_ext fun l hl => by
    rw [lane_fillM _ _ _ _ hl]
    split_ifs with a b
    · exact h0 l a
    · rw [b, h1]
    · exact h2 l (by omega) hl
theorem digestM_length (salt code : List Lane) : (digestM salt code).length = 7 := by simp [digestM]
theorem digestM_getD (salt code : List Lane) (i : ℕ) (h : i < 7) :
    (digestM salt code).getD i 0 = lane (stateM salt code (callsM code.length)) i := by
  simp [digestM, List.getD_eq_getElem?_getD, h]

def column (s : ℕ → ℕ → Lane) (k : ℕ) : State := Vector.ofFn fun w => s w.val k
theorem lane_column (s : ℕ → ℕ → Lane) (k w : ℕ) (h : w < 25) : lane (column s k) w = s w k := lane_ofFn _ w h

theorem column_step {salt code : List Lane} {s s₁ s₂ : ℕ → ℕ → Lane} {k t : ℕ}
    (h : column s k = stateM salt code t) (h0 : ∀ w < 16, s₁ w k = blockM code t w) (h1 : s₁ 16 k = 0)
    (h2 : ∀ w, 16 < w → w < 25 → s₁ w k = s w k) (hp : column s₂ k = keccakP 12 (column s₁ k)) :
    column s₂ k = stateM salt code (t + 1) := by
  rw [hp, stateM, ← h]
  refine congrArg _ (eq_fillM (fun l hl => ?_) ?_ fun l a b => ?_)
  · rw [lane_column _ _ _ (by omega), h0 l hl]
  · rw [lane_column _ _ _ (by omega), h1]
  · rw [lane_column _ _ _ b, lane_column _ _ _ b, h2 l a b]

theorem column_read {salt code : List Lane} {s : ℕ → ℕ → Lane} {k t : ℕ} (h : column s k = stateM salt code (t + 1))
    (ht : callsM code.length = t + 1) : (List.range 7).map (s · k) = digestM salt code := by
  rw [digestM, ht, ← h]
  exact List.map_congr_left fun i hi => (lane_column _ _ _ (by have := List.mem_range.1 hi; omega)).symm

end Refine.Aggregate.Math.Sponge
