import Aggregate.Circuit.Proof.Gates.Linear
import Aggregate.Circuit.Proof.Shake.Lane
import Aggregate.Circuit.Statement.Sponge
open Aggregate.Circuit.Rounds.Zerocheck

open Aggregate.Circuit.Compact

namespace Aggregate.Circuit.Rounds.Circ

theorem pushW_masked (a b c : WordExpr) (m : W) : (pushW a b c m).Masked := by
  intro z i hi
  simp only [pushW] at hi
  simp [pushW, eval_mask, BitVec.getLsbD_and, hi]

theorem pushW_ok (a b c : WordExpr) (m : W) (z : ℕ → W) :
    (pushW a b c m).Ok z ↔ (a.eval z &&& b.eval z) &&& m = c.eval z &&& m := by
  simp only [AndW.Ok, pushW, eval_mask]
  constructor <;> intro h <;> rw [← h] <;> ac_rfl

theorem ones_eq : ones = 0xffffffffffffffff#64 := by decide

theorem r1 : ((1 : ℤ) % 64).toNat = 1 := by decide
theorem r2 : ((2 : ℤ) % 64).toNat = 2 := by decide
theorem rm1 : ((-1 : ℤ) % 64).toNat = 63 := by decide
theorem rm2 : ((-2 : ℤ) % 64).toNat = 62 := by decide
theorem rm3 : ((-3 : ℤ) % 64).toNat = 61 := by decide

theorem foldl_take_succ {α β : Type} (f : β → α → β) (a : β) (l : List α) (k : ℕ) (hk : k < l.length) :
    (l.take (k + 1)).foldl f a = f ((l.take k).foldl f a) l[k] := by
  rw [List.take_add_one, List.foldl_append, List.getElem?_eq_getElem hk]
  rfl

theorem unit_prefix (u : Call) (tl : ℕ) (z : ℕ → W) (h : u.Ok tl z) :
    ∀ k, 1 ≤ k → k ≤ u.rc.length → state tl z (u.t0 + k - 1) = (u.rc.take k).foldl rnd (u.inp z)
  | 0, h0, _ => absurd h0 (by omega)
  | 1, _, hl => by
      have := h 0 (by omega)
      simp only [Call.prev, ↓reduceIte, add_zero] at this
      rw [show u.t0 + 1 - 1 = u.t0 by omega, this, show (1 : ℕ) = 0 + 1 from rfl, List.take_add_one,
        List.take_zero, List.nil_append, List.getElem?_eq_getElem (by omega : 0 < u.rc.length)]
      rfl
  | k + 2, _, hl => by
      have ih := unit_prefix u tl z h (k + 1) (by omega) (by omega)
      have := h (k + 1) (by omega)
      simp only [Call.prev, if_neg (show k + 1 ≠ 0 by omega)] at this
      rw [show u.t0 + (k + 2) - 1 = u.t0 + (k + 1) by omega, this, ih]
      show _ = List.foldl rnd (u.inp z) (List.take ((k + 1) + 1) u.rc)
      rw [foldl_take_succ rnd (u.inp z) u.rc (k + 1) (by omega)]

theorem unit_out (u : Call) (tl : ℕ) (z : ℕ → W) (hrc : u.rc = RC) (h : u.Ok tl z) :
    state tl z (u.t0 + 23) = keccakF (u.inp z) := by
  have := unit_prefix u tl z h 24 (by omega) (by rw [hrc]; rfl)
  rw [show u.t0 + 24 - 1 = u.t0 + 23 by omega] at this
  rw [this, hrc]
  rfl

def blocksOf (z : ℕ → W) (lanes : List WordExpr) (nb : ℕ) : List (Fin 17 → W) :=
  (List.range nb).map fun b l => (lanes.getD (17 * b + l.val) (kc 0)).eval z

theorem spongeUnits_mem (tl u0 : ℕ) (lanes : List WordExpr) (b : ℕ) (hb : b < lanes.length / 17) :
    (⟨24 * (u0 + b), RC, fun l =>
      let prev := if 0 < b then wd (l.val * 2 ^ tl + 24 * (u0 + b) - 1) else kc 0
      if l.val < 17 then prev ^^^ lanes.getD (17 * b + l.val) (kc 0) else prev⟩ : Call) ∈
      spongeUnits tl u0 lanes := by
  simp only [spongeUnits, List.mem_map, List.mem_range]
  exact ⟨b, hb, rfl⟩

theorem sponge_prefix (tl u0 : ℕ) (lanes : List WordExpr) (z : ℕ → W)
    (h : ∀ u ∈ spongeUnits tl u0 lanes, u.Ok tl z) :
    ∀ b, b < lanes.length / 17 → state tl z (24 * (u0 + b) + 23) = Shake.absorbLanes (blocksOf z lanes (b + 1))
  | b, hb => by
      have hu := h _ (spongeUnits_mem tl u0 lanes b hb)
      rw [unit_out _ tl z rfl hu]
      unfold blocksOf Shake.absorbLanes
      rw [List.range_succ, List.map_append, List.foldl_append, List.map_singleton, List.foldl_cons,
        List.foldl_nil, Shake.absorbBlock]
      congr 1
      funext x y s
      have hprev : List.foldl Shake.absorbBlock Shake.zeroSt
          (List.map (fun b l => (lanes.getD (17 * b + l.val) (kc 0)).eval z) (List.range b)) x y s =
          BitVec.getLsbD ((if 0 < b then wd ((lane x y).val * 2 ^ tl + 24 * (u0 + b) - 1) else kc 0).eval z) s := by
        rcases Nat.eq_zero_or_pos b with rfl | hb0
        · simp [Shake.zeroSt]
        · rw [if_pos hb0, eval_wd]
          have ih := sponge_prefix tl u0 lanes z h (b - 1) (by omega)
          rw [show b - 1 + 1 = b by omega] at ih
          unfold blocksOf Shake.absorbLanes at ih
          rw [← ih]
          simp only [state, lane]
          congr 2
          omega
      simp only [Call.inp]
      by_cases hl : x.val + 5 * y.val < 17
      · rw [if_pos (show (lane x y).val < 17 from hl), dif_pos hl, eval_xor, BitVec.getLsbD_xor, hprev]
        rfl
      · rw [if_neg (show ¬ (lane x y).val < 17 from hl), dif_neg hl, Bool.xor_false, hprev]
termination_by b => b

end Aggregate.Circuit.Rounds.Circ
