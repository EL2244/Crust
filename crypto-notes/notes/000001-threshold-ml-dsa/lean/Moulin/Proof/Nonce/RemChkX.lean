import Moulin.Proof.Nonce.RemData
import Moulin.Proof.Nonce.Spec

namespace Moulin.Proof.Nonce.Hrem
open Moulin.Proof.Renyi
set_option maxRecDepth 100000

def extOK (i : ℕ) : Bool :=
  decide (0 < zE i) && decide (zE i ≤ 1 / 2) &&
    decide (((List.range 39).map (fun j => ubq (j + 2) * zE i ^ (2 * (j + 2)))).sum +
      (2 * zE i) ^ 81 * Xq 0 ≤ XE i)

theorem ext_small : (List.range 8).all extOK = true := by decide +kernel

theorem ext_large : (List.range 14).all (fun i => decide (zE (i + 8) = zq.getD i 0) &&
    decide (XE (i + 8) = Xq i)) = true := by decide +kernel

theorem ext_len : ext.length = 22 := by decide

theorem hx_lt : (Hn : ℚ) * Xq 13 < 82 := by decide +kernel

theorem zq13 : zq.getD 13 0 = 1 := by decide +kernel

def bigQ : ℚ := ((Hn : ℚ) * Xq 13) ^ 81 / (Nat.factorial 81 : ℚ) / (1 - (Hn : ℚ) * Xq 13 / 82)

def firstQ : ℚ := ((List.range 80).map (fun i => Wq (i + 1))).sum *
  ((List.range 80).map (fun i => Sq (i + 1) / Wq (i + 1))).sum

theorem close_ok : (1 + 1 / 2 ^ 8) * firstQ + (1 + 2 ^ 8) * bigQ ≤ 1 / 2 ^ 236 := by decide +kernel

theorem W_pos : (List.range 80).all (fun i => decide (0 < Wq (i + 1))) = true := by decide +kernel

end Moulin.Proof.Nonce.Hrem
