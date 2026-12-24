import Refine.RangeKeys.Proof.Drawn.Steer
/-! # One run of the twins in the kernel: key, commitment, steering, challenge and the three bounds -/
namespace Refine.RangeKeys.Drawn
open Common Fips204.Twin
open Fips204 (ml65)
set_option maxRecDepth 100000

/-- A x for the vector x. -/
noncomputable def times (Z : ℕ) (A x : ℕ → ℕ) (k : (ℕ → ℕ) → Bool) : Bool :=
  tab 5 (fun s => nttN Z (x s)) fun h => tab 6 (fun r => inttN Z (dot (fun s => A (5 * r + s)) h 5)) k
noncomputable def quietT (Z : ℕ) : Bool := matrix ml65 rho fun A =>
  tab 5 (fun r => addN (off 512 10 (key2.getD r 0)) (off 512 10 (key3.getD r 0))) fun s1 => times Z A s1 fun t' =>
  tab 6 (fun r => addN (t' r) (addN (off 512 10 (key2.getD (5 + r) 0)) (off 512 10 (key3.getD (5 + r) 0)))) fun t =>
  tab 5 (fun r => off 131072 18 (nonce2.getD r 0)) fun a1 => times Z A a1 fun a' =>
  tab 6 (fun r => addN (a' r) (off 131072 18 (nonce2.getD (5 + r) 0))) fun a =>
  tab 5 (fun r => off 131072 18 (nonce3.getD r 0)) fun b1 => times Z A b1 fun b' =>
  tab 6 (fun r => addN (b' r) (off 131072 18 (nonce3.getD (5 + r) 0))) fun b =>
  tab 6 (fun r => mkq fun x => decN (val (a r) x) (val (b r) x)) fun W => tab 6 (fun r => inttN Z (A (5 * r))) fun col =>
  tab 6 (fun r => mkq (shiftN 14 (W r) (col r))) fun v => now (scoreN v) fun best =>
  allN 16 (fun κ => Nat.beq κ 14 || tab 6 (fun r => mkq (shiftN κ (W r) (col r))) fun v' => Nat.blt best (scoreN v')) &&
  forceB (rho ++ enc 6 10 fun r x => highN (val (t r) x)) fun pk => hash pk 64 fun tr => hash (tr ++ [0, 0]) 64 fun mu =>
  hash (mu ++ enc 6 4 fun r x => topN (val (v r) x)) 48 fun ct => ball ml65 Z ct fun C =>
  tab 5 (fun r => addN (addN (addN (a1 r) (b1 r)) (inttN Z (mulN C (nttN Z (s1 r)))))
    (mkq fun x => cond (Nat.beq r 0 && Nat.beq x 14) 1 0)) fun z => times Z A z fun u' =>
  tab 6 (fun r => subN (u' r) (inttN Z (mulN C (nttN Z (mkq fun x => Nat.mul (highN (val (t r) x)) 8192))))) fun u =>
  tab 6 (fun r => subN (v r) (u r)) fun e =>
  (all2 6 fun r x => near 261888 (val (e r) x)) && (all2 5 fun r x => near 524092 (val (z r) x)) &&
    Nat.ble (sum2 6 fun r x => cond (Nat.beq (topN (val (u r) x)) (topN (val (v r) x))) 0 1) 55
theorem quiet_check : now zetasN quietT = true := by decide +kernel

end Refine.RangeKeys.Drawn
