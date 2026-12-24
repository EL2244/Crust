import Model.Smooth.DeliverSmooth
import Model.PF.Block
import Calls.Solvers
import Prog.Code.Tests
import Prog.Proof.Assemble
/-! Assemble. -/
namespace Threshold.AsmCode
open Threshold.Lang
open Threshold.Pf (Res Coefs Hats IsA IsC IsE matA sib)
open Threshold.Spec (fin)
open E2E (Y bytesOf Rho Mat Wv Zv ofFin tab rhoBytes polysQ polyQ upd)
open Vecs (T48 cut48)
open Classical
variable (O : Oracle)

/-- The polynomials of t1 in a key. -/
def keyT1 (pk : Bytes) (i : Nat) : Sig.Assemble.Rq := Sig.Assemble.ofInts fun j => Threshold.Spec.unpack 10 pk 32 (256 * i + j)
open Sig.Assemble in
/-- The signature if the tests of the verifier pass. -/
noncomputable def verdict (A : Mat) (t1 : Nat → Rq) (C : Sig.NP Int) (zz w : Nat → Nat → Int) (ct : Bytes) : Bytes :=
  if ShortZ zz ∧ Sig.Encode.weight (hOf A t1 (toq C) zz w) ≤ 80 ∧ ∀ i, i < 4 → ∀ j, j < 256 →
    MLDSA.useHint 95232 (hOf A t1 (toq C) zz w i j) (coef (approx A t1 (toq C) zz i) j) = w i j
  then Sig.Encode.sigEncode (ct.take 32) zz (hOf A t1 (toq C) zz w) else []
theorem w1_range (M : Mat) (w : Nat → Nat → Int) (k i j : Nat) :
    0 ≤ Sig.Assemble.w1Of M w k i j ∧ Sig.Assemble.w1Of M w k i j < 44 := by
  rw [Sig.Assemble.w1Of]; exact Sig.Pack.high_range _
theorem w1_bnd {u : Vec} {M : Mat} {w : Nat → Nat → Int} {k : Nat}
    (h : Is u 1024 fun n => (Sig.Assemble.w1Of M w k (n / 256) (n % 256)).toNat) : Bnd u (2 ^ 6) :=
  h.bnd (by decide) fun n _ => by have := w1_range M w k (n / 256) (n % 256); omega
open Sig.Assemble in
/-- Assemble under any string as key and at any offset. -/
theorem assemble_bytes (sig z A inp ct c w1 : Vec) (k : Nat) (M : Mat) (C : Sig.NP Int) (p : Nat → Rq) (wt : Nat → Nat → Int)
    (hs : sig.size = 2420) (hz : Coefs z 4 p) (hA : IsA A M) (sk : 1312 ≤ inp.size) (bk : Bnd inp 256) (sc : ct.size = 48) (bc : Bnd ct 256) (hc : IsC c C)
    (hw : Is w1 1024 fun n => (w1Of M wt k (n / 256) (n % 256)).toNat) (kl : k < 8192) :
    Code.assemble.Does O [k] [sig, z, A, slice inp 0 1312, ct, c, w1] fun r out => r ≤ 1 ∧ (slice (out 0) 0 (2420 * r)).toList =
      verdict M (keyT1 inp.toList) C (zOf p (fun _ => 0) k) (w1Of M wt k) ct.toList := by
  have l : (slice inp 32 1280).toList.length = 1280 := size_slice (by omega)
  delta verdict
  exact @Code.assemble_does O sig z A _ ct c w1 k M C p (keyT1 inp.toList) (Threshold.Spec.unpack 10 (slice inp 32 1280).toList 0)
    (w1Of M wt k) (zOf p (fun _ => 0) k) hs hz hA (size_slice (by omega)) bk.slice
    (by rw [slice_slice (by decide)]; exact (Pm.pack_unpack (by rw [l]) fun _ hx => bk.slice.mem hx).symm) (fun n => Pm.unpack_lt 0 n)
    (fun n hn => by
      have := Pm.unpack_lt (c := 10) (b := inp.toList) 32 n
      rw [keyT1, coef_ofInts _ (Nat.mod_lt _ (by decide)), Nat.div_add_mod, toList_slice, Pm.unpack_slice (by omega)]
      omega)
    sc bc hc hw (w1_range M wt k) kl (fun l j => by rw [zOf, Lean.Grind.Semiring.add_zero])
    (hOf M (keyT1 inp.toList) (toq C) (zOf p (fun _ => 0) k) (w1Of M wt k)) (funext fun _ => funext fun _ => by rw [hOf])
end Threshold.AsmCode
