import Fips.Verify
import Prog.Math.Ntt
import OnLists.VerifyEq
/-! Algorithms 41 and 42 on arrays are the ring isomorphism and its inverse. -/
namespace Threshold.Fips
export OnLists (poly zeta ntt nttInv)
open Standards in
/-- The polynomial with the transform h. -/
def untransform (h : Nat → Nat) : Sig.Assemble.Rq :=
  Sig.Assemble.ofInts fun j => ((Fips204.NTTinv (.ofFn fun k => h k mod Fips204.q))[j]?.getD 0).val
end Threshold.Fips
namespace Threshold.Orc
open Lean.Grind Sig Sig.NP Sig.Assemble Threshold.Pm
open Sig.Stock (brv8 ζ)
attribute [local instance] Semiring.natCast Ring.intCast

theorem poly_get (f : Nat → Int) {j : Nat} (hj : j < 256) : (Fips.poly f)[j]! = f j % 8380417 := by
  unfold Fips.poly
  rw [getElem!_pos _ j (by simpa using hj), Array.getElem_ofFn]
theorem cast_emod (x : Int) : ((x % 8380417 : Int) : Fq) = (x : Fq) := ZP.intCast_emod (p := 8380417) x
theorem poly_cast (f : Nat → Int) {j : Nat} (hj : j < 256) : (((Fips.poly f)[j]! : Int) : Fq) = (f j : Fq) := by
  rw [poly_get f hj, cast_emod]
theorem zeta_cast (m : Nat) : ((Fips.zeta m : Int) : Fq) = ζ ^ brv8 m := by
  have e : Fips.zeta m = ((ζ ^ brv8 m).val : Nat) := by
    rw [ZP.val_pow, show ζ.val = 1753 by decide, Sig.Stock.brv8_eq, Int.natCast_emod, Int.natCast_pow]; rfl
  rw [e]; exact ZP.intCast_val _
attribute [local irreducible] Fips.poly Fips.zeta

/-- The array holds the numbers a modulo q. -/
def Rep (w : Array Int) (a : Nat → Nat) : Prop := ∀ j, j < 256 → ((w[j]! : Int) : Fq) = (a j : Fq)

def fwdA (w : Array Int) (len : Nat) : Array Int := Fips.poly fun j =>
  if j % (2 * len) < len then w[j]! + Fips.zeta (128 / len + j / (2 * len)) * w[j + len]!
  else w[j - len]! - Fips.zeta (128 / len + j / (2 * len)) * w[j]!
def invA (w : Array Int) (len : Nat) : Array Int := Fips.poly fun j =>
  if j % (2 * len) < len then w[j]! + w[j + len]! else -Fips.zeta (256 / len - 1 - j / (2 * len)) * (w[j - len]! - w[j]!)

theorem inside {len : Nat} (hl : len ∈ [128, 64, 32, 16, 8, 4, 2, 1]) {j : Nat} (hj : j < 256) (c : j % (2 * len) < len) :
    j + len < 256 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
theorem Rep.fwd {w : Array Int} {a : Nat → Nat} (h : Rep w a) {len : Nat} (hl : len ∈ [128, 64, 32, 16, 8, 4, 2, 1]) :
    Rep (fwdA w len) (fwdLayer len a) := fun j hj => by
  rw [fwdA, poly_cast _ hj, cast_fwd]
  split
  · next c => rw [Ring.intCast_add, Ring.intCast_mul, zeta_cast, h j hj, h _ (inside hl hj c)]
  · rw [Ring.intCast_sub, Ring.intCast_mul, zeta_cast, h j hj, h _ (by omega)]
theorem Rep.inv {w : Array Int} {a : Nat → Nat} (h : Rep w a) (hb : ∀ j, a j < 8380417) {len : Nat}
    (hl : len ∈ [128, 64, 32, 16, 8, 4, 2, 1]) : Rep (invA w len) (invLayer len a) := fun j hj => by
  rw [invA, poly_cast _ hj, cast_inv _ _ _ (Nat.le_of_lt (hb _))]
  split
  · next c => rw [Ring.intCast_add, h j hj, h _ (inside hl hj c)]
  · rw [Ring.intCast_mul, Ring.intCast_neg, Ring.intCast_sub, zeta_cast, h j hj, h _ (by omega)]; grind

theorem ntt_rep {w : Array Int} {a : Nat → Nat} (h : Rep w a) : Rep (Fips.ntt w) (Pm.ntt a) :=
  ((((((((h.fwd (len := 128) (by decide)).fwd (len := 64) (by decide)).fwd (len := 32) (by decide)).fwd (len := 16)
    (by decide)).fwd (len := 8) (by decide)).fwd (len := 4) (by decide)).fwd (len := 2) (by decide)).fwd (len := 1) (by decide))
theorem inv_rep {w : Array Int} {a : Nat → Nat} (h : Rep w a) (hb : ∀ j, a j < 8380417) :
    Rep ([1, 2, 4, 8, 16, 32, 64, 128].foldl invA w) (invTo a 8) :=
  ((((((((h.inv hb (len := 1) (by decide)).inv (invLayer_lt _ _) (len := 2) (by decide)).inv (invLayer_lt _ _) (len := 4)
    (by decide)).inv (invLayer_lt _ _) (len := 8) (by decide)).inv (invLayer_lt _ _) (len := 16) (by decide)).inv
    (invLayer_lt _ _) (len := 32) (by decide)).inv (invLayer_lt _ _) (len := 64) (by decide)).inv (invLayer_lt _ _)
    (len := 128) (by decide))

/-- **Algorithm 41 gives the transform.** -/
theorem ntt_hat (f : Nat → Int) {k : Nat} (hk : k < 256) :
    (((Fips.ntt (Fips.poly f))[k]! : Int) : Fq) = slot ζ (brv8 k) (ofInts f) := by
  have r : Rep (Fips.poly f) fun j => ((ofInts f).coeff j).val := fun j hj => by
    rw [poly_cast f hj, ZP.natCast_val, ofInts, coeff_ofCoeffs _ hj]
  rw [ntt_rep r k hk, ntt_eq _ hk, cast_hat, poly_of_coef (p := ofInts f) fun _ _ => rfl]
/-- **Algorithm 42 inverts it.** -/
theorem nttInv_coef {w : Array Int} {p : Rq} (h : ∀ k, k < 256 → ((w[k]! : Int) : Fq) = slot ζ (brv8 k) p) {j : Nat}
    (hj : j < 256) : (Fips.nttInv w)[j]! = coef p j := by
  have r := inv_rep (w := w) (a := hat p) (fun k hk => by rw [h k hk, cast_hat]) (hat_lt p) j hj
  have e : (Fips.nttInv w)[j]! = 8347681 * ([1, 2, 4, 8, 16, 32, 64, 128].foldl invA w)[j]! % 8380417 := poly_get _ hj
  have i := intt_eq (hat p) (fun k _ => Nat.le_of_lt (hat_lt p k)) hj
  rw [unhat_hat] at i
  have c := (ZP.intCast_eq_iff (p := 8380417) _ (invTo (hat p) 8 j : Nat)).1 (r.trans (Ring.intCast_natCast _).symm)
  rw [e, ← i, intt]
  generalize ([1, 2, 4, 8, 16, 32, 64, 128].foldl invA w)[j]! = x at c ⊢
  generalize invTo (hat p) 8 j = y at c ⊢
  rw [Int.mul_emod, show x % 8380417 = (y : Int) % 8380417 from c, ← Int.mul_emod]
  rfl
theorem untransform_eq (h : Nat → Nat) : Fips.untransform h = unhat h := ext_coeff fun j hj => by
  have a := (OnLists.holds_poly (g := (h ·)) (f := .ofFn fun k => Standards.mod (h k) _) fun j hj => by simp).nttInv hj
  have b := nttInv_coef (w := Fips.poly (h ·)) (p := unhat h) (fun k hk => by
    rw [poly_cast _ hk, ← cast_hat, hat_unhat _ hk, cast_mod, Ring.intCast_natCast]) hj
  rw [Fips.untransform, ofInts, coeff_ofCoeffs _ hj, Vector.getElem?_eq_getElem hj, Option.getD_some, ← a, b]
  exact ZP.intCast_val _
end Threshold.Orc
