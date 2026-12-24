import Common.Regularity.Proof.Ring
import Common.Tools.GaussMeasure
import Common.Tools.Prog
import Common.Tools.RingSlots
import Rime.Proof.Core.Game
import Rime.Proof.Oracle.Lifted.Base
import Shared.Circuit.Base1
import Shared.Games.Bridge.Spec
import Shared.Members.Stock.Spec
import Shared.Shell.Base
import Shared.Shell.Base.Via
noncomputable section
namespace Shared.Games.Roster.Core
open Classical Finset Function Common
open Shared.Games.Groups (le)
open Shared.Games.Groups.Stock (ball padded field_padded)
open Standards.Fips204 (ML_DSA_87 CoeffFromHalfByte BitUnpack Within ones Power2Round HighBits LowBits MakeHint)
open Common.Standard (polys toBytes)

namespace Stock
variable {α : Type}
abbrev Poly := Fin 256 → Fq
abbrev Big := Fin 8 → Fin 7 → Poly
abbrev Edge := {c : Fin 8 × Fin 7 // ¬ (c.1.val < 6 ∧ c.2.val < 5)}
abbrev shake : Shake :=
  ⟨Rho × Edge ⊕ Bytes, Two (fun _ => Poly) fun _ => Fin 384 → Fin 256, fun | .inl _ => unif _ | .inr _ => unif _⟩
abbrev X := Shaken shake
def hash (x : Bytes) : X Out := call (Sum.inl (Sum.inl x))
def stream (x : Bytes) : X Bytes := do
  let o ← hash x
  let o' : Fin 384 → Fin 256 ← call (Sum.inr (Sum.inr x))
  pure (List.ofFn o ++ List.ofFn o')
def lift (p : P α) : X α := p.via hash

def expandA (rho : Rho) : X Big := do
  let A : Mat ← call (Sum.inl (Sum.inr rho))
  each 8 fun i => each 7 fun j => if h : i.val < 6 ∧ j.val < 5 then pure (A ⟨i, h.1⟩ ⟨j, h.2⟩)
    else call (Sum.inr (Sum.inl (rho, ⟨(i, j), h⟩)))
def app (A : Big) (v : Vec 7 Fq) : Vec 8 Fq := fun i => ∑ j, ringMul (A i.divNat j) v j i.modNat
/-- The values that CoeffFromHalfByte (Algorithm 15) accepts among the halves of the bytes, in order, and then zeros. -/
def bounded (x : Bytes) : Fin 256 → ℤ := fun k => Seal.wrap <|
  (((x.flatMap fun z : Fin 256 => [Fin.ofNat 16 z.val, Fin.ofNat 16 (z.val / 16)]).filterMap (CoeffFromHalfByte (P := ML_DSA_87))).map
    (·.val)).getD k 0
def expandS (seed : Bytes) (n r : ℕ) : X (Vec n ℤ) := do
  let v ← each n fun i => stream (seed ++ le 2 (r + i))
  pure fun i => bounded (v i.divNat) i.modNat
/-- BitUnpack (Algorithm 19) as ExpandMask calls it. -/
def unmask (x : Bytes) : Fin 256 → ℤ := Seal.wrap (BitUnpack (2 ^ 19 - 1) (2 ^ 19) (padded _ x)).get
def expandMask (seed : Bytes) (kappa : ℕ) : X (Vec 7 ℤ) := do
  let v ← each 7 fun i => stream (seed ++ le 2 (kappa + i))
  pure fun i => unmask (v i.divNat) i.modNat
/-- sigEncode (Algorithm 26). Outside the ranges that the algorithm asks for, the value is empty. -/
def sigEncode (ct : Bytes) (z : Vec 7 ℤ) (h : Vec 8 Bool) : Bytes := Seal.wrap <|
  if ok : (∀ i : Fin 7, Within (-(2 ^ 19 - 1 : ℕ)) (2 ^ 19 : ℕ) (polys z)[i]) ∧ ones (polys h) ≤ 75
  then toBytes (Standards.Fips204.sigEncode (P := ML_DSA_87) (padded _ ct) (polys z) (polys h) ok).toList else []
def format (ctx m : Bytes) : Bytes := 0 :: .ofNat _ ctx.length :: ctx ++ m

structure Secret where (rho : Rho) (K tr : Bytes) (s1 : Vec 7 ℤ) (s2 t0 : Vec 8 ℤ)
def fromSeed (xi : Rho) : X (Bytes × Secret) := do
  let o ← hash (List.ofFn xi ++ [8, 7])
  let rho : Rho := fun i => o (i.castLE (by decide))
  let A ← expandA rho
  let s1 ← expandS ((take 96 o).drop 32) 7 0
  let s2 ← expandS ((take 96 o).drop 32) 8 7
  let t := app A (modq s1) + modq s2
  let t0 : Vec 8 ℤ := fun i => (Power2Round (t i)).2
  let pk := Groups.Stock.Key.encode (rho, A, fun i => .ofNat _ (Power2Round (t i)).1.toNat)
  let tr ← hash pk
  pure (pk, ⟨rho, (take 128 o).drop 96, take 64 tr, s1, s2, t0⟩)
def attempt (sk : Secret) (A : Big) (mu seed : Bytes) (kappa : ℕ) : X (Option Bytes) := do
  let y ← expandMask seed kappa
  let w := app A (modq y)
  let ct := take 64 (← hash (mu ++ Standard.w1Encode ML_DSA_87 fun i => HighBits (P := ML_DSA_87) (w i)))
  let c := ball (← hash ct)
  let z := centred (modq y + scale c (modq sk.s1))
  let u := w - scale c (modq sk.s2)
  let ct0 := scale c (modq sk.t0)
  let h : Vec 8 Bool := fun i => MakeHint (P := ML_DSA_87) (-ct0 i : Fq) (u i + ct0 i : Fq)
  pure (if size z < 524288 - 120 ∧ size (fun i => LowBits (P := ML_DSA_87) (u i)) < 261888 - 120 ∧
      size (centred ct0) < 261888 ∧ #{i | h i} ≤ 75
    then some (sigEncode ct z h) else none)
def loop (step : ℕ → X (Option Bytes)) : (left n : ℕ) → X (Option Bytes × ℕ)
  | 0, n => pure (none, n)
  | left + 1, n => step n >>= fun r => r.elim (loop step left (n + 1)) fun y => pure (some y, n + 1)
def sign (sk : Secret) (ctx m : Bytes) : X (Option Bytes × ℕ) :=
  if ctx.length ≤ 255 then do
    let rnd ← sample (unif Rho)
    let A ← expandA sk.rho
    let mu := take 64 (← hash (sk.tr ++ format ctx m))
    let seed := take 64 (← hash (sk.K ++ List.ofFn rnd ++ mu))
    loop (fun n => attempt sk A mu seed (7 * n)) 1000 0
  else pure (none, 0)
def verify (pk ctx m y : Bytes) : X Prop :=
  if pk.length = 2592 ∧ ctx.length ≤ 255 then do
    let A ← expandA fun i => pk.getD i 0
    lift (Groups.Stock.verify (Roster.Stock.decode (fun _ => A) pk) (format ctx m) y)
  else pure False
def ident : Ident shake := ⟨Secret, sample (unif Rho) >>= fromSeed, sign, verify⟩

def Correct : Prop := ∀ g, ∀ k ∈ (fixed g ident.keygen).support, ∀ ctx m y n,
  (some y, n) ∈ (fixed g (ident.sign k.2 ctx m)).support →
  fixed g (ident.verify k.1 ctx m y) = .pure True ∧ 1 ≤ n ∧ n ≤ 1000

theorem bounded_form (x : Bytes) (k) : bounded x k =
    (((x.flatMap fun z => [z.val % 16, z.val / 16]).filter (· < 15)).map fun b => (2 : ℤ) - ((b % 5 : ℕ) : ℤ)).getD k 0 := by
  have one (b : Fin 16) : ([b].filterMap (CoeffFromHalfByte (P := ML_DSA_87))).map (·.val) =
      ([b.val].filter (· < 15)).map fun b => (2 : ℤ) - ((b % 5 : ℕ) : ℤ) := by revert b; decide
  rw [bounded, Seal.wrap_eq, List.filterMap_flatMap, List.filter_flatMap, List.map_flatMap, List.map_flatMap]
  refine congrArg (List.getD · _ _) (List.flatMap_congr fun z _ => ?_)
  have e : z.val / 16 = (Fin.ofNat 16 (z.val / 16)).val := (Nat.mod_eq_of_lt (by omega)).symm
  rw [← List.singleton_append, ← List.singleton_append (x := z.val % 16), List.filterMap_append, List.filter_append,
    List.map_append, List.map_append, one, one, ← e]; rfl
theorem unmask_form (x : Bytes) (k) : unmask x k = (524288 : ℤ) - ((number x / 2 ^ (20 * k.val) % 2 ^ 20 : ℕ) : ℤ) := by
  have c : Standards.Fips204.bitlen (2 ^ 19 - 1 + 2 ^ 19) = 20 := by decide +kernel
  have := field_padded (c := 20) (n := 640) (s := 0) (a := 0) (m := 640) (j := k) x le_rfl (by omega)
  rw [Agree.MlDsa.part, List.drop_zero, List.take_of_length_le (by simp), List.drop_zero, Nat.mul_zero, Nat.zero_add,
    Nat.mul_comm] at this
  rw [unmask, Seal.wrap_eq, Agree.MlDsa.BitUnpack_eq, number, ← this, c]
  exact Vector.getElem_ofFn ..
theorem sigEncode_length (ct z h) : (sigEncode ct z h).length ≤ 4627 := by
  rw [sigEncode, Seal.wrap_eq]
  split
  · rw [toBytes, List.length_map, Vector.length_toList]; decide +kernel
  · exact Nat.zero_le _
theorem highBits_form (r : Fq) : (HighBits (P := ML_DSA_87) r : ZMod 16) = useHint false r :=
  congrArg Int.cast (Standard.highBits_eq ML_DSA_87 r)
theorem lowBits_form (r : Fq) : LowBits (P := ML_DSA_87) r = (decompose r).2 := rfl
theorem makeHint_form (u c : Fq) : MakeHint (P := ML_DSA_87) (-c : Fq) (u + c : Fq) =
    decide (useHint false (u + c) ≠ useHint false u) := by
  rw [Standard.makeHint_eq ML_DSA_87 rfl, highBits_form, highBits_form, add_neg_cancel_right]
end Stock
end Shared.Games.Roster.Core
