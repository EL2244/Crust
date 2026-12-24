import Signer.BackEncode
import Fips.Verify
import Fips.PartsEq
/-! The parts with the constants of this parameter set. -/
namespace MlDsa.Fips
theorem halves_eq (s : Bytes) : halves s =
    (s.flatMap fun b => [b % 16, b / 16]).filterMap fun z : Nat => (if z < 15 then some (2 - z % 5) else none : Option Int) := by
  refine congrArg (List.filterMap · _) (funext fun z => ?_)
  split
  · next h => exact (by decide +kernel : ∀ x : Fin 16, (Standards.Fips204.CoeffFromHalfByte x).map (·.val) = (fun z : Nat => (if z < 15 then some (2 - z % 5) else none : Option Int)) x.val) ⟨z, h⟩
  · exact (if_neg (by omega)).symm
theorem rejNTTPoly_eq (seed : Bytes) : rejNTTPoly seed = (do
    let s ← hash .shake128 seed 1008
    pure ((coeffs s).take 256)) := rfl
theorem expandA_eq (ρ : Bytes) : expandA ρ = (List.range 16).mapM fun n => rejNTTPoly (ρ ++ [n % 4, n / 4]) := rfl
theorem sampleInBall_eq (ct : Bytes) : sampleInBall ct = (do
    let s ← hash .shake256 ct 256
    pure (Sig.sibLoop (fun t => (s.getD (t / 8) 0).testBit (t % 8)) (s.drop 8) 217 fun _ => 0)) := rfl
/-- The first 32 bytes of a key. -/
def rho (pk : Bytes) : Bytes := OnLists.nats (OnLists.fit 32 pk).toList
theorem rho_eq {pk : Bytes} (l : 32 ≤ pk.length) (b : ∀ x ∈ pk.take 32, x < 256) : rho pk = pk.take 32 := by
  rw [rho, OnLists.toList_fit l, OnLists.nats_bytes b]
theorem times_set (A y) : times A y =
    (List.range 4).map fun r => nttInv (poly fun j => Sig.sumTo 4 fun s => (A[4 * r + s]![j]! : Int) * (y.map ntt)[s]![j]!) := times_eq A y
end MlDsa.Fips

namespace MlDsa.Orc
open Sig.Encode
attribute [local irreducible] Fips.poly Fips.nttInv simpleBitUnpack Sig.sumTo
/-- Steps 9 and 10 of Algorithm 8. -/
def wOf (pk σ : Bytes) (h : Nat → Nat → Bool) (A : List (List Nat)) (c : Nat → Int) : Nat → Nat → Int :=
  let z := (List.range 4).map fun s => Fips.ntt (Fips.poly (sigZ σ s))
  let c := Fips.ntt (Fips.poly c)
  let w := (List.range 4).map fun r =>
    let t := Fips.ntt (Fips.poly fun j => simpleBitUnpack 10 ((pk.drop (32 + 320 * r)).take 320) j * 2 ^ 13)
    Fips.nttInv (Fips.poly fun j => Sig.sumTo 4 (fun s => (A[4 * r + s]![j]! : Int) * z[s]![j]!) - c[j]! * t[j]!)
  fun r j => Rounding.useHint 95232 (h r j) w[r]![j]!

theorem range_get {α : Type} [Inhabited α] (f : Nat → α) {n i : Nat} (h : i < n) : ((List.range n).map f)[i]! = f i := by
  rw [getElem!_pos _ i (by simpa using h), List.getElem_map, List.getElem_range]
theorem sum_eq (f : Nat → Int) (n : Nat) : Sig.sumTo n f = ((List.range n).map f).sum := by
  induction n with
  | zero => rw [Sig.sumTo]; rfl
  | succ n ih => rw [Sig.sumTo, ih, List.range_succ, List.map_append, List.sum_append]; simp
theorem wOf_sum (pk σ h A c) {r j : Nat} (hr : r < 4) : wOf pk σ h A c r j = Rounding.useHint 95232 (h r j) (Fips.nttInv (Fips.poly fun j =>
    ((List.range 4).map fun s => (A[4 * r + s]![j]! : Int) * (OnLists.ntt (Fips.poly (sigZ σ s)))[j]!).sum - (OnLists.ntt (Fips.poly c))[j]! *
      (OnLists.ntt (Fips.poly fun j => simpleBitUnpack 10 ((pk.drop (32 + 320 * r)).take 320) j * 2 ^ 13))[j]!))[j]! := by
  unfold wOf
  dsimp only
  rw [range_get _ hr, Fips.ntt_eq]
  simp only [sum_eq]
  refine congrArg (fun f => Rounding.useHint _ _ (Fips.nttInv (Fips.poly f))[j]!) (funext fun j => ?_)
  exact congrArg (List.sum · - _) (List.map_congr_left fun s m => by rw [range_get _ (List.mem_range.1 m)])
attribute [local irreducible] wOf
open Standards.Fips204 in
theorem verify_eq (pk M σ : Bytes) : Fips.verify pk M σ =
    if pk.length ≠ 1312 ∨ σ.length ≠ 2420 then .ret (some false) else
    match sigH σ with
    | none => .ret (some false)
    | some h => (Fips.expandA (Fips.rho pk)).bind fun A => (hash .shake256 pk 64).bind fun tr =>
      (hash .shake256 (tr ++ M) 64).bind fun μ => (Fips.sampleInBall (sigC σ)).bind fun c =>
        if (∃ a ∈ A, a.length < 256) ∨ c.2 < 256 then .ret none else
        (hash .shake256 (μ ++ w1Encode (wOf pk σ h A c.1)) 32).bind fun ct =>
          .ret (some (decide (Sig.Polys.ShortZ (sigZ σ) ∧ sigC σ = ct))) := by
  have e := OnLists.verify_eq (hash .shake256) (hash .shake128) 256 pk M σ (wOf pk σ) (fun h A c r j hr hj => wOf_sum pk σ h A c hr)
    (Sig.Polys.ShortZ (sigZ σ)) Iff.rfl
  rw [show 32 + 32 * k * (bitlen (q - 1) - d) = 1312 by decide +kernel, show lam / 4 + ℓ * 32 * (1 + bitlen (γ₁ - 1)) + ω + k = 2420 by decide +kernel] at e
  refine Eq.trans (by unfold Fips.verify; rfl) (e.trans ?_)
  refine ite_congr rfl (fun _ => rfl) fun _ => ?_
  cases sigH σ <;> rfl
end MlDsa.Orc
