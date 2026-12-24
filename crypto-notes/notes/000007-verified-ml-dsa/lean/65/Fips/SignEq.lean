import Fips.Sign
import Fips.Answers
/-! Key generation and signing in the form in which proofs compute. -/
namespace MlDsa.Fips
open Rounding (power2Round)
open Standards.Fips204 (bitlen η γ₁)

theorem mask_eq : mask = fun v => poly (Sig.Encode.bitUnpack 20 524288 v) := mask_of (by decide +kernel) rfl
theorem secrets_eq (sk : Bytes) : secrets sk =
    let part (c : Nat) (b : Int) (o n : Nat) :=
      (List.range n).map fun i => ntt (poly (Sig.Encode.bitUnpack c b ((sk.drop (o + 32 * c * i)).take (32 * c))))
    (part 4 4 128 5, part 4 4 768 6, part 13 4096 1536 6) := by
  have e := secrets_of sk
  rw [show bitlen (η + η) = 4 by decide +kernel] at e
  exact e
theorem expandS_eq (ρ : Bytes) : expandS ρ = (List.range 11).mapM (fun r => do
    let s ← hash .shake256 (ρ ++ [r, 0]) 512
    pure ((halves s).take 256)) :=
  mapM_congr fun r m => by rw [counter_two (by have := List.mem_range.1 m; omega)]
theorem all_expandS (ρ : Bytes) : All (fun s => s.length = 11 ∧ ∀ a ∈ s, ∀ x ∈ a, -(η : Int) ≤ x ∧ x ≤ η) (expandS ρ) :=
  All.mapM fun _ => (All.top _).bind fun _ _ _ m => halves_range (List.mem_of_mem_take m)
attribute [local irreducible] expandA expandS hash in
theorem keyGen_eq (ξ : Bytes) : keyGen ξ = (do
    let x ← hash .shake256 (ξ ++ [6, 5]) 128
    let A ← expandA (x.take 32)
    let s ← expandS ((x.drop 32).take 64)
    if (∃ a ∈ A, a.length < 256) ∨ ∃ a ∈ s, a.length < 256 then return none
    let w := times A ((s.take 5).map fun a => poly (a[·]!))
    let t (i j : Nat) := power2Round (w[i]![j]! + s[5 + i]![j]!)
    let pk := Sig.Codec.pkEncode (x.take 32) fun i j => (t i j).1.toNat
    let tr ← hash .shake256 pk 64
    return some (pk, x.take 32 ++ x.drop 96 ++ tr ++ s.flatMap (fun a => bitPack 4 4 (a[·]!)) ++
      (List.range 6).flatMap fun i => bitPack 13 4096 fun j => (t i j).2)) := by
  unfold keyGen
  rw [counter_one (by decide), counter_one (by decide), List.append_assoc]
  refine (all_hash ..).congr fun x hx => congrArg _ (funext fun A => (all_expandS _).congr fun s hs => ?_)
  refine ite_congr rfl (fun _ => rfl) fun _ => (all_hash ..).congr fun tr ht => ?_
  rw [skEncode_of ⟨by rw [List.length_take, hx.1]; rfl, by rw [List.length_drop, hx.1], ht.1⟩
    ⟨fun _ m => hx.2 _ (List.mem_of_mem_take m), fun _ m => hx.2 _ (List.mem_of_mem_drop m), ht.2⟩ (entries_range hs.2)
    fun _ _ => (Rounding.power2Round_spec _).2.imp id (·.1) |>.imp id id, show bitlen (η + η) = 4 by decide +kernel, bitPack_eq,
    flatMap_rows s _ hs.1]
  rfl
end MlDsa.Fips
