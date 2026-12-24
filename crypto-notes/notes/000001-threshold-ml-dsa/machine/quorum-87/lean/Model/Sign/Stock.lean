import Model.Sign.Assemble
import Model.Sign.Sample
import Model.Sign.Slots
namespace Sig.Stock
open Lean.Grind Sig NP Encode Assemble
attribute [local instance] Semiring.natCast Ring.intCast

def brv8 (k : Nat) : Nat := Standards.Fips204.BitRev8 (.ofNat 256 k)
theorem brv8_eq (k : Nat) : brv8 k = (List.range 8).foldl (fun r i => 2 * r + (k / 2 ^ i % 2)) 0 := by
  have : ∀ k < 256, brv8 k = (List.range 8).foldl (fun r i => 2 * r + (k / 2 ^ i % 2)) 0 := by decide +kernel
  rw [show brv8 k = brv8 (k % 256) by simp [brv8, Fin.ofNat], this _ (Nat.mod_lt _ (by decide))]
  have e (i) (h : i < 8) : k % 2 ^ 8 / 2 ^ i % 2 = k / 2 ^ i % 2 := by
    simp only [← Nat.toNat_testBit, Nat.testBit_mod_two_pow, h, decide_true, Bool.true_and]
  simp (disch := decide) only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.foldl, show 256 = 2 ^ 8 from rfl, e]

/-- ζ = 1753. Entry i of the transform of a is a(ζ^{2 brv(i) + 1}). -/
def ζ : Fq := 1753

theorem ζ_pow_256 : ζ ^ 256 = -1 := by rw [ZP.pow_eq_powMod]; decide +kernel

export OnLists (pkEncode)
theorem pkEncode_eq {ρ : Bytes} (hρ : ρ.length = 32) (hb : IsBytes ρ) (t1 : Nat → Nat → Nat) :
    pkEncode ρ t1 = ρ ++ (List.range 8).flatMap (fun i => simpleBitPack 10 (t1 i)) := OnLists.pkEncode_eq hρ hb t1
def pkT1 (pk : Bytes) (i : Nat) : Rq := ofInts (fun j => simpleBitUnpack 10 (((pk.drop 32).drop (i * 320)).take 320) j)
theorem pk_roundtrip (ρ : Bytes) (hρ : ρ.length = 32) (hb : IsBytes ρ) (t1 : Nat → Nat → Nat) (ht : ∀ i j, t1 i j < 2 ^ 10) :
    (pkEncode ρ t1).length = 2592 ∧ (pkEncode ρ t1).take 32 = ρ ∧
    ∀ i, i < 8 → pkT1 (pkEncode ρ t1) i = ofInts (fun j => t1 i j) := by
  rw [pkEncode_eq hρ hb]
  refine ⟨?_, List.take_left' hρ, fun i hi => ofInts_congr (fun j hj => ?_)⟩
  · rw [List.length_append, hρ, length_flatMap_const _ _ 320 (fun _ => length_simpleBitPack 10 _),
      List.length_range]
  · have := block_of_flatMap (List.range 8) (fun i => simpleBitPack 10 (t1 i)) 320
      (fun _ => length_simpleBitPack 10 _) [] i (by simpa using hi)
    rw [List.append_nil, List.getElem_range] at this
    rw [List.drop_left' hρ, this, simpleBitUnpack_pack 10 _ j hj, Nat.mod_eq_of_lt (ht i j)]

end Sig.Stock
