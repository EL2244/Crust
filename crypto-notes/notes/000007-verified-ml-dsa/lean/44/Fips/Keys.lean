import Fips.Poly
import OnLists.VerifyEq
import Fips.Ball
import Ring.Slots
set_option autoImplicit true
set_option relaxedAutoImplicit true
namespace Sig.Codec
open Lean.Grind Sig NP Encode Polys
attribute [local instance] Semiring.natCast Ring.intCast

@[irreducible] def brv8 (k : Nat) : Nat := Standards.Fips204.BitRev8 (.ofNat 256 k)
theorem brv8_eq (k : Nat) : brv8 k = OnLists.bitRev8 k := by
  have e : ∀ m : Fin 256, Standards.Fips204.BitRev8 m = OnLists.bitRev8 m := by decide +kernel
  have m (i : Nat) (h : i ∈ List.range 8) : k % 256 / 2 ^ i % 2 = k / 2 ^ i % 2 := by
    rw [← Nat.toNat_testBit, ← Nat.toNat_testBit, Nat.testBit_mod_two_pow _ 8, decide_eq_true (List.mem_range.1 h), Bool.true_and]
  rw [brv8, e, OnLists.bitRev8, OnLists.bitRev8, Fin.val_ofNat]
  simp only [List.range_succ, List.range_zero, List.nil_append, List.foldl_append, List.foldl_cons, List.foldl_nil] at m ⊢
  simp only [m, List.mem_append, List.mem_singleton, true_or, or_true]

/-- ζ = 1753. Entry i of the transform of a is a(ζ^{2 brv(i) + 1}). -/
def ζ : Fq := 1753

theorem ζ_pow_256 : ζ ^ 256 = -1 := by rw [ZP.pow_eq_powMod]; decide +kernel

export OnLists (pkEncode)
theorem pkEncode_eq {ρ : Bytes} (l : ρ.length = 32) (b : IsBytes ρ) (t1 : Nat → Nat → Nat) :
    pkEncode ρ t1 = ρ ++ (List.range 4).flatMap (fun i => simpleBitPack 10 (t1 i)) := OnLists.pkEncode_eq l b t1
theorem pkEncode_lt (ρ t1) : IsBytes (pkEncode ρ t1) := by unfold OnLists.pkEncode; exact OnLists.nats_lt _
theorem pkEncode_congr (ρ : Bytes) {a b : Nat → Nat → Nat} (h : ∀ i j, i < Standards.Fips204.k → j < 256 → a i j = b i j) :
    pkEncode ρ a = pkEncode ρ b := by
  unfold OnLists.pkEncode
  have e {u v hu hv} (e : u = v) : Standards.Fips204.pkEncode (OnLists.fit 32 ρ) u hu = Standards.Fips204.pkEncode (OnLists.fit 32 ρ) v hv := by
    subst e; rfl
  rw [e (OnLists.rows_congr fun i j hi hj => by rw [h i j hi hj])]
theorem length_pkEncode (ρ t1) : (pkEncode ρ t1).length = 1312 := by
  unfold OnLists.pkEncode; rw [OnLists.length_nats, Vector.length_toList]; rfl
def pkT1 (pk : Bytes) (i : Nat) : Rq := ofInts (fun j => simpleBitUnpack 10 (((pk.drop 32).drop (i * 320)).take 320) j)

theorem pk_roundtrip (ρ : Bytes) (hρ : ρ.length = 32) (hb : IsBytes ρ) (t1 : Nat → Nat → Nat) (ht : ∀ i j, t1 i j < 2 ^ 10) :
    (pkEncode ρ t1).length = 1312 ∧ (pkEncode ρ t1).take 32 = ρ ∧
    ∀ i, i < 4 → pkT1 (pkEncode ρ t1) i = ofInts (fun j => t1 i j) := by
  rw [pkEncode_eq hρ hb]
  refine ⟨?_, List.take_left' hρ, fun i hi => ofInts_congr (fun j hj => ?_)⟩
  · rw [List.length_append, hρ, length_flatMap_const _ _ 320 (fun _ => length_simpleBitPack 10 _),
      List.length_range]
  · have := block_of_flatMap (List.range 4) (fun i => simpleBitPack 10 (t1 i)) 320
      (fun _ => length_simpleBitPack 10 _) [] i (by simpa using hi)
    rw [List.append_nil, List.getElem_range] at this
    rw [List.drop_left' hρ, this, simpleBitUnpack_pack 10 _ j hj, Nat.mod_eq_of_lt (ht i j)]

end Sig.Codec
