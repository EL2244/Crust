import Refine.StatelessKeygen.Witness.Calls
import Refine.StatelessKeygen.Statement.Filed
/-! # Calls under which stamps differ -/
noncomputable section
namespace Refine.StatelessKeygen.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust nunatak_stateless Classical
open Refine.Stateless (ascii)
open Refine.Stateless.Witness (ones ones_gives)

/-- Some calls meet Laws, and the exception of Unrepeated fails under them. -/
def StampsDiffer : Prop := ∃ X C, @Laws X C ∧ ∀ f π : Bytes, π.length = 64 →
  ¬ ∃ i j, i < j ∧ j < 2 ^ 23 ∧ C.stamp f π i = C.stamp f π j

/-- The number that follows π, in each lane. -/
def lane (x : Bytes) : U64 := ⟨BitVec.ofNat 64 (number (x.drop 64))⟩
def src (x : Bytes) : mldsa.keccak.Stream := ⟨Array.repeat 25#usize (lane x), 8#usize, 0#usize, 0#usize⟩
def flow (x : Bytes) : ℕ → Fin 256 := fun j => Fips204.Keccak.readByte (Mldsa.st (src x).state) (j % 8)
theorem src_gives (x : Bytes) : Mldsa.Gives (src x) (flow x) 0 := by
  have e : Fips204.Keccak.keccakP 0 = id := funext fun A => Fips204.Keccak.keccakP_form (n := 0) (by decide) A
  refine ⟨(show Mldsa.Rate 8 from ⟨by decide, by decide, by decide⟩), (show 0 ≤ 24 by decide), (show 0 ≤ 8 by decide),
    Mldsa.st (src x).state, 0, fun j => ?_, rfl, rfl⟩
  show _ = Fips204.Keccak.readByte ((Fips204.Keccak.keccakP 0)^[j / 8] _) (j % 8)
  rw [e, Function.iterate_id, id]; rfl
/-- The calls of the other witnesses, but for stamps, which repeat the eight bytes of their number. -/
def callsCount : Calls := { calls with prf := fun _ p x => if p = ascii "keygen-stamp" then flow x else fun _ => 1 }
@[reducible] def outsideCount : Outside :=
  { outside with toSigning := { outside.toSigning with
      oracle_prf := fun _ p x => ok (if bytes p.val = ascii "keygen-stamp" then src (bytes x.val) else ones)
      oracle_derive := fun k p x => ok (arr 32#usize fun i => callsCount.prf (bytes k.val) (bytes p.val) (bytes x.val) (0 + i)) } }
theorem lawsCount : @Laws outsideCount callsCount := by
  obtain ⟨a, b, c, -, -, f, g, h, i, j, k, l, m, n, o, p, r, s⟩ := Witness.laws
  refine @Laws.mk outsideCount callsCount a b c (fun k p x _ _ => ?_) (fun k p x _ _ => ?_) f g h i ⟨fun k x _ => ?_, j.2⟩ k l m n o p r s
  · refine (spec_ok (if bytes p.val = ascii "keygen-stamp" then src (bytes x.val) else ones)).2 ?_
    show Mldsa.Gives _ (if bytes p.val = ascii "keygen-stamp" then flow (bytes x.val) else fun _ => 1) 0
    split
    · exact src_gives _
    · exact ones_gives
  · exact (spec_ok (arr 32#usize fun i => callsCount.prf (bytes k.val) (bytes p.val) (bytes x.val) (0 + i))).2 (bytes_arr _ _)
  · show Nunatak.Rule.modq.Serves (if ascii "rand" = ascii "keygen-stamp" then flow x else fun _ => 1) 0 5635
    rw [if_neg (by decide)]; exact serves _
theorem flow_at (x : Bytes) (t : ℕ) (h : t < 8) : (flow x t).val = number (x.drop 64) % 2 ^ 64 / 2 ^ (8 * t) % 256 := by
  have e : Fips204.Keccak.lane (Mldsa.st (src x).state) 0 = BitVec.ofNat 64 (number (x.drop 64)) := by
    have a : (src x).state.val[0]! = lane x := by
      show (Array.repeat 25#usize (lane x)).val[0]! = lane x
      rw [Array.repeat_val]; rfl
    show (Mldsa.st (src x).state)[0]?.getD 0 = _
    rw [Vector.getElem?_eq_getElem (by decide), Option.getD_some, Mldsa.st, Vector.getElem_ofFn]
    exact congrArg UScalar.bv a
  simp only [flow, Fips204.Keccak.readByte, Nat.mod_eq_of_lt h, Nat.div_eq_of_lt h, e, Fin.val_ofNat, BitVec.toNat_ushiftRight,
    BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
theorem counts_differ (f π : Bytes) (hπ : π.length = 64) :
    ¬ ∃ i j, i < j ∧ j < 2 ^ 23 ∧ callsCount.stamp f π i = callsCount.stamp f π j := by
  rintro ⟨i, j, h1, h2, e⟩
  have s (n : ℕ) : callsCount.stamp f π n = List.ofFn fun t : Fin 32 => flow (π ++ le 8 n) (0 + t) := by
    show Mldsa.read (if ascii "keygen-stamp" = ascii "keygen-stamp" then flow (π ++ le 8 n) else fun _ => 1) 0 32 = _
    rw [if_pos rfl]; rfl
  rw [s, s] at e
  have e := List.ofFn_injective e
  have g (t : ℕ) (ht : t < 8) : i % 256 ^ 8 % 2 ^ 64 / 2 ^ (8 * t) % 256 = j % 256 ^ 8 % 2 ^ 64 / 2 ^ (8 * t) % 256 := by
    have := congrArg Fin.val (congrFun e ⟨t, by omega⟩)
    simp only [Nat.zero_add] at this
    rwa [flow_at _ _ ht, flow_at _ _ ht, List.drop_left' hπ, List.drop_left' hπ, number_le, number_le] at this
  have a := g 0 (by decide); have b := g 1 (by decide); have c := g 2 (by decide)
  norm_num at a b c h2
  omega
theorem stampsDiffer : StampsDiffer := ⟨outsideCount, callsCount, lawsCount, counts_differ⟩

end Refine.StatelessKeygen.Witness
