import Refine.Stateless.Proof.Bodies
import Refine.Stateless.Proof.GameKeys
import Refine.Nunatak.Witness.Outside
/-! # Outside calls exist for each choice of the values that a party expands -/
noncomputable section
namespace Refine.Stateless.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust _root_.Stateless _root_.Stateless.Sessions
open Refine.Nunatak (Rule RustTag)
open Refine.Nunatak.Witness (exF exG exTag exNonce ltq)

theorem exMasks (x : AttemptPiece) : ∃ r : alloc.vec.Vec I32 × alloc.vec.Vec I32 × alloc.vec.Vec U8,
    IsMasks r.1.val r.2.1.val r.2.2.val x := by
  obtain ⟨a, ha⟩ := exG (maskOf x) (by norm_num) fun i => by have := (x.1 i).isLt; unfold maskOf; omega
  obtain ⟨b, hb⟩ := exG (mask'Of x) (by norm_num) fun i => by have := (x.2.1 i).isLt; unfold mask'Of; omega
  obtain ⟨d, hd⟩ := exF .U8 (fun i => (x.2.2 i).val) (by norm_num) fun i => lt_trans (Fin.isLt _) (by decide)
  exact ⟨(a, b, d), ha, hb, hd⟩
theorem exLasting (y : (Poly → Fin 9 → Fin 256 → Fq) × (Poly → Fin 256 → Tag)) :
    ∃ r : alloc.vec.Vec U32 × alloc.vec.Vec RustTag, IsRows r.1.val y.1 ∧ IsLasting r.2.val y.2 := by
  obtain ⟨a, ha⟩ := exF .U32 (n := 25344) (fun j => (y.1 (Code.polyAt (j % 2816 / 256)) (.ofNat _ (j / 2816)) (.ofNat _ j)).val)
    (by norm_num) fun _ => ltq _
  obtain ⟨b, hb⟩ := Code.exists_lasting y.2
  obtain ⟨la, ha⟩ := Nunatak.nats_iff.1 ha
  refine ⟨(a, b), ⟨la, fun p r k => ?_⟩, hb⟩
  have := Code.place_lt p; have := r.isLt; have := k.isLt
  refine (ha ⟨2816 * r.val + 256 * place p + k.val, by omega⟩).trans ?_
  have e1 : (2816 * r.val + 256 * place p + k.val) % 2816 / 256 = place p := by omega
  have e2 : Fin.ofNat 9 ((2816 * r.val + 256 * place p + k.val) / 2816) = r := Fin.ext (by simp only [Fin.val_ofNat]; omega)
  have e3 : Fin.ofNat 256 (2816 * r.val + 256 * place p + k.val) = k := Fin.ext (by simp only [Fin.val_ofNat]; omega)
  simp only [e1, e2, e3, Code.polyAt_place]

/-- A stream of zeros: a sponge of no rounds on the zero state. -/
def zeros : mldsa.keccak.Stream := ⟨Array.repeat 25#usize 0#u64, 8#usize, 0#usize, 0#usize⟩
theorem zeros_gives : Mldsa.Gives zeros (fun _ => 0) 0 := by
  have e : Fips204.Keccak.keccakP 0 = id := funext fun A => Fips204.Keccak.keccakP_form (n := 0) (by decide) A
  refine ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, Mldsa.st zeros.state, 0, fun j => ?_, rfl, rfl⟩
  have h : ∀ i < 8, Fips204.Keccak.readByte (Mldsa.st zeros.state) i = 0 := by decide +kernel
  show 0 = Fips204.Keccak.readByte ((Fips204.Keccak.keccakP 0)^[j / 8] _) (j % 8)
  rw [e, Function.iterate_id, id, h _ (Nat.mod_lt _ (by norm_num))]
/-- A stream of ones. -/
def ones : mldsa.keccak.Stream := ⟨Array.repeat 25#usize 72340172838076673#u64, 8#usize, 0#usize, 0#usize⟩
theorem ones_gives : Mldsa.Gives ones (fun _ => 1) 0 := by
  have e : Fips204.Keccak.keccakP 0 = id := funext fun A => Fips204.Keccak.keccakP_form (n := 0) (by decide) A
  refine ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, Mldsa.st ones.state, 0, fun j => ?_, rfl, rfl⟩
  have h : ∀ i < 8, Fips204.Keccak.readByte (Mldsa.st ones.state) i = 1 := by decide +kernel
  show 1 = Fips204.Keccak.readByte ((Fips204.Keccak.keccakP 0)^[j / 8] _) (j % 8)
  rw [e, Function.iterate_id, id, h _ (Nat.mod_lt _ (by norm_num))]
/-- Calls that give the values of O, with views of zeros and streams of ones, on the samplers of the three-party crate. -/
@[reducible] def ext (O : Oracles) : nunatak_stateless.Ext where
  toExt := Nunatak.made (Nunatak.Witness.ext Nunatak.realOracles)
  oracle_prf _ _ _ := ok ones
  oracle_view _ _ := ok (arr 64#usize 0)
  oracle_coin_point _ := ok (arr 32#usize 0)
  oracle_view_at _ _ _ := ok (arr 64#usize 0)
  oracle_lasting k d v w := ok (exLasting (O.lasting (bytes k.val) (bytes d.val) v.val w.val)).choose
  oracle_RULES := ok 1#u32
  oracle_derive _ _ _ := ok (arr 32#usize 0)
  oracle_mac k p x := ok (arr 32#usize (O.mac (bytes k.val) (bytes p.val) (bytes x.val)))
  oracle_nonce_piece k d m ν := ok (exNonce (O.nonce (bytes k.val) (bytes d.val) (bytes m.val) ν.val)).choose
  oracle_attempt_piece k d m ν a := ok (exMasks (O.attempt (bytes k.val) (bytes d.val) (bytes m.val) ν.val a.val)).choose
  oracle_item_mask k d m i p w :=
    ok (exTag (O.mask (bytes k.val) (bytes d.val) (bytes m.val) (bytes i.val) p.val w.val)).choose

theorem runs (O : Oracles) : @Runs (ext O) O := @Runs.mk (ext O) O (fun _ _ _ _ _ => (spec_ok _).2 (bytes_arr _ _))
  (fun _ _ _ _ => (spec_ok _).2 (exNonce _).choose_spec) (fun _ _ _ _ _ => (spec_ok _).2 (exMasks _).choose_spec)
  (fun _ _ _ _ => (spec_ok _).2 (exLasting _).choose_spec) (fun _ _ _ _ _ _ _ => (spec_ok _).2 (exTag _).choose_spec)
  (fun _ _ _ _ => (spec_ok _).2 trivial) (fun _ _ _ _ _ => (spec_ok _).2 trivial)
  fun _ _ _ _ _ => (spec_ok _).2 ⟨_, ones_gives⟩
theorem draws (O : Oracles) : @Draws (ext O) ⟨0, 1⟩ := @Draws.mk (ext O) ⟨0, 1⟩ (fun _ _ _ _ => (spec_ok _).2 (bytes_arr _ _))
  (fun _ _ _ _ _ => (spec_ok _).2 ones_gives)
  ⟨fun _ _ _ _ _ => (spec_ok _).2 trivial, fun _ => (spec_ok _).2 trivial, (spec_ok _).2 trivial⟩
  (fun s d n => spec_mono (Nunatak.coins.oracleWords s d n) fun _ g => by simpa using congrArg List.length g)
  (fun s _ _ v hs hv => Nunatak.hash_uniform_spec s hs v hv)
  fun _ _ _ _ _ _ => ⟨0, (by decide : 1 + 256 * 1 + 65536 * (1 % 128) < q)⟩
/-- The game has outside calls, and for each O some calls meet Runs and Draws together. -/
theorem outside : Nonempty Code.Outside ∧ ∀ O, ∃ X T, @Runs X O ∧ @Draws X T ∧ ∀ k p x n, T.prf k p x n ≠ 0 :=
  ⟨⟨⟨ext, runs⟩⟩, fun O => ⟨ext O, _, runs O, draws O, fun _ _ _ _ => (by decide : (1 : Fin 256) ≠ 0)⟩⟩

end Refine.Stateless.Witness
