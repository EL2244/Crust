import Refine.Nunatak.Statement.Keygen
import Refine.Nunatak.Proof.BodiesLoops
import Rust.Std.Spec
/-! # The premises of key generation can be met: streams of zeros, constant hashes and the crate's own samplers -/
noncomputable section
namespace Refine.Nunatak.Keygen.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust _root_.Nunatak.Engine.Keygen
def s0 : mldsa.keccak.Stream := ⟨Array.repeat 25#usize 0#u64, 8#usize, 0#usize, 0#usize⟩
theorem g0 : Refine.Mldsa.Gives s0 (fun _ => 0) 0 := by
  have e : ∀ Z, Fips204.Keccak.keccakP 0 Z = Z := fun Z => Fips204.Keccak.keccakP_form (Nat.zero_le _) Z
  have e' : Fips204.Keccak.keccakP 0 = id := funext e
  refine ⟨⟨by decide, by decide, by decide⟩, by decide, by decide, Refine.Mldsa.st s0.state, 0, fun j => ?_, rfl, rfl⟩
  show (0 : Fin 256) = Fips204.Keccak.readByte ((Fips204.Keccak.keccakP 0)^[j / 8] _) (j % 8)
  rw [e', Function.iterate_id]
  have : j % 8 < 8 := Nat.mod_lt _ (by decide)
  generalize j % 8 = k at this
  interval_cases k <;> decide
def zA (N : Usize) : Std.Array U8 N := Array.repeat N 0#u8
def zV : alloc.vec.Vec U8 := .from (List.replicate 1568 0#u8) (by rw [List.length_replicate]; scalar_tac)
theorem zV_len : zV.val.length = 1568 := by unfold zV; rw [alloc.vec.Vec.from_val, List.length_replicate]
attribute [irreducible] zV
def z11 : Std.Array U32 11#usize := Array.repeat 11#usize 0#u32
def p11 : Std.Array U32 11#usize := z11.set 1#usize 1#u32
def XX (K : nunatak.Ext) : nunatak.Ext := { K with
  hash_stream := fun _ _ _ _ => ok s0, hash_sid := fun _ => ok (zA _), hash_digest := fun _ _ => ok (zA _),
  hash_mac := fun _ _ _ => ok (zA _),
  hash_oracle_residues := fun _ _ n => ok (.from (List.replicate n.val z11) (by simp; scalar_tac)),
  hash_coin_head := fun _ _ => ok (zA _), hash_point_residues := fun _ _ => ok p11,
  hash_hedge := fun _ _ _ => ok (zA _), hash_coins := fun _ _ => ok (zA _),
  ext_EK_LEN := ok 1568#usize, ext_CT_LEN := ok 1568#usize, ext_public_key := fun _ => ok zV,
  ext_encapsulate := fun _ _ => ok (some (zV, ⟨zA _⟩)), ext_decapsulate := fun _ _ => ok (some ⟨zA _⟩),
  hash_below_q := nunatak_hash.hash.below_q, hash_below := nunatak_hash.hash.below }
def HH : Keygen.Hashes where
  str _ _ _ _ := fun _ => 0
  sha _ := bytes (zA 64#usize).val
  digest _ _ := bytes (zA 64#usize).val
  mac _ _ _ := fun _ => 0
  weights _ _ _ := fq z11
  head _ _ := bytes (zA 32#usize).val
  point _ _ := fq p11
  hedge _ _ _ := bytes (zA 32#usize).val
  coins _ _ := bytes (zA 32#usize).val
  publicKey _ := bytes zV.val
  encaps _ _ := some (bytes zV.val, bytes (zA 32#usize).val)
  decaps _ _ := bytes (zA 32#usize).val
theorem runs (K : nunatak.Ext) : @Keygen.Runs (XX K) HH := by
  refine @Keygen.Runs.mk (XX K) HH ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro k s l n; exact (spec_ok _).2 g0
  · intro x; exact (spec_ok _).2 rfl
  · intro k x; exact (spec_ok _).2 rfl
  · intro k l d; exact (spec_ok _).2 (by show bytes (zA 32#usize).val = List.ofFn fun _ : Fin 32 => (0 : Fin 256); decide)
  · intro s g n hn
    refine (spec_ok _).2 ⟨by simp, fun j h => ?_⟩
    have : (alloc.vec.Vec.from (List.replicate n.val z11) (by simp; scalar_tac)).val[j] = z11 := by simp
    rw [this]
    exact ⟨by intro i hi; interval_cases i <;> decide, rfl⟩
  · intro s g; exact (spec_ok _).2 rfl
  · intro s x
    refine (spec_ok _).2 ⟨by intro i hi; interval_cases i <;> decide, rfl, ?_⟩
    rintro ⟨k, hlt, hk⟩
    have e : fqReading.nd k = fqOf fun i => if i = 0 then (k : Fq) else 0 := by
      simp only [fqReading, FieldQ.nodes, field, dif_pos hlt]; simp [fqOf, Fin.sum_univ_succ]
    have := congrFun (fqOf_injective (e.symm.trans hk)) 1
    simp only [show (1 : Fin 11) ≠ 0 by decide, if_false] at this
    have h1 : ((p11.val[(1 : Fin 11).val]!).val) = 1 := by decide
    rw [h1] at this
    exact absurd this (by simp)
  · intro a b c; exact (spec_ok _).2 rfl
  · intro a b; exact (spec_ok _).2 rfl
  · exact ⟨rfl, rfl⟩
  · intro a; exact (spec_ok _).2 (show bytes zV.val = bytes zV.val ∧ _ from ⟨Eq.refl _, zV_len⟩)
  · intro a b; exact (spec_ok _).2 ⟨rfl, by intro y hy; cases hy; exact zV_len⟩
  · intro a b _; exact (spec_ok _).2 ⟨_, rfl, rfl⟩
  · intro s f i hs hf
    have := hash_below_q_spec s hs
    rw [if_pos hf] at this
    exact this
  · intro s f i hs hf
    have := hash_below_spec s hs 3#u32 3#u32
    exact (if_pos hf).mp this
  · intro k s n m
    exact ⟨fun k _ => ⟨0, by simp [Rule.masked, HH]⟩, fun _ _ k _ => ⟨0, by simp [Rule.modq, HH, q]⟩⟩
theorem kem_ok (own) : KemAgrees HH own := fun _ _ _ => ⟨_, rfl, rfl⟩
/-- Runs and KemAgrees hold together. -/
def Met : Prop := ∀ K : nunatak.Ext, ∃ (X : nunatak.Ext) (H : Keygen.Hashes), @Keygen.Runs X H ∧ ∀ own, KemAgrees H own
theorem met : Met := fun K => ⟨XX K, HH, runs K, kem_ok⟩

end Refine.Nunatak.Keygen.Witness
