import Refine.MoulinCore.Proof.Fips.OnBytes
import Refine.MoulinCore.Proof.All.Wit
open Common Common.ExpandA Moulin Moulin.Proof MoulinMajority
/-! # A witness for the claims on bytes -/
noncomputable section
namespace Refine.MoulinCore
open Rust hiding span_loop slice_eq array_eq usize_big
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Shared.Games moulin_core Refine.Moulin Finset Refine.MoulinCore.Keccak
open Refine.Moulin.Fips

theorem ball0 (y) : (Fips204.sampleInBall Fips204.ml65 (xof ⟨0, 0, 0, 0, 0⟩) ⟨256, 0, 448, 0⟩ y).isSome := by
  have : Fips204.sampleInBall Fips204.ml65 (xof ⟨0, 0, 0, 0, 0⟩) ⟨256, 0, 448, 0⟩ y =
    Fips204.sampleInBall Fips204.ml65 ⟨fun _ _ => 0, fun _ _ => 0⟩ ⟨256, 0, 448, 0⟩ [] := rfl
  rw [this]; decide +kernel

theorem onBytes_met : OnBytesMet := by
  let X : moulin_core.Ext := ⟨0, 0, 0, 0, 0⟩
  have hH : X.H = fun _ => 0 := rfl
  have hA : Expands X (Rust.fixed 32 (arr 32#usize 0).val) fun _ _ => Rust.Ntt.intt (rej 0) := fun r s =>
    ⟨0, fun _ => rfl, by decide +kernel, (Rust.Ntt.ntt_intt _).symm⟩
  generalize (fun _ _ => Rust.Ntt.intt (rej 0) : Mat) = A at hA
  obtain ⟨m, em, hm⟩ := spec_imp_exists (expand_spec (arr 32#usize 0) hA)
  obtain ⟨t, ht⟩ : ∃ t : alloc.vec.Vec U32, Below q t.val (0 : Vec 6 Fq) :=
    ⟨⟨short (List.replicate 1536 0#u32) (by rw [List.length_replicate]; decide)⟩, by
      rw [Code.vec_mk_val, short_val, Below, nats, List.map_replicate]
      exact (List.ofFn_const (6 * 256) 0).symm⟩
  obtain ⟨k, ek, hk⟩ := spec_imp_exists (Moulin.Fips.new_spec hm ht)
  obtain ⟨z, hz⟩ : ∃ z : Slice I64, IntsAre z.val (0 : Vec 5 ℤ) :=
    ⟨short (List.replicate 1280 0#i64) (by rw [List.length_replicate]; decide), by
      rw [short_val, IntsAre, ints, List.map_replicate]
      exact (List.ofFn_const (5 * 256) 0).symm⟩
  have mz : modq (0 : Vec 5 ℤ) = 0 := funext fun _ => Int.cast_zero
  let pk : PK := ⟨Rust.fixed 32 (arr 32#usize 0).val, A, high 0⟩
  let v : Vec 6 (ZMod 16) := fun i => useHint false (nearOf X.H pk (take 48 0) 0 i) + if i = 0 then 1 else 0
  obtain ⟨w1, h1⟩ := exists_words v
  have c0 : bytes (arr 48#usize 0).val = take 48 0 := by rw [bytes_arr]; decide +kernel
  have m0 : bytes (arr 64#usize 0).val = take 64 0 := by rw [bytes_arr]; decide +kernel
  have c1 : bytes (arr 48#usize 1).val ≠ take 48 0 := by rw [bytes_arr]; decide +kernel
  have l1 : (bytes (arr 48#usize 1).val).length = 48 := by rw [bytes_arr, List.length_ofFn]; rfl
  have cz (i) : -524288 < centred (0 : Vec 5 Fq) i ∧ centred (0 : Vec 5 Fq) i ≤ 524288 := by simp [centred]
  have hs : hintedSig X.H pk (take 48 0) 0 v = ⟨take 48 0, 0, fun i => decide (i = 0)⟩ := by
    rw [hintedSig]
    refine congrArg _ (funext fun i => decide_eq_decide.2 ?_)
    simp only [v, ne_eq, left_eq_add]
    split <;> simp [*]
    decide
  have one : #{i : Fin (6 * 256) | decide (i = 0) = true} = 1 := by simp [filter_eq']
  obtain ⟨r, er, hr⟩ := spec_imp_exists (signature_spec hk (arr 64#usize 0) (arr 48#usize 0) hz (fun _ => by simp) h1)
  dsimp only at hr
  rw [c0, mz, hs, if_pos ⟨one.le.trans (by decide), (accepts_zero ..).2 rfl⟩] at hr
  obtain ⟨sig, rfl, es⟩ := Option.map_eq_some_iff.1 hr
  let s : Sig := ⟨bytes (arr 48#usize 1).val, 0, fun _ => false⟩
  have back : sigOf (sigEncode s) = some s := sigOf_sigEncode l1 cz (by simp [s])
  obtain ⟨bad, eb⟩ : ∃ b : Slice U8, bytes b.val = sigEncode s :=
    ⟨short (unbytes (sigEncode s)) (by rw [unbytes_length, sigEncode_length l1]; decide), by rw [short_val, bytes_unbytes]⟩
  have hmu (M) : bytes (arr 64#usize 0).val = muOf X.H pk M := m0
  refine ⟨X, k, _, A, 0, arr 64#usize 0, arr 48#usize 0, z, w1, 0, v, ⟨256, 0, 448, 0⟩, sig, bad, hk, hz, fun _ => by simp, h1, hmu, hA, le_rfl, le_rfl,
    ball0, er, by rw [eb, back]; rfl, fun M => ⟨?_, ?_⟩⟩
  · obtain ⟨r, e, h⟩ := spec_imp_exists (Bytewise.onBytes.signature X k _ A 0 (arr 64#usize 0) (arr 48#usize 0) z w1 0 v (bytes M.val) ⟨256, 0, 448, 0⟩ hk hz
      (fun _ => by simp) h1 (hmu _) hA le_rfl le_rfl (ball0 _))
    rw [er] at e
    have e2 : some sig = r := by simpa using e
    exact h sig (by rw [← e2]; rfl)
  · obtain ⟨b, e, hb⟩ := spec_imp_exists (verifies_spec hk M bad)
    obtain ⟨b', e', hb'⟩ := spec_imp_exists (Bytewise.onBytes.verifies X k _ A 0 M bad ⟨256, 0, 448, 0⟩ hk hA le_rfl le_rfl (ball0 _))
    rw [e] at e'
    obtain rfl : b = b' := by simpa using e'
    intro a
    obtain ⟨s', m', a'⟩ := hb.1 (hb'.2 a)
    rw [eb, back, Option.mem_def, Option.some.injEq] at m'
    exact c1 ((accepts_zero ..).1 (m' ▸ a' :))
end Refine.MoulinCore
