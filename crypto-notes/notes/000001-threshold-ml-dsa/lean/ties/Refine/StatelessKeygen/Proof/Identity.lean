import Refine.StatelessKeygen.Statement.Bodies
import Refine.Stateless.Proof.KeysImport
import Refine.Mldsa.Main
/-! # The keys that an identity secret gives -/
noncomputable section
namespace Refine.StatelessKeygen.Identity
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust Classical
open Refine.Mldsa nunatak_stateless_identity
open Refine.Nunatak (Clears array_zeroize_spec vec_zeroize_spec)

instance bytesClear : Clears (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes) := ⟨fun _ => .ret trivial⟩
theorem secret_length {xi k} (e : Fips204.keyGen Fips204.ml65 Fips204.real used xi = some k) : k.2.length = 4032 := by
  simp only [Fips204.keyGen, Fips204.keyGenInternal, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
  obtain ⟨A, -, ⟨s1, s2⟩, -, rfl⟩ := e
  have cut (x : Bytes) (i n : ℕ) (hi : i + n ≤ 128) : (Fips204.part (Fips204.real.h x 128) i n).length = n := by
    rw [Fips204.part, List.length_take, List.length_drop, Fips204.h_length]; omega
  exact (Fips204.skEncode_length _ (cut _ _ _ (by omega)) (cut _ _ _ (by omega)) (Fips204.h_length ..)).trans (by decide)
theorem expand_spec (secret : Slice U8) : ext.expand secret ⦃ r =>
    r.map (fun x => (bytes x.1.val, bytes x.2.val)) = keysOf (bytes secret.val) ∧ ∀ x ∈ r, x.2.val.length = 4032 ⦄ := by
  obtain ⟨-, len, -⟩ := Fips204.Main.lengths
  simp only [Prod.mk.injEq] at len
  have n0 : ext.ID_SECRET_LEN.val = 32 := by unfold ext.ID_SECRET_LEN; rfl
  have n1 : ext.ID_SK_LEN.val = 4032 := by unfold ext.ID_SK_LEN; rfl
  have n2 : ext.ID_PK_LEN.val = 1952 := by unfold ext.ID_PK_LEN; rfl
  unfold ext.expand
  dsimp only
  split
  · have : secret.val.length ≠ 32 := by scalar_tac
    simp [keysOf, this]
  have ls : secret.val.length = 32 := by scalar_tac
  simp only [Array.to_slice_mut, lift, bind_tc_ok, Std.uncurry_apply_pair]
  step as ⟨s, es⟩
  step as ⟨pk, hp, lp⟩
  step as ⟨sk, hs, lk⟩
  simp only [alloc.vec.Vec.deref_mut, bind_tc_ok, Std.uncurry_apply_pair]
  obtain ⟨⟨b, p, k⟩, e, h1, -, h3⟩ := spec_imp_exists
    (keygen_spec .MlDsa65 ((Array.repeat 32#usize 0#u8).from_slice s) pk.slice sk.slice)
  have lp' : pk.slice.val.length = (par .MlDsa65).pkLen := (lp.trans n2).trans (by simp only [par]; omega)
  have lk' : sk.slice.val.length = (par .MlDsa65).skLen := (lk.trans n1).trans (by simp only [par]; omega)
  rw [Array.from_slice_val _ _ (by rw [es]; exact ls), es] at h1 h3
  simp only [lp', lk', true_and] at h1 h3
  show (mldsa.sign.keygen _ _ pk.slice sk.slice >>= _) ⦃ _ ⦄
  rw [e, bind_tc_ok, keysOf, bytes_length, if_pos ls, show Fips204.ml65 = par .MlDsa65 from rfl]
  simp only [Std.uncurry_apply_pair]
  step
  cases b
  · simp only [Bool.false_eq_true, if_false]
    step
    exact ⟨(Option.not_isSome_iff_eq_none.1 fun g => Bool.false_ne_true (h1.2 g)).symm, nofun⟩
  · simp only [if_true]
    step
    exact ⟨(h3 rfl).symm, fun _ h => by cases h; exact (bytes_length _).symm.trans (secret_length (h3 rfl))⟩

end Refine.StatelessKeygen.Identity
