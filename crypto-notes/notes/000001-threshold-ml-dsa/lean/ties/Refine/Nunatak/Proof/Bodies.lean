import Refine.Nunatak.Proof.BodiesFills
import Refine.Nunatak.Proof.Wipe
/-! # The hashes and the expansions of src/hash.rs -/
noncomputable section
namespace Refine.Nunatak
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust Refine.Mldsa Classical _root_.Nunatak
  Nunatak.Protocol
open Fips204.Keccak (kmacXof256 cshake256 sha3 leftEncode spongeP)

theorem cast64 (l : Slice U8) : (UScalar.cast .U64 l.len).val = (bytes l.val).length := by
  rw [bytes_length]; simp
theorem read_sha3 (M : Bytes) : read (spongeP 72 24 0x06 M) 0 64 = sha3 64 M := by
  simp only [Mldsa.read, sha3, Nat.zero_add, Fips204.Keccak.sponge_eq_spongeP]
theorem read_ofFn (f : Flow) (n : ℕ) : read f 0 n = .ofFn fun i : Fin n => f i := by
  unfold Mldsa.read; simp only [Nat.zero_add]
/-- A squeeze into an array of N bytes. -/
theorem squeeze_array {N : Usize} {f : Flow} {i : ℕ} (s : mldsa.keccak.Stream) (hs : Mldsa.Gives s f i) (a : Std.Array U8 N) :
    mldsa.keccak.Stream.squeeze s a.to_slice ⦃ t y => bytes (a.from_slice y).val = read f i N.val ∧
      Mldsa.Gives t f (i + N.val) ⦄ := by
  have l : a.to_slice.val.length = N.val := by simp
  refine spec_mono (squeeze_spec s _ hs) ?_
  rintro ⟨t, y⟩ ⟨ly, hy, g⟩
  rw [l] at ly hy g
  exact ⟨by rw [Array.from_slice_val _ _ ly]; exact hy, g⟩

theorem to_slice_val {α : Type} {N : Usize} (a : Std.Array α N) : a.to_slice.val = a.val := by simp
theorem make_val {α : Type} (N : Usize) (l : List α) (h) : (Array.make N l h).val = l := by simp
theorem relabel {α : Type} {P : α → Prop} {a : α} (b : α) (h : P a) (e : a = b) : P b := e ▸ h

@[step] theorem stream_body (k s l n) : nunatak_hash.hash.stream k s l n ⦃ r =>
    Mldsa.Gives r (prf (bytes k.val) (bytes s.val) (bytes l.val) n.val) 0 ⦄ := by
  unfold nunatak_hash.hash.stream
  simp only [Std.lift, bind_tc_ok]
  step as ⟨x, hx⟩
  rw [to_slice_val, to_slice_val, make_val] at hx
  replace hx := relabel (P := fun S => Took x 136 24 4 (kmacHead _ S)) (ascii "nunatak/prf") hx (by decide)
  step as ⟨x1, h1⟩
  step as ⟨x2, h2⟩
  step as ⟨x3, h3⟩
  step as ⟨x4, h4⟩
  step as ⟨r, hr⟩
  rw [to_slice_val, to_slice_val, cast64, u32_to_le] at hr
  rw [prf, ← kmac_eq]
  simpa only [List.append_assoc] using hr
theorem mac_body (k l d) : nunatak_hash.hash.mac k l d ⦃ r =>
    bytes r.val = .ofFn (realOracles.mac (bytes k.val) (bytes l.val) (bytes d.val)) ⦄ := by
  unfold nunatak_hash.hash.mac
  simp only [Std.lift, bind_tc_ok, Array.to_slice_mut]
  step as ⟨x, hx⟩
  rw [to_slice_val, to_slice_val, make_val] at hx
  replace hx := relabel (P := fun S => Took x 136 24 4 (kmacHead _ S)) (ascii "nunatak/mac") hx (by decide)
  step as ⟨x1, h1⟩
  step as ⟨x2, h2⟩
  step as ⟨x3, h3⟩
  step as ⟨r, hr⟩
  rw [cast64, List.append_assoc (kmacHead _ _), List.append_assoc (kmacHead _ _), kmac_eq] at hr
  step with squeeze_array r hr as ⟨t, y, hy, _⟩
  exact hy.trans (read_ofFn _ 32)
theorem sid_body (x) : nunatak_hash.hash.sid x ⦃ r => bytes r.val = sha3 64 (bytes x.val) ⦄ := by
  unfold nunatak_hash.hash.sid
  step as ⟨x0, h0⟩
  step as ⟨x1, h1⟩
  step as ⟨r, hr⟩
  rw [hr, List.nil_append, read_sha3]
theorem pad_name_body (s x) : nunatak_hash.hash.pad_name s x ⦃ r => bytes r.val = sha3 64 (bytes s.val ++ bytes x.val) ⦄ := by
  unfold nunatak_hash.hash.pad_name
  simp only [Std.lift, bind_tc_ok]
  step as ⟨x0, h0⟩
  step as ⟨x1, h1⟩
  step as ⟨x2, h2⟩
  step as ⟨r, hr⟩
  rw [hr, List.nil_append, read_sha3, to_slice_val]
theorem coin_body (s x) : nunatak_hash.hash.coin s x ⦃ r => Mldsa.Gives r (coinFlow (bytes s.val) (bytes x.val)) 0 ⦄ := by
  unfold nunatak_hash.hash.coin
  simp only [Std.lift, bind_tc_ok]
  step as ⟨x0, h0⟩
  rw [to_slice_val, make_val] at h0
  replace h0 := relabel (P := fun S => Took x0 136 24 4 (cshakeHead [] S)) (ascii "nunatak/coin") h0 (by decide)
  step as ⟨x1, h1⟩
  step as ⟨x2, h2⟩
  step as ⟨r, hr⟩
  rwa [to_slice_val, List.append_assoc (cshakeHead _ _), labelled_eq _ _ (by decide)] at hr
theorem weights_body (s) : nunatak_hash.hash.weights s ⦃ r => Mldsa.Gives r (weightFlow (bytes s.val)) 0 ⦄ := by
  unfold nunatak_hash.hash.weights
  simp only [Std.lift, bind_tc_ok]
  step as ⟨x0, h0⟩
  rw [to_slice_val, make_val] at h0
  replace h0 := relabel (P := fun S => Took x0 136 24 4 (cshakeHead [] S)) (ascii "nunatak/weights") h0 (by decide)
  step as ⟨x1, h1⟩
  step as ⟨r, hr⟩
  rwa [to_slice_val, labelled_eq _ _ (by decide)] at hr
theorem digest_body (k x) : nunatak_hash.hash.digest k x ⦃ r =>
    bytes r.val = read (kmacXof256 (bytes k.val) (bytes x.val) (ascii "nunatak/digest")) 0 64 ⦄ := by
  unfold nunatak_hash.hash.digest
  simp only [Std.lift, bind_tc_ok, Array.to_slice_mut]
  step as ⟨x0, h0⟩
  rw [to_slice_val, to_slice_val, make_val] at h0
  replace h0 := relabel (P := fun S => Took x0 136 24 4 (kmacHead _ S)) (ascii "nunatak/digest") h0 (by decide)
  step as ⟨x1, h1⟩
  step as ⟨r, hr⟩
  rw [kmac_eq] at hr
  step with squeeze_array r hr as ⟨t, y, hy, _⟩
  exact hy
/-- The stream under a label of the crate. -/
theorem toFlow (purpose : String) {r k s n} {N : Usize} {l : List U8} {h}
    (g : Mldsa.Gives r (prf k s (bytes (Array.make N l h).to_slice.val) n) 0) (e : bytes l = ascii ("nunatak/" ++ purpose)) :
    Mldsa.Gives r (flow purpose k s n) 0 := by
  rwa [to_slice_val, make_val, e] at g
instance : Clears (nunatak_hash.zeroize.Zeroize.Blanket nunatak_hash.U8.Insts.ZeroizeDefaultIsZeroes) :=
  ⟨fun _ => .ret trivial⟩
theorem hedge_body (seed clock k) : nunatak_hash.hash.hedge seed clock k ⦃ r => bytes r.val = read (cshake256 (ascii "nunatak/hedge")
    (bytes seed.val ++ le 8 clock.val ++ read (flow "nonce-hedge" (bytes k.val) (List.replicate 64 0) 0) 0 32)) 0 32 ⦄ := by
  unfold nunatak_hash.hash.hedge
  simp only [Std.lift, bind_tc_ok, Array.to_slice_mut]
  step as ⟨r, hr⟩
  replace hr := toFlow "nonce-hedge" hr (by decide)
  have z : bytes (Array.repeat 64#usize 0#u8).val = List.replicate 64 0 := by simp [Array.repeat, bytes]; decide
  rw [z] at hr
  step with squeeze_array r hr as ⟨t, y, hy, _⟩
  step as ⟨x0, h0⟩
  rw [to_slice_val, make_val] at h0
  replace h0 := relabel (P := fun S => Took x0 136 24 4 (cshakeHead [] S)) (ascii "nunatak/hedge") h0 (by decide)
  step as ⟨x1, h1⟩
  step as ⟨x2, h2⟩
  step as ⟨x3, h3⟩
  step as ⟨o, ho⟩
  step as ⟨_⟩
  rw [ho, to_slice_val, to_slice_val, to_slice_val, u64_to_le, hy, List.append_assoc (cshakeHead _ _),
    List.append_assoc (cshakeHead _ _), labelled_eq _ _ (by decide)]
theorem coins_body (own ek) : nunatak_hash.hash.coins own ek ⦃ r =>
    bytes r.val = read (cshake256 (ascii "nunatak/kem-coins") (bytes own.val ++ bytes ek.val)) 0 32 ⦄ := by
  unfold nunatak_hash.hash.coins
  simp only [Std.lift, bind_tc_ok]
  step as ⟨x0, h0⟩
  rw [to_slice_val, make_val] at h0
  replace h0 := relabel (P := fun S => Took x0 136 24 4 (cshakeHead [] S)) (ascii "nunatak/kem-coins") h0 (by decide)
  step as ⟨x1, h1⟩
  step as ⟨x2, h2⟩
  step as ⟨o, ho⟩
  rw [ho, to_slice_val, List.append_assoc (cshakeHead _ _), labelled_eq _ _ (by decide)]
theorem hashes : Hashes :=
  ⟨stream_body, sid_body, pad_name_body, coin_body, weights_body, digest_body, mac_body, hedge_body, coins_body⟩

end Refine.Nunatak
