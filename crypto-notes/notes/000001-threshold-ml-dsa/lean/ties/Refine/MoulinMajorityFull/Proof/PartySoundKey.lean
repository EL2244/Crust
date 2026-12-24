import Refine.MoulinMajorityFull.Proof.KeyShareKey
open Common
open Rust
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Aeneas.Std.WP Result Shared.Games moulin_majority_full
namespace SoundKey

theorem below_exists {n : ℕ} (x : Fin n → Fq) (hn : n ≤ Usize.max) : ∃ v : alloc.vec.Vec U32, Rust.Below q v.val x := by
  refine ⟨alloc.vec.Vec.from (List.ofFn fun i => (⟨BitVec.ofNat 32 (x i).val⟩ : U32)) (by simpa using hn), ?_⟩
  simp only [Rust.Below, alloc.vec.Vec.from_val, nats, List.map_ofFn]
  congr 1; funext i
  show (BitVec.ofNat 32 (x i).val).toNat = (x i).val
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt ((ZMod.val_lt (x i)).trans (by decide))

theorem usize_32 : 2 ^ 32 - 1 ≤ Usize.max := by have := Usize.bounds_eq; scalar_tac

theorem key_exists (X : Tables) (rho : Shared.Gauss.Key) (T : Vec 6 Fq) : ∃ k : fips.PublicKey, KeyIs X k rho T := by
  have hu := usize_32
  obtain ⟨e, he⟩ := below_exists (Fips.nttVec (Fips.flat (X.ora (.a rho)))) (by omega)
  obtain ⟨t, ht⟩ := below_exists T (by omega)
  have hm : MatrixIs ⟨arr 32#usize rho, e⟩ rho (X.ora (.a rho)) := ⟨fixed_arr 32#usize rho, he⟩
  obtain ⟨k, -, hk⟩ := spec_imp_exists (Fips.new_spec hm ht)
  exact ⟨k, hk⟩

theorem fits_len {r : Bytes} (h : CommitteeFits r) : r.length ≤ Usize.max := by
  have := usize_32; have := h.length; have := h.most; omega

def committeeOf (r : Bytes) (h : CommitteeFits r) : key_share.Committee :=
  alloc.vec.Vec.from (unbytes r) (by simpa [unbytes] using fits_len h)
theorem committeeOf_val (r : Bytes) (h : CommitteeFits r) : bytes (committeeOf r h).val = r := by
  simp [committeeOf, alloc.vec.Vec.from_val]

end SoundKey
end Refine.MoulinMajorityFull
