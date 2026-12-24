import Sylvanite.Proof.Impl.Tokens.Table
import Sylvanite.Gen.Tokens.Kind
/-! What two small functions compute. -/
open Aeneas Aeneas.Std sylvanite_tokens sylvanite_core
namespace Sylvanite.Impl.Tok
open Sylvanite.Tok

theorem parameters_eq (v : U16) : kind.parameters v =
    .ok (if v.val % 16 = 3 then suites.V192 else if v.val % 16 = 4 then suites.V192T else suites.B192).pd := by
  have e : (v &&& 15#u16).val = v.val % 16 := by
    rw [UScalar.val_and]; exact Nat.and_two_pow_sub_one_eq_mod v.val 4
  unfold kind.parameters
  simp only [lift, bind_tc_ok]
  split
  · rename_i h; rw [if_pos (by rw [← e, h]; rfl)]
  · rename_i h; rw [if_neg (by rw [← e, h]; decide), if_pos (by rw [← e, h]; rfl)]
  · rename_i h₁ h₂
    rw [if_neg (c := _ = 3) fun c => h₁ (UScalar.eq_of_val_eq (e.trans c)),
      if_neg (c := _ = 4) fun c => h₂ (UScalar.eq_of_val_eq (e.trans c))]

/-- The first four bytes of SHA-256 of the key and the item. -/
theorem hash_eq (key x : A32) : table.hash key x ⦃ h =>
    let d : ℕ → BitVec 32 := fun i : ℕ => (sha256 (bytesV key.val ++ bytesV x.val))[i]!.setWidth 32
    h.bv = d 0 <<< 24 ||| d 1 <<< 16 ||| d 2 <<< 8 ||| d 3 ⦄ := by
  unfold table.hash
  have d : ∀ v : alloc.vec.Vec U8, v.deref.length = v.val.length := fun v => by simp [alloc.vec.Vec.deref]
  step as ⟨s, hs⟩
  step as ⟨s1, hs1⟩
  have : s.length = 32 ∧ s1.length = 32 := by simp [hs, hs1]
  step as ⟨v, hv⟩
  have : v.deref.length = 64 := by rw [d, hv]; simp; scalar_tac
  step as ⟨g, hg⟩
  step*
  have e : sha256 (bytesV key.val ++ bytesV x.val) = bytesV g.val := by
    rw [hg]; simp [alloc.vec.Vec.deref, hv, hs, hs1, bytesV]
  have l : g.val.length = 32 := by simp
  have b (j : ℕ) (hj : j < 32) : (bytesV g.val)[j]! = (g.val[j]'(by omega)).bv := by
    simp [bytesV, l, hj]
  simp only [e, b 0 (by omega), b 1 (by omega), b 2 (by omega), b 3 (by omega), UScalar.bv_or, i10_post1, i6_post1, i2_post1,
    i5_post1, i9_post1, i1_post, i4_post, i8_post, i12_post, i_post, i3_post, i7_post, i11_post]
  rfl

end Sylvanite.Impl.Tok
