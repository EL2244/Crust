import Sylvanite.Proof.Impl.Tokens.B64
import Sylvanite.Proof.Impl.Tokens.DirLists
import Sylvanite.Proof.Math.Tokens.JsonModel
/-! The callees of auth.rs and json.rs, in the form that their proofs use. -/
open Aeneas Aeneas.Std sylvanite_tokens

namespace Sylvanite.Impl.Tok
open Sylvanite.Tok

/-- The value of a result that is not an error. -/
def okV {α β : Type} (f : α → β) : core.result.Result α error.TokenError → Option β
  | .Ok a => some (f a)
  | .Err _ => none

namespace Text

theorem bytesV_take_succ (l : List U8) (i : ℕ) (h : i < l.length) :
    bytesV (l.take (i + 1)) = bytesV (l.take i) ++ [l[i].bv] := by
  rw [List.take_succ_eq_append_getElem h, bytesV_app]; rfl

theorem u8_toNat (c : U8) : c.bv.toNat = c.val := Eq.trans rfl rfl
theorem u8_eq (a b : U8) : a = b ↔ a.val = b.val := UScalar.eq_equiv a b

theorem clone8_spec (v : alloc.vec.Vec U8) : alloc.vec.CloneVec.clone core.clone.CloneU8 v ⦃ r => r = v ⦄ := by
  unfold alloc.vec.CloneVec.clone
  step with Slice.clone_spec (clone := core.clone.CloneU8.clone) (s := v.slice) (fun _ _ => rfl) as ⟨s, hs⟩
  rw [← hs]

theorem extend8_spec' (v : alloc.vec.Vec U8) (s : Slice U8) (h : v.val.length + s.val.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v s ⦃ r =>
      bytesV r.val = bytesV v.val ++ bytesV s.val ∧ r.val.length = v.val.length + s.val.length ⦄ := by
  unfold alloc.vec.Vec.extend_from_slice
  obtain ⟨s', e, rfl⟩ := WP.spec_imp_exists
    (Slice.clone_spec (clone := core.clone.CloneU8.clone) (s := s) (fun _ _ => rfl))
  rw [dif_pos h]
  split <;> rename_i hm <;> rw [e] at hm <;> simp_all [bytesV]

theorem eq_spec' (a b : Slice U8) : bytes.eq a b ⦃ r => r = true ↔ bytesV a.val = bytesV b.val ⦄ :=
  WP.spec_mono (eq_spec a b) fun _ h => by simp [h]

theorem decimal_spec' (a : U64) :
    bytes.decimal a ⦃ r => bytesV r.val = decimal a.val ∧ r.val.length = (decimal a.val).length ⦄ :=
  WP.spec_mono (decimal_spec a) fun _ h => ⟨h, by rw [← h, bytesV_len]⟩

theorem parse_decimal_spec' (a : Slice U8) :
    bytes.parse_decimal a ⦃ r => parseDecimal (bytesV a.val) = r.map (·.val) ⦄ :=
  WP.spec_mono (parse_decimal_spec a) fun _ h => h.symm

theorem encode_spec' (a : Slice U8) (h : 4 * ((a.val.length + 2) / 3) ≤ Usize.max) :
    b64.encode a ⦃ r => bytesV r.val = b64 (bytesV a.val) ∧ r.val.length = 4 * ((a.val.length + 2) / 3) ⦄ :=
  WP.spec_mono (encode_spec a h) fun _ h => ⟨h, by rw [← bytesV_len, h, length_b64, bytesV_len]⟩

theorem decode_spec' (a : Slice U8) : b64.decode a ⦃ r => unb64 (bytesV a.val) = r.map (bytesV ·.val) ⦄ :=
  WP.spec_mono (decode_spec a) fun r h => by
    cases r with
    | none => exact decodeBy_eq_none.2 fun ⟨b, _, e⟩ => h b e
    | some v => exact (decodeBy_eq_some fun _ _ _ _ e => b64_injective e).2 ⟨trivial, h⟩

attribute [scoped step] eq_spec' decimal_spec' parse_decimal_spec' encode_spec' decode_spec' extend8_spec' clone8_spec

end Text
end Sylvanite.Impl.Tok
