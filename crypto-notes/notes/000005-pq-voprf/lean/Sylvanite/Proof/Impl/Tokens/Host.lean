import Sylvanite.Gen.Tokens.Desk
import Sylvanite.Proof.Impl.Tokens.Accept
/-! The digest in the names of records, and when a client answers. -/
open Aeneas Aeneas.Std sylvanite_tokens
namespace Sylvanite.Impl.Tok.Host
open Sylvanite.Tok

/-- SHA-256 of the period in 8 bytes and of the two strings of each cell, each after its length in 2 bytes. -/
def layout (c : accept.Config) : Bytes := sha256 (be 8 c.period.val ++
  c.cells.val.flatMap fun x => vec16 (bytesV x.info.val) ++ vec16 (bytesV x.extensions.val))

theorem layout_spec (c : accept.Config) (n : c.cells.length ≤ 16)
    (h : ∀ x ∈ c.cells.val, x.info.length < 2 ^ 16 ∧ x.extensions.length < 2 ^ 16) :
    desk.layout c ⦃ r => bytesV r.val = layout c ⦄ := by
  let f := fun x : accept.Cell => vec16 (bytesV x.info.val) ++ vec16 (bytesV x.extensions.val)
  have lp (t : alloc.vec.Vec U8) (ht : t.length = 8) : desk.layout_loop c.cells t 0#usize ⦃ r =>
      bytesV r.val = bytesV t.val ++ c.cells.val.flatMap f ∧ r.length ≤ 2 ^ 22 ⦄ := by
    apply loop.spec_decr_nat (fun p : alloc.vec.Vec U8 × Usize => c.cells.length - p.2.val)
      (fun p => p.2.val ≤ c.cells.length ∧ bytesV p.1.val = bytesV t.val ++ (c.cells.val.take p.2.val).flatMap f ∧
        p.1.length ≤ 8 + p.2.val * 131076)
    · rintro ⟨o, i⟩ ⟨hi, hb, hl⟩
      unfold desk.layout_loop.body
      dsimp only at *
      split
      · have lt : i.val < c.cells.val.length := by scalar_tac
        step as ⟨x, hx⟩
        have := h x (hx ▸ List.getElem_mem _)
        have e1 : x.info.deref.length = x.info.length := by simp [alloc.vec.Vec.deref]
        have e2 : x.extensions.deref.length = x.extensions.length := by simp [alloc.vec.Vec.deref]
        step with put_vec16_spec as ⟨a, ha, la⟩
        step with put_vec16_spec as ⟨b, hb', lb⟩
        step as ⟨j, hj⟩
        refine ⟨by scalar_tac, ?_, by scalar_tac, by scalar_tac⟩
        simp only [hj, List.take_succ_eq_append_getElem lt, List.flatMap_append, hb', ha, hb, ← hx]
        simp [f, alloc.vec.Vec.deref]
      · rw [List.take_of_length_le (by scalar_tac)] at hb
        exact ⟨hb, by scalar_tac⟩
    · simp [ht]
  unfold desk.layout
  step with put64_spec as ⟨t, ht, lt⟩
  step with lp t (by simpa using lt) as ⟨u, hu, lu⟩
  have : u.deref.length = u.length := by simp [alloc.vec.Vec.deref]
  step as ⟨r, hr⟩
  rw [hr, layout]; congr 1
  simpa [ht, alloc.vec.Vec.deref] using hu

theorem answers_spec (status : U64) (r : Bool) (s h : Slice U8) : host.answers status r s h ⦃ b => b = true ↔
    status.val = 401 ∧ r = false ∧ (bytesV s.val = ascii "https" ∨
      bytesV h.val ∈ [ascii "127.0.0.1", ascii "[::1]", ascii "localhost"]) ⦄ := by
  unfold host.answers
  split
  · cases r
    · exact WP.spec_mono (Cl.secure_spec s h) fun _ x => by simp_all
    · simp
  · simp; scalar_tac

end Sylvanite.Impl.Tok.Host
