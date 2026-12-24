import Aggregate.Circuit.Statement.Fidelity.Value
import Refine.Aggregate.Proof.Messages.DigestAll
import Refine.Aggregate.Proof.Messages.MathCode
open Aggregate.Iop.MessageClaim aggregate_verify.messages

namespace Refine.Aggregate.Messages
open Aeneas Aeneas.Std Result Aggregate.Iop Aggregate.Iop.Fidelity Refine.Aggregate.Math.Sponge aggregate_verify

theorem wds_eq (l : List U64) : wds l = (bvs l).map BitVec.toFin := by
  rw [wds, bvs, List.map_map]; rfl

theorem digests_of (G : List W → List (Fin (2 ^ 64))) {T : Type}
    (inst : core.borrow.Borrow T MessageList) (salt : Array U64 7#usize) (leaves : Slice T)
    (held : T → MessageList) (h : ∀ b ∈ leaves.val, inst.borrow b = ok (held b) ∧ MessageListOk (held b))
    (hG : ∀ c, G c = (digestM (bvs salt.val) c).map BitVec.toFin) :
    messages.digests inst salt leaves ⦃ r => ∃ v, r = some v ∧ v.val.map (fun d => wds d.val) =
      leaves.val.map fun b => G (code (messagesOf (held b))) ⦄ := by
  have hL : Digest.Lends inst leaves.val fun k => (leaves.val[k]?.map fun b => code (messagesOf (held b))).getD [] := by
    intro k hk
    obtain ⟨h1, h2⟩ := h _ (List.getElem_mem hk)
    refine ⟨_, h1, by simp [hk, h2.code], ?_⟩
    have := Codes.code_length_le _ h2.fits.2
    have := h2.fits.1
    simp only [List.getElem?_eq_getElem hk, Option.map_some, Option.getD_some]
    omega
  refine WP.spec_mono (Digest.digests_plain inst salt leaves _ hL) ?_
  rintro _ ⟨v, rfl, hv⟩
  refine ⟨v, rfl, ?_⟩
  have hn : v.val.length = leaves.val.length := by simpa using congrArg List.length hv
  refine List.ext_getElem (by rw [List.length_map, List.length_map, hn]) fun k k1 k2 => ?_
  have hk : k < leaves.val.length := by rwa [List.length_map] at k2
  have e := List.getElem_of_eq hv (i := k) (by rw [List.length_map, hn]; exact hk)
  rw [List.getElem_map, List.getElem_map, List.getElem_range, List.getElem?_eq_getElem hk, Option.map_some,
    Option.getD_some] at e
  rw [List.getElem_map, List.getElem_map, wds_eq, hG, e]

end Refine.Aggregate.Messages
