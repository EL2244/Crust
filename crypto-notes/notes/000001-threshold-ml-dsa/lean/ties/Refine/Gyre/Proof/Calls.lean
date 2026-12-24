import Common.Tools.Encoding
import Refine.Gyre.Proof.Newcomer
/-! # The hashes that members alone call, certificates and signed approvals -/
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Common gyre Rust
open _root_.Gyre Classical

variable [X : Ext] {O : Party.Oracles}
section Calls
variable (hA : Answers O)
include hA
@[step] theorem call_batch_seed (l v t : Array U8 64#usize) :
    hash.batch_seed l v t ⦃ r => bytes r.val = O.batchSeed (bytes l.val) (bytes v.val) (bytes t.val) ⦄ := hA.batchSeed l v t
@[step] theorem call_nonce (l v t : Array U8 64#usize) :
    hash.nonce l v t ⦃ r => bytes r.val = O.nonce (bytes l.val) (bytes v.val) (bytes t.val) ⦄ := hA.nonce l v t
@[step] theorem call_spare_seed (l v t : Array U8 64#usize) :
    hash.spare_seed l v t ⦃ r => bytes r.val = O.spareSeed (bytes l.val) (bytes v.val) (bytes t.val) ⦄ := hA.spareSeed l v t
@[step] theorem call_hedge_seed (l v t : Array U8 64#usize) :
    hash.hedge_seed l v t ⦃ r => bytes r.val = O.hedgeSeed (bytes l.val) (bytes v.val) (bytes t.val) ⦄ := hA.hedgeSeed l v t
@[step] theorem call_hedge (s : Array U8 64#usize) (n : U64) :
    hash.hedge s n ⦃ r => bytes r.val = O.hedge (bytes s.val) n.val ⦄ := hA.hedge s n
@[step] theorem call_session_seed (s d : Array U8 64#usize) (i : U32) :
    hash.session_seed s d i ⦃ r => bytes r.val = O.sessionSeed (bytes s.val) (bytes d.val) i.val ⦄ := hA.sessionSeed s d i
@[step] theorem call_give_pad (k : Array U8 32#usize) (c : Slice U8) (s v : Array U8 64#usize) (i l : U32) :
    hash.give_pad k c s v i l ⦃ r =>
      Streams r 1280 (O.givePad (bytes k.val) (bytes s.val) i.val l.val (bytes v.val) (bytes c.val)) ⦄ := hA.givePad k c s v i l
end Calls

theorem certified_spec (hA : Answers O) (x : task.Task) (m : Party.Task) (hx : TaskIs x m) (sh : task.Sharing) (s : Party.Sharing)
    (hs : SharingIs sh s) (b : Slice U8) :
    task.certified x sh b ⦃ r => r = true ↔ m.Certified O s (PK.of (s.rho, E s.rho) s.t).encode (bytes b.val) ⦄ := by
  unfold task.certified Party.Task.Certified
  have big := @usize_big
  have eid := sig_val
  have e2 : (bytes b.val).length = b.val.length := bytes_length _
  refine spec_bind (task_valid_spec x m hx hA) fun v hv => ?_
  split
  swap
  · rename_i h1; exact (spec_ok _).2 ⟨nofun, fun c => (h1 (hv.2 c.1)).elim⟩
  rename_i h1
  have hv := hv.1 h1
  obtain ⟨k1, k2, k3⟩ := hx.keyed (O := O) hv
  rw [kind_ne, bind_tc_ok]
  have hkind : m.kind = .keygen ↔ x.kind = .Keygen := by rw [hx.kind]; cases x.kind <;> simp [kind]
  split
  · rename_i h2
    refine (spec_ok _).2 ⟨nofun, fun c => ?_⟩
    rw [hkind.1 c.2.1] at h2; simp at h2
  rename_i h2
  have h2 : m.kind = .keygen := hkind.2 (by revert h2; cases x.kind <;> simp [kindIdx])
  refine spec_bind (committee_parties_spec _ hx.small.1) fun all hall => ?_
  refine spec_bind (parties_at_spec b 0#usize _) fun o ho => ?_
  rw [deref_val, hall, ← hx.who] at ho
  change _ = Party.parties _ 0 _ at ho
  rcases o with _ | l
  · exact (spec_ok _).2 ⟨nofun, fun ⟨_, _, l, hl, _⟩ => by rw [← ho] at hl; cases hl⟩
  simp only [Option.map_some] at ho
  have hle := parties_le ho.symm
  have e1 : (nats l.val).length = l.val.length := by simp [nats]
  have hf : m.who.f = x.committee.f.val := by rw [hx.who]; rfl
  simp only [← ho, Option.mem_def, Option.some.injEq, exists_eq_left', e1, hf, e2, Party.sigBytes, hv, h2, true_and]
  split
  · exact (spec_ok _).2 ⟨nofun, fun c => by have := c.1; scalar_tac⟩
  rename_i h3
  have h3 : x.committee.f.val < l.val.length := by scalar_tac
  step as ⟨i3, e3⟩
  have : (alloc.vec.Vec.len l).val * i3.val ≤ 255 * 4628 := Nat.mul_le_mul (by simp; omega) (by omega)
  step as ⟨i4, e4⟩; step as ⟨i5, e5⟩
  have e5 : i5.val = 1 + l.val.length * (1 + 4627) := by rw [e5, e4, e3, eid, vec_len_val]
  split
  · rename_i h4; exact (spec_ok _).2 ⟨nofun, fun c => by simp at h4; exact (h4 (by have := c.2.1; omega)).elim⟩
  rename_i h4
  have h4 : b.val.length = 1 + l.val.length * (1 + 4627) := by simp at h4; omega
  refine spec_bind (task_name_spec x m hx k1 k2 hA) fun a ha => ?_
  have le : sh.key.encoded.val.length = 1952 := by
    rw [← bytes_length, hs.1.encoded]; exact PK.length_encode _
  refine spec_bind (sharing_certificate_spec sh a (by omega) hA) fun w hw => ?_
  step as ⟨i7, e7⟩
  have e7 : i7.val = 1 + l.val.length := by rw [e7]; simp
  refine spec_mono (committee_all_signed_spec _ _ _ w b i7 (fun j hj => entry_of_all ?_) (by rw [deref_val, e7]; omega) hA)
    fun r hr => ?_
  · rw [← hx.who]; exact ((parties_some ho.symm).2.2 _ (List.mem_map_of_mem (by rwa [deref_val] at hj))).2
  rw [hr, deref_val, certificate_bytes, hw, ha, hs.1.encoded, hs.2, e7, Party.Committee.allSigned, e1, hx.who]
  exact ⟨fun c => ⟨h3, h4, c⟩, fun c => c.2.2⟩

theorem approval_spec (hW : Words64) (hA : Answers O) (me : task.Identity) (record : Array U8 64#usize) (key : finish.Key) (rho : Rho)
    (t : Vec 6 Fq) (hk : KeyIs key rho t) (ctx m : Slice U8) (hm : m.val.length < 2 ^ 62) (fresh : Array U8 64#usize) :
    online.approval me record key ctx m fresh ⦃ r => r.map (bytes ·.val) = if ctx.val.length ≤ 255 then
      some ((identity me (bytes fresh.val)).sign O "gyre/approval"
        (O.digest 21 (bytes record.val ++ Party.keyName O rho t ++ (0 :: Party.byte ctx.val.length :: bytes ctx.val ++ bytes m.val)))) else none ⦄ := by
  unfold online.approval
  have big := links_max hW
  refine spec_bind (online_request_spec ctx m (by omega)) fun o ho => ?_
  rcases o with _ | v
  · simp only [branch_none, bind_tc_ok, from_residual_eq]
    refine (spec_ok _).2 ?_
    split <;> simp_all
  simp only [branch_some, bind_tc_ok]
  by_cases hc : ctx.val.length ≤ 255
  swap
  · rw [if_neg hc] at ho; cases ho
  rw [if_pos hc, Option.map_some, Option.some.injEq] at ho
  have lv : v.val.length = 2 + ctx.val.length + m.val.length := by
    rw [← bytes_length, ho]; simp [bytes_length]; omega
  refine spec_bind (approval_statement_spec hA record key rho t hk v.deref (by rw [deref_val]; omega)) fun a ha => ?_
  refine spec_bind (identity_sign_spec me _ a fresh hA) fun s hs => (spec_ok _).2 ?_
  rw [if_pos hc, Option.map_some, hs, approval_bytes, identity_sign_eq, ha, deref_val, ho]
end Refine.Gyre
