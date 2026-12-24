import Refine.MoulinMajorityFull.Proof.Landed
import Refine.MoulinMajorityFull.Proof.OpenSpecRows
open Common _root_.Rust MoulinMajority
open moulin_majority_full.alloc.vec.Vec.Insts
noncomputable section
namespace Refine.MoulinMajorityFull
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full
open Refine.MoulinMajorityFull.Bits (lenOf lenAll)
variable [X : MoulinMajority.Rust.Ext] {F : Type} {I : field.Scalar F} {m : ℕ} [Fact m.Prime] {G : Setup}

def entryFormAt (t : MoulinMajority.Task G) (c : wire.Field) (p : ℕ) : List wire.Vector :=
  if p < Loops.addsEnd t c then c.entry.val else c.other_entry.val

def vectorBytes (l : List wire.Vector) (v : ℕ) (e : Bytes) : Bytes :=
  (e.drop (lenAll (l.take v))).take ((l[v]?.map lenOf).getD 0)

omit X in
theorem pts_vec_extend_spec {T : Type} (c : core.clone.Clone T) (hc : ∀ x, c.clone x = ok x) (v : alloc.vec.Vec T) (s : Slice T)
    (h : v.val.length + s.val.length ≤ Usize.max) : alloc.vec.Vec.extend_from_slice c v s ⦃ r => r.val = v.val ++ s.val ⦄ := by
  obtain ⟨s', e, rfl⟩ := spec_imp_exists (Slice.clone_spec (clone := c.clone) (s := s) fun _ _ => hc _)
  unfold alloc.vec.Vec.extend_from_slice
  rw [dif_pos h]
  split
  · rename_i h'; rw [Result.match.isOk, e, Result.ok.injEq] at h'; subst h'; simp
  all_goals simp_all

omit X in
theorem pts_secret_extend_spec {T : Type} (z : zeroize.DefaultIsZeroes T) (hc : ∀ x, z.coremarkerCopyInst.cloneInst.clone x = ok x)
    (v : alloc.vec.Vec T) (s : Slice T) (h : v.val.length + s.val.length ≤ Usize.max) :
    secret.SecretVec.extend_from_slice z v s ⦃ r => (show alloc.vec.Vec T from r).val = v.val ++ s.val ⦄ := by
  simp only [secret.SecretVec.extend_from_slice, secret.SecretVec.room, bind_tc_ok]
  exact spec_mono (spec_bind (pts_vec_extend_spec _ hc v s h) fun _ e => by simpa using e) fun _ e => e

omit X in
theorem pts_lenAll_take_le (l : List wire.Vector) (n : ℕ) : lenAll (l.take n) ≤ lenAll l := by
  unfold lenAll
  exact ((List.take_sublist n l).map lenOf).sum_le_sum fun _ _ => Nat.zero_le _

omit X in
@[step] theorem open_append_entry_spec (L : Laws I m) (hzc : ∀ x, I.zeroizeDefaultIsZeroesInst.coremarkerCopyInst.cloneInst.clone x = ok x) {b : U32} (hB : I.BITS = ok b) (hb : b.val ≤ 64) (h0 : 0 < b.val)
    {x : link.received.Received} {t : MoulinMajority.Task G} {n : ℕ} {kept : Bool} {fs : List (MoulinMajority.Field G)} {common private' : Bytes}
    (h : LandedIs x t n kept fs common private') (hc : CommonFits t fs common) (cr : quorum.Quorum) (hcr : QuorumIs cr t)
    (hs : Small t) (i : Usize) (hi : i.val < fs.length)
    (hl : (∃ f, fs[i.val] = .list f) ∨ ∃ w a b f m, fs[i.val] = .echo w a b f m)
    (k : ℕ) (hk : k < (fs[i.val].senders t).length) (p : Usize)
    (hp : p.val = (placesOf t (x.fields.val[i.val]'(h.fields.length_eq ▸ hi)).from).1 + k) (vector : Usize)
    (hv : vector.val < (entryFormAt t (x.fields.val[i.val]'(h.fields.length_eq ▸ hi)) p.val).length)
    (hsane : ∀ v ∈ entryFormAt t (x.fields.val[i.val]'(h.fields.length_eq ▸ hi)) p.val, v.count.val * v.bits.val ≤ Usize.max)
    (hall : lenAll (entryFormAt t (x.fields.val[i.val]'(h.fields.length_eq ▸ hi)) p.val) ≤ Usize.max)
    (hfit : lenAll ((entryFormAt t (x.fields.val[i.val]'(h.fields.length_eq ▸ hi)) p.val).take (vector.val + 1)) ≤
      (pieceAt (fieldForms (·.common t) fs i.val) k (bytesOf (·.common t) fs i.val common)).length)
    (out : alloc.vec.Vec F)
    (hy : 8 * (((entryFormAt t (x.fields.val[i.val]'(h.fields.length_eq ▸ hi)) p.val)[vector.val]?.map lenOf).getD 0) + 64 ≤ Usize.max)
    (hroom : out.val.length + 8 * (((entryFormAt t (x.fields.val[i.val]'(h.fields.length_eq ▸ hi)) p.val)[vector.val]?.map lenOf).getD 0) / b.val ≤ Usize.max) :
    open.append_entry I out x cr i vector p ⦃ r => ∃ l, r.val = out.val ++ l ∧ Goods L l ∧
      l.map L.val = (Bits.taken b.val
        (8 * (vectorBytes (entryFormAt t (x.fields.val[i.val]'(h.fields.length_eq ▸ hi)) p.val) vector.val
          (pieceAt (fieldForms (·.common t) fs i.val) k (bytesOf (·.common t) fs i.val common))).length / b.val)
        (vectorBytes (entryFormAt t (x.fields.val[i.val]'(h.fields.length_eq ▸ hi)) p.val) vector.val
          (pieceAt (fieldForms (·.common t) fs i.val) k (bytesOf (·.common t) fs i.val common)))).map Nat.cast ⦄ := by
  unfold open.append_entry open.vector_of
  simp only [LawfulMonad.bind_assoc]
  step with landed_field_spec h i hi as ⟨f, ef, hf⟩
  step with field_entry_of_spec (c := f) hcr hs p as ⟨form, eform⟩
  step with landed_entry_spec h hc i hi hl k hk p hp as ⟨s, es⟩
  have eF : form.val = entryFormAt t (x.fields.val[i.val]'(h.fields.length_eq ▸ hi)) p.val := by
    rw [eform, ef]; rfl
  step as ⟨s1, es1⟩
  have e1 : s1.val = form.val.take vector.val := by rw [es1]; simp [List.slice]
  have hlv : vector.val < form.val.length := eF ▸ hv
  have hsplit : lenAll (form.val.take (vector.val + 1)) = lenAll (form.val.take vector.val) + lenOf form.val[vector.val] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hlv, lenAll, lenAll, List.map_append]; simp
  have hsl : s.val.length = (pieceAt (fieldForms (·.common t) fs i.val) k (bytesOf (·.common t) fs i.val common)).length := by
    rw [← es]; simp [bytes]
  have hfit' : lenAll (form.val.take (vector.val + 1)) ≤ s.val.length := by rw [hsl, eF]; exact hfit
  have hs1 : ∀ v ∈ s1.val, v.count.val * v.bits.val ≤ Usize.max := fun v hv' =>
    hsane v (eF ▸ List.mem_of_mem_take (e1 ▸ hv'))
  have hal1 : lenAll s1.val ≤ Usize.max := by
    rw [e1]; exact le_trans (pts_lenAll_take_le _ _) (eF ▸ hall)
  step with Bits.wire_len_spec s1 hs1 hal1 as ⟨i1, ei1⟩
  have hi1 : i1.val ≤ s.val.length := by rw [ei1, e1]; omega
  step as ⟨s2, es2⟩
  step as ⟨v, ev⟩
  have hvm : v ∈ entryFormAt t (x.fields.val[i.val]'(h.fields.length_eq ▸ hi)) p.val := by
    rw [← eF, ev]; exact List.getElem_mem hlv
  step with Bits.len_spec v (hsane v hvm) as ⟨i2, ei2⟩
  have hlen2 : lenOf v = i2.val := by rw [ei2]; rfl
  have hi2 : i2.val ≤ s2.val.length := by
    rw [es2, List.length_drop, ← hlen2, ev, ei1, e1]; omega
  step as ⟨s3, es3⟩
  have hget : ((entryFormAt t (x.fields.val[i.val]'(h.fields.length_eq ▸ hi)) p.val)[vector.val]?.map lenOf).getD 0 = i2.val := by
    rw [← eF, List.getElem?_eq_getElem hlv, ← hlen2, ev]; rfl
  have eS : bytes s3.val = vectorBytes (entryFormAt t (x.fields.val[i.val]'(h.fields.length_eq ▸ hi)) p.val) vector.val
      (pieceAt (fieldForms (·.common t) fs i.val) k (bytesOf (·.common t) fs i.val common)) := by
    unfold vectorBytes
    rw [hget, ← eF, ← es, es3, es2, ← e1, ← ei1]
    simp [bytes, List.map_take, List.map_drop]
  have hs3 : s3.val.length = i2.val := by
    rw [es3]; simp [List.slice]; omega
  unfold «open».append
  step with Bits.read_values_spec L hB hb h0 s3 (by rw [hs3]; rw [hget] at hy; exact hy) as ⟨vals, gv, mv⟩
  rw [show secret.Secret.new (Moulin_majority_fullSecretWipe I.zeroizeDefaultIsZeroesInst) vals = ok vals from rfl]
  simp only [bind_tc_ok]
  rw [show secret.Secret.Insts.CoreOpsDerefDeref.deref (Moulin_majority_fullSecretWipe I.zeroizeDefaultIsZeroesInst)
    vals = ok vals from rfl]
  simp only [bind_tc_ok]
  have hroom' : out.val.length + vals.val.length ≤ Usize.max := by
    have e := congrArg List.length mv
    simp only [List.length_map, Bits.taken, List.length_ofFn] at e
    rw [e, hs3]; rw [hget] at hroom; exact hroom
  step with pts_secret_extend_spec _ hzc out (alloc.vec.Vec.deref vals) (by simpa [alloc.vec.Vec.deref] using hroom') as ⟨r, er⟩
  refine ⟨vals.val, by simpa [alloc.vec.Vec.deref] using er, gv, ?_⟩
  rw [mv, ← eS]
  simp [bytes]

end Refine.MoulinMajorityFull
