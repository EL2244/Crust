import Refine.Aggregate.Proof.Check.Header
import Refine.Aggregate.Proof.Messages.PairList
import Refine.Aggregate.Proof.Table.Loop
open Aggregate.Reader aggregate_verify.pair_list

namespace Refine.Aggregate.Check
open Aeneas Aeneas.Std Result Aeneas.Std.WP Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Iop.Entries Aggregate.Iop.KeyLists aggregate_verify Refine.Aggregate.Math.Check
open aggregate_verify.forms.two_layer (Asked)
open aggregate_verify.signers (Signers)
open aggregate_verify.api.need (Need)

variable {com : Words Nw}

theorem deref_val_c {α : Type} (v : alloc.vec.Vec α) : v.deref.val = v.val := by simp [alloc.vec.Vec.deref]

theorem into_vec_one {α : Type} (x : α) (hx) :
    (alloc.slice.Slice.into_vec (Std.Array.make 1#usize [x] hx).to_slice).val = [x] :=
  (Array.val_to_slice _).trans (by simp)

theorem formed_clone (f : api.message.Message) : api.message.Message.Insts.CoreCloneClone.clone f = ok f := by
  unfold api.message.Message.Insts.CoreCloneClone.clone
  obtain ⟨y, h1, h2⟩ := WP.spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneU64 f.words fun _ _ => rfl)
  obtain ⟨z, h3, h4⟩ := WP.spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneU8 f.mprime fun _ _ => rfl)
  rw [h1, h3, ← h2, ← h4]
  simp [core.clone.impls.CloneUsize.clone, lift]

theorem indices_sort {sh : PairList} (hs : PairListOk sh) : ((indicesIn sh).toFinset).sort (· ≤ ·) = indicesIn sh :=
  sort_eq_of_rising hs.rising fun _ => List.mem_toFinset

theorem listed_pairList {sh : PairList} (hs : PairListOk sh) : listed (pairsOf sh) = (indicesIn sh).toFinset := by
  rw [listed, hs.fst]

theorem readable_pairList {sh : PairList} (hs : PairListOk sh) {id bits w t} (hl : alloc.vec.Vec.length bits ≤ 256)
    (hb : setBitsOf bits.val = indicesIn sh) : Readable ⟨id, .Pairs sh, bits, w, t⟩ := by
  have hc : (setBitsOf bits.val).length = sh.val.messages.count.val := by rw [hb, hs.count]
  exact ⟨hl, hs.listed, hc⟩

noncomputable def coverShown (com : Words Nw) (l : List (ℕ × Bytes)) : Shown :=
  ⟨l, ∑ j ∈ listed l, weightOf com j, totalOf com⟩

theorem short207 (a : Asked) (ha : AskedOk a) : Short207 (callOf a) := by
  cases a with
  | One m need =>
    simp only [callOf, Short207]
    rw [MessageOk.length ha]
    exact ha.len
  | PairLists all =>
    simp only [callOf, Short207]
    intro list hs p hp
    obtain ⟨s, hs1, rfl⟩ := List.mem_map.1 hs
    have hok : PairListOk s := ha s hs1
    have hm : p.2 ∈ messagesOf s.val.messages := by
      unfold pairsOf at hp
      exact (List.of_mem_zip hp).2
    exact hok.listed.fits.2 _ hm

end Refine.Aggregate.Check
