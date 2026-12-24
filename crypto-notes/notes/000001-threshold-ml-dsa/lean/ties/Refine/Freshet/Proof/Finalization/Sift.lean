import Refine.Freshet.Proof.Lock
import Refine.RangeKeys.Proof.Sort
/-! # Loops over the parties, and what a tally keeps -/
noncomputable section
namespace Refine.Freshet
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical ControlFlow
open Refine.Nilas (label first field Within modQ IsMat Words WordsK)
open Refine.RangeKeys (fq Red rowsOf arrays Wide Gives A32 A64)
open Refine.RangeKeys.Spec (Vals cut zeros pack unpack lagrange points numbers shuffled blend inner subVals)
open Refine.QuorumLock (Elem elem elemBytes Reduced AllReduced)
variable {O : Oracles} {s : Setting} {x : setting.Setting}
open Refine.RangeKeys (upto_succ mem_upto get_set! nats_get rowsOf_row)

/-- A loop that pushes the number of each party that meets p. -/
theorem sift_loop {ty : UScalarTy}
    (body : Span × alloc.vec.Vec (UScalar ty) → Result (ControlFlow (Span × alloc.vec.Vec (UScalar ty)) (alloc.vec.Vec (UScalar ty))))
    (p : ℕ → Bool) (n : Usize) (v : alloc.vec.Vec (UScalar ty))
    (hs : ∀ (i : Usize) it it' (y : alloc.vec.Vec (UScalar ty)), i.val < n.val → nextOf it = ok (some i, it') →
      y.val.length ≤ v.val.length + i.val → body (it, y) ⦃ r => ∃ y', r = cont (it', y') ∧
        nats y'.val = nats y.val ++ if p (i.val + 1) then [i.val + 1] else [] ⦄)
    (hd : ∀ it it' y, nextOf it = ok (none, it') → body (it, y) ⦃ r => r = done y ⦄) :
    loop body (⟨0#usize, n⟩, v) ⦃ r => nats r.val = nats v.val ++ (List.range' 1 n.val).filter p ⦄ := by
  refine index_loop body (fun k y => nats y.val = nats v.val ++ (List.range' 1 k).filter p) _ 0#usize n v (by simp) (by simp) ?_ ?_
  · intro i it it' y hi e h
    have l : y.val.length ≤ v.val.length + i.val := by
      have := List.length_filter_le p (List.range' 1 i.val)
      rw [← nats_length, h, List.length_append, nats_length]
      simpa using this
    refine spec_mono (hs i it it' y hi e l) ?_
    rintro _ ⟨y', rfl, h'⟩
    refine ⟨_, rfl, ?_⟩
    rw [h', h, upto_succ, List.filter_append, List.append_assoc, List.filter_singleton]
    simp only [Bool.cond_eq_ite]
  · intro it it' y e h
    exact spec_mono (hd it it' y e) fun _ c => ⟨y, c, h⟩

theorem nodup_parties : s.parties.Nodup := List.nodup_range'
theorem parties_rise : s.parties.Pairwise (· < ·) := List.pairwise_lt_range'
theorem parties_length : s.parties.length = s.n := List.length_range'
theorem word_mem {ty : UScalarTy} {l : List (UScalar ty)} {k : ℕ} (h : k < l.length) : (l[k]!).val ∈ nats l := by
  rw [← nats_get, getElem!_pos (nats l) k (by simpa using h)]; exact List.getElem_mem _
theorem nats_take {ty : UScalarTy} (l : List (UScalar ty)) (k : ℕ) : nats (l.take k) = (nats l).take k := by
  simp [nats, List.map_take]
theorem take_word {ty : UScalarTy} {l : List (UScalar ty)} {k : ℕ} (h : k < l.length) :
    (nats l).take (k + 1) = (nats l).take k ++ [(l[k]!).val] := by
  rw [List.take_add_one, List.getElem?_eq_getElem (by simpa using h)]; simp [nats, h]
theorem clone_vec {T : Type} (inst : core.clone.Clone T) (hc : ∀ a, inst.clone a = ok a) (v : alloc.vec.Vec T) :
    alloc.vec.CloneVec.clone inst v = ok v := by
  obtain ⟨s', e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := inst.clone) (s := v.slice) fun a _ => hc a)
  simp [alloc.vec.CloneVec.clone, e, ← h]
theorem copy_vec {T : Type} (inst : core.clone.Clone T) (hc : ∀ a, inst.clone a = ok a) (v : Slice T) :
    alloc.slice.Slice.to_vec inst v = ok ⟨v⟩ := by
  obtain ⟨⟨s'⟩, e, rfl⟩ := spec_imp_exists (alloc.slice.Slice.to_vec_spec inst v fun a _ => hc a)
  exact e
/-- A word less one, as a place. -/
theorem word_place (a : U32) (h : 1 ≤ a.val) :
    ∃ j : Usize, (UScalar.cast .Usize a - 1#usize : Result Usize) = ok j ∧ j.val = a.val - 1 :=
  Refine.RangeKeys.less _ (by rw [show (UScalar.cast .Usize a).val = a.val by scalar_tac]; omega)
/-- A place plus one, as a word. -/
theorem place_word (i : Usize) (h : i.val < 128) :
    ∃ j : U32, (UScalar.cast .U32 i + 1#u32 : Result U32) = ok j ∧ j.val = i.val + 1 := by
  have e : (UScalar.cast .U32 i).val = i.val := by scalar_tac
  have : (UScalar.cast .U32 i + 1#u32 : Result U32) ⦃ r => r.val = i.val + 1 ⦄ := by
    step as ⟨r, hr⟩
    omega
  exact spec_imp_exists this

variable [Lock]
theorem Spec.Tally.Fits.has {y : Tally} {i : ℕ} (h : y.Fits O i) : y.Has i := by
  obtain ⟨-, b, hb, -⟩ := h
  exact Option.isSome_of_mem hb
theorem Spec.Tally.Has.party {y : Tally} {i : ℕ} (h : y.Has i) (hl : y.ballots.length = s.n) : i ∈ s.parties := by
  unfold Tally.Has Tally.ballot at h
  split at h
  · simp at h
  · refine mem_upto.2 ⟨by omega, ?_⟩
    by_contra c
    rw [getElem!_neg _ _ (by omega)] at h
    exact Bool.noConfusion h
theorem TallyGood.party {y : lock.Tally} (hy : TallyGood O s y) {i : ℕ} (h : (tallyOf y).Has i) : i ∈ s.parties :=
  h.party (by simp [tallyOf, hy.length])
theorem search_ballots (y : Tally) : (y.search O s).ballots = y.ballots := rfl
theorem open_ballots (y : Tally) (order : List ℕ) : (y.open O s order).ballots = y.ballots := by
  unfold Tally.open
  dsimp only
  split_ifs <;> rfl
theorem open_keeps {y : Tally} (h : y.opened ≠ []) (order : List ℕ) : y.open O s order = y := by
  unfold Tally.open
  exact if_pos (.inl h)
theorem has_congr {y z : Tally} (h : y.ballots = z.ballots) (i : ℕ) : y.Has i ↔ z.Has i := by
  unfold Tally.Has Tally.ballot; rw [h]
theorem mem_inClear {y : Shares} {i : ℕ} : i ∈ y.inClear s ↔ i ∈ s.parties ∧ y.clear[i - 1]! = true := by
  simp [Shares.inClear]
/-- The share of a voter has the width, and lies below q. -/
theorem SharesGood.share {y : finalization.Shares} (hy : SharesGood O s y) {i : ℕ} (h : (tallyOf y.tally).Has i) :
    Red (y.values.val[i - 1]!).val ∧ (y.values.val[i - 1]!).val.length = s.width := by
  obtain ⟨h1, h2⟩ := mem_upto.1 (hy.tally.party h)
  have l : i - 1 < y.values.val.length := by rw [hy.values]; omega
  have := hy.shares (i - 1) _ (List.getElem?_eq_getElem l)
  rw [getElem!_pos y.values.val _ l]
  exact ⟨this.1, this.2 (by rwa [show i - 1 + 1 = i by omega])⟩
theorem SharesGood.cleared {y : finalization.Shares} (hy : SharesGood O s y) {i : ℕ} (h : i ∈ (sharesOf y).inClear s) :
    (tallyOf y.tally).Fits O i := by
  obtain ⟨h1, h2⟩ := mem_inClear.1 h
  obtain ⟨h3, h4⟩ := mem_upto.1 h1
  have := hy.fits (i - 1) (by omega) h2
  rwa [show i - 1 + 1 = i by omega] at this

end Refine.Freshet
