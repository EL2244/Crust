import Refine.MoulinMajorityFull.Proof.PackedDealForm
import Refine.MoulinMajorityFull.Proof.PackedProgSendBase
import Refine.MoulinMajorityFull.Proof.PackedRunFlow
import Refine.MoulinMajorityFull.Proof.PackedRunGive
open Common Refine.MoulinMajorityFull.Packed MoulinMajority MoulinMajority.Packed
open moulin_majority_full.packed.prepare
noncomputable section
namespace Refine.MoulinMajorityFull.PackedRun
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full Shared.Games Moulin.Proof MoulinMajority Function
open Classical
open Refine.MoulinMajorityFull.Audit (Tab IsP IsQ)
variable {G : Setup} {Self S : Type} {C : Setting G Self S}

theorem signer_place {t : MoulinMajority.Task G} {i : Party G} {p : ℕ} (hp : t.partyList[p]? = some i) : p < t.signers.card ↔ i ∈ t.signers := by
  obtain ⟨hp', ei⟩ := List.getElem?_eq_some_iff.1 hp
  have e : i ∈ t.signers ↔ i ∈ t.partyList.take t.signers.card := by rw [← Packed.signersSort]; exact (Finset.mem_sort _).symm
  rw [e, List.mem_take_iff_getElem]
  refine ⟨fun h => ⟨p, by omega, ei⟩, fun ⟨m, hm, e'⟩ => ?_⟩
  have := (List.Nodup.getElem_inj_iff (Finset.sort_nodup t.parties _) (hi := (lt_min_iff.1 hm).2) (hj := hp')).1 (e'.trans ei.symm)
  omega
theorem signer_link_spec {shape : packed.shape.Shape} (hs : ShapeIs shape C.t) {o : Option link.Link} (hm : o.isSome = C.party)
    (hp : ∀ L ∈ o, C.t.partyList[L.place.val]? = some C.i) : signer_link shape o ⦃ r => r = if C.keeps then o else none ⦄ := by
  cases o with
  | none => exact (spec_ok _).2 (ite_self _).symm
  | some L =>
    unfold signer_link
    refine spec_bind (shape_keeps_spec hs L.place) fun b hb => ?_
    have e : b = C.keeps := by rw [hb, Setting.keeps, ← hm]; simp [signer_place (hp L rfl)]
    rw [e]; cases C.keeps <;> exact (spec_ok _).2 rfl
theorem helps_spec {shape : packed.shape.Shape} (hs : ShapeIs shape C.t) {o : Option link.Link} (hm : o.isSome = C.party)
    (hp : ∀ L ∈ o, C.t.partyList[L.place.val]? = some C.i) : packed.prepare.helps shape o ⦃ r => r = (C.party && !C.keeps) ⦄ := by
  cases o with
  | none => exact (spec_ok _).2 (by rw [← hm]; rfl)
  | some L =>
    unfold packed.prepare.helps
    refine spec_bind (shape_keeps_spec hs L.place) fun b hb => ?_
    have e : b = C.keeps := by rw [hb, Setting.keeps, ← hm]; simp [signer_place (hp L rfl)]
    rw [e, ← hm]; cases C.keeps <;> exact (spec_ok _).2 rfl

theorem one_record {t : MoulinMajority.Task G} {c : packed.program.Packed} {seat keeps V vq cov γ mw ms} (h : Is c t seat keeps V vq cov γ 3 mw ms)
    (b : Boardable c t seat V γ 3 mw) : c.wide.claims.val.length = 1 ∧ c.wide.received.val = 0 := by
  have len (l : List program.Claims) : (l.flatMap (cw mw.lists)).length = (l.map (·.len.val)).sum := by simp [List.length_flatMap, cw]
  have nil (l : List program.Claims) (hl : ∀ r ∈ l, 0 < r.len.val) (e : (l.map (·.len.val)).sum = 0) : l = [] := by
    rcases l with _ | ⟨r, l⟩
    · rfl
    · have := hl r (by simp); simp at e; omega
  have z : placesTo t 3 = 0 := rfl
  have pos := h.records.1
  have l0 := nil _ (fun r m => pos r (List.mem_of_mem_take m)) ((len _).symm.trans (h.wide.1.landed.2.trans (h.places.2.1.trans z)))
  have all : (c.wide.claims.val.map (·.len.val)).sum = roots t := by
    rw [← len, h.wide.1.claims, List.length_map]; exact b.count.trans (by rw [h.places.2.1, z, shown_3]; simp [roots])
  obtain ⟨e, he, ee⟩ := Option.map_eq_some_iff.1 h.squares.1
  have m := List.mem_of_mem_head? he
  have md : e ∈ c.named.val.drop c.next.val := (List.mem_append.1 (by rwa [List.take_append_drop])).resolve_left
    fun m' => by have := h.named.2.2.2.1 e m'; rw [h.places.1, z] at this; omega
  obtain ⟨j, -, -, f, -, f1, f2⟩ := b.named e md
  have f0 := nil _ (fun r m => pos r (List.mem_of_mem_take m)) (f1.trans (congrArg (·.1) ee))
  obtain ⟨r, er, lr⟩ := Option.map_eq_some_iff.1 f2
  have lr : r.len.val = roots t := lr.trans (congrArg (·.2.2) ee)
  rcases ec : c.wide.claims.val with _ | ⟨r', l⟩
  · rw [ec] at er; cases er
  rw [ec] at er f0 all l0 pos
  obtain rfl : f = 0 := by cases f; rfl; simp at f0
  obtain rfl : r' = r := by simpa using er
  rw [nil l (fun r m => pos r (by simp [m])) (by simp at all; omega)]
  exact ⟨rfl, by rcases e : c.wide.received.val with _ | k; rfl; rw [e] at l0; simp at l0⟩

theorem tab_wordsQ {l : List field.Fq} {n f} (e : l.map fqOf = (List.range n).map f) (g : ∀ x ∈ l, FqOk x) : Audit.Tab IsQ l n f := by
  have hl : l.length = n := by simpa using congrArg List.length e
  refine ⟨hl, fun i hi => ⟨g _ (List.getElem_mem _), ?_⟩⟩
  have := congrArg (·[i]?) e
  simpa [List.getElem?_eq_getElem hi, hl ▸ hi] using this
theorem take_fine {pts} {m : Prog} {n : ℕ} (h : m.Fine pts) (hu : m.used = ∅) (pre : m.PreTake true n) : (m.take true n).2.Fine pts :=
  { h with
    taken := fun b => by cases b; exacts [h.taken false, pre]
    unused := fun _ _ _ _ => by rw [show (m.take true n).2.used = ∅ from hu]; exact Finset.notMem_empty _ }
theorem mq_spec {k : Bool} {n : ℕ} {f : ℕ → Fq} (x : alloc.vec.Vec field.Fq)
    (h : wordsQ x = (if k then (List.range (n + 32)).map f else []) ∧ OkQ x) :
    (if x.len < packed.prepare.CHECK_Q then ok (alloc.vec.Vec.new field.Fq) else do
      let i5 ← x.len - packed.prepare.CHECK_Q
      let s3 ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice field.Fq) x { «end» := i5 }
      alloc.slice.Slice.to_vec field.Fq.Insts.CoreCloneClone s3) ⦃ v => Audit.Tab IsQ v.val (if k then n else 0) f ⦄ := by
  have lq := congrArg List.length h.1
  unfold packed.prepare.CHECK_Q
  cases k
  · rw [if_pos (by simp [wordsQ] at lq; scalar_tac)]
    exact (spec_ok _).2 (.nil _)
  · have lq : x.val.length = n + 32 := by simpa [wordsQ] using lq
    rw [if_neg (by scalar_tac), if_pos rfl]
    step as ⟨i5, h5⟩
    step as ⟨s3, hs3⟩
    refine spec_mono (to_vec_val _ s3 fun _ => rfl) fun v hv => ?_
    rw [hv, show s3.val = x.val.take n by rw [show n = i5.val by scalar_tac]; simpa using hs3]
    exact (tab_wordsQ h.1 h.2).take (by omega)
end Refine.MoulinMajorityFull.PackedRun
