import Refine.MoulinMajorityFull.Proof.ReplayCodeBase
import MoulinMajority.Proof.CallWalkEnd
open MoulinMajority
open _root_.Rust
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Shared.Games Moulin.Proof moulin_majority_full
variable {G : Setup} {t : MoulinMajority.Task G} {c : quorum.Quorum} {i j : Party G}
variable {A : replay.Log} {L : Log G} {B : replay.Inquiry} {I : Inquiry G} {p p' : Usize}
namespace Rc
open Refine.MoulinMajorityFull.Plan (span_loop scan_loop)

theorem show_at (e : InquiryIs c t B I) (hp : At t p j) : ∃ u : p.val < B.disclosures.val.length, bytes B.disclosures.val[p.val].val = I.disclosures j :=
  map_at (g := fun s : alloc.vec.Vec U8 => bytes s.val) e.shows hp
theorem shows_length (e : InquiryIs c t B I) : B.disclosures.val.length = t.partyList.length := by simpa [owned] using congrArg List.length e.shows
theorem whole_spec (e : InquiryIs c t B I) : B.whole ⦃ r => r = decide (∀ i ∈ t.parties, I.disclosures i ≠ []) ⦄ := by
  have n := shows_length e
  unfold replay.Inquiry.whole replay.Inquiry.whole_loop
  refine scan_loop _ (fun k => ∀ i ∈ t.partyList.take k, I.disclosures i ≠ []) _ _ _ (by simp) (by simp) (fun k it it' _ hk nx hs => ?_) fun it nx hs => ?_
  · have hk : k.val < t.partyList.length := by simpa [n] using hk
    obtain ⟨u, v⟩ := show_at e (at_of_lt hk)
    simp only [replay.Inquiry.whole_loop.body, nx, bind_tc_ok]
    step as ⟨s, hs'⟩
    step as ⟨b, hb⟩
    have hb : b = decide (I.disclosures t.partyList[k.val] = []) := by rw [hb, ← v, hs']; simp [bytes]
    split
    · refine (spec_ok _).2 (decide_eq_false fun w => w _ (mem_olds.1 (List.getElem_mem hk)) ?_).symm
      simpa [hb] using ‹b = true›
    · refine (spec_ok _).2 ⟨rfl, ?_⟩
      rw [take_succ hk]
      exact List.forall_mem_append.2 ⟨hs, by simpa [hb] using ‹¬ b = true›⟩
  · simp only [replay.Inquiry.whole_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 (decide_eq_true fun i hi => hs i (by simpa [n] using mem_olds.2 hi)).symm
theorem partner_at (h : QuorumFits c t) {v : List Usize} (hv : nats v = (t.partners i).map t.partyList.idxOf) {k : ℕ} (hk : k < v.length) :
    ∃ u : k < (t.partners i).length, At t v[k] (t.partners i)[k] := by
  have n : v.length = (t.partners i).length := by simpa using congrArg List.length hv
  refine ⟨n ▸ hk, at_of_idx ((partners_sub h).subset (List.getElem_mem _)) ?_⟩
  have := congrArg (·[k]?) hv
  simpa [nats, hk, n ▸ hk] using this
theorem at_inj (h : At t p i) (h' : At t p' j) : p = p' ↔ i = j :=
  ⟨fun e => by subst e; exact Option.some.inj (h.symm.trans h'), fun e => UScalar.eq_of_val_eq (by rw [← at_idx h, e, at_idx h'])⟩
theorem end_spec (h : QuorumFits c t) (e : LogIs c t A L) (hp : At t p i) (hp' : At t p' j) (m : j ∈ t.partners i) :
    A.end p p' ⦃ o => ∃ a, o = some a ∧ a.val = 64 * (many t i + (t.partners i).idxOf j) ⦄ := by
  have := many_le (i := i) h; have := partners_le (i := i) h; have := big; have := run_key
  have nd := (partners_sub (i := i) h).nodup (nodup t)
  unfold replay.Log.end replay.Log.end_loop
  simp only [deref_arc, e.group, bind_tc_ok]
  refine spec_bind (Out.partners h hp) fun v hv => ?_
  have n : v.val.length = (t.partners i).length := by simpa using congrArg List.length hv
  refine scan_loop _ (fun k => j ∉ (t.partners i).take k) _ _ _ (by simp) (by simp) (fun k it it' _ hk nx hs => ?_) fun it nx hs => ?_
  · have hk : k.val < v.val.length := by simpa using hk
    obtain ⟨u, w⟩ := partner_at h hv hk
    simp only [replay.Log.end_loop.body, nx, bind_tc_ok]
    step as ⟨x, hx⟩
    subst hx
    split
    · rename_i z
      refine spec_bind (seeds_spec (A := A) h e hp) fun a ha => ?_
      step as ⟨b, hb⟩
      step as ⟨r, hr⟩
      refine ⟨_, rfl, ?_⟩
      rw [← (at_inj w hp').1 z, nd.idxOf_getElem, hr, ha, hb, run_key]; omega
    · rename_i z
      refine (spec_ok _).2 ⟨rfl, ?_⟩
      rw [List.take_succ_eq_append_getElem u, List.mem_append, List.mem_singleton]
      exact fun y => y.elim hs fun y => z ((at_inj w hp').2 y.symm)
  · exact (hs (by simpa [n] using m)).elim
theorem key_slice {d : List U8} {a b : Usize} (ha : a.val = 64 * (many t i + (t.partners i).idxOf j)) (hb : b.val = a.val + 64) :
    bytes (d.slice a.val b.val) = keyOf t i (bytes d) j := by
  rw [List.slice, bytes_take, bytes_drop, keyOf, hb, ha]; congr 1; omega
def Long (t : MoulinMajority.Task G) (I : Inquiry G) : Prop := ∀ i ∈ t.parties, (I.disclosures i).length = disclosureLength t i
theorem unequal_spec (h : QuorumFits c t) (e : InquiryIs c t B I) (w : Long t I) (hp : At t p i) (hp' : At t p' j) (m : j ∈ t.partners i) :
    B.unequal p p' ⦃ r => r = decide (keyOf t i (I.disclosures i) j ≠ keyOf t j (I.disclosures j) i) ⦄ := by
  have m' := ByteBlame.Road.partners_symm h.batch (mem_olds.1 (at_mem hp)) m
  have := big; have := run_key
  have := many_le (i := i) h; have := many_le (i := j) h; have := partners_le (i := i) h; have := partners_le (i := j) h
  have := List.idxOf_lt_length_of_mem m; have := List.idxOf_lt_length_of_mem m'
  obtain ⟨u, v⟩ := show_at e hp; obtain ⟨u', v'⟩ := show_at e hp'
  have l := w i (mem_olds.1 (at_mem hp)); have l' := w j (mem_olds.1 (at_mem hp'))
  rw [← v, bytes_length, disclosureLength] at l; rw [← v', bytes_length, disclosureLength] at l'
  unfold replay.Inquiry.unequal
  refine spec_bind (end_spec h e.log hp hp' m) fun _ ⟨a, ea, ha⟩ => ?_
  refine spec_bind (end_spec h e.log hp' hp m') fun _ ⟨b, eb, hb⟩ => ?_
  subst ea eb
  dsimp only
  step as ⟨x, hx⟩
  step as ⟨a', ha'⟩
  step as ⟨s, hs, _⟩
  step as ⟨y, hy⟩
  step as ⟨b', hb'⟩
  step as ⟨s', hs', _⟩
  rw [Code.slice_ne, hs, hs', key_slice ha (by omega), key_slice hb (by omega), hx, hy, v, v']
  exact (spec_ok _).2 rfl
def pairsAt (t : MoulinMajority.Task G) (I : Inquiry G) (i : Party G) (k : ℕ) : List (ℕ × ℕ) := (((t.partners i).take k).filter fun j =>
  i < j ∧ keyOf t i (I.disclosures i) j ≠ keyOf t j (I.disclosures j) i).map fun j => (G.point i, G.point j)
theorem pairs_spec (h : QuorumFits c t) (e : InquiryIs c t B I) (w : Long t I) :
    B.pairs ⦃ r => r.val.map (fun e => (e.1.val, e.2.val)) = I.pairs t ⦄ := by
  have n := shows_length e; have := olds_le h; have := big
  unfold replay.Inquiry.pairs replay.Inquiry.pairs_loop0
  simp only [deref_arc, e.log.group, bind_tc_ok]
  refine span_loop _ (fun k (s : alloc.vec.Vec (U8 × U8)) => s.val.length ≤ 128 * k ∧ s.val.map (fun e => (e.1.val, e.2.val)) =
    (t.partyList.take k).flatMap fun i => pairsAt t I i (t.partners i).length) _ _ _ _
    (by simp) (by simp) (fun k it it' s _ hk nx ⟨ls, hs⟩ => ?_) fun it s nx hs => ?_
  · have hk : k.val < t.partyList.length := by simpa [n] using hk
    have hp := at_of_lt hk
    generalize t.partyList[k.val] = i at hp
    have := partners_le (i := i) h
    simp only [replay.Inquiry.pairs_loop0.body, nx, bind_tc_ok]
    refine spec_bind (Out.partners h hp) fun v hv => ?_
    have nv : v.val.length = (t.partners i).length := by simpa using congrArg List.length hv
    have inner : replay.Inquiry.pairs_loop0_loop0 ⟨0#usize, v.len⟩ B.log.task B.log.quorum B.log.params B.log.sent B.log.commons B.log.deal
        B.log.told B.log.privates B.log.fields B.given B.answered B.disclosures B.found c s k v ⦃ r => r.val.length ≤ s.val.length + 128 ∧
          r.val.map (fun e => (e.1.val, e.2.val)) = s.val.map (fun e => (e.1.val, e.2.val)) ++ pairsAt t I i (t.partners i).length ⦄ := by
      unfold replay.Inquiry.pairs_loop0_loop0
      refine span_loop _ (fun m (r : alloc.vec.Vec (U8 × U8)) => r.val.length ≤ s.val.length + m ∧ r.val.map (fun e => (e.1.val, e.2.val)) =
        s.val.map (fun e => (e.1.val, e.2.val)) ++ pairsAt t I i m) _ _ _ _
        (by simp) (by simp [pairsAt]) (fun m jt jt' r _ hm nx ⟨lr, hr⟩ => ?_) fun jt r nx hr => ?_
      · have hm : m.val < v.val.length := by simpa using hm
        obtain ⟨u, z⟩ := partner_at h hv hm
        have next : pairsAt t I i (m.val + 1) = pairsAt t I i m.val ++ if i < (t.partners i)[m.val] ∧ keyOf t i (I.disclosures i) (t.partners i)[m.val] ≠
            keyOf t (t.partners i)[m.val] (I.disclosures (t.partners i)[m.val]) i then [(G.point i, G.point (t.partners i)[m.val])] else [] := by
          rw [pairsAt, List.take_succ_eq_append_getElem u, List.filter_append, List.map_append]
          split_ifs with y <;> simp [pairsAt, y]
        simp only [replay.Inquiry.pairs_loop0_loop0.body, nx, bind_tc_ok]
        step as ⟨x, hx⟩
        subst hx
        rw [next]
        split
        · rename_i lt
          have lt := (lt_iff hp z).1 ((UScalar.lt_equiv ..).1 lt)
          refine spec_bind (unequal_spec (B := B) h e w hp z (List.getElem_mem u)) fun b hb => ?_
          split
          · refine spec_bind (Out.point h hp) fun a ha => spec_bind (Out.point h z) fun a' ha' => ?_
            step as ⟨o, ho⟩
            rw [if_pos ⟨lt, by simpa [hb] using ‹b = true›⟩, ho]
            exact ⟨by simp; omega, by simp [hr, ha, ha']⟩
          · rw [if_neg fun y => ‹¬ b = true› (by simpa [hb] using y.2)]
            exact (spec_ok _).2 ⟨rfl, by dsimp only; omega, by simp [hr]⟩
        · rename_i lt
          rw [if_neg fun y => lt ((UScalar.lt_equiv ..).2 ((lt_iff hp z).2 y.1))]
          exact (spec_ok _).2 ⟨rfl, by dsimp only; omega, by simp [hr]⟩
      · simp only [replay.Inquiry.pairs_loop0_loop0.body, nx, bind_tc_ok]
        exact (spec_ok _).2 (by simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length, nv] at hr; exact ⟨by omega, hr.2⟩)
    refine spec_bind inner fun r ⟨lr, hr⟩ => (spec_ok _).2 ⟨rfl, by dsimp only; omega, ?_⟩
    rw [take_succ hk, at_get hp, List.flatMap_append, hr, hs]; simp
  · simp only [replay.Inquiry.pairs_loop0.body, nx, bind_tc_ok]
    exact (spec_ok _).2 (by simpa [n, Inquiry.pairs, pairsAt] using hs.2)
theorem names_spec (h : QuorumFits c t) (e : LogIs c t A L) (v : alloc.vec.Vec Usize) {l : List (Party G)} (hl : l.Sublist t.partyList)
    (hv : nats v.val = l.map t.partyList.idxOf) : replay.Inquiry.finding_loop1 ⟨0#usize, v.len⟩ A v (alloc.vec.Vec.new U8) ⦃ r =>
      nats r.val = l.map G.point ⦄ := by
  have := hl.length_le; have := olds_le h; have := big
  have n : v.val.length = l.length := by simpa using congrArg List.length hv
  unfold replay.Inquiry.finding_loop1
  refine span_loop _ (fun k (s : alloc.vec.Vec U8) => nats s.val = (l.take k).map G.point) _ _ _ _
    (by simp) rfl (fun k it it' s _ hk nx hs => ?_) fun it s nx hs => ?_
  · have hk : k.val < l.length := by simpa [n] using hk
    have ls : s.val.length ≤ 128 := by have := congrArg List.length hs; simp at this; omega
    simp only [replay.Inquiry.finding_loop1.body, nx, bind_tc_ok, deref_arc, e.group]
    step as ⟨x, hx⟩
    have z : At t x l[k.val] := at_of_idx (hl.subset (List.getElem_mem _)) (by
      have := congrArg (·[k.val]?) hv; simpa [nats, hk, n ▸ hk, hx] using this)
    refine spec_bind (Out.point h z) fun a ha => ?_
    step as ⟨o, ho⟩
    rw [ho, List.take_succ_eq_append_getElem hk, nats_append, hs, List.map_append, List.map_singleton, ← ha]; rfl
  · simp only [replay.Inquiry.finding_loop1.body, nx, bind_tc_ok]
    exact (spec_ok _).2 (by simpa [n] using hs)
end Rc
end Refine.MoulinMajorityFull.Coordinator
