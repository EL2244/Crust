import Refine.Gyre.Proof.Early
import Refine.Gyre.Proof.Tags
/-! # The test of a member: places, forms and keys -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common gyre Rust
open _root_.Gyre Classical
variable [X : Ext] {O : Party.Oracles}

/-- What the steps of the test read of a member. -/
structure Sees (x : member.Member) (y : Party.Member) : Prop where
  (shape : BatchIs x.shape y.batch) (sane : Sane y.batch) (me : x.links.me.val = y.me) (mine : y.me ∈ y.batch.listed)
  (who : committee x.task.committee = y.task.who) (keyed : Keyed x.task.committee)
  (entry : ∀ i ∈ y.batch.listed, Entry x.task.committee i)
theorem sees_of {keyed : Bool} {x : member.Member} {y : Party.Member} (hB : Base O keyed x y) (hJ : Joined x y) : Sees x y :=
  ⟨hJ.shape, hJ.sane, hB.me.1, hJ.mine, hB.task.who.symm, Keyed.of_valid (hB.task.who ▸ hB.valid.1), fun i hi => by
    have := hJ.within i hi
    rw [hB.task.who] at this
    simp [Party.Committee.all, Party.upTo, committee, strings] at this; exact ⟨this.1, by omega⟩⟩
omit X in
theorem parcelAt_succ (y : Party.Member) (D : List ℕ) {k : ℕ} (hk : k < D.length) :
    y.parcelAt D (k + 1) = y.parcelAt D k + y.batch.parcelLen (D.getD k 0) y.me := by
  simp only [Party.Member.parcelAt, List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.map_append,
    List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.getD_eq_getElem _ _ hk]
  omega
omit X in
theorem parcelAt_mono (y : Party.Member) (D : List ℕ) {k n : ℕ} (hk : k ≤ n) (hn : n ≤ D.length) : y.parcelAt D k ≤ y.parcelAt D n := by
  induction n, hk using Nat.le_induction with
  | base => rfl
  | succ n _ ih => rw [parcelAt_succ y D (by omega)]; have := ih (by omega); omega
omit X in
theorem parcelAt_zero (y : Party.Member) (D : List ℕ) : y.parcelAt D 0 = 1 + D.length * (1 + y.batch.headerLen + 4627) := by
  simp [Party.Member.parcelAt]
theorem parcelAt_le {y : Party.Member} (h : Sane y.batch) {D : List ℕ} (hD : D.length ≤ 128) {k : ℕ} (hk : k ≤ D.length) :
    y.parcelAt D k ≤ 2 ^ 22 + k * 2 ^ 26 := by
  induction k with
  | zero =>
    have := h.headerLen
    have := Nat.mul_le_mul hD (show 1 + y.batch.headerLen + 4627 ≤ 21012 by omega)
    rw [parcelAt_zero]; omega
  | succ k ih => rw [parcelAt_succ y D (by omega)]; have := ih (by omega); have := h.parcelLen (D.getD k 0) y.me; omega
omit X in
theorem nats_getD {l : List U32} {k : ℕ} (hk : k < l.length) : (nats l).getD k 0 = l[k].val := by
  simp [nats, List.getD_eq_getElem?_getD, hk]
omit X in
theorem getD_mem {D : List ℕ} {k : ℕ} (hk : k < D.length) : D.getD k 0 ∈ D := by
  rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem hk
theorem sig_bytes_val : task.ID_SIG_BYTES.val = 4627 := by unfold task.ID_SIG_BYTES; rfl

/-- The places at which the parcels start, with the end last. -/
def Starts (y : Party.Member) (D : List ℕ) (s : alloc.vec.Vec Usize) : Prop :=
  s.val.length = D.length + 1 ∧ ∀ k (hk : k < s.val.length), s.val[k].val = y.parcelAt D k
theorem parcels_spec (hw : Words64) (hA : Answers O) {x : member.Member} {y : Party.Member} (h : Sees x y) (dealers : Slice U32)
    (hin : ∀ i ∈ nats dealers.val, i ∈ y.batch.listed) (hl : dealers.val.length ≤ 128) :
    member.Member.parcels x dealers ⦃ s => Starts y (nats dealers.val) s ⦄ := by
  unfold member.Member.parcels member.Member.parcels_loop
  have hmax := links_max hw
  have hh := h.sane.headerLen
  have sb := @sig_bytes_val X
  have lD : (nats dealers.val).length = dealers.val.length := by simp
  refine spec_bind (header_len_spec _ _ h.shape h.sane) fun i1 e1 => ?_
  step as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  have b4 := Nat.mul_le_mul hl (show i3.val ≤ 21012 by omega)
  step as ⟨i4, e4⟩
  have e4' : i4.val = dealers.val.length * i3.val := by simpa using e4
  step as ⟨i5, e5⟩
  step as ⟨s0, es0⟩
  refine index_loop _ (fun k (s : alloc.vec.Vec Usize) => s.val.length = k + 1 ∧
    ∀ j (hj : j < s.val.length), s.val[j].val = y.parcelAt (nats dealers.val) j) _ _ _ _ (by simp) ?_ ?_ ?_
  · refine ⟨by simp [es0, alloc.slice.Slice.into_vec, Array.make], fun j hj => ?_⟩
    obtain rfl : j = 0 := by simpa [es0, alloc.slice.Slice.into_vec, Array.make] using hj
    simp only [es0, alloc.slice.Slice.into_vec, Array.make, parcelAt_zero, lD]
    simp [e5, e4', e3, e2, e1, sb]
  · rintro k it it' s hk e ⟨h1, h2⟩
    have hk : k.val < dealers.val.length := by simpa using hk
    simp only [member.Member.parcels_loop.body, e, bind_tc_ok]
    step as ⟨a, ea⟩
    step as ⟨i, ei⟩
    have ed : (nats dealers.val).getD k.val 0 = i.val := by rw [ei]; exact nats_getD hk
    refine spec_bind (parcel_len_spec _ _ h.shape h.sane i x.links.me (hin _ (ed ▸ getD_mem (by omega))) (h.me ▸ h.mine) hA)
      fun n en => ?_
    have ea' : a.val = y.parcelAt (nats dealers.val) k.val := by rw [ea]; exact h2 _ _
    have b1 := parcelAt_le h.sane (D := nats dealers.val) (by omega) (k := k.val) (by omega)
    have b2 := h.sane.parcelLen i.val x.links.me.val
    step as ⟨c, ec⟩
    step as ⟨s', es'⟩
    refine ⟨_, rfl, by simp [es', h1], fun j hj => ?_⟩
    by_cases hj' : j < s.val.length
    · simp only [es', List.getElem_append_left hj']; exact h2 j hj'
    · obtain rfl : j = k.val + 1 := by simp [es'] at hj; omega
      rw [parcelAt_succ _ _ (by omega), ed, ← h.me, ← en, ← ea', ← ec]
      simp [es', h1]
  · rintro it it' s e ⟨h1, h2⟩
    simp only [member.Member.parcels_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h1, h2⟩

theorem slice_full (s : Slice U8) : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFullSlice U8) s () = .ok s := rfl
theorem vec_full (v : alloc.vec.Vec U8) : alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice U8) v () = .ok v.slice := by
  simp [alloc.vec.Vec.index]
/-- The dealer's signed header and the member's parcel hold. -/
def Holding (O : Party.Oracles) (y : Party.Member) (header : Bytes) (i : ℕ) (signed parcel : Bytes) : Prop :=
  (if i = y.me then signed.take y.batch.headerLen = header else y.batch.Fits O i y.me (signed.take y.batch.headerLen) parcel) ∧
    y.task.who.signed O i "gyre/header" (y.batch.named O 14 i (signed.take y.batch.headerLen)) (signed.drop y.batch.headerLen)
theorem dealt_spec (hw : Words64) (hA : Answers O) {x : member.Member} {y : Party.Member} (h : Sees x y) (own : deal.Dealing)
    (i : U32) (hi : i.val ∈ y.batch.listed) (signed parcel : Slice U8) (hs : signed.val.length = y.batch.headerLen + 4627) :
    member.Member.dealt x own i signed parcel ⦃ r => r = true ↔
      Holding O y (bytes own.header.val) i.val (bytes signed.val) (bytes parcel.val) ⦄ := by
  unfold member.Member.dealt
  have hmax := links_max hw
  have hh := h.sane.headerLen
  refine spec_bind (header_len_spec _ _ h.shape h.sane) fun n en => ?_
  refine spec_bind (tb_slice_to_read signed n (by omega)) fun hd ehd => ?_
  have eh : bytes hd.val = (bytes signed.val).take y.batch.headerLen := by rw [ehd, en, bytes_take]
  have lh : hd.val.length = y.batch.headerLen := by rw [ehd]; simp; omega
  refine spec_bind (Pₘ := fun f : Bool => f = true ↔ if i.val = y.me then (bytes signed.val).take y.batch.headerLen = bytes own.header.val
    else y.batch.Fits O i.val y.me ((bytes signed.val).take y.batch.headerLen) (bytes parcel.val)) ?_ fun f ef => ?_
  · split
    · rename_i e
      have e' : i.val = y.me := by rw [e, h.me]
      rw [slice_full, bind_tc_ok, vec_full, bind_tc_ok, slice_eq, if_pos e', ← eh]
      exact (spec_ok _).2 (decide_eq_true_iff.trans bytes_inj.symm)
    · rename_i e
      have e' : i.val ≠ y.me := fun c => e (UScalar.eq_of_val_eq (by rw [c, h.me]))
      refine spec_bind (header_parses_spec _ _ h.shape h.sane hd) fun c ec => ?_
      rw [if_neg e', ← eh, ← h.me]
      split
      · rename_i hc
        exact parcel_fits_spec _ _ h.shape h.sane i x.links.me hi (h.me ▸ h.mine) e hd parcel lh (ec.1 hc).2 hA
      · rename_i hc
        exact (spec_ok _).2 ⟨nofun, fun hf => absurd (ec.2 ⟨lh, hf.2.1⟩) hc⟩
  split
  · rename_i hf
    refine spec_bind (named_spec _ _ h.shape _ i hd (by omega) hA) fun a ea => ?_
    refine spec_bind (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec ⟨n⟩ signed (by simp [Slice.length]; omega))
      fun s ⟨es, _⟩ => ?_
    refine spec_mono (committee_signed_spec _ i _ a s (h.entry _ hi) hA) fun r er => ?_
    rw [er, ea, es, eh, header_bytes, of_header_val, bytes_drop, en, Holding, ← h.who]
    exact ⟨fun c => ⟨ef.1 hf, c⟩, fun c => c.2⟩
  · rename_i hf
    exact (spec_ok _).2 ⟨nofun, fun c => absurd (ef.2 c.1) hf⟩
omit X in
theorem request_at {b : Bytes} {i : ℕ} {D : List ℕ} {f : ℕ} {m : Party.Request} (h : Party.request b i D f = some m) : i < b.length := by
  unfold Party.request at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨a, ha, -⟩ := h
  exact (parties_some ha).1
omit X in
theorem header_within (y : Party.Member) (D : List ℕ) {k : ℕ} (hk : k < D.length) :
    1 + D.length + (k + 1) * (y.batch.headerLen + 4627) ≤ y.parcelAt D D.length := by
  have := parcelAt_mono y D (Nat.zero_le D.length) le_rfl
  have := Nat.mul_le_mul_right (y.batch.headerLen + 4627) (show k + 1 ≤ D.length from hk)
  rw [parcelAt_zero, show D.length * (1 + y.batch.headerLen + 4627) = D.length + D.length * (y.batch.headerLen + 4627) by ring] at *
  omega
/-- The slice of the body from one start to the next is the parcel. -/
theorem parcel_slice {y : Party.Member} {D : List ℕ} {k : ℕ} (hk : k < D.length) (b : List U8) :
    bytes (List.slice (y.parcelAt D k) (y.parcelAt D (k + 1)) b) = y.parcel D (bytes b) k := by
  rw [parcelAt_succ y D hk, cut_slice]; rfl
theorem well_formed_loop_spec (hw : Words64) (hA : Answers O) {x : member.Member} {y : Party.Member} (h : Sees x y) (body : Slice U8)
    (dealers : alloc.vec.Vec U32) (hin : ∀ i ∈ nats dealers.val, i ∈ y.batch.listed) (hl : dealers.val.length ≤ 128) (d size : Usize)
    (hd : d.val = dealers.val.length) (hs : size.val = y.batch.headerLen + 4627) (starts : alloc.vec.Vec Usize)
    (hst : Starts y (nats dealers.val) starts) (hend : y.parcelAt (nats dealers.val) d.val ≤ body.val.length) (own : deal.Dealing) :
    member.Member.well_formed_loop0 ⟨0#usize, d⟩ x.task.kind x.task.committee.f x.task.committee.t x.task.committee.label x.task.committee.origin x.task.committee.parent
      x.task.committee.keys x.task.committee.links x.task.sharing x.task.attempts x.task.at_once x.task.form
      x.task.target x.task_name x.stage x.seen x.batch_seed x.hedge_seed x.calls x.hedge x.seed x.spare_seed x.link
      x.hello x.shape.session x.shape.listed x.shape.spare x.shape.objections x.shape.f x.shape.len x.dealing x.received
      x.missing x.waiting x.links.me x.links.members x.links.session x.links.pad x.links.sending x.links.checking x.view
      x.stated x.earlier x.folds x.fresh x.work x.check x.local x.ready x.key x.key_hat x.approved x.first x.mu
      x.challenges x.doubts x.rho x.stored x.certificate x.last x.failed body dealers d size starts own true ⦃ r =>
      r = true ↔ ∀ k < d.val, Holding O y (bytes own.header.val) ((nats dealers.val).getD k 0)
        (y.signedHeader (nats dealers.val) (bytes body.val) k) (y.parcel (nats dealers.val) (bytes body.val) k) ⦄ := by
  unfold member.Member.well_formed_loop0
  have hmax := links_max hw
  have hh := h.sane.headerLen
  have lD : (nats dealers.val).length = d.val := by simp [hd]
  refine index_loop _ (fun n (r : Bool) => r = true ↔ ∀ k < n, Holding O y (bytes own.header.val) ((nats dealers.val).getD k 0)
    (y.signedHeader (nats dealers.val) (bytes body.val) k) (y.parcel (nats dealers.val) (bytes body.val) k)) _ _ _ _ (by simp)
    (by simp) ?_ ?_
  · rintro k it it' r hk e hr
    simp only [member.Member.well_formed_loop0.body, e, bind_tc_ok]
    have b0 := header_within y (nats dealers.val) (k := k.val) (by omega)
    have b1 := Nat.mul_le_mul (show k.val + 1 ≤ 128 by omega) (show size.val ≤ 21012 by omega)
    have b2 : (k.val + 1) * size.val = k.val * size.val + size.val := by ring
    rw [lD, ← hs] at b0
    step as ⟨i1, e1⟩; step as ⟨i2, e2⟩; step as ⟨i3, e3⟩; step as ⟨i4, e4⟩; step as ⟨i5, e5⟩
    have b3 : i5.val * size.val = (k.val + 1) * size.val := by rw [e5]
    step as ⟨i6, e6⟩; step as ⟨i7, e7⟩
    have e7' : i7.val = i3.val + size.val := by omega
    step as ⟨sg, esg, lsg⟩
    have es : bytes sg.val = y.signedHeader (nats dealers.val) (bytes body.val) k.val := by
      rw [esg, e7', cut_slice, e3, e2, e1, Party.Member.signedHeader, lD, hs]
    split
    · rename_i c
      have l1 := hst.1
      step as ⟨i, ei⟩
      have ed : (nats dealers.val).getD k.val 0 = i.val := by rw [ei]; exact nats_getD (by omega)
      step as ⟨a, ea⟩; step as ⟨j, ej⟩; step as ⟨z, ez⟩
      have ea' : a.val = y.parcelAt (nats dealers.val) k.val := by rw [ea]; exact hst.2 _ _
      have ez' : z.val = y.parcelAt (nats dealers.val) (k.val + 1) := by rw [ez, ← ej]; exact hst.2 _ _
      have m1 := parcelAt_mono y (nats dealers.val) (k := k.val) (n := k.val + 1) (by omega) (by omega)
      have m2 := parcelAt_mono y (nats dealers.val) (k := k.val + 1) (n := d.val) (by omega) (by omega)
      step as ⟨p, ep, lp⟩
      have ep' : bytes p.val = y.parcel (nats dealers.val) (bytes body.val) k.val := by rw [ep, ea', ez', parcel_slice (by omega)]
      refine spec_bind (dealt_spec hw hA h own i (hin _ (ed ▸ getD_mem (by omega))) sg p
        (by simp only [Slice.length] at lsg; omega)) fun b eb => ?_
      rw [es, ep', ← ed] at eb
      split <;> rename_i c' <;> refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      · exact ⟨fun _ n hn => (Nat.lt_succ_iff_lt_or_eq.1 hn).elim (hr.1 c n) fun e => e ▸ eb.1 c', fun _ => rfl⟩
      · exact ⟨nofun, fun a => absurd (eb.2 (a _ (Nat.lt_succ_self _))) c'⟩
    · rename_i c
      exact (spec_ok _).2 ⟨_, rfl, nofun, fun a => absurd (hr.2 fun n hn => a n (by omega)) c⟩
  · rintro it it' r e hr
    simp only [member.Member.well_formed_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hr⟩
theorem well_formed_loop_same : @member.Member.well_formed_loop1 X = @member.Member.well_formed_loop0 X := rfl
omit X in
theorem wellFormed_eq (y : Party.Member) (header b : Bytes) {D : List ℕ} (hD : Party.parties b 0 y.batch.listed = some D) :
    y.wellFormed O header b = (Party.request b (y.parcelAt D D.length) D y.batch.f).bind fun req =>
      if y.task.who.T ≤ D.length ∧ y.me ∈ D ∧ (y.task.kind = .sign → y.task.fit ((y.batch.len - 16) * (D.length - y.batch.f)) ≠ 0) ∧
        ∀ k < D.length, Holding O y header (D.getD k 0) (y.signedHeader D b k) (y.parcel D b k) then some (D, req) else none := by
  simp only [Party.Member.wellFormed, hD, Option.bind_eq_bind]
  show (Party.request b (y.parcelAt D D.length) D y.batch.f).bind _ = _
  exact congrArg _ (funext fun _ => if_congr Iff.rfl rfl rfl)
omit X in
theorem rising_few {D L : List ℕ} (h : D.Pairwise (· < ·)) (hin : ∀ i ∈ D, i ∈ L) : D.length ≤ L.length :=
  (List.subperm_of_subset (h.imp Nat.ne_of_lt) hin).length_le
def Parsed (a : alloc.vec.Vec U32 × links.Request) (c : List ℕ × Party.Request) : Prop := nats a.1.val = c.1 ∧ RequestIs a.2 c.2
theorem well_formed_spec (hw : Words64) (hA : Answers O) {keyed : Bool} {x : member.Member} {y : Party.Member} (hB : Base O keyed x y)
    (hJ : Joined x y) {header : Bytes} {own : List Fq} (hd : Deals O x y header own) (body : Slice U8) :
    member.Member.well_formed x body ⦃ r => Option.Rel Parsed r (y.wellFormed O header (bytes body.val)) ⦄ := by
  have h := sees_of hB hJ
  have hmax := links_max hw
  have hh := h.sane.headerLen
  have few := h.sane.few
  have sb := @sig_bytes_val X
  obtain ⟨dl, hdl, ehd, -⟩ := hd
  unfold member.Member.well_formed
  refine spec_bind (parties_at_spec body 0#usize _) fun o eo => ?_
  rw [deref_val, h.shape.listed, show (0#usize : Usize).val = 0 from rfl] at eo
  cases o with
  | none =>
    simp only [branch_none, bind_tc_ok, from_residual_eq, spec_ok, Party.Member.wellFormed, ← eo]
    exact .none
  | some D =>
  have hD : Party.parties (bytes body.val) 0 y.batch.listed = some (nats D.val) := eo.symm
  obtain ⟨-, rise, hin⟩ := parties_some hD
  have hin : ∀ i ∈ nats D.val, i ∈ y.batch.listed := fun i hi => (hin i hi).2
  have lD : (nats D.val).length = D.val.length := by simp
  have hl : D.val.length ≤ 128 := lD ▸ (rising_few rise hin).trans few
  have eT : y.task.who.T = x.task.committee.t.val := by rw [← h.who]; rfl
  have v1 := hB.valid.1.1; have v2 := hB.valid.1.2.1
  have no (c : ¬ (y.task.who.T ≤ D.val.length ∧ y.me ∈ nats D.val ∧
      (y.task.kind = .sign → y.task.fit ((y.batch.len - 16) * (D.val.length - y.batch.f)) ≠ 0))) :
      Option.Rel Parsed none (y.wellFormed O header (bytes body.val)) := by
    rw [wellFormed_eq y header _ hD, lD]
    cases Party.request (bytes body.val) (y.parcelAt (nats D.val) D.val.length) (nats D.val) y.batch.f with
    | none => exact .none
    | some q => rw [Option.bind_some, if_neg fun a => c ⟨a.1, a.2.1, a.2.2.1⟩]; exact .none
  simp only [branch_some, bind_tc_ok, well_formed_loop_same]
  refine spec_bind (header_len_spec _ _ h.shape h.sane) fun n en => ?_
  step as ⟨size, es⟩
  refine spec_bind (parcels_spec hw hA h D.deref (by simpa using hin) (by simpa using hl)) fun st hst => ?_
  rw [deref_val] at hst
  split <;> rename_i c1
  · exact (spec_ok _).2 (no fun a => by scalar_tac)
  have hT : y.task.who.T ≤ D.val.length := by scalar_tac
  refine spec_bind (place_spec D.deref x.links.me (by rw [deref_val]; exact rise.imp Nat.ne_of_lt)) fun p ep => ?_
  rw [deref_val, h.me] at ep
  split <;> rename_i c2
  · exact (spec_ok _).2 (no fun a => absurd (List.idxOf_lt_length_iff.2 a.2.1) (by rw [← ep, c2]; simp))
  have hme : y.me ∈ nats D.val := by
    by_contra a
    exact c2 (UScalar.eq_of_val_eq (by rw [ep, List.idxOf_eq_length_iff.2 a]; simp))
  refine spec_bind (work_kind_eq _ _) fun c ec => ?_
  split
  case' isTrue hc =>
    have ll := h.shape.length
    have cnt := hJ.count
    refine spec_bind (task_attempts_with_spec x.task y.task hB.task hB.valid _ D.len (fun _ => by simp; omega) (by simp; omega)
      (by simp; omega) (by simpa using hl)) fun a ea => ?_
    have ea : a.val = y.task.fit ((y.batch.len - 16) * (D.val.length - y.batch.f)) := by
      rw [ea, ec.1 hc, hJ.len, hJ.f]; simp [ll]
    split <;> rename_i c3
    · exact (spec_ok _).2 (no fun b => b.2.2 (by rw [hB.task.kind, ec.1 hc]; rfl) (by rw [← ea, c3]; rfl))
    have hfit : y.task.kind = .sign → y.task.fit ((y.batch.len - 16) * (D.val.length - y.batch.f)) ≠ 0 :=
      fun _ b => c3 (UScalar.eq_of_val_eq (ea.trans b))
  case' isFalse hc =>
    have hfit : y.task.kind = .sign → y.task.fit ((y.batch.len - 16) * (D.val.length - y.batch.f)) ≠ 0 := fun b => by
      rw [hB.task.kind] at b
      exact absurd (ec.2 (by cases e : x.task.kind <;> rw [e] at b <;> first | rfl | cases b)) hc
  all_goals
    have l1 := hst.1
    step as ⟨z, ez⟩
    have ez' : z.val = y.parcelAt (nats D.val) D.val.length := by rw [ez]; simpa using hst.2 D.val.length (by omega)
    refine spec_bind (request_read_spec body z D.deref x.shape.f (by simp; omega) (by have := h.shape.f; have := h.sane.many; omega))
      fun q hq => ?_
    rw [deref_val, ez', h.shape.f] at hq
    rw [wellFormed_eq y header _ hD, lD]
    generalize hr : Party.request (bytes body.val) (y.parcelAt (nats D.val) D.val.length) (nats D.val) y.batch.f = rq at hq
    cases hq with
    | none => simp only [branch_none, bind_tc_ok, from_residual_eq, spec_ok]; exact .none
    | some hq =>
    simp only [branch_some, bind_tc_ok, hdl, core.option.Option.as_ref]
    rw [← hdl]
    refine spec_bind (well_formed_loop_spec hw hA h body D hin hl D.len size (by simp) (by omega) st hst
      (by have := request_at hr; simp at this ⊢; omega) dl) fun r er => ?_
    rw [ehd, vec_len_val] at er
    split <;> rename_i c4 <;> rw [spec_ok, Option.bind_some]
    · rw [if_pos ⟨hT, hme, hfit, er.1 c4⟩]; exact .some ⟨rfl, hq⟩
    · rw [if_neg fun a => c4 (er.2 a.2.2.2)]; exact .none

/-- What the later steps use of a test that has its form. -/
structure Formed (O : Party.Oracles) (y : Party.Member) (b : Bytes) (D : List ℕ) : Prop where
  (parse : Party.parties b 0 y.batch.listed = some D) (count : y.task.who.T ≤ D.length) (mine : y.me ∈ D)
  (fit : y.task.kind = .sign → y.task.fit ((y.batch.len - 16) * (D.length - y.batch.f)) ≠ 0) (stop : y.parcelAt D D.length < b.length)
  (fits : ∀ k < D.length, D.getD k 0 ≠ y.me →
    y.batch.Fits O (D.getD k 0) y.me ((y.signedHeader D b k).take y.batch.headerLen) (y.parcel D b k))
omit X in
theorem formed_of {y : Party.Member} {header b : Bytes} {D : List ℕ} {q : Party.Request} (h : y.wellFormed O header b = some (D, q)) :
    Formed O y b D ∧ ReqOk D y.batch.f q := by
  cases hD : Party.parties b 0 y.batch.listed with
  | none => simp [Party.Member.wellFormed, hD] at h
  | some D' =>
  rw [wellFormed_eq y header b hD, Option.bind_eq_some_iff] at h
  obtain ⟨q', hq, h⟩ := h
  split_ifs at h with c
  cases h
  exact ⟨⟨hD, c.1, c.2.1, c.2.2.1, request_at hq, fun k hk hn => by have := (c.2.2.2 k hk).1; rwa [if_neg hn] at this⟩, request_ok hq⟩
omit X in
theorem Formed.listed {y : Party.Member} {b : Bytes} {D : List ℕ} (h : Formed O y b D) : ∀ i ∈ D, i ∈ y.batch.listed :=
  fun i hi => ((parties_some h.parse).2.2 i hi).2
theorem Formed.few {y : Party.Member} {b : Bytes} {D : List ℕ} (h : Formed O y b D) (hs : Sane y.batch) : D.length ≤ 128 :=
  (rising_few (parties_some h.parse).2.1 h.listed).trans hs.few
omit X in
/-- The parcel of another dealer holds a sealed key and its name, and lies within the bytes. -/
theorem Formed.room {y : Party.Member} {b : Bytes} {D : List ℕ} (h : Formed O y b D) {k : ℕ} (hk : k < D.length)
    (hn : D.getD k 0 ≠ y.me) : 1664 ≤ y.batch.parcelLen (D.getD k 0) y.me ∧ y.parcelAt D k + y.batch.parcelLen (D.getD k 0) y.me ≤ b.length := by
  have := parcelAt_mono y D (k := k + 1) (n := D.length) hk le_rfl
  have := h.stop
  rw [parcelAt_succ y D hk] at *
  refine ⟨?_, by omega⟩
  unfold Party.Batch.parcelLen
  rw [if_neg hn]; split <;> simp [Party.parcelHead]

/-- The key from dealer number `k`, if it unseals. -/
def keyAt (O : Party.Oracles) (y : Party.Member) (D : List ℕ) (b : Bytes) (k i : ℕ) : Option Bytes :=
  if i = y.me then some (Party.zeros 32) else
    y.batch.unseal O ((y.me, i) ∈ y.batch.objections) i y.me (if (y.me, i) ∈ y.batch.objections then y.spareSeed else O.linkKemSeed y.link)
      ((y.parcel D b k).take Party.sealBytes) (Party.cut (y.parcel D b k) Party.sealBytes 64)
theorem key_from_spec (hw : Words64) (hA : Answers O) {x : member.Member} {y : Party.Member} (h : Sees x y)
    (hs : bytes x.spare_seed.val = y.spareSeed) (hl : bytes x.link.val = y.link) (body : Slice U8) {D : List ℕ}
    (hF : Formed O y (bytes body.val) D) {k : ℕ} (hk : k < D.length) (i : U32) (hi : D.getD k 0 = i.val) (a : Usize)
    (ha : a.val = y.parcelAt D k) :
    member.Member.key_from x i body a ⦃ r => r.map (bytes ·.val) = keyAt O y D (bytes body.val) k i.val ⦄ := by
  unfold member.Member.key_from keyAt
  have hmax := links_max hw
  split <;> rename_i c
  · rw [if_pos (by rw [c, h.me])]; exact (spec_ok _).2 rfl
  have c' : i.val ≠ y.me := fun e => c (UScalar.eq_of_val_eq (by rw [e, h.me]))
  obtain ⟨r1, r2⟩ := hF.room hk (hi ▸ c')
  rw [bytes_length] at r2
  have hb := body.property
  have i128 := (h.sane.range _ (hi ▸ hF.listed _ (getD_mem hk))).2
  have m128 := (h.sane.range _ h.mine).2
  refine spec_bind (seal_bytes_spec hA) fun n en => ?_
  step as ⟨j, ej⟩
  step as ⟨s, es, ls⟩
  refine spec_bind (seal_bytes_spec hA) fun n' en' => ?_
  step as ⟨j', ej'⟩
  step as ⟨nm, enm⟩
  have e1 : bytes s.val = (y.parcel D (bytes body.val) k).take Party.sealBytes := by
    rw [es, ej, cut_slice, Party.Member.parcel, cut_take _ _ _ _ (by show 1600 ≤ _; omega), ha, en]
  have e2 : bytes nm.val = Party.cut (y.parcel D (bytes body.val) k) Party.sealBytes 64 := by
    rw [enm, ej', Party.Member.parcel, cut_of_cut _ _ _ _ _ (by show 1600 + 64 ≤ _; omega), ha, en']
  refine spec_bind (objected_spec _ _ h.shape i x.links.me (by omega) (by have := h.me; omega)) fun o eo => ?_
  rw [if_neg c', ← e1, ← e2, ← hs, ← hl, ← h.me]
  split <;> rename_i co
  · rw [if_pos (eo.1 co), decide_eq_true (eo.1 co)]
    exact unseal_spec _ _ h.shape _ _ _ _ _ (by simp only [Slice.length] at ls; omega) hA
  · rw [if_neg fun e => co (eo.2 e), decide_eq_false fun e => co (eo.2 e)]
    exact unseal_link_spec _ _ h.shape _ _ _ _ _ (by simp only [Slice.length] at ls; omega) hA
def keysOf (O : Party.Oracles) (y : Party.Member) (D : List ℕ) (b : Bytes) : List (ℕ × Option Bytes) := D.zip (D.mapIdx (keyAt O y D b))
def Lacks (y : Party.Member) (a : ℕ × Option Bytes) : Prop := a.2 = none ∧ (y.me, a.1) ∉ y.batch.objections
def Fails (y : Party.Member) (a : ℕ × Option Bytes) : Prop := a.2 = none ∧ (y.me, a.1) ∈ y.batch.objections
omit X in
theorem keysOf_take (y : Party.Member) (D : List ℕ) (b : Bytes) {k : ℕ} (hk : k < D.length) :
    (keysOf O y D b).take (k + 1) = (keysOf O y D b).take k ++ [(D.getD k 0, keyAt O y D b k (D.getD k 0))] := by
  rw [List.take_add_one, List.getElem?_eq_getElem (by simpa [keysOf] using hk)]
  simp [keysOf, List.getElem?_eq_getElem hk]
theorem take_keys_spec (hw : Words64) (hA : Answers O) {x : member.Member} {y : Party.Member} (h : Sees x y)
    (hs : bytes x.spare_seed.val = y.spareSeed) (hl : bytes x.link.val = y.link) (hm : x.missing.val = []) (hf : x.failed = false)
    (dealers : Slice U32) (body : Slice U8) (hF : Formed O y (bytes body.val) (nats dealers.val)) :
    member.Member.take_keys x dealers body ⦃ x' => ∃ g m f, x' = { x with received := g, missing := m, failed := f } ∧
      let K := keysOf O y (nats dealers.val) (bytes body.val)
      seeds g = K.map (·.2.getD (Party.zeros 32)) ∧ nats m.val = (K.filter (Lacks y ·)).map (·.1) ∧ (f = true ↔ ∃ a ∈ K, Fails y a) ⦄ := by
  unfold member.Member.take_keys member.Member.take_keys_loop
  have hmax := links_max hw
  have lD : (nats dealers.val).length = dealers.val.length := by simp
  have few := hF.few h.sane
  refine spec_bind (parcels_spec hw hA h dealers hF.listed (by omega)) fun st hst => ?_
  let K := keysOf O y (nats dealers.val) (bytes body.val)
  refine spec_bind (index_loop _ (fun n (s : alloc.vec.Vec (Array U8 32#usize) × alloc.vec.Vec U32 × Bool) =>
    seeds s.1 = (K.take n).map (·.2.getD (Party.zeros 32)) ∧ nats s.2.1.val = ((K.take n).filter (Lacks y ·)).map (·.1) ∧
      (s.2.2 = true ↔ ∃ a ∈ K.take n, Fails y a) ∧ s.1.val.length ≤ n ∧ s.2.1.val.length ≤ n)
    (fun r => r.2.2.1 = x.links ∧ seeds r.1 = K.map (·.2.getD (Party.zeros 32)) ∧ nats r.2.1.val = (K.filter (Lacks y ·)).map (·.1) ∧
      (r.2.2.2 = true ↔ ∃ a ∈ K, Fails y a)) _ _ _ (by simp) (by simp [seeds, hm, hf, nats]) ?_ ?_) ?_
  · rintro k it it' ⟨g, m, f⟩ hk e ⟨h1, h2, h3, h4, h5⟩
    have hk : k.val < dealers.val.length := by simpa using hk
    dsimp only at h1 h2 h3 h4 h5
    simp only [member.Member.take_keys_loop.body, e, bind_tc_ok]
    have l1 := hst.1
    step as ⟨i, ei⟩
    have ed : (nats dealers.val).getD k.val 0 = i.val := by rw [ei]; exact nats_getD hk
    step as ⟨a, ea⟩
    refine spec_bind (key_from_spec hw hA (y := y) { h with } hs hl body hF (k := k.val) (by omega) i ed a (by rw [ea]; exact hst.2 _ _))
      fun o eo => ?_
    have eK : K.take (k.val + 1) = K.take k.val ++ [(i.val, o.map (bytes ·.val))] := by rw [keysOf_take _ _ _ (by omega), ed, eo]
    have i128 := (h.sane.range _ (ed ▸ hF.listed _ (getD_mem (by omega)))).2
    have m128 := (h.sane.range _ h.mine).2
    rw [eK]
    cases o with
    | some key =>
      step as ⟨g', eg⟩
      refine ⟨_, rfl, ?_, ?_, ?_, by simp [eg]; omega, by simp; omega⟩
      · simp [seeds, eg] at h1 ⊢; exact h1
      · simp [h2, Lacks]
      · simp [h3, Fails]
    | none =>
      step as ⟨g', eg⟩
      step as ⟨j, ej⟩
      obtain rfl : j = i := by rw [ej, ei]
      have e1 : seeds g' = (K.take k.val ++ [(j.val, (none : Option Bytes))]).map (·.2.getD (Party.zeros 32)) := by
        simp only [seeds, eg, List.map_append] at h1 ⊢; rw [h1]; rfl
      refine spec_bind (objected_spec _ _ h.shape j x.links.me (by omega) (by have := h.me; omega)) fun c ec => ?_
      rw [h.me] at ec
      split <;> rename_i hc
      · refine (spec_ok _).2 ⟨_, rfl, e1, ?_, ?_, by simp [eg]; omega, by simp; omega⟩
        · simp [h2, Lacks, ec.1 hc]
        · exact ⟨fun _ => ⟨(j.val, none), by simp, rfl, ec.1 hc⟩, fun _ => rfl⟩
      · step as ⟨j', ej'⟩
        step as ⟨m', em⟩
        have ej2 : j' = j := by rw [ej', ej]
        have nc : (y.me, j.val) ∉ y.batch.objections := fun e => hc (ec.2 e)
        refine ⟨_, rfl, e1, ?_, ?_, by simp [eg]; omega, by simp [em]; omega⟩
        · rw [em, nats_append, h2, List.filter_append, List.map_append, ej2]; simp [Lacks, nc, nats]
        · simp [h3, Fails, nc]
  · rintro it it' ⟨g, m, f⟩ e ⟨h1, h2, h3, -⟩
    simp only [member.Member.take_keys_loop.body, e, bind_tc_ok]
    have : K.take dealers.len.val = K := List.take_of_length_le (by simp [K, keysOf])
    rw [this] at h1 h2 h3
    exact (spec_ok _).2 ⟨_, rfl, rfl, h1, h2, h3⟩
  · rintro ⟨g, m, l, f⟩ ⟨rfl, h1, h2, h3⟩
    exact (spec_ok _).2 ⟨g, m, f, rfl, h1, h2, h3⟩
theorem test_loop_spec (hw : Words64) (hA : Answers O) (t : task.Task) (hk : Keyed t.committee) (hedge : Array U8 64#usize)
    (m : alloc.vec.Vec U32) (hm : m.val.length ≤ 128) (l : links.Links) (hl : Entry t.committee l.me.val)
    (he : ∀ i ∈ nats m.val, Entry t.committee i) (id : task.Identity) (out : alloc.vec.Vec U8) (ho : out.val.length ≤ 1) :
    member.Member.test_loop ⟨0#usize, m.len⟩ t hedge m l id out ⦃ r => r.1 = t ∧ r.2.1 = l ∧ bytes r.2.2.val = bytes out.val ++
      (nats m.val).flatMap fun i => Party.byte l.me.val :: Party.byte i ::
        (identity id (bytes hedge.val)).sign O "gyre/objection" (Party.objectionText O (committee t.committee) l.me.val i) ⦄ := by
  unfold member.Member.test_loop
  have hmax := links_max hw
  refine index_loop _ (fun n (s : alloc.vec.Vec U8) => s.val.length ≤ 1 + n * 4629 ∧ bytes s.val = bytes out.val ++
    ((nats m.val).take n).flatMap fun i => Party.byte l.me.val :: Party.byte i ::
      (identity id (bytes hedge.val)).sign O "gyre/objection" (Party.objectionText O (committee t.committee) l.me.val i)) _ _ _ _
    (by simp) (by simpa using ho) ?_ ?_
  · rintro k it it' s hk' e ⟨h1, h2⟩
    have hk' : k.val < m.val.length := by simpa using hk'
    simp only [member.Member.test_loop.body, e, bind_tc_ok]
    step as ⟨i, ei⟩
    have ed : (nats m.val).getD k.val 0 = i.val := by rw [ei]; exact nats_getD hk'
    refine spec_bind (put_objection_spec s id _ l.me i hedge hl (he _ (ed ▸ getD_mem (by simpa using hk'))) hk hA (by omega)) fun v ev => ?_
    refine (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩
    · have := congrArg List.length ev
      simp only [bytes_length, List.length_append, List.length_cons, identity_sign_length hA] at this; omega
    · rw [ev, h2, List.take_add_one, List.getElem?_eq_getElem (by simpa using hk'), ← List.getD_eq_getElem _ 0, ed]; simp
  · rintro it it' s e ⟨-, h2⟩
    simp only [member.Member.test_loop.body, e, bind_tc_ok]
    rw [List.take_of_length_le (by simp)] at h2
    exact (spec_ok _).2 ⟨_, rfl, rfl, rfl, h2⟩
end Refine.Gyre
