import Refine.MoulinMajorityFull.Proof.CoordinatorOutBase
open _root_.Rust MoulinMajority MoulinMajority.ByteBlame MoulinMajority.Packed
open moulin_majority_full.quorum
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Shared.Games Moulin.Proof moulin_majority_full
variable {G : Setup} {t : MoulinMajority.Task G} {c : quorum.Quorum} {n : ℕ} {kept : Bool} {fl : wire.Field} {f : MoulinMajority.Field G} {i j : Party G}

namespace Out
theorem packed_ok (h : QuorumFits c t) (z : t.slots ≠ 0) : Ok t := ⟨h.ok, h.batch.1, z⟩
theorem signers_pre : holders t true <+: t.partyList := signers_sort t ▸ List.take_prefix _ _
theorem targets_le (h : QuorumFits c t) (e : Stands t n kept fl f) : (f.targets t j).length ≤ 128 := by
  have := few h
  have o := e.formal
  cases f <;> simp only [Field.targets, List.length_nil] <;> first
    | omega | exact o.elim | exact List.length_erase_le.trans (o.2 ▸ signers_pre.length_le.trans this) | exact List.length_erase_le.trans this
    | exact (List.length_filter_le _ _).trans (dealSide_parties t _ ▸ side_le h _)
theorem extend (v : alloc.vec.Vec wire.Vector) (s : Slice wire.Vector) (h : v.val.length + s.val.length ≤ Usize.max) :
    alloc.vec.Vec.extend_from_slice wire.Vector.Insts.CoreCloneClone v s ⦃ r => r.val = v.val ++ s.val ⦄ := Plan.extend_spec _ (fun _ => rfl) v s h
theorem repeated (s : Slice wire.Vector) (k : Usize) (hs : s.val.length ≤ 4) (hk : k.val ≤ 128) :
    wire.repeated s k ⦃ r => r.val.length ≤ 512 ∧ r.val ⊆ s.val ⦄ := by
  unfold wire.repeated wire.repeated_loop
  have : s.len.val * k.val ≤ 4 * 128 := Nat.mul_le_mul (by simpa using hs) hk
  step as ⟨i, _⟩
  refine loop.spec_decr_nat (fun x => k.val - x.2.val) (fun x => x.2.val ≤ k.val ∧ x.1.val.length ≤ 4 * x.2.val ∧ x.1.val ⊆ s.val)
    _ _ _ ?_ ⟨by simp, by simp [alloc.vec.Vec.with_capacity], by simp [alloc.vec.Vec.with_capacity]⟩
  rintro ⟨l, i⟩ ⟨a1, a2, a3⟩
  unfold wire.repeated_loop.body
  dsimp only at *
  split
  · step with extend l s (by scalar_tac) as ⟨l', el⟩
    step as ⟨i', ei⟩
    exact ⟨by scalar_tac, by rw [el, List.length_append]; omega, by rw [el]; exact List.append_subset.2 ⟨a3, List.Subset.refl _⟩, by scalar_tac⟩
  · exact (spec_ok _).2 ⟨by omega, a3⟩
theorem sent_in (h : QuorumFits c t) (e : Stands t n kept fl f) {p} (hp : At t p j) :
    fl.sent_in c p ⦃ r => r.val.length ≤ 512 ∧ Shaped r.val (sentForm (bareLink t n j) j f) ∧ ((∀ m, f ≠ .packed m) → Short 512 r.val) ⦄ := by
  obtain ⟨u, ej⟩ := party h hp
  by_cases sd : j ∈ f.senders t
  swap
  · unfold wire.Field.sent_in
    step with sends h e hp as ⟨b, eb⟩
    rw [if_neg (by simp [eb, sd])]
    exact (spec_ok _).2 ⟨by simp, by unfold sentForm; rw [if_pos (show j ∉ f.senders (bareLink t n j).task from sd)]; exact ⟨by simp, rfl, fun _ => rfl⟩,
      fun _ => ⟨by simp, by simp⟩⟩
  have big := wide h.wide
  have nw : t.receivers = ∅ := by obtain ⟨-, b⟩ := h.batch; cases t <;> simp_all [Task.receivers]
  have room : (allParties t).length * (fl.entry.val.length + fl.other_entry.val.length + 33) ≤ 128 * 43 :=
    Nat.mul_le_mul (parties h ▸ few h) (by
      by_cases q : ∃ m, f = .packed m
      · obtain ⟨m, q⟩ := q; have := e.thin m q; omega
      · push Not at q; have := (e.entry q).1; have := (e.other q (List.ne_nil_of_mem sd)).1; omega)
  obtain ⟨r, er, sh⟩ := spec_imp_exists (field_sent_in_spec h.ok h.is (small h) h.batch.1 e.is (fun a b x => by subst x; exact e.formal)
    (bareLink t n j) rfl rfl (.inr nw) (by omega) p u)
  by_cases q : ∃ m, f = .packed m
  · obtain ⟨m, rfl⟩ := q
    suffices fl.sent_in c p ⦃ r => r.val.length ≤ 512 ⦄ by rw [er] at this ⊢; exact (spec_ok _).2 ⟨(spec_ok r).1 this, ej ▸ sh, fun a => (a m rfl).elim⟩
    obtain ⟨k0, -, -, ⟨sv, -⟩, -⟩ := e.is.2.2
    obtain ⟨lt, ej⟩ := List.getElem?_eq_some_iff.1 hp
    have lt' : p.val < fl.packing.val.sent.val.length := sv.length_eq ▸ lt
    have := (sv.get lt' lt).length_eq
    have fin : packed.routes.at (alloc.vec.Vec.deref fl.packing.val.sent) p ⦃ r => r.val.length ≤ 512 ⦄ :=
      spec_mono (Loops.at_spec' _ p (by simpa [alloc.vec.Vec.deref] using lt')) fun r a => by
        simp only [List.get_eq_getElem, packing, vectors] at this
        simp only [a, alloc.vec.Vec.deref, Slice.from_val, this]; split_ifs <;> simp
    unfold wire.Field.sent_in
    step with sends h e hp as ⟨b, eb⟩
    rw [if_pos (by simp [eb, sd])]
    step with field_entry_of_spec (c := fl) h.is (small h) p as ⟨s, _⟩
    rw [route, bind_tc_ok, ← route_eq]
    split at k0
    · rw [routeOf_nine k0]; simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]; exact fin
    · rw [routeOf_ten k0]; simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]; exact fin
  push Not at q
  suffices fl.sent_in c p ⦃ r => Short 512 r.val ⦄ by rw [er] at this ⊢; exact (spec_ok _).2 ⟨((spec_ok r).1 this).1, ej ▸ sh, fun _ => (spec_ok r).1 this⟩
  unfold wire.Field.sent_in
  step with sends h e hp as ⟨b, eb⟩
  split
  swap
  · exact (spec_ok _).2 ⟨by simp, by simp⟩
  step with field_entry_of_spec (c := fl) h.is (small h) p as ⟨s, es⟩
  have sh : Short 5 s.val := by rw [es]; split_ifs; exacts [e.entry q, e.other q (List.ne_nil_of_mem (a := j) (by simp_all))]
  have plain : alloc.slice.Slice.to_vec wire.Vector.Insts.CoreCloneClone s ⦃ r => Short 512 r.val ⦄ :=
    spec_mono (alloc.slice.Slice.to_vec_spec _ s fun _ _ => rfl) fun r a => by
      rw [show r.val = s.val from a ▸ rfl]; exact ⟨sh.1.trans (by omega), sh.2⟩
  have rep (k : Usize) (hk : k.val ≤ 128) (s4 : s.val.length ≤ 4) : wire.repeated s k ⦃ r => Short 512 r.val ⦄ :=
    spec_mono (repeated s k s4 hk) fun r a => ⟨a.1, fun v m => sh.2 v (a.2 m)⟩
  have tags : (do
      let i1 ← s.len + 1#usize
      let form1 ← alloc.vec.Vec.extend_from_slice wire.Vector.Insts.CoreCloneClone (alloc.vec.Vec.with_capacity wire.Vector i1) s
      let i2 ← fl.tags_in c p
      let v ← wire.Vector.bytes i2
      alloc.vec.Vec.push form1 v) ⦃ r => Short 512 r.val ⦄ := by
    have := sh.1
    step as ⟨i, _⟩
    step with extend (alloc.vec.Vec.with_capacity wire.Vector i) s (by simp [alloc.vec.Vec.with_capacity]) as ⟨w, ew⟩
    replace ew : w.val = s.val := ew
    step with tags_in h e hp as ⟨k, ek⟩
    have : (f.targets t j).length ≤ 128 := targets_le h e
    step as ⟨v, ev⟩
    step as ⟨r, er⟩
    refine ⟨by simp [er, ew]; omega, fun y m => ?_⟩
    rw [er, ew, List.mem_append, List.mem_singleton] at m
    exact m.elim (sh.2 y) fun a => by rw [a, ev.1, ek]; split_ifs <;> omega
  have v := e.is.2.2
  rw [route, bind_tc_ok]
  cases f <;> (first | exact e.formal.elim | exact (q _ rfl).elim | simp only [routeOf, v.1]) <;> first
    | exact e.formal.elim | exact plain | exact tags | (cases kept <;> exact plain) | skip
  step with field_dealt_to_spec h.ok h.is (small h) h.batch.1 e.is p u as ⟨k, ek⟩
  exact rep k (by rw [ek, ej]; exact targets_le h e) (by rw [es, v.2.2.1, ite_self]; exact e.few nofun)
theorem private_plain (h : QuorumFits c t) (e : Stands t n kept fl f) (q : ∀ m, f ≠ .packed m) {p} (hp : At t p j) :
    fl.private_in c p ⦃ r => Short 512 r.val ∧ ∀ v ∈ r.val, Plain v ⦄ := by
  obtain ⟨u, ej⟩ := party h hp
  have big := wide h.wide
  have rep (s : Slice wire.Vector) (sh : Short 4 s.val) (pl : ∀ v ∈ s.val, Plain v) (k : Usize) (hk : k.val ≤ 128) :
      wire.repeated s k ⦃ r => Short 512 r.val ∧ ∀ v ∈ r.val, Plain v ⦄ :=
    spec_mono (repeated s k sh.1 hk) fun r a => ⟨⟨a.1, fun v m => sh.2 v (a.2 m)⟩, fun v m => pl v (a.2 m)⟩
  have none' : (ok (alloc.vec.Vec.new wire.Vector) : Result _) ⦃ r => Short 512 r.val ∧ ∀ v ∈ r.val, Plain v ⦄ := by simp [Short]
  obtain ⟨b, eb, -⟩ := spec_imp_exists (field_takes_spec (c := fl) h.is (small h) p)
  obtain ⟨k, ek, ek'⟩ := spec_imp_exists (quorum_others_spec h.is (small h) fl.from p)
  have hk : k.val ≤ 128 := by have := side_le h fl.from; omega
  have v := e.is.2.2
  unfold wire.Field.private_in
  simp only [route, eb, ek, bind_tc_ok]
  cases b
  · cases f <;> (first | exact e.formal.elim | exact (q _ rfl).elim | simp only [routeOf, v.1]) <;> first | exact none' | (cases kept <;> exact none')
  cases f <;> (first | exact e.formal.elim | exact (q _ rfl).elim | simp only [routeOf, v.1, if_true]) <;> first
    | exact none' | (cases kept <;> exact none') | skip
  · step with field_dealt_from_spec h.ok h.is (small h) h.batch.1 e.is p u as ⟨m, em⟩
    refine rep _ (by simpa using e.four) (fun y m => ?_) m ?_
    · obtain ⟨x, -, a⟩ := forall₂_left v.2.1 y (by simpa using m); exact .inl ⟨x, a⟩
    · rw [em]; exact (List.length_filter_le _ _).trans (side_le h .Dealers)
  · unfold wire.TAG
    step as ⟨y, ey⟩
    simp only [Std.lift, bind_tc_ok]
    exact rep _ ⟨by simp, by simp [Array.make, ey.1]⟩ (by simpa [Array.make] using .inr ⟨_, ey⟩) k hk
  · rename_i w x
    step with symbols h e as ⟨y, ey⟩
    unfold wire.TAG
    step as ⟨z, ez⟩
    simp only [Std.lift, bind_tc_ok]
    obtain ⟨a, ea, ha⟩ : ∃ a, fl.entry.val = [a] ∧ VecIs a x := by
      have := v.2.2.1; unfold VecsAre at this; generalize fl.entry.val = l at this
      cases this with | cons a b => cases b; exact ⟨_, rfl, a⟩
    have lt := (e.entry q).2 a (by simp [ea])
    have le : t.groups x.2 ≤ x.2 := by
      unfold Task.groups Check.ceilDiv
      rcases x.2 with _ | m
      · simp
      · exact Nat.div_le_of_le_mul (by simp; nlinarith)
    rw [ha.1] at lt
    refine rep _ ⟨by simp, by simp [Array.make, ey.1, ez.1]; omega⟩ ?_ k hk
    simpa [Array.make] using ⟨.inl ⟨_, ey⟩, .inr ⟨_, ez⟩⟩
theorem signers_zero (z : t.slots = 0) : t.signers = t.parties := by
  rcases t with _ | ⟨_, _, _, _ | _, _⟩ | _ <;> first | rfl | exact absurd z (Nat.succ_ne_zero _)
theorem senders (h : QuorumFits c t) (l : Slice wire.Field) {fs : List (MoulinMajority.Field G)} (e : List.Forall₂ (Stands t n kept) l.val fs) :
    wire.senders l ⦃ s => (∃ f ∈ fs, f.senders t ≠ []) → ∀ j, j ∈ sideParties t s ↔ ∃ f ∈ fs, j ∈ f.senders t ⦄ := by
  refine spec_mono (wire_senders_spec l) fun s es ⟨f, m, ne⟩ j => ?_
  have nw : t.receivers = ∅ := by obtain ⟨-, b⟩ := h.batch; cases t <;> simp_all [Task.receivers]
  have sub : t.rounders.sort (· ≤ ·) ⊆ t.dealers ∧ t.dealers ⊆ t.partyList := by
    refine ⟨?_, Linking.Keep.dealers_sub⟩
    rw [rounders_sort, dealers_eq]
    have := olds_length_ge h.ok h.batch.1
    refine (List.take_prefix_take_left ?_).subset
    obtain ⟨-, b⟩ := h.batch
    cases t <;> simp_all [dealersEnd]
  have kp : (t.signers.sort (· ≤ ·)) ⊆ t.partyList ∧ (t.dealers ⊆ t.signers.sort (· ≤ ·)) := by
    refine ⟨signers_pre.subset, ?_⟩
    by_cases z : t.slots = 0
    · rw [signers_zero z]; exact sub.2
    · exact fun a m => (Finset.mem_sort _).2 ((sizes G t (packed_ok h z)).sizes.2.2.2.2.2.2.2.1 (List.mem_toFinset.2 m))
  have wid (a b) (ha : a ≠ .New) (hb : b ≠ .New) : widerOf a b ≠ .New ∧ (j ∈ sideParties t (widerOf a b) ↔ j ∈ sideParties t a ∨ j ∈ sideParties t b) := by
    have := @sub.1 j; have := @sub.2 j; have := @kp.1 j; have := @kp.2 j
    cases a <;> cases b <;> simp_all [widerOf, sideParties, news h, holders] <;> tauto
  have fold : ∀ (L : List Side) a, a ≠ .New → (∀ b ∈ L, b ≠ .New) →
      (j ∈ sideParties t (L.foldl widerOf a) ↔ j ∈ sideParties t a ∨ ∃ b ∈ L, j ∈ sideParties t b) := by
    intro L
    induction L with
    | nil => simp
    | cons b L ih =>
      intro a ha hL
      rw [List.foldl_cons, ih _ (wid a b ha (hL b (by simp))).1 fun x m => hL x (by simp [m]), (wid a b ha (hL b (by simp))).2]
      simp [or_assoc]
  have left (x) (m : x ∈ l.val) : ∃ f ∈ fs, Stands t n kept x f := forall₂_left e x m
  have right (f) (m : f ∈ fs) : ∃ x ∈ l.val, Stands t n kept x f := forall₂_left e.flip f m
  generalize hL : (l.val.filter (·.from ≠ .Coordinator)).map (·.from) = L
  have mem (b) : b ∈ L ↔ b ≠ .Coordinator ∧ ∃ x ∈ l.val, x.from = b := by
    rw [← hL]; simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun ⟨x, ⟨a, b⟩, c⟩ => ⟨c ▸ b, x, a, c⟩, fun ⟨a, x, b, c⟩ => ⟨x, ⟨b, c ▸ a⟩, c⟩⟩
  have new (b) (m : b ∈ L) : b ≠ .New := by
    obtain ⟨-, x, a, rfl⟩ := (mem b).1 m; obtain ⟨f, -, s⟩ := left x a; exact (s.is.2.1 nw).1
  have all : (∃ b ∈ L, j ∈ sideParties t b) ↔ ∃ f ∈ fs, j ∈ f.senders t := by
    constructor
    · rintro ⟨b, m, u⟩
      obtain ⟨-, x, a, rfl⟩ := (mem b).1 m; obtain ⟨f, m, s⟩ := left x a; exact ⟨f, m, s.is.1 ▸ u⟩
    · rintro ⟨f, m, u⟩
      obtain ⟨x, a, s⟩ := right f m
      rw [← s.is.1] at u
      exact ⟨x.from, (mem _).2 ⟨fun z => (by rw [z] at u; cases u), x, a, rfl⟩, u⟩
  obtain ⟨x, a, s⟩ := right f m
  have : x.from ∈ L := (mem _).2 ⟨fun z => ne (by rw [← s.is.1, z]; rfl), x, a, rfl⟩
  rw [es, sendersOf, hL, ← all]
  cases L with
  | nil => cases this
  | cons b L => rw [List.headD_cons, fold _ _ (new b (by simp)) new]; simp
theorem sane (hw : System.Platform.numBits = 64) {v : wire.Vector} (h : Plain v) (hv : v.count.val < 2 ^ 22) :
    Bits.Sane v := by
  have big := wide hw
  rcases h with ⟨x, a, b, d⟩ | ⟨n, a, b, d⟩
  · have := Bits.modulus_le x.1
    rw [Bits.Sane, b, d]; unfold MoulinMajority.width at *; split_ifs at * <;> omega
  · rw [Bits.Sane, b, d]; omega
theorem len_le {l : List wire.Vector} (h : ∀ v ∈ l, Plain v) (hl : Short 4096 l) : Bits.lenAll l ≤ 4096 * 2 ^ 25 := by
  refine (List.sum_le_card_nsmul _ (2 ^ 25) fun x m => ?_).trans (by simpa using Nat.mul_le_mul_right _ hl.1)
  obtain ⟨v, mv, rfl⟩ := List.mem_map.1 m
  have := hl.2 v mv
  rcases h v mv with ⟨x, a, b, d⟩ | ⟨n, a, b, d⟩ <;> rw [Bits.lenOf, b] <;> (try unfold MoulinMajority.width; split_ifs) <;> omega
theorem vector_len (hw : System.Platform.numBits = 64) {v : wire.Vector} (h : Plain v) (hv : v.count.val < 2 ^ 22) :
    v.len ⦃ r => r.val = sizeOf' [formOf v] ⦄ := by
  have big := wide hw
  have := (sane hw h hv).2.2
  exact spec_mono (Bits.len_spec v (by omega)) fun r e => by
    rw [← List.map_singleton, ← (formsAre_self (vs := [v]) (by simpa using h)).lenAll, e]; simp [Bits.lenAll, Bits.lenOf]
theorem len (hw : System.Platform.numBits = 64) (l : Slice wire.Vector) (h : ∀ v ∈ l.val, Plain v) (hl : Short 4096 l.val) :
    wire.len l ⦃ r => r.val = sizeOf' (l.val.map formOf) ⦄ := by
  have big := wide hw
  have := len_le h hl
  exact (formsAre_self h).len_spec (by rw [← (formsAre_self h).lenAll]; omega)
theorem fits (hw : System.Platform.numBits = 64) (l : Slice wire.Vector) (h : ∀ v ∈ l.val, Plain v) (hl : Short 4096 l.val) (d : Slice U8) :
    wire.fits l d ⦃ r => r = (cutBy (l.val.map formOf) (bytes d.val)).isSome ⦄ := by
  have big := wide hw
  have := len_le h hl
  exact spec_mono (Bits.fits_spec l d (fun v m => sane hw (h v m) (hl.2 v m)) (by omega)) fun r e =>
    Bool.eq_iff_iff.2 (e.trans ((formsAre_self h).fits _))
theorem count_le {l : List wire.Vector} (h : ∀ v ∈ l, Plain v) {v} (m : v ∈ l) : v.count.val ≤ sizeOf' (l.map formOf) := by
  rw [← (formsAre_self h).lenAll]
  refine le_trans ?_ (List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem m))
  rcases h v m with ⟨x, a, b, d⟩ | ⟨n, a, b, d⟩ <;> rw [Bits.lenOf, b] <;> (try unfold MoulinMajority.width; split_ifs) <;> omega
theorem len' (hw : System.Platform.numBits = 64) (l : Slice wire.Vector) (h : ∀ v ∈ l.val, Plain v) (hl : sizeOf' (l.val.map formOf) ≤ 2 ^ 50) :
    wire.len l ⦃ r => r.val = sizeOf' (l.val.map formOf) ⦄ := by
  have big := wide hw
  exact (formsAre_self h).len_spec (by omega)
theorem fits' (hw : System.Platform.numBits = 64) (l : Slice wire.Vector) (h : ∀ v ∈ l.val, Plain v) (hl : sizeOf' (l.val.map formOf) ≤ 2 ^ 50) (d : Slice U8) :
    wire.fits l d ⦃ r => r = (cutBy (l.val.map formOf) (bytes d.val)).isSome ⦄ := by
  have big := wide hw
  refine spec_mono (Bits.fits_spec l d (fun v m => ?_) (by rw [(formsAre_self h).lenAll]; omega)) fun r e => Bool.eq_iff_iff.2 (e.trans ((formsAre_self h).fits _))
  have := count_le h m
  rcases h v m with ⟨x, a, b, d⟩ | ⟨n, a, b, d⟩
  · have := Bits.modulus_le x.1
    rw [Bits.Sane, b, d]; unfold MoulinMajority.width at *; split_ifs at * <;> omega
  · rw [Bits.Sane, b, d]; omega
theorem private_in (h : QuorumFits c t) (e : Stands t n kept fl f) {p} (hp : At t p j) :
    fl.private_in c p ⦃ r => Shaped r.val ((f.sources t j).map fun _ => f.pieceAt t j) ∧ ((∀ m, f ≠ .packed m) → Short 512 r.val) ⦄ := by
  obtain ⟨u, ej⟩ := party h hp
  have big := wide h.wide
  have room : (allParties t).length * (fl.entry.val.length + 32) ≤ 128 * 37 :=
    Nat.mul_le_mul (parties h ▸ few h) (by
      by_cases q : ∃ m, f = .packed m
      · obtain ⟨m, q⟩ := q; have := e.thin m q; omega
      · push Not at q; have := (e.entry q).1; omega)
  obtain ⟨r, er, sh⟩ := spec_imp_exists (field_private_in_spec h.ok h.is (small h) h.batch.1 e.is p u (by omega))
  rw [er]
  exact (spec_ok _).2 ⟨ej ▸ sh.1, fun q => by have := private_plain h e q hp; rw [er] at this; exact ((spec_ok r).1 this).1⟩
theorem read_words (hw : System.Platform.numBits = 64) {v : wire.Vector} {x} (h : VecIs v x) (hv : x.2 < 2 ^ 22) (d : Slice U8) {y}
    (hd : bytes d.val = MoulinMajority.pack [x] y) : v.read_words d ⦃ r => WordsAre r.val x y ⦄ := by
  obtain ⟨s1, -, s2⟩ := sane hw (.inl ⟨x, h⟩) (h.1 ▸ hv)
  have l := congrArg List.length hd
  rw [bytes_length, Byte.pack_length, Bits.size_one] at l
  refine spec_mono (Bits.read_words_spec v d s1 ?_ s2) fun r e => by rw [WordsAre, e, hd, h.1, h.2.1, Bits.taken_pack]; rfl
  rw [l, h.1, h.2.1, Nat.mul_comm]
  exact Nat.div_le_div_right ((Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans (Nat.le_add_right _ _))
theorem write_words (hw : System.Platform.numBits = 64) {v : wire.Vector} {x} (h : VecIs v x) (hv : x.2 < 2 ^ 22) (out : alloc.vec.Vec U8)
    (ho : out.val.length < 2 ^ 60) (l : Slice U64) {y} (hl : WordsAre l.val x y) :
    v.write_words out l ⦃ r => bytes r.val = bytes out.val ++ MoulinMajority.pack [x] y ⦄ := by
  have big := wide hw
  obtain ⟨s1, -, s2⟩ := sane hw (.inl ⟨x, h⟩) (h.1 ▸ hv)
  have e : Rust.nats l.val = Bits.wordsOf x.1 x.2 y := hl
  have : v.count.val * v.bits.val ≤ 2 ^ 22 * 64 := Nat.mul_le_mul (h.1 ▸ hv.le) s1
  refine spec_mono (Bits.write_words_spec v out l s1 (by simpa [h.1] using congrArg List.length e)
    (fun z m => (Bits.wordsOf_lt z (e ▸ m)).trans_le (h.2.1 ▸ Bits.modulus_le _)) (by omega) (by omega)) fun r a => ?_
  rw [a, e, h.2.1, ← Bits.pack_one]
end Out
end Refine.MoulinMajorityFull.Coordinator
