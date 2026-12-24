import Refine.Gyre.Proof.LeadDefs
/-! # coordinator.rs: names, messages and rounds -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common gyre Rust Classical
open _root_.Gyre
open gyre.coordinator (Coordinator Stage)
variable [ofRecord : OfRecord] [Ext] {O : Party.Oracles} {c : Coordinator} {d : Party.Lead}

section Tools
variable {T β : Type}
theorem vec_get (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i ⦃ x => x = v.val[i.val] ⦄ := by
  step as ⟨x, hx⟩; exact hx
theorem vec_getD (v : alloc.vec.Vec T) (i : Usize) (z : T) (h : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) v i ⦃ x => x = v.val.getD i.val z ⦄ :=
  spec_mono (vec_get v i h) fun _ e => e.trans (List.getD_eq_getElem _ _ h).symm
theorem slice_get (v : Slice T) (i : Usize) (h : i.val < v.val.length) : Slice.index_usize v i ⦃ x => x = v.val[i.val] ⦄ :=
  Slice.index_usize_spec v i h
theorem vec_set (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) v i ⦃ x back => x = v.val[i.val] ∧ ∀ y, (back y).val = v.val.set i.val y ⦄ := by
  step as ⟨x, back, hx, hb⟩
  exact ⟨hx, fun y => by rw [hb]; simp⟩
theorem vec_push (v : alloc.vec.Vec T) (x : T) (h : v.val.length < Usize.max) : alloc.vec.Vec.push v x ⦃ r => r.val = v.val ++ [x] ⦄ := by
  step as ⟨r, hr⟩; exact hr
theorem when_pos {p : Prop} [Decidable p] {a b : Result β} {Q : β → Prop} (h : p) (ha : a ⦃ Q ⦄) : (if p then a else b) ⦃ Q ⦄ := by
  rwa [if_pos h]
theorem when_neg {p : Prop} [Decidable p] {a b : Result β} {Q : β → Prop} (h : ¬ p) (hb : b ⦃ Q ⦄) : (if p then a else b) ⦃ Q ⦄ := by
  rwa [if_neg h]
theorem when_both {p : Prop} [Decidable p] {a b : Result β} {Q : β → Prop} (ha : p → a ⦃ Q ⦄) (hb : ¬ p → b ⦃ Q ⦄) :
    (if p then a else b) ⦃ Q ⦄ := by
  split
  exacts [ha ‹_›, hb ‹_›]
/-- The place of a party's entry in a book. -/
theorem less_one (p : U32) (h : 1 ≤ p.val) {f : Usize → Result β} {Q : β → Prop} (hk : ∀ i : Usize, i.val = p.val - 1 → f i ⦃ Q ⦄) :
    (do let i ← lift (UScalar.cast .Usize p); let j ← i - 1#usize; f j) ⦃ Q ⦄ := by
  have := cast_usize_u32 p
  simp only [lift, bind_tc_ok]
  step as ⟨j, hj⟩
  exact hk j (by omega)
theorem nats_at {ty} (l : List (UScalar ty)) {k : ℕ} (hk : k < l.length) : (nats l).getD k 0 = l[k].val := by
  simp [nats, List.getD_eq_getElem?_getD, hk]
theorem nats_mem {ty} {l : List (UScalar ty)} {k : ℕ} (hk : k < l.length) : l[k].val ∈ nats l := List.mem_map_of_mem (List.getElem_mem hk)
/-- Membership by `place`. -/
theorem place_in (v : alloc.vec.Vec U32) (x : U32) : wire.place v.deref x ⦃ r => (r < alloc.vec.Vec.len v ↔ x.val ∈ nats v.val) ⦄ :=
  spec_mono (place_absent _ x) fun r h => by
    rw [deref_val] at h
    have e : r < alloc.vec.Vec.len v ↔ r.val < v.val.length := by simp [UScalar.lt_equiv]
    rw [e, ← not_iff_not, ← h.1]; omega
/-- A loop that keeps the words of which `P` holds. -/
theorem keep_loop (body : Span × alloc.vec.Vec U32 → Result (ControlFlow (Span × alloc.vec.Vec U32) (alloc.vec.Vec U32)))
    (v : alloc.vec.Vec U32) (P : ℕ → Bool)
    (hs : ∀ (i : Usize) it it' (o : alloc.vec.Vec U32) (h : i.val < v.val.length), nextOf it = ok (some i, it') → o.val.length < Usize.max →
      body (it, o) ⦃ r => ∃ o', r = cont (it', o') ∧ o'.val = if P v.val[i.val].val then o.val ++ [v.val[i.val]] else o.val ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = done x ⦄) :
    loop body (⟨0#usize, alloc.vec.Vec.len v⟩, alloc.vec.Vec.new U32) ⦃ r => nats r.val = (nats v.val).filter P ⦄ := by
  refine index_loop body (fun k o => nats o.val = ((nats v.val).take k).filter P ∧ o.val.length ≤ k) _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro i it it' o hi e ⟨h1, h2⟩
    have hi : i.val < v.val.length := by simpa using hi
    refine spec_mono (hs i it it' o hi e (by have := v.property; omega)) ?_
    rintro _ ⟨o', rfl, h⟩
    refine ⟨_, rfl, ?_, by
      rw [h]; split; exacts [by rw [List.length_append]; exact Nat.succ_le_succ h2, Nat.le_succ_of_le h2]⟩
    rw [h, take_succ_getD _ 0 (by simpa using hi), nats_at _ hi, List.filter_append, ← h1]
    split <;> simp [nats, *]
  · rintro it it' o e ⟨h, -⟩
    exact spec_mono (hd it it' o e) fun _ e => ⟨o, e, by rw [h, List.take_of_length_le (by simp)]⟩
end Tools
theorem Mirrors.lied (hi : Mirrors c d) : c.book.lied.val = d.book.lied := congrArg Party.Book.lied hi.book
theorem Mirrors.silent (hi : Mirrors c d) : c.book.silent.val = d.book.silent := congrArg Party.Book.silent hi.book
theorem Mirrors.gone (hi : Mirrors c d) : c.book.gone.val = d.book.gone := congrArg Party.Book.gone hi.book
theorem Mirrors.filed (hi : Mirrors c d) : strings c.book.objections = d.book.objections := congrArg Party.Book.objections hi.book
theorem Mirrors.length (hi : Mirrors c d) : c.log.val.length = d.log.length := by rw [← hi.log, List.length_map]
theorem Mirrors.count (hi : Mirrors c d) : c.members.val.length = d.members.length := by rw [← hi.members, nats_length]
theorem Mirrors.T (hi : Mirrors c d) : c.task.committee.t.val = d.task.who.T := by rw [hi.task.who]; rfl
theorem Mirrors.keys (hi : Mirrors c d) : c.task.committee.keys.val.length = d.task.who.keys.length := by
  rw [hi.task.who]; simp [committee, strings]
theorem Mirrors.member (hi : Mirrors c d) {k : ℕ} (hk : k < c.members.val.length) : c.members.val[k].val ∈ d.members :=
  hi.members ▸ nats_mem hk
theorem Mirrors.entry (hi : Mirrors c d) (hf : Firm O d) {i : ℕ} (h : i ∈ d.batch.listed) : Entry c.task.committee i :=
  ⟨(hf.entry h).1, hi.keys ▸ (hf.entry h).2.1⟩
theorem Mirrors.keyed (hi : Mirrors c d) (hf : Firm O d) : Keyed c.task.committee := Keyed.of_valid (hi.task.who ▸ hf.valid.1)
theorem Firm.lied (hf : Firm O d) {i : ℕ} (h : i ∈ d.batch.listed) : i - 1 < d.book.lied.length ∧ i - 1 < d.book.silent.length := by
  have := hf.entry h; have := hf.fits.1; have := hf.fits.2.1; omega
/-- The place of a listed party, and of a member. -/
theorem place_listed {s : deal.Shape} (hs : BatchIs s d.batch) (hf : Firm O d) (p : U32) :
    wire.place s.listed.deref p ⦃ r => r.val = d.place p.val ⦄ :=
  spec_mono (place_spec _ p (by rw [deref_val, hs.listed]; exact hf.sane.nodup)) fun r h => by rwa [deref_val, hs.listed] at h
theorem place_member {v : alloc.vec.Vec U32} (hv : nats v.val = d.members) (hf : Firm O d) (p : U32) :
    wire.place v.deref p ⦃ r => r.val = d.members.idxOf p.val ⦄ :=
  spec_mono (place_spec _ p (by rw [deref_val, hv]; exact hf.members.nodup)) fun r h => by rwa [deref_val, hv] at h
theorem Mirrors.named (hi : Mirrors c d) {v : alloc.vec.Vec Bool} {l} (h : v.val = (d.name l).book.lied) :
    Mirrors { c with book := { c.book with lied := v } } (d.name l) :=
  { hi with book := by show Party.Book.mk _ _ _ _ = Party.Book.mk _ _ _ _; rw [h, hi.silent, hi.gone, hi.filed]; rfl }
theorem Mirrors.hushed (hi : Mirrors c d) {v : alloc.vec.Vec Bool} {i b} (h : v.val = d.book.silent.set (i - 1) b) :
    Mirrors { c with book := { c.book with silent := v } } (d.hush i b) :=
  { hi with book := by show Party.Book.mk _ _ _ _ = Party.Book.mk _ _ _ _; rw [h, hi.lied, hi.gone, hi.filed] }
theorem Mirrors.left (hi : Mirrors c d) {v : alloc.vec.Vec Bool} {i} (h : v.val = d.book.gone.set (i - 1) true) :
    Mirrors { c with book := { c.book with gone := v } } (d.leave i) :=
  { hi with book := by show Party.Book.mk _ _ _ _ = Party.Book.mk _ _ _ _; rw [h, hi.lied, hi.silent, hi.filed] }
theorem Firm.gone (hf : Firm O d) {i : ℕ} (h : i ∈ d.batch.listed) : i - 1 < d.book.gone.length := by
  have := hf.entry h; have := hf.fits.2.2.1; omega
/-- A message of one byte. -/
theorem byte_message (x : U8) : bytes (alloc.slice.Slice.into_vec (Std.Array.to_slice (Array.make 1#usize [x] : Array U8 1#usize))).val = [byte x] := rfl
theorem lead_stage_eq (a b : Stage) : coordinator.Stage.Insts.CoreCmpPartialEqStage.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [coordinator.Stage.Insts.CoreCmpPartialEqStage.eq, read_discriminant, coordinator.Stage.read_discriminant]
theorem lead_side_eq (a b : coordinator.Side) : coordinator.Side.Insts.CoreCmpPartialEqSide.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [coordinator.Side.Insts.CoreCmpPartialEqSide.eq, read_discriminant, coordinator.Side.read_discriminant]
theorem name_spec (hi : Mirrors c d) (hf : Firm O d) (p : U32) (hp : p.val ∈ d.batch.listed) :
    Coordinator.name c p ⦃ c' => Mirrors c' (d.name [p.val]) ∧ Keeps c c' ⦄ := by
  unfold Coordinator.name
  refine less_one p (hf.entry hp).1 fun i e => spec_bind (vec_set _ i (by rw [hi.lied, e]; exact (hf.lied hp).1)) ?_
  rintro ⟨_, back⟩ ⟨-, h⟩
  exact (spec_ok _).2 ⟨hi.named (by rw [h, hi.lied, e]; rfl), rfl, rfl⟩
theorem send_spec (hi : Mirrors c d) (hl : d.log.length < 2 ^ 57) (hW : Words64) (common : Str) (own : alloc.vec.Vec Str) (next : Stage) :
    Coordinator.send c common own next ⦃ e c' => e = .Continue ∧ Mirrors c' (d.send (bytes common.val) (strings own) (mode next)).2 ∧
      core c' = core c ∧ c'.stage = next ⦄ := by
  unfold Coordinator.send
  have := links_max hW
  step as ⟨r, hr⟩
  · rfl
  refine spec_bind (vec_push _ _ (by rw [hi.length]; omega)) fun v hv => (spec_ok _).2 ⟨rfl, { hi with log := ?_, mode := rfl }, rfl, rfl⟩
  show v.val.map entry = d.log ++ _
  rw [hv, List.map_append, hi.log, ← hi.batch.listed]
  simp [entry, hr, List.map_const']
theorem fail_done (hi : Mirrors c d) (hf : Firm O d) : Coordinator.fail c ⦃ e c' => Done O d.fail e c' ⦄ := by
  unfold Coordinator.fail
  exact (spec_ok _).2 (show Done O _ _ _ from ⟨trivial, { hi with mode := rfl }, hf.fail, trivial⟩)
theorem vote_done (hi : Mirrors c d) (hf : Firm O d) (hs : d.side = .none) (hg : d.gifts = []) (ht : Tested' d) (hl : d.log.length < 2 ^ 57)
    (hW : Words64) : Coordinator.vote c ⦃ e c' => Done O d.vote e c' ⦄ := by
  unfold Coordinator.vote
  simp only [lift, bind_tc_ok]
  refine spec_mono (send_spec (c := { c with vouched := { c.vouched with entry := 0#usize } })
    (d := { d with vouched := (0, d.vouched.2) }) { hi with vouched := ⟨rfl, hi.vouched.2⟩ } hl hW _ _ _) ?_
  rintro ⟨_, c'⟩ ⟨rfl, h1, -, h3⟩
  have e : bytes (alloc.slice.Slice.into_vec (Std.Array.to_slice (Array.make 1#usize [message.VOTE] : Array U8 1#usize))).val = [8] := by
    unfold message.VOTE; rfl
  rw [e] at h1
  refine ⟨trivial, h1, Firm.sends (d := { d with vouched := (0, d.vouched.2) }) { hf with } hs hg ht nofun nofun (.inl rfl) (.inl (.inl rfl))
    (by rw [h3]; nofun) (fun a => by have := a.1; rw [h3] at this; cases this), ?_⟩
  unfold Prog; rw [h3]; trivial
theorem missed_spec (hi : Mirrors c d) (hf : Firm O d) (p : U32) (hp : p.val ∈ d.batch.listed) (a : Slice (U32 × Str)) :
    conduct.Coordinator.missed c p a ⦃ c' => Mirrors c' (d.missed (said a.val) p.val) ∧ Keeps c c' ⦄ := by
  unfold conduct.Coordinator.missed conduct.Coordinator.missed_loop Party.Lead.missed
  refine spec_bind (index_loop _ (fun k (b : Bool) => b = true ↔ p.val ∈ ((said a.val).take k).map (·.1))
    (fun b : Bool => b = true ↔ p.val ∈ (said a.val).map (·.1)) _ _ _ (by simp) (by simp) ?_ ?_) fun b hb => ?_
  · rintro j it it' b hj e h
    have hj : j.val < a.val.length := by simpa using hj
    have e' : (said a.val).take (j.val + 1) = (said a.val).take j.val ++ [(a.val[j.val].1.val, bytes a.val[j.val].2.val)] := by
      rw [take_succ_getElem _ (by simpa [said] using hj)]; simp [said]
    simp only [conduct.Coordinator.missed_loop.body, e, bind_tc_ok]
    rw [e', List.map_append, List.mem_append, ← h]
    split
    · exact (spec_ok _).2 ⟨_, rfl, by simp [*]⟩
    · refine spec_bind (slice_get a j hj) ?_
      rintro ⟨i, s⟩ q
      exact (spec_ok _).2 ⟨_, rfl, by rw [← q]; simp [*, UScalar.eq_equiv, eq_comm (a := p.val)]⟩
  · intro it it' b e h
    simp only [conduct.Coordinator.missed_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [said])] at h⟩
  split
  · rw [if_pos (hb.1 ‹_›)]; exact name_spec hi hf p hp
  · rw [if_neg (mt hb.2 ‹_›)]
    refine less_one p (hf.entry hp).1 fun j ej => spec_bind (vec_getD _ j false (by rw [hi.gone, ej]; exact hf.gone hp)) ?_
    rintro _ rfl
    rw [hi.gone, ej]
    refine when_both (fun q => by rw [if_pos q]; exact (spec_ok _).2 ⟨hi, .refl c⟩) fun q => ?_
    rw [if_neg q]
    refine less_one p (hf.entry hp).1 fun i e => spec_bind (vec_set _ i (by rw [hi.silent, e]; exact (hf.lied hp).2)) ?_
    rintro ⟨_, back⟩ ⟨-, h⟩
    exact (spec_ok _).2 ⟨hi.hushed (by rw [h, hi.silent, e]), rfl, rfl⟩
theorem present_spec (hi : Mirrors c d) (hf : Firm O d) : Coordinator.present c ⦃ v => nats v.val = d.present ⦄ := by
  unfold Coordinator.present Coordinator.present_loop Party.Lead.present
  rw [← hi.members]
  refine keep_loop _ _ _ (fun k it it' o hk e ho => ?_) fun it it' o e => by simp [Coordinator.present_loop.body, e]
  have hm := hf.members.2 _ (hi.member hk)
  have hp := hf.place hm
  simp only [Coordinator.present_loop.body, e, bind_tc_ok]
  refine spec_bind (vec_get _ k hk) ?_
  rintro _ rfl
  refine spec_bind (place_listed hi.batch hf _) fun i ei => less_one _ (hf.entry hm).1 fun j ej =>
    spec_bind (vec_getD _ j false (by rw [hi.lied, ej]; exact (hf.lied hm).1)) ?_
  rintro _ rfl
  rw [hi.lied, ej]
  split
  · exact (spec_ok _).2 ⟨_, rfl, (if_neg (by simp only [decide_eq_true_eq]; tauto)).symm⟩
  refine spec_bind (vec_getD _ i false (by rw [hi.away, hf.away, ei]; exact hp)) ?_
  rintro _ rfl
  rw [hi.away, ei]
  split
  · exact (spec_ok _).2 ⟨_, rfl, (if_neg (by simp only [decide_eq_true_eq]; tauto)).symm⟩
  have hs : i.val < c.seen.val.length := by rw [← nats_length, hi.seen, hf.seen, ei]; exact hp
  refine spec_bind (vec_get _ i hs) fun n e3 => ?_
  have e4 : n.val = d.seen.getD (d.place c.members.val[k.val].val) 0 := by rw [← hi.seen, ← ei, nats_at _ hs, e3]
  have := hi.length
  split
  · exact spec_bind (vec_push _ _ ho) fun o' h => (spec_ok _).2 ⟨_, rfl, h.trans (if_pos (by
      rw [decide_eq_true_eq, ← e4]; exact ⟨‹_›, ‹_›, by scalar_tac⟩)).symm⟩
  · exact (spec_ok _).2 ⟨_, rfl, (if_neg (by rw [decide_eq_true_eq, ← e4]; rintro ⟨-, -, h⟩; scalar_tac)).symm⟩
theorem steady_spec (hi : Mirrors c d) (hf : Firm O d) : Coordinator.steady c ⦃ v => nats v.val = d.steady ⦄ := by
  unfold Coordinator.steady Coordinator.steady_loop Party.Lead.steady
  refine spec_bind (present_spec hi hf) fun v hv => ?_
  rw [← hv]
  refine keep_loop _ _ _ (fun k it it' o hk e ho => ?_) fun it it' o e => by simp [Coordinator.steady_loop.body, e]
  have hm := hf.members.2 _ (hf.present.2 _ (hv ▸ nats_mem hk))
  simp only [Coordinator.steady_loop.body, e, bind_tc_ok]
  refine spec_bind (vec_get _ k hk) ?_
  rintro _ rfl
  refine less_one _ (hf.entry hm).1 fun j ej => spec_bind (vec_getD _ j false (by rw [hi.silent, ej]; exact (hf.lied hm).2)) ?_
  rintro _ rfl
  rw [hi.silent, ej]
  split
  · exact (spec_ok _).2 ⟨_, rfl, (if_neg (by simp only [decide_eq_true_eq]; tauto)).symm⟩
  refine spec_bind (vec_get _ k hk) ?_
  rintro _ rfl
  exact spec_bind (vec_push _ _ ho) fun o' h => (spec_ok _).2 ⟨_, rfl, h.trans (if_pos (by rw [decide_eq_true_eq]; assumption)).symm⟩
theorem new_round_spec (hi : Mirrors c d) (hf : Firm O d) (n : Usize) (P : Engine.Plan Fq)
    (hn : n.val = match P with | .sum v _ => v.length | _ => 0) (hP : ∀ v k, P = .sum v k → v.length ≤ 2 ^ 23) :
    Coordinator.new_round c n ⦃ c' => Mirrors c' (d.round P) ∧ Keeps c c' ⦄ := by
  unfold Coordinator.new_round
  step as ⟨v, hv⟩
  have h : Holds v.val (d.round P).sums := by
    rw [hv, hn]
    cases P <;> first | exact holds_nil | (simp only [Party.Lead.round, List.map_const']; exact holds_zeros _)
  have := hf.small; have := hi.count
  refine spec_bind (steady_spec (c := { c with sums := v }) (d := { d with sums := (d.round P).sums }) { hi with sums := h }
    { hf with sums := (hf.round hP).sums }) fun v1 h1 =>
    spec_bind (numbers_spec _ (by simp; omega)) fun v2 h2 => (spec_ok _).2 ⟨{ hi with sums := h, request := ⟨h1, ?_⟩ }, rfl, rfl⟩
  rw [h2]; simp [hi.count, Party.Lead.round]
theorem lead_frame_spec (hi : Mirrors c d) (hf : Firm O d) (out : Str) (k : Usize) (hk : k.val < d.log.length) (p : U32) (hp : p.val ∈ d.members)
    (hr : out.val.length + (d.frame k.val p.val).length ≤ Usize.max) :
    Coordinator.frame c out k p ⦃ o => bytes o.val = bytes out.val ++ d.frame k.val p.val ⦄ := by
  unfold Coordinator.frame
  have hk' : k.val < c.log.val.length := hi.length ▸ hk
  refine spec_bind (vec_get _ k hk') fun x ex => ?_
  have he : d.log[k.val]? = some (entry x) := by rw [← hi.log, List.getElem?_map, List.getElem?_eq_getElem hk', ex]; rfl
  have ho := (hf.log _ (List.mem_of_getElem? he)).2.1
  simp only [Party.Lead.frame, he, Option.elim_some] at hr ⊢
  step as ⟨b, hb⟩
  refine spec_bind (Pₘ := fun s : Slice U8 => bytes s.val = (entry x).own.getD (d.members.idxOf p.val) []) ?_ fun s hs => ?_
  · split
    · exact (spec_ok _).2 (by simp_all [entry, strings, Std.Array.empty])
    · have hl : x.own.val.length = d.members.length := by
        rcases ho with h | h <;> simp_all [entry, strings]
      refine spec_bind (place_member hi.members hf p) fun i ei => ?_
      have hi' : i.val < x.own.val.length := by rw [ei, hl]; exact List.idxOf_lt_length_of_mem hp
      exact spec_bind (vec_get _ i hi') fun v ev => (spec_ok _).2 (by rw [deref_val, ev, ← ei]; exact (strings_getD _ hi').symm)
  rw [← hs] at hr ⊢
  have w (n : Usize) : bytes (core.num.U32.to_le_bytes (UScalar.cast .U32 n)).to_slice.val = Party.word n.val := by
    rw [to_slice_val, u32_to_le, UScalar.cast_val_eq]
    refine List.map_congr_left fun j hj => Fin.ext ?_
    have := List.mem_range.1 hj
    show n.val % 2 ^ 32 / 256 ^ j % 256 = n.val / 256 ^ j % 256
    interval_cases j <;> omega
  have wl (n : Usize) : (core.num.U32.to_le_bytes (UScalar.cast .U32 n)).to_slice.val.length = 4 := by simp
  simp only [entry, List.length_append, bytes_length, Party.word, List.length_map, List.length_range] at hr
  simp only [lift, bind_tc_ok]
  refine spec_bind (Rust.extend_spec _ _ (by rw [wl]; omega)) fun o1 e1 => ?_
  step as ⟨n, en⟩
  have l1 : o1.val.length = out.val.length + 4 := by rw [e1, List.length_append, wl]
  refine spec_bind (Rust.extend_spec _ _ (by rw [wl]; omega)) fun o2 e2 => ?_
  have l2 : o2.val.length = out.val.length + 8 := by rw [e2, List.length_append, wl, l1]
  refine spec_bind (Rust.extend_spec _ _ (by rw [deref_val]; omega)) fun o3 e3 => ?_
  rw [deref_val] at e3
  refine spec_mono (Rust.extend_spec _ _ (by rw [e3, List.length_append]; omega)) fun o4 e4 => ?_
  rw [e4, e3, e2, e1]
  simp only [bytes_append, w, en, entry, List.length_append, bytes_length, List.append_assoc, vec_len_val, Slice.len_val]
theorem served_spec (hi : Mirrors c d) (hf : Firm O d) : Coordinator.served c ⦃ v => nats v.val = d.served ⦄ := by
  unfold Coordinator.served Coordinator.served_loop Party.Lead.served
  rw [lead_side_eq, bind_tc_ok, ← hi.side]
  split
  · rw [clone32, show c.side = .Attest from of_decide_eq_true ‹_›]
    exact (spec_ok _).2 hi.vouched.2.1
  rename_i ne
  rw [if_neg (by revert ne; cases c.side <;> simp [side]), ← hi.members]
  refine keep_loop _ _ _ (fun k it it' o hk e ho => ?_) fun it it' o e => by simp [Coordinator.served_loop.body, e]
  have hm := hf.members.2 _ (hi.member hk)
  simp only [Coordinator.served_loop.body, e, bind_tc_ok, lead_side_eq]
  refine spec_bind (vec_get _ k hk) ?_
  rintro _ rfl
  refine spec_bind (Pₘ := fun b : Bool => b = true ↔ (side c.side matches .none) ∨ c.members.val[k.val].val ∈ d.lacking) ?_ fun b hb => ?_
  · split <;> rename_i q
    · exact (spec_ok _).2 (by rw [of_decide_eq_true q]; simp [side])
    · refine spec_bind (place_in _ _) fun r h => (spec_ok _).2 ?_
      rw [decide_eq_true_eq, h, hi.lacking]
      revert q; cases c.side <;> simp [side]
  split
  swap; · exact (spec_ok _).2 ⟨_, rfl, (if_neg (by rw [decide_eq_true_eq]; exact fun h => ‹¬ b = true› (hb.2 h.1))).symm⟩
  refine less_one _ (hf.entry hm).1 fun j ej => spec_bind (vec_getD _ j false (by rw [hi.lied, ej]; exact (hf.lied hm).1)) ?_
  rintro _ rfl
  rw [hi.lied, ej]
  split
  · exact (spec_ok _).2 ⟨_, rfl, (if_neg (by simp only [decide_eq_true_eq]; tauto)).symm⟩
  refine spec_bind (place_listed hi.batch hf _) fun i ei =>
    spec_bind (vec_getD _ i false (by rw [hi.behind, hf.behind, ei]; exact hf.place hm)) ?_
  rintro _ rfl
  rw [hi.behind, ei]
  split
  · exact (spec_ok _).2 ⟨_, rfl, (if_neg (by simp only [decide_eq_true_eq]; tauto)).symm⟩
  · exact spec_bind (vec_push _ _ ho) fun o' h => (spec_ok _).2 ⟨_, rfl, h.trans (if_pos (by
      rw [decide_eq_true_eq]; exact ⟨hb.1 ‹_›, ‹_›, ‹_›⟩)).symm⟩
end Refine.Gyre
