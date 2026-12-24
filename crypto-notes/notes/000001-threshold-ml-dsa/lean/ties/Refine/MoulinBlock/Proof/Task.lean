import Refine.MoulinBlock.Statement.Sessions
import Refine.MoulinUnaided.Proof.BatchCode
/-! # src/task.rs, and the nonce on the parts of a task -/
noncomputable section
namespace Refine.MoulinBlock
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin Rust moulin_mpc moulin_block Classical
open _root_.MoulinUnaided hiding Wide
open Refine.MoulinUnaided hiding check_eq
open Refine.MoulinUnaided.Wire
variable [X : moulin_unaided.Ext]

omit X in
theorem parts_few (t : task.Task) : 6 ≤ (partsOf t).length ∧ (partsOf t).length ≤ 8 := by unfold partsOf; cases t.resharing <;> simp
omit X in
theorem set_second {v : alloc.vec.Vec (alloc.vec.Vec U8)} (h : 2 ≤ v.val.length) (b : U8) {β} {f : alloc.vec.Vec (alloc.vec.Vec U8) → Result β} {Q}
    (k : ∀ u : alloc.vec.Vec _, owned u.val = (owned v.val).set 1 [byte b] → f u ⦃ Q ⦄) :
    (do let (_, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec U8)) v 1#usize
        f (back (alloc.slice.Slice.into_vec (Array.make 1#usize [b]).to_slice))) ⦃ Q ⦄ := by
  step as ⟨_, back, _, hback⟩
  refine k _ ?_
  simp [hback, owned, List.map_set, alloc.slice.Slice.into_vec, bytes]
theorem parts5_spec {t : task.Task} (ht : t.signers.val.length ≤ 2 ^ 16) :
    task.parts t ⦃ v => owned v.val = (partsOf t).set 1 [5] ⦄ := by
  unfold task.parts
  refine spec_bind (parts_spec ht) fun v hv => ?_
  have := parts_few t
  have len : v.val.length = (partsOf t).length := by simpa [owned] using congrArg List.length hv
  simp only [Std.lift, bind_tc_ok]
  exact set_second (f := ok) (by omega) _ fun u hu => (spec_ok _).2 (by rw [hu, hv]; unfold task.KIND; rfl)
omit X in
theorem parts_eq (j : Job) : parts j = j.parts.set 1 [5] := by simp [parts, Job.parts]; decide

/-- The channel after round 0, as the code forms it on any reply. -/
def named (O : Calls) (ch : Chan) (task : List Bytes) (l : Landed) : Chan :=
  let c := l.common.getD 0 []; let sid := O.digest "sid" (task ++ cut (List.replicate (c.length / 64) 64) c)
  { ch with sid := sid, dg := O.digest "view" [sid, l.common.flatten ++ l.rest.getD []], task := none }
omit X in
theorem named_eq (O ch task) {l : Landed} (h : l.rest = none) (h' : ¬ l.parties.reshare) :
    named O ch task l = { ch with task := some task }.absorb O l := by
  simp [named, Chan.absorb, Landed.digest, h, h']
theorem name_spec (w : Wide) {c ch} (hc : ChannelIs c ch) (none' : ch.task = none) {t : task.Task} (ht : t.signers.val.length ≤ 2 ^ 16) {L l}
    (hl : LandedIs L l) (some : l.fields ≠ []) :
    task.name c t L ⦃ c' => ChannelIs c' (named calls ch ((partsOf t).set 1 [5]) l) ⦄ := by
  have lab : bytes labels.SID.val = purpose "sid" := by unfold labels.SID; rw [toStr_bytes _ (by decide)]; decide
  have lab' : bytes labels.VIEW.val = purpose "view" := by unfold labels.VIEW; rw [toStr_bytes _ (by decide)]; decide
  have big := usize_big
  have pl := (parts_few t).2
  unfold task.name
  refine spec_bind (parts5_spec ht) fun v hv => spec_bind (common_spec w hl (i := 0#usize) (List.length_pos_iff.2 some)) fun y hy => ?_
  have sl : y.val.length ≤ 2 ^ 60 := by
    have := lengths_succ l.common 0
    have := hl.short
    rw [← bytes_length, hy]; simp only [UScalar.ofNatCore_val_eq]; omega
  have := y.property
  step as ⟨n, hn⟩
  have hn' : n.val = y.val.length / 64 := by simpa using hn
  unfold task.name_loop
  refine spec_bind (run_loop _ (fun k (u : alloc.vec.Vec (alloc.vec.Vec U8)) => owned u.val = (partsOf t).set 1 [5] ++
      (List.range k).map fun i => ((bytes y.val).drop (64 * i)).take 64) id (by simp) (by simpa using hv)
    (fun i it it' u _ hi e hu => ?_) fun it it' s e => by simp only [task.name_loop.body, e, bind_tc_ok]; rfl) ?_
  · have ul : u.val.length = (partsOf t).length + i.val := by simpa [owned] using congrArg List.length hu
    simp only [task.name_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨j, hj⟩
    step as ⟨b, hb⟩
    refine spec_bind (slice_range y (by omega) (by omega)) fun s hs => ?_
    step as ⟨z, hz⟩
    step as ⟨u', hu'⟩
    refine ⟨_, rfl, ?_⟩
    rw [List.range_succ, List.map_append, ← List.append_assoc, ← hu, hu']
    simp [owned, hz, hs, ha, hb, hj, Nat.mul_add]
  rintro u ⟨_, hu, rfl⟩
  refine spec_bind (answers.owned _ _) fun d hd => ?_
  rw [lab, Rust.deref_val, hu, hn', ← cut_replicate, ← bytes_length, hy] at hd
  simp only [Std.lift, bind_tc_ok, channel.Landed.all_common]
  refine spec_bind (answers.hash _ _) fun d' hd' => (spec_ok _).2 ?_
  refine ⟨hc.parties, hc.fine, hc.place, hd, ?_, hc.party, hc.next, hc.task.trans none', hc.listed, hc.crs, hc.kind, hc.keys⟩
  rw [hd', lab']
  refine congrArg (calls.digest "view") ?_
  simp [Rust.parts, hd, hl.common]
  rfl
theorem encode_six (w : Wide) {v : alloc.vec.Vec (alloc.vec.Vec U8)} {ps} (hv : owned v.val = ps) (six : ps.length = 6)
    (short : ∀ p ∈ ps, p.length < 2 ^ 61) : moulin_core.hash.encode_owned v.deref ⦃ r => bytes (alloc.vec.Vec.val r) = encode ps ⦄ := by
  unfold Wide at w
  rw [← Rust.deref_val] at hv
  refine spec_mono (encode_owned_spec _ (hv ▸ short) ?_) fun r hr => hv ▸ hr
  have := List.sum_le_card_nsmul (ps.map (·.length + 10)) (2 ^ 61 + 10) (by simpa using fun p hp => (short p hp).le)
  rw [hv]; simp only [List.length_map, smul_eq_mul, six] at this; omega
omit X in
theorem five_short {j : Job} (f : j.Formed) (two : j.kind = 2) : (parts j).length = 6 ∧ ∀ p ∈ parts j, p.length < 2 ^ 61 := by
  have more : j.more = [] := by obtain ⟨-, -, e⟩ | ⟨-, ⟨-, e⟩ | ⟨e, -⟩⟩ := f.2.2.2.2.2 <;> first | exact e | omega
  refine ⟨by simp [parts, Job.parts, more], fun p hp => ?_⟩
  rw [parts_eq] at hp
  exact (List.mem_or_eq_of_mem_set hp).elim (f.short.2 p) fun e => by simp [e]
omit X in
theorem two_parts {j : Job} (two : j.kind = 2) : (parts j).set 1 [2] = j.parts := by simp [parts, Job.parts, two]; decide
omit X in
theorem admit_eq {y : Bytes} {j : Job} (f : j.Formed) (two : j.kind = 2) (e : encode (parts j) = y) (short : y.length ≤ 512) :
    admit y = .ok j := by
  have ex : ∃ j : Job, j.Formed ∧ j.kind = 2 ∧ encode (parts j) = y := ⟨j, f, two, e⟩
  obtain ⟨a, b, c⟩ := ex.choose_spec
  rw [admit, if_neg (not_lt.2 short), dif_pos ex, a.inj f (by rw [← two_parts b, ← two_parts two,
    encode_same (five_short a b).2 (five_short f two).2 (c.trans e.symm)])]
theorem write_spec (w : Wide) {t : task.Task} (dm : t.design = moulin_unaided.labels.NAME) (f : (jobOf t).Formed) (two : (jobOf t).kind = 2) :
    task.write t ⦃ y => bytes y.val = encode (parts (jobOf t)) ⦄ := by
  have ht : t.signers.val.length < 256 := by simpa [jobOf, nats] using f.2.2.1
  unfold task.write
  refine spec_bind (parts5_spec (by omega)) fun v hv => ?_
  rw [partsOf_eq _ dm, ← parts_eq] at hv
  refine spec_bind (encode_six w hv (five_short f two).1 (five_short f two).2) fun u hu => ?_
  simp only [secret_deref, bind_tc_ok]
  exact spec_mono (to_vec_spec _) fun r hr => by rw [hr, Rust.deref_val, hu]
theorem admit5_spec (w : Wide) (y : Slice U8) : task.admit y ⦃ r =>
    Ends (fun t j => jobOf t = j ∧ j.Formed ∧ j.kind = 2 ∧ t.design = moulin_unaided.labels.NAME) r (admit (bytes y.val)) ⦄ := by
  have big := usize_big
  have no (h : ∀ j : Job, j.Formed → j.kind = 2 → decode 6 (bytes y.val) ≠ some (parts j)) : admit (bytes y.val) = .error .Task := by
    rw [admit, dif_neg fun ⟨j, f, two, e⟩ => h j f two (by rw [← e, ← (five_short f two).1]; exact decode_encode (five_short f two).2),
      ite_self]
  unfold task.admit task.LONGEST
  simp only [check_eq, bind_tc_ok]
  by_cases long : 512 < (bytes y.val).length
  · rw [if_neg (by simpa using long), admit, if_pos long]; simp only [asks, bind_tc_ok]; exact (spec_ok _).2 rfl
  rw [if_pos (by simpa using long)]
  simp only [branch_ok, bind_tc_ok]
  refine spec_bind (spans_spec y 6#usize) fun o ho => ?_
  rw [show (6#usize).val = 6 from rfl] at ho
  rcases e : decode 6 (bytes y.val) with _ | ps <;> rw [e] at ho <;> cases ho
  · rw [no fun _ _ _ => by rw [e]; nofun]; exact (spec_ok _).2 rfl
  rename_i l hl
  obtain ⟨six, enc, short⟩ := decode_some e
  refine part_then hl 1#usize (by simp [six]) fun s hs => spec_bind (Pₘ := fun b : Bool => b = true ↔ ps.getD 1 [] = [5]) ?_ fun b hb => ?_
  · rw [show (1#usize).val = 1 from rfl] at hs
    split
    · rename_i one
      have one : s.val.length = 1 := by simpa [UScalar.eq_equiv] using one
      refine part_then hl 1#usize (by simp [six]) fun s' hs' => ?_
      have same : s'.val = s.val := bytes_inj.1 (hs'.trans hs.symm)
      obtain ⟨x, ex⟩ := List.length_eq_one_iff.1 one
      refine spec_bind (Slice.index_usize_spec s' 0#usize (by simp [same, one])) fun a ha => (spec_ok _).2 ?_
      have : a = x := by simpa [same, ex] using ha
      rw [← hs, ex, this]; unfold task.KIND
      simp [bytes, byte, Fin.ext_iff, UScalar.eq_equiv]
    · rename_i one
      refine (spec_ok _).2 ⟨nofun, fun h => absurd ?_ one⟩
      have := congrArg List.length (hs.trans h)
      simpa [UScalar.eq_equiv] using this
  cases b
  · simp only [asks, bind_tc_ok, if_false]
    rw [no fun j _ _ h => ?_]; · exact (spec_ok _).2 rfl
    obtain rfl := Option.some.inj (e.symm.trans h)
    exact absurd (hb.2 (by simp [parts, Job.parts]; decide)) nofun
  have five := hb.1 rfl
  simp only [asks, bind_tc_ok, if_true, Std.lift]
  unfold task.admit_loop
  refine spec_bind (run_loop _ (fun k (u : alloc.vec.Vec (alloc.vec.Vec U8)) => owned u.val = ps.take k) id (by simp) (by simp [owned])
    (fun i it it' u _ hi e hu => ?_) fun it it' s e => by simp only [task.admit_loop.body, e, bind_tc_ok]; rfl) ?_
  · have hi : i.val < ps.length := by simpa [six] using hi
    have ul : u.val.length = i.val := by simpa [owned, hi.le] using congrArg List.length hu
    simp only [task.admit_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine part_then hl i hi fun p hp => spec_bind (to_vec_spec _) fun z hz =>
      spec_bind (alloc.vec.Vec.push_spec u z (by omega)) fun u' hu' => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [List.take_succ_eq_append_getElem hi, ← hu, hu']
    simp [owned, hz, hp, hi]
  rintro u ⟨_, hu, rfl⟩
  rw [List.take_of_length_le (by simp [six])] at hu
  refine set_second (f := fun v => do
    let z ← moulin_core.hash.encode_owned v.deref
    let v ← moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref _ z
    task.Task.admit moulin_unaided.labels.NAME v.deref) (by simpa [owned, six] using (congrArg List.length hu).ge.trans' (by omega)) _ fun v hv => ?_
  rw [hu, show byte task.BATCH = 2 by unfold task.BATCH; rfl] at hv
  have short' : ∀ p ∈ ps.set 1 [2], p.length < 2 ^ 61 := fun p hp => (List.mem_or_eq_of_mem_set hp).elim (short p) fun e => by simp [e]
  refine spec_bind (encode_six w hv (by simp [six]) short') fun z hz => ?_
  simp only [secret_deref, bind_tc_ok]
  have back : (ps.set 1 [2]).set 1 [5] = ps := by
    rw [List.set_set, ← five, List.getD_eq_getElem _ _ (by omega), List.set_getElem_self]
  refine spec_mono (admit_spec w _) fun r hr => ?_
  rw [Rust.deref_val, hz] at hr
  by_cases ex : ∃ j : Job, j.Formed ∧ encode j.parts = encode (ps.set 1 [2])
  · obtain ⟨j, f, ej⟩ := ex
    have ep := encode_same f.short.2 short' ej
    have two : j.kind = 2 := by
      have := congrArg (·.getD 1 []) ep
      simp only [Job.parts, List.cons_append, List.getD_cons_succ, List.getD_cons_zero] at this
      rw [List.getD_eq_getElem _ _ (by simp [six]), List.getElem_set_self] at this
      exact le_inj f.kind (by norm_num) (this.trans (by decide))
    rw [admit_of f ej] at hr
    rw [admit_eq f two (by rw [parts_eq, ep, back, enc]) (not_lt.1 long)]
    cases r
    · exact ⟨hr.1, f, two, hr.2.2⟩
    · exact hr
  · rw [Job.admit, dif_neg ex] at hr
    rw [no fun j f two h => ex ⟨j, f, by rw [Option.some.inj (e.symm.trans h), two_parts two]⟩]
    cases r <;> exact hr

variable {c : coins.Coins} {C : Coins} (h : CoinsIs c C)
include h
theorem nonce_of_spec (hs : C.st ≠ none) {v : Slice (alloc.vec.Vec U8)} (len : v.val.length = 6) :
    coins.Coins.nonce_of c v ⦃ y => C.nonce calls (owned v.val) = .ok (bytes y.val) ∧ y.val.length = 64 ⦄ := by
  obtain ⟨s, es⟩ := Option.ne_none_iff_exists'.1 hs
  obtain ⟨h1, h2⟩ := h.1 s es
  have lab : bytes labels.NONCE.val = purpose "nonce" := by unfold labels.NONCE; exact ascii_lit _ _
  unfold coins.Coins.nonce_of
  refine spec_bind (Pₘ := fun r => Yields r (calls.prf C.hk (purpose "nonce") (s :: owned v.val))) ?_ fun r hr => ?_
  · rw [← h1, ← h2, ← lab]
    unfold coins.Coins.nonce_stream
    have at' (i : Usize) (hi : i.val < v.val.length) : v.index_usize i = ok v.val[i.val]! := Wire.slice_at v hi
    obtain ⟨a, b, c, d, e, f, ev⟩ : ∃ a b c d e f, v.val = [a, b, c, d, e, f] := by
      match v.val, len with | [a, b, c, d, e, f], _ => exact ⟨_, _, _, _, _, _, rfl⟩
    rw [if_pos (by simp [UScalar.eq_equiv, len])]
    simp (disch := simp [len]) only [plumb, at']
    exact spec_mono (answers.prf _ _ _) fun r hr => by simpa [Rust.parts, owned, ev] using hr
  refine spec_bind (stream_bytes hr 64#usize) ?_
  rintro ⟨a, _⟩ ⟨ha, -⟩
  simp only [plumb, to_vec_eq]
  exact spec.ret ⟨by rw [Coins.nonce, es]; exact congrArg Except.ok (by simpa [vec_mk] using ha.symm), by simp⟩
omit h in
theorem readsTask : ReadsTask := fun w y => spec_mono (admit5_spec w y) fun r hr => by
  rcases r with t | r <;> rcases e : admit (bytes y.val) with z | j <;> simp only [e, Ends] at hr ⊢
  exacts [hr.1 ▸ partsOf_eq _ hr.2.2.2, hr]
end Refine.MoulinBlock
