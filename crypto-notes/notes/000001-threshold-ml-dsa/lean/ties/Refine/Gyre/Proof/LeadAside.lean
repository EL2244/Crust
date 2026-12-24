import Refine.Gyre.Proof.LeadFile
import Refine.Gyre.Proof.LeadAnswers
/-! # coordinator.rs: the two rounds aside, in which signatures take the place of tags -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common gyre Rust Classical
open _root_.Gyre
open gyre.coordinator (Coordinator Stage)
variable [ofRecord : OfRecord] [Ext] {O : Party.Oracles} {c : Coordinator} {d : Party.Lead}

abbrev Pile := alloc.vec.Vec (U32 × Str)
theorem move_one {β : Type} (v out : Pile) (a : Usize) (ha : a.val < v.val.length) (ho : out.val.length < Usize.max) (F : Pile → Pile → Usize → β) :
    (do let (i, _) ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (U32 × Str)) v a
        let ((j, w), back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (U32 × Str)) v a
        let (v1, v2) ← core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault U8) w
        let out1 ← alloc.vec.Vec.push out (i, v1)
        let a1 ← a + 1#usize
        ok (F (back (j, v2)) out1 a1)) ⦃ r => ∃ v' o a', r = F v' o a' ∧ v'.val.length = v.val.length ∧
      v'.val.drop (a.val + 1) = v.val.drop (a.val + 1) ∧ o.val = out.val ++ [v.val[a.val]] ∧ a'.val = a.val + 1 ⦄ := by
  refine spec_bind (vec_get v a ha) fun ⟨i, x⟩ e1 => spec_bind (vec_set v a ha) fun ⟨⟨j, w⟩, back⟩ ⟨e2, e3⟩ => ?_
  refine spec_bind (core.mem.take_spec _ w _ rfl) fun _ e4 => ?_
  subst e4
  refine spec_bind (vec_push out _ ho) fun o eo => ?_
  have := v.property
  refine spec_bind (Usize.add_spec (x := a) (y := 1#usize) (by scalar_tac)) fun a1 ea => (spec_ok _).2 ⟨_, o, a1, rfl, by rw [e3, List.length_set],
    by rw [e3, List.drop_set_of_lt (Nat.lt_succ_self _)], ?_, by simpa using ea⟩
  rw [eo, ← e2]; rw [← e2] at e1; cases e1; rfl
theorem merge_loop (hW : Words64) (late held : Pile) (h1 : late.val.length ≤ 128) (h2 : held.val.length ≤ 128) :
    Coordinator.rejoin_loop1 late held (alloc.vec.Vec.new _) 0#usize 0#usize ⦃ o =>
      said o.val = (said held.val).merge (said late.val) fun x y => x.1 < y.1 ⦄ := by
  unfold Coordinator.rejoin_loop1
  have hmax := links_max hW
  refine loop.spec_decr_nat (fun x : Pile × Pile × Pile × Usize × Usize => (held.val.length - x.2.2.2.1.val) + (late.val.length - x.2.2.2.2.val))
    (fun x => x.1.val.length = late.val.length ∧ x.2.1.val.length = held.val.length ∧ x.2.2.2.1.val ≤ held.val.length ∧
      x.2.2.2.2.val ≤ late.val.length ∧ x.2.2.1.val.length = x.2.2.2.1.val + x.2.2.2.2.val ∧
      said x.2.2.1.val ++ (said (x.2.1.val.drop x.2.2.2.1.val)).merge (said (x.1.val.drop x.2.2.2.2.val)) (fun x y => x.1 < y.1) =
        (said held.val).merge (said late.val) fun x y => x.1 < y.1) _ _ _ ?_ (by simp [said])
  rintro ⟨l, h, o, a, b⟩ ⟨i1, i2, i3, i4, i5, i6⟩
  dsimp only at i1 i2 i3 i4 i5 i6
  have tH (ha : a.val < h.val.length) (q : b.val = l.val.length ∨ ∃ hb : b.val < l.val.length, h.val[a.val].1.val < l.val[b.val].1.val) :=
    spec_mono (move_one h o a ha (by omega) fun h' o' a' => (cont (l, h', o', a', b) : ControlFlow _ Pile)) (P₁ := fun r => match r with
      | done y => said y.val = (said held.val).merge (said late.val) fun x y => x.1 < y.1
      | cont x => (x.1.val.length = late.val.length ∧ x.2.1.val.length = held.val.length ∧ x.2.2.2.1.val ≤ held.val.length ∧
        x.2.2.2.2.val ≤ late.val.length ∧ x.2.2.1.val.length = x.2.2.2.1.val + x.2.2.2.2.val ∧
        said x.2.2.1.val ++ (said (x.2.1.val.drop x.2.2.2.1.val)).merge (said (x.1.val.drop x.2.2.2.2.val)) (fun x y => x.1 < y.1) =
          (said held.val).merge (said late.val) fun x y => x.1 < y.1) ∧
        (held.val.length - x.2.2.2.1.val) + (late.val.length - x.2.2.2.2.val) < (held.val.length - a.val) + (late.val.length - b.val)) <| by
      rintro _ ⟨h', o', a', rfl, e1, e2, e3, e4⟩
      refine ⟨⟨i1, e1.trans i2, by dsimp only; omega, i4, by dsimp only; rw [e3, List.length_append, List.length_singleton]; omega, ?_⟩,
        by dsimp only; omega⟩
      dsimp only
      rw [← i6, e4, e2, e3, List.drop_eq_getElem_cons ha]
      rcases q with q | ⟨hb, q⟩
      · rw [q, List.drop_length]; simp only [said, List.map_append, List.map_cons, List.map_nil, List.merge_right, List.append_assoc]; rfl
      · rw [List.drop_eq_getElem_cons hb]
        simp only [said, List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.cons_merge_cons, q, decide_true, if_true]; rfl
  have tL (hb : b.val < l.val.length) (q : a.val = h.val.length ∨ ∃ ha : a.val < h.val.length, ¬ h.val[a.val].1.val < l.val[b.val].1.val) :=
    spec_mono (move_one l o b hb (by omega) fun l' o' b' => (cont (l', h, o', a, b') : ControlFlow _ Pile)) (P₁ := fun r => match r with
      | done y => said y.val = (said held.val).merge (said late.val) fun x y => x.1 < y.1
      | cont x => (x.1.val.length = late.val.length ∧ x.2.1.val.length = held.val.length ∧ x.2.2.2.1.val ≤ held.val.length ∧
        x.2.2.2.2.val ≤ late.val.length ∧ x.2.2.1.val.length = x.2.2.2.1.val + x.2.2.2.2.val ∧
        said x.2.2.1.val ++ (said (x.2.1.val.drop x.2.2.2.1.val)).merge (said (x.1.val.drop x.2.2.2.2.val)) (fun x y => x.1 < y.1) =
          (said held.val).merge (said late.val) fun x y => x.1 < y.1) ∧
        (held.val.length - x.2.2.2.1.val) + (late.val.length - x.2.2.2.2.val) < (held.val.length - a.val) + (late.val.length - b.val)) <| by
      rintro _ ⟨l', o', b', rfl, e1, e2, e3, e4⟩
      refine ⟨⟨e1.trans i1, i2, i3, by dsimp only; omega, by dsimp only; rw [e3, List.length_append, List.length_singleton]; omega, ?_⟩,
        by dsimp only; omega⟩
      dsimp only
      rw [← i6, e4, e2, e3, List.drop_eq_getElem_cons hb]
      rcases q with q | ⟨ha, q⟩
      · rw [q, List.drop_length]; simp only [said, List.map_append, List.map_cons, List.map_nil, List.nil_merge, List.append_assoc]; rfl
      · rw [List.drop_eq_getElem_cons ha]
        simp only [said, List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.cons_merge_cons, q, decide_false,
          Bool.false_eq_true, if_false]; rfl
  unfold Coordinator.rejoin_loop1.body
  dsimp only
  split
  · rename_i p
    have p : a.val < h.val.length := by simpa using p
    split
    · rename_i q; exact spec_mono (tH p (.inl (by rw [q]; simp))) fun r h => by cases r <;> exact h
    rename_i q
    have q : b.val < l.val.length := by
      have : b.val ≠ l.val.length := fun z => q (UScalar.eq_of_val_eq (by simpa using z))
      omega
    refine spec_bind (vec_get h a p) fun ⟨x, _⟩ ex => spec_bind (vec_get l b q) fun ⟨y, _⟩ ey => ?_
    show (if x < y then _ else _) ⦃ _ ⦄
    split
    · rename_i r; exact spec_mono (tH p (.inr ⟨q, by rw [← ex, ← ey]; simpa using r⟩)) fun r h => by cases r <;> exact h
    · rename_i r; exact spec_mono (tL q (.inr ⟨p, by rw [← ex, ← ey]; simpa using r⟩)) fun r h => by cases r <;> exact h
  · rename_i p
    have p' : a.val = h.val.length := by have : ¬ a.val < h.val.length := by simpa using p
                                         omega
    split
    · rename_i q
      have q : b.val < l.val.length := by simpa using q
      rw [if_neg fun z => by rw [z] at q; simp at q]
      exact spec_mono (tL q (.inl p')) fun r h => by cases r <;> exact h
    · rename_i q
      have q : b.val = l.val.length := by have : ¬ b.val < l.val.length := by simpa using q
                                          omega
      rw [p', q, List.drop_length, List.drop_length] at i6
      exact (spec_ok _).2 (by simpa [said] using i6)
theorem rejoin_spec (hW : Words64) (hi : Mirrors c d) (hf : Firm O d) (late : Pile) (h1 : Ans d (said late.val)) (h2 : Ans d d.held) :
    Coordinator.rejoin c late ⦃ a c' => said a.val = d.held.merge (said late.val) (fun x y => x.1 < y.1) ∧
      Mirrors c' { d.name d.lacking with held := [], side := .none } ∧ Keeps c c' ⦄ := by
  unfold Coordinator.rejoin Coordinator.rejoin_loop0
  have l : c.lacking.val.length = d.lacking.length := by rw [← hi.lacking, nats_length]
  refine spec_bind (index_loop _ (fun k x => Mirrors x (d.name (d.lacking.take k)) ∧ Keeps c x)
    (fun x => Mirrors x (d.name d.lacking) ∧ Keeps c x) _ _ _ (by simp) ⟨hi, .refl _⟩ ?_ ?_) fun x ⟨m, k⟩ => ?_
  · rintro k it it' x hk e ⟨m, kp⟩
    have hk : k.val < d.lacking.length := by simpa [l] using hk
    have xl : nats x.lacking.val = d.lacking := m.lacking
    have lx : k.val < x.lacking.val.length := by rw [← nats_length, xl]; exact hk
    simp only [Coordinator.rejoin_loop0.body, e, bind_tc_ok]
    refine spec_bind (vec_get _ k lx) fun i ei => ?_
    have ei : i.val = d.lacking[k.val] := by simp [← xl, ei, nats]
    refine spec_bind (name_spec m (hf.name _) i (hf.members.2 _ (hf.lacking.2 _ (ei ▸ List.getElem_mem hk)))) fun x' ⟨n1, n2⟩ =>
      (spec_ok _).2 ⟨_, rfl, ?_, kp.trans n2⟩
    rwa [name_append, ei, List.take_append_getElem] at n1
  · rintro it it' x e ⟨m, kp⟩
    simp only [Coordinator.rejoin_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [l])] at m, kp⟩
  refine spec_bind (core.mem.take_spec _ x.held _ rfl) fun _ e => ?_
  subst e
  have xh : said x.held.val = d.held := m.held
  have := hf.small
  refine spec_bind (merge_loop hW late x.held (by have := h1.1.length_le; simp [said] at this; omega)
    (by have := h2.1.length_le; rw [← xh] at this; simp [said] at this; omega)) fun o eo => (spec_ok _).2 ⟨xh ▸ eo, ?_, k⟩
  exact { m with held := rfl, side := rfl }

/-- The reply is a valid signature of the sender on its statement. -/
abbrev Attests (O : Party.Oracles) (d : Party.Lead) (x : (ℕ × Bytes) × ℕ × Option Bytes) : Prop :=
  ∃ b ∈ x.2.2, b.length = 1 + Party.sigBytes ∧ b.head? = some 14 ∧ d.task.who.signed O x.1.1 "gyre/statement" x.1.2 b.tail
theorem vouched_at (hi : Mirrors c d) {k : ℕ} (hk : k < d.vouched.2.1.length) : ∃ (h1 : k < c.vouched.senders.val.length)
    (h2 : k < c.vouched.statements.val.length), d.vouched.2.1[k] = (c.vouched.senders.val[k].val, bytes c.vouched.statements.val[k].val) := by
  obtain ⟨-, v1, v2, -⟩ := hi.vouched
  have l1 : c.vouched.senders.val.length = d.vouched.2.1.length := by simpa using congrArg List.length v1
  have l2 : c.vouched.statements.val.length = d.vouched.2.1.length := by simpa using congrArg List.length v2
  refine ⟨l1 ▸ hk, l2 ▸ hk, Prod.ext ?_ ?_⟩
  · have := congrArg (·[k]?) v1; exact Eq.symm (by simpa [nats, hk, l1] using this)
  · have := congrArg (·[k]?) v2; exact Eq.symm (by simpa [hk, l2] using this)
theorem signature_of_spec (hA : Answers O) (hi : Mirrors c d) (hf : Firm O d) (k : Usize) (hk : k.val < d.vouched.2.1.length) (j : ℕ)
    (r : Option Str) : Coordinator.signature_of c k r ⦃ s => if Attests O d (d.vouched.2.1[k.val], j, r.map (bytes ·.val)) then
      bytes s.val = ((r.map (bytes ·.val)).getD []).tail ∧ s.val.length = 4627 else s.val = [] ⦄ := by
  unfold Coordinator.signature_of
  obtain ⟨h1, h2, e⟩ := vouched_at hi hk
  rcases r with _ | b
  · exact (spec_ok _).2 (by rw [if_neg (by simp [Attests])]; rfl)
  have sb : task.ID_SIG_BYTES.val = 4627 := by unfold task.ID_SIG_BYTES; rfl
  have iff : Attests O d (d.vouched.2.1[k.val], j, (some b).map (bytes ·.val)) ↔ b.val.length = 4628 ∧ (bytes b.val).head? = some 14 ∧
      d.task.who.signed O c.vouched.senders.val[k.val].val "gyre/statement" (bytes c.vouched.statements.val[k.val].val) (bytes b.val).tail := by
    simp [Attests, e, Party.sigBytes]
  simp only [iff]
  step as ⟨n, en⟩
  split
  swap
  · rename_i q; exact (spec_ok _).2 (by rw [if_neg fun z => q (UScalar.eq_of_val_eq (by simp [z.1, en, sb]))]; rfl)
  rename_i q
  have lb : b.val.length = 4628 := by have := congrArg UScalar.val q; simpa [en, sb] using this
  refine spec_bind (vec_get b 0#usize (by simp [lb])) fun x ex => ?_
  have hd : (bytes b.val).head? = some 14 ↔ x = message.ATTESTED := by
    rw [ex]; exact head_byte (by omega) 14 (by omega) _ (by unfold message.ATTESTED; rfl)
  split
  swap
  · rename_i q; exact (spec_ok _).2 (by rw [if_neg fun z => q (hd.1 z.2.1)]; rfl)
  rename_i q2
  refine spec_bind (vec_get _ k h1) fun p ep => spec_bind (vec_get _ k h2) fun w ew => ?_
  refine spec_bind (tb_vec_from_read b 1#usize (by simp [lb])) fun s es => ?_
  have tl : bytes (b.val.drop 1) = (bytes b.val).tail := by rw [bytes_drop, List.drop_one]
  have pm : p.val ∈ d.batch.listed := hf.senders.2 _ (List.mem_map.2 ⟨_, List.getElem_mem hk, by rw [e, ep]⟩)
  refine spec_bind (committee_signed_spec _ p _ w s (hi.entry hf pm) hA) fun g hg => ?_
  have hg : g = true ↔ d.task.who.signed O c.vouched.senders.val[k.val].val "gyre/statement"
      (bytes c.vouched.statements.val[k.val].val) (bytes b.val).tail := by
    rw [hg, es, ep, ew, statement_bytes, hi.task.who, ← tl]; rfl
  split
  · rename_i q3
    refine spec_bind (tb_vec_from_read b 1#usize (by simp [lb])) fun s1 es1 => spec_mono (to_vec_spec s1) fun z ez => ?_
    rw [if_pos ⟨lb, hd.2 q2, hg.1 q3⟩, ez, es1]
    exact ⟨tl, by simp [lb]⟩
  · rename_i q3; exact (spec_ok _).2 (by rw [if_neg fun z => q3 (hg.2 z.2.2)]; rfl)
theorem ended_spec (hi : Mirrors c d) (o : Option Str) : Coordinator.ended c o ⦃ r => r = true ↔ ∃ b ∈ o.map (bytes ·.val), d.Ended b ⦄ := by
  cases o with
  | none => exact (spec_ok _).2 (by simp)
  | some b =>
    have := when_ended (Q := fun r : Bool => r = true ↔ d.Ended (bytes b.val)) (X := ok true) (Y := ok false) b c.task.kind
      (fun h => (spec_ok _).2 (iff_of_true rfl ⟨h.1, hi.task.kind ▸ h.2⟩)) fun h => (spec_ok _).2 (iff_of_false nofun fun q => h ⟨q.1, hi.task.kind ▸ q.2⟩)
    unfold Coordinator.ended
    simp only [kind_ne, bind_tc_ok] at this ⊢
    simp only [Option.map_some, Option.mem_def, Option.some.injEq, exists_eq_left']
    convert this using 6
    cases c.task.kind <;> simp [kindIdx]
def judge (O : Party.Oracles) (d c : Party.Lead) (x : (ℕ × Bytes) × ℕ × Option Bytes) : Party.Lead :=
  if Attests O d x then c else if ∃ b ∈ x.2.2, c.Ended b then c.leave x.1.1 else if x.2.2.isSome then c.name [x.1.1] else c.hush x.1.1 true
theorem judged (d : Party.Lead) (l : List _) : Noted d (l.foldl (judge O d) d) ∧ (l.foldl (judge O d) d).lacking = d.lacking :=
  noted_fold _ (fun c x => by
    unfold judge; split_ifs
    exacts [⟨.refl _, rfl⟩, ⟨noted_leave .., rfl⟩, ⟨noted_name .., rfl⟩, ⟨noted_hush .., rfl⟩]) l d
theorem judged_log (d : Party.Lead) (l) : ∀ c : Party.Lead, (List.foldl (judge O d) c l).log = c.log := by
  induction l with
  | nil => exact fun _ => rfl
  | cons x l ih => intro c; rw [List.foldl_cons, ih]; unfold judge; split_ifs <;> rfl
theorem judge_loop (hW : Words64) (hA : Answers O) (hi : Mirrors c d) (hf : Firm O d) (r : alloc.vec.Vec (U32 × Option Str))
    (hr : (heard r.val).length = d.vouched.2.1.length) :
    Coordinator.attested_loop0 ⟨0#usize, alloc.vec.Vec.len c.vouched.senders⟩ c r (alloc.vec.Vec.new U32) (alloc.vec.Vec.new U8) ⦃ c' sg ss =>
      Mirrors c' ((d.vouched.2.1.zip (heard r.val)).foldl (judge O d) d) ∧ Keeps c c' ∧
      nats sg.val = ((d.vouched.2.1.zip (heard r.val)).filter (Attests O d ·)).map (·.1.1) ∧
      bytes ss.val = ((d.vouched.2.1.zip (heard r.val)).filter (Attests O d ·)).flatMap (fun x => (x.2.2.getD []).tail) ∧
      sg.val.length ≤ 128 ∧ ss.val.length ≤ 128 * 4627 ⦄ := by
  unfold Coordinator.attested_loop0
  have hmax := links_max hW
  have ls : c.vouched.senders.val.length = d.vouched.2.1.length := by simpa using congrArg List.length hi.vouched.2.1
  have few : d.vouched.2.1.length ≤ 128 := by have := hf.senders.length_le; have := hf.few; simp at *; omega
  have lr : r.val.length = d.vouched.2.1.length := by simpa [heard] using hr
  set L := d.vouched.2.1.zip (heard r.val) with eL
  have lL : L.length = d.vouched.2.1.length := by rw [eL, List.length_zip, hr, min_self]
  refine index_loop _ (fun k (x : Coordinator × alloc.vec.Vec U32 × Str) => Mirrors x.1 ((L.take k).foldl (judge O d) d) ∧ Keeps c x.1 ∧
      nats x.2.1.val = ((L.take k).filter (Attests O d ·)).map (·.1.1) ∧
      bytes x.2.2.val = ((L.take k).filter (Attests O d ·)).flatMap (fun x => (x.2.2.getD []).tail) ∧
      x.2.1.val.length ≤ k ∧ x.2.2.val.length ≤ k * 4627) _ _ _ _ (by simp) ⟨hi, .refl _, rfl, rfl, le_rfl, le_rfl⟩ ?_ ?_
  · rintro k it it' ⟨x, sg, ss⟩ hk e ⟨i1, i2, i3, i4, i5, i6⟩
    have hk : k.val < d.vouched.2.1.length := by simpa [ls] using hk
    dsimp only at i1 i2 i3 i4 i5 i6
    obtain ⟨n, nl⟩ := judged (O := O) d (L.take k.val)
    have f1 := hf.noted n (nl ▸ hf.lacking)
    have ev : ((L.take k.val).foldl (judge O d) d).vouched = d.vouched := by rw [n.rest]
    have et : ((L.take k.val).foldl (judge O d) d).task = d.task := by rw [n.rest]
    have eb : ((L.take k.val).foldl (judge O d) d).batch = d.batch := by rw [n.rest]
    obtain ⟨h1, h1', e1⟩ := vouched_at i1 (k := k.val) (by rw [ev]; exact hk)
    have tk : L.take (k.val + 1) = L.take k.val ++ [(d.vouched.2.1[k.val], r.val[k.val].1.val, r.val[k.val].2.map (bytes ·.val))] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (lL ▸ hk)]; simp [eL, heard]
    simp only [Coordinator.attested_loop0.body, e, bind_tc_ok]
    refine spec_bind (vec_get _ k h1) fun p ep => ?_
    have ep : d.vouched.2.1[k.val].1 = p.val := by simp only [ev] at e1; rw [e1, ep]
    have pm : p.val ∈ d.batch.listed := hf.senders.2 _ (List.mem_map.2 ⟨_, List.getElem_mem hk, ep⟩)
    refine spec_bind (vec_get r k (by omega)) fun ⟨j, o⟩ eo => ?_
    rw [← eo] at tk
    refine spec_bind (signature_of_spec hA i1 f1 k (by rw [ev]; exact hk) j.val o) fun s es => ?_
    have es : if Attests O d (d.vouched.2.1[k.val], j.val, o.map (bytes ·.val)) then
        bytes s.val = ((o.map (bytes ·.val)).getD []).tail ∧ s.val.length = 4627 else s.val = [] := by
      simpa only [Attests, ev, et] using es
    rw [tk, List.foldl_append, List.foldl_cons, List.foldl_nil, List.filter_append, judge]
    simp only [alloc.vec.Vec.is_empty, bind_tc_ok]
    by_cases g : Attests O d (d.vouched.2.1[k.val], j.val, o.map (bytes ·.val))
    · rw [if_pos g] at es ⊢
      rw [if_neg (by intro z; simp at z; simp [z] at es)]
      refine spec_bind (vec_push sg p (by omega)) fun sg' e2 => spec_bind (Rust.extend_spec ss _ (by rw [deref_val]; omega)) fun ss' e3 =>
        (spec_ok _).2 ⟨_, rfl, i1, i2, ?_, ?_, by simp [e2]; omega, by simp [e3]; omega⟩
      · dsimp only; rw [e2, nats_append, i3]; simp [g, nats, ep]
      · dsimp only; rw [e3, bytes_append, i4, deref_val, es.1]; simp [g]
    · rw [if_neg g] at es ⊢
      rw [if_pos (by simp [es]), List.filter_cons_of_neg (by simpa using g), List.filter_nil, List.append_nil]
      refine spec_bind (vec_get r k (by omega)) fun ⟨j', o'⟩ eo' => ?_
      obtain rfl : o' = o := congrArg Prod.snd (eo'.trans eo.symm)
      refine spec_bind (ended_spec i1 o') fun b1 eb1 => when_both (fun q => ?_) fun q => ?_
      · rw [if_pos (eb1.1 q), ep]
        refine less_one p (hf.entry pm).1 fun i e => spec_bind (vec_set _ i (by rw [i1.gone, e]; exact f1.gone (eb ▸ pm))) ?_
        rintro ⟨_, back⟩ ⟨-, h⟩
        exact (spec_ok _).2 ⟨_, rfl, i1.left (by rw [h, i1.gone, e]), i2, i3, i4, i5.trans (Nat.le_succ _), i6.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))⟩
      rw [if_neg (mt eb1.2 q)]
      refine spec_bind (vec_get r k (by omega)) fun ⟨j'', o''⟩ eo'' => ?_
      obtain rfl : o'' = o' := congrArg Prod.snd (eo''.trans eo.symm)
      show (if _ then _ else _) ⦃ _ ⦄
      rcases o'' with _ | z
      · rw [if_neg (by simp [core.option.Option.is_some]), if_neg (by simp), ep]
        refine less_one p (hf.entry pm).1 fun i e => spec_bind (vec_set _ i (by rw [i1.silent, e]; exact (f1.lied (eb ▸ pm)).2)) ?_
        rintro ⟨_, back⟩ ⟨-, h⟩
        exact (spec_ok _).2 ⟨_, rfl, i1.hushed (by rw [h, i1.silent, e]), i2, i3, i4, i5.trans (Nat.le_succ _), i6.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))⟩
      · rw [if_pos (by simp [core.option.Option.is_some]), if_pos (by simp), ep]
        exact spec_bind (name_spec i1 f1 p (eb ▸ pm)) fun x' ⟨n1, n2⟩ =>
          (spec_ok _).2 ⟨_, rfl, n1, i2.trans n2, i3, i4, i5.trans (Nat.le_succ _), i6.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))⟩
  · rintro it it' ⟨x, sg, ss⟩ e ⟨i1, i2, i3, i4, i5, i6⟩
    simp only [Coordinator.attested_loop0.body, e, bind_tc_ok]
    have : (alloc.vec.Vec.len c.vouched.senders).val = L.length := by simp [ls, lL]
    rw [this] at i1 i3 i4 i5 i6
    rw [List.take_length] at i1 i3 i4
    exact (spec_ok _).2 ⟨_, rfl, i1, i2, i3, i4, i5.trans (lL ▸ few), i6.trans (Nat.mul_le_mul_right _ (lL ▸ few))⟩
/-- The part of member number `k`, with the bytes `x` in the place of its tags if it is among `l`. -/
def mended (d : Party.Lead) (l : List ℕ) (x y : Bytes) (k : ℕ) (b : Bytes) : Bytes :=
  if d.members.getD k 0 ∈ l then b.take d.vouched.2.2 ++ x ++ y else b
theorem mend_loop (hW : Words64) (hi : Mirrors c d) (hf : Firm O d) {e₀ : Party.Entry} (he : d.log[d.vouched.1]? = some e₀)
    (h1 : e₀.own.length = d.members.length) (h2 : ∀ b ∈ e₀.own, d.vouched.2.2 ≤ b.length ∧ b.length < 2 ^ 60)
    (sg : alloc.vec.Vec U32) (ss : Str) (l1 : sg.val.length ≤ 128) (l2 : ss.val.length ≤ 128 * 4627) :
    Coordinator.attested_loop1 ⟨0#usize, alloc.vec.Vec.len c.lacking⟩ c.members c.log c.lacking c.vouched sg ss ⦃ v w => w = c.vouched ∧
      v.val.map entry = d.log.modify d.vouched.1 fun e => { e with own := e.own.mapIdx (mended d d.lacking (Party.putParties (nats sg.val)) (bytes ss.val)) } ⦄ := by
  unfold Coordinator.attested_loop1
  have hmax := links_max hW
  have ll : c.lacking.val.length = d.lacking.length := by rw [← hi.lacking, nats_length]
  obtain ⟨v1, -, -, v4⟩ := hi.vouched
  obtain ⟨nl, en⟩ := List.getElem?_eq_some_iff.1 he
  refine index_loop _ (fun k (v : alloc.vec.Vec coordinator.Entry) => v.val.map entry = d.log.set d.vouched.1 
    { e₀ with own := e₀.own.mapIdx (mended d (d.lacking.take k) (Party.putParties (nats sg.val)) (bytes ss.val)) }) _ _ _ _ (by simp) ?_ ?_ ?_
  · rw [hi.log]; unfold mended; simp [← en, List.mapIdx_eq_zipIdx_map, List.zipIdx_map_fst]; exact (List.set_getElem_self nl).symm
  · intro k it it' v hk e h
    have hk : k.val < d.lacking.length := by simpa [ll] using hk
    simp only [Coordinator.attested_loop1.body, e, bind_tc_ok]
    refine spec_bind (vec_get _ k (by omega)) fun i ei => ?_
    have ei : i.val = d.lacking[k.val] := by simp [← hi.lacking, ei, nats]
    have im : i.val ∈ d.members := hf.lacking.2 _ (ei ▸ List.getElem_mem hk)
    refine spec_bind (place_member hi.members hf i) fun l el => ?_
    have lm : l.val < d.members.length := el ▸ List.idxOf_lt_length_of_mem im
    have ml : d.members.getD l.val 0 = i.val := by rw [List.getD_eq_getElem _ _ lm]; simp [el]
    have lv : v.val.length = d.log.length := by simpa using congrArg List.length h
    have ev : entry v.val[c.vouched.entry.val] = 
        { e₀ with own := e₀.own.mapIdx (mended d (d.lacking.take k.val) (Party.putParties (nats sg.val)) (bytes ss.val)) } := by
      have := congrArg (·[c.vouched.entry.val]?) h
      simpa [v1, lv, nl] using this
    have eo := congrArg Party.Entry.own ev
    dsimp only [entry] at eo
    have lo : v.val[c.vouched.entry.val].own.val.length = d.members.length := by simpa [strings, h1] using congrArg List.length eo
    have fresh : i.val ∉ d.lacking.take k.val := fun z => by
      obtain ⟨j, hj, z⟩ := List.mem_iff_getElem.1 z
      rw [List.getElem_take, ei] at z
      have := (hf.lacking.nodup.getElem_inj_iff).1 z
      simp at hj; omega
    refine spec_bind (vec_get v _ (by omega)) fun x ex => spec_bind (vec_get x.own l (by rw [ex]; omega)) fun b eb => ?_
    have eb' : bytes b.val = e₀.own[l.val] := by
      have := congrArg (·[l.val]?) eo
      simp only [strings, List.getElem?_map, List.getElem?_mapIdx, List.getElem?_eq_getElem (lo ▸ lm : l.val < _),
        List.getElem?_eq_getElem (h1 ▸ lm : l.val < e₀.own.length), Option.map_some, Option.some.injEq, mended, ml, if_neg fresh] at this
      rw [eb, ← this]; simp only [ex]
    obtain ⟨b1, b2⟩ := h2 _ (List.getElem_mem (h1 ▸ lm : l.val < e₀.own.length))
    rw [← eb', bytes_length] at b1 b2
    refine spec_bind (Pₘ := fun s : Slice U8 => s.val = b.val.take c.vouched.at.val)
      (spec_mono (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨c.vouched.at⟩ b.slice (show c.vouched.at.val ≤ b.val.length from v4 ▸ b1)) fun _ h => h.1) fun s es => ?_
    refine spec_bind (to_vec_spec s) fun o eo1 => ?_
    have lo1 : o.val.length ≤ b.val.length := by rw [eo1, es]; simp
    refine spec_bind (put_parties_spec o _ (by rw [deref_val]; omega)) fun o1 e1 => ?_
    rw [deref_val] at e1
    have l3 : o1.val.length = o.val.length + (1 + sg.val.length) := by have := congrArg List.length e1; simp [Party.putParties] at this; omega
    refine spec_bind (Rust.extend_spec o1 _ (by rw [deref_val]; omega)) fun o2 e2 => ?_
    refine spec_bind (vec_set v _ (by omega)) fun ⟨x1, back⟩ ⟨ex1, hb⟩ => spec_bind (vec_set x1.own l (by rw [ex1]; omega)) ?_
    rintro ⟨_, back1⟩ ⟨-, hb1⟩
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hb, List.map_set, h, v1, List.set_set]
    congr 1
    rw [← ex1] at ev eo
    have c1 := congrArg Party.Entry.common ev
    have c2 := congrArg Party.Entry.replies ev
    dsimp only [entry] at c1 c2 ⊢
    rw [c1, c2, strings, hb1, List.map_set, ← strings, eo]
    congr 1
    rw [← List.take_append_getElem hk, ← ei]
    refine List.ext_getElem (by simp) fun j q1 q2 => ?_
    have hj : j < d.members.length := by simpa [h1] using q2
    rw [List.getElem_set, List.getElem_mapIdx, List.getElem_mapIdx, mended, mended]
    split
    · subst j
      rw [if_pos (by rw [ml]; simp), e2, bytes_append, e1, deref_val, eo1, es, bytes_take, eb', v4]
    · rename_i ne
      refine if_congr ⟨fun z => List.mem_append_left _ z, fun z => (List.mem_append.1 z).resolve_right fun z => ne ?_⟩ rfl rfl
      rw [el, ← List.mem_singleton.1 z, List.getD_eq_getElem _ _ hj, hf.members.nodup.idxOf_getElem]
  · intro it it' v e h
    simp only [Coordinator.attested_loop1.body, e, bind_tc_ok]
    rw [List.take_of_length_le (by simp [ll])] at h
    exact (spec_ok _).2 ⟨_, rfl, rfl, by rw [h, List.modify_eq_set_getElem?, he]; rfl⟩
theorem attested_done (hW : Words64) (hA : Answers O) (h : CInv O c d) (hr : Room d) (hs : c.stage ≠ .Over) (ha : d.side = .attest)
    (r : alloc.vec.Vec (U32 × Option Str)) (hl : (heard r.val).length = d.vouched.2.1.length) :
    Coordinator.attested c r ⦃ e c' => Done O (d.attested O (heard r.val)) e c' ⦄ := by
  unfold Coordinator.attested
  have hm : d.mode ≠ .over := by rw [← h.is.mode]; revert hs; cases c.stage <;> simp [mode]
  have hf := h.tidy.toFirm
  have td := h.tidy.attested hm ha (heard r.val)
  refine spec_bind (judge_loop hW hA h.is hf r hl) fun ⟨c1, sg, ss⟩ ⟨h1, k1, g1, g2, g3, g4⟩ => ?_
  obtain ⟨n, nl⟩ := judged (O := O) d (d.vouched.2.1.zip (heard r.val))
  have lg := judged_log (O := O) d (d.vouched.2.1.zip (heard r.val)) d
  set d1 := (d.vouched.2.1.zip (heard r.val)).foldl (judge O d) d with ed
  set g := (d.vouched.2.1.zip (heard r.val)).filter (Attests O d ·) with eg
  have f1 : Firm O d1 := hf.noted n (nl ▸ hf.lacking)
  have eq : d.attested O (heard r.val) = if g.length < d1.task.who.T then d1.fail else (.next, { d1 with
      side := .again
      log := d1.log.modify d1.vouched.1 fun e => 
        { e with own := e.own.mapIdx (mended d1 d1.lacking (Party.putParties (g.map (·.1.1))) (g.flatMap fun x => (x.2.2.getD []).tail)) } }) := rfl
  rw [eq] at td ⊢
  have ls : sg.val.length = g.length := by simpa using congrArg List.length g1
  show (if _ then _ else _) ⦃ _ ⦄
  split
  · rename_i q; rw [if_pos (by rw [← ls, ← h1.T]; simpa using q)]; exact fail_done h1 f1
  rename_i q
  rw [if_neg (by rw [← ls, ← h1.T]; simpa using q)] at td ⊢
  obtain ⟨-, t2, -, -, -, -, -, t8⟩ := h.tidy.live hm
  obtain ⟨e₀, he, q1, q2⟩ := t2.resolve_left (t8 (by rw [ha]; nofun)).2.2.2.1
  have ev : d1.vouched = d.vouched := by rw [n.rest]
  have em : d1.members = d.members := by rw [n.rest]
  refine spec_bind (mend_loop hW h1 f1 (e₀ := e₀) (by rw [lg, ev]; exact he) (em ▸ q1) (fun b hb => ⟨ev ▸ q2 b hb, ?_⟩) sg ss g3 g4)
    fun ⟨v, w⟩ ⟨e1, e2⟩ => ?_
  · have a1 := List.le_sum_of_mem (List.mem_map_of_mem (f := fun e : Party.Entry => 8 + e.common.length + (e.own.map List.length).sum)
      (List.mem_of_getElem? he))
    have a2 := List.le_sum_of_mem (List.mem_map_of_mem (f := List.length) hb)
    have := hr.1; omega
  obtain rfl : w = c1.vouched := e1
  rw [g1, g2] at e2
  refine (spec_ok _).2 ⟨trivial, { h1 with log := e2, side := rfl }, ?_, (h.prog.keeps k1 n.node :)⟩
  show Tidy O _ (Summing c1.stage) (c1.stage = .EchoUse ∧ c1.task.kind = .Sign)
    (¬ (c1.stage = .Dealing ∨ c1.stage = .Products ∨ c1.stage = .EchoView ∧ c1.task.kind = .Reshare))
  rw [k1.2, k1.task]; exact td
end Refine.Gyre
