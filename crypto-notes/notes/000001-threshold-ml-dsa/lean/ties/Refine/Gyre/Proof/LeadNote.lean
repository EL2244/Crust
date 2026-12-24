import Refine.Gyre.Proof.LeadBase
/-! # coordinator.rs: statements and tags of the kept answers -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common gyre Rust Classical
open _root_.Gyre
open gyre.coordinator (Coordinator Stage)
variable [ofRecord : OfRecord] [gyre.Ext] {O : Party.Oracles} {c : Coordinator} {d : Party.Lead}

theorem str_cut (v : Str) (i j : Usize) {a n : ℕ} (hi : i.val = a) (hj : j.val = a + n) (h : a + n ≤ v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice U8) v ⟨i, j⟩ ⦃ s => bytes s.val = Party.cut (bytes v.val) a n ⦄ := by
  step as ⟨s, hs⟩
  rw [hs, hi, hj]; exact cut_slice ..
theorem byte_val_eq (x : U8) : Party.byte x.val = byte x := Fin.ext (Nat.mod_eq_of_lt x.hBounds)
/-- The first byte of an answer. -/
theorem kind_byte (v : Str) (h : bytes v.val ≠ []) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U8) v 0#usize ⦃ x => ∀ k : U8, x = k ↔ (bytes v.val).head? = some (byte k) ⦄ := by
  obtain ⟨x, l, e⟩ := List.exists_cons_of_ne_nil (l := v.val) fun e => h (by rw [e]; rfl)
  refine spec_mono (vec_get v 0#usize (by simp [e])) fun y hy k => ?_
  simp only [hy, e, bytes_cons, List.head?_cons, Option.some.injEq, byte_injective.eq_iff]
  rfl
theorem said_succ (a : Slice (U32 × Str)) {j : ℕ} (hj : j < a.val.length) :
    (said a.val).take (j + 1) = (said a.val).take j ++ [(a.val[j].1.val, bytes a.val[j].2.val)] := by
  rw [take_succ_getElem _ (by simpa [said] using hj)]; simp [said]
theorem said_has (a : Slice (U32 × Str)) {j : ℕ} (hj : j < a.val.length) : (a.val[j].1.val, bytes a.val[j].2.val) ∈ said a.val :=
  List.mem_map.2 ⟨_, List.getElem_mem hj, rfl⟩
theorem said_all (a : Slice (U32 × Str)) : (said a.val).take (Slice.len a).val = said a.val := List.take_of_length_le (by simp [said])
/-- The places `kept` hold the answers `g`. -/
def Picks (a : Slice (U32 × Str)) (kept : List Usize) (g : Party.Answers) : Prop :=
  List.Forall₂ (fun (i : Usize) x => (said a.val)[i.val]? = some x) kept g
theorem Picks.get {a kept g} (h : Picks a kept g) {k : ℕ} (hk : k < kept.length) : ∃ h' : kept[k].val < a.val.length,
    (a.val[kept[k].val].1.val, bytes a.val[kept[k].val].2.val) ∈ g ∧
    g.take (k + 1) = g.take k ++ [(a.val[kept[k].val].1.val, bytes a.val[kept[k].val].2.val)] := by
  have hg : k < g.length := h.length_eq ▸ hk
  have e : (said a.val)[kept[k].val]? = some g[k] := List.Forall₂.get h hk hg
  have h' : kept[k].val < a.val.length := by simpa [said] using (List.getElem?_eq_some_iff.1 e).1
  have e' : (a.val[kept[k].val].1.val, bytes a.val[kept[k].val].2.val) = g[k] := by simpa [said, h'] using e
  exact ⟨h', e' ▸ List.getElem_mem hg, e' ▸ take_succ_getElem g hg⟩
/-- A loop that keeps the places of the answers of which `P` holds. -/
theorem pick_loop {β : Type} (body : Span × alloc.vec.Vec Usize → Result (ControlFlow (Span × alloc.vec.Vec Usize) β))
    (a : Slice (U32 × Str)) (P : ℕ × Bytes → Bool) (fin : alloc.vec.Vec Usize → β)
    (hs : ∀ (i : Usize) it it' (o : alloc.vec.Vec Usize) (h : i.val < a.val.length), nextOf it = ok (some i, it') → o.val.length < Usize.max →
      body (it, o) ⦃ r => ∃ o', r = cont (it', o') ∧ o'.val = if P (a.val[i.val].1.val, bytes a.val[i.val].2.val) then o.val ++ [i] else o.val ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = done (fin x) ⦄) :
    loop body (⟨0#usize, Slice.len a⟩, alloc.vec.Vec.new Usize) ⦃ r => ∃ kept, r = fin kept ∧ Picks a kept.val ((said a.val).filter P) ⦄ := by
  refine index_loop body (fun k o => Picks a o.val (((said a.val).take k).filter P) ∧ o.val.length ≤ k) _ _ _ _ (by simp) ⟨.nil, by simp⟩ ?_ ?_
  · rintro i it it' o hi e ⟨h1, h2⟩
    have hi : i.val < a.val.length := by simpa using hi
    refine spec_mono (hs i it it' o hi e (by have := a.property; omega)) ?_
    rintro _ ⟨o', rfl, h⟩
    refine ⟨_, rfl, ?_, by
      rw [h]; split; exacts [by rw [List.length_append]; exact Nat.succ_le_succ h2, Nat.le_succ_of_le h2]⟩
    rw [h, said_succ a hi, List.filter_append]
    split <;> rename_i q
    · rw [List.filter_cons_of_pos q]
      exact List.rel_append h1 (.cons (by simp [said, hi]) .nil)
    · rwa [List.filter_cons_of_neg q, List.filter_nil, List.append_nil]
  · rintro it it' o e ⟨h, -⟩
    exact spec_mono (hd it it' o e) fun _ e => ⟨_, e, o, rfl, by rwa [said_all] at h⟩
/-- A loop that makes one part for each member. -/
theorem own_loop (body : Span × alloc.vec.Vec Str → Result (ControlFlow (Span × alloc.vec.Vec Str) (alloc.vec.Vec Str)))
    (v : alloc.vec.Vec U32) (F : ℕ → Bytes)
    (hs : ∀ (i : Usize) it it' (o : alloc.vec.Vec Str) (h : i.val < v.val.length), nextOf it = ok (some i, it') → o.val.length < Usize.max →
      body (it, o) ⦃ r => ∃ (x : Str) (o' : alloc.vec.Vec Str), r = cont (it', o') ∧ o'.val = o.val ++ [x] ∧ bytes x.val = F v.val[i.val].val ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = done x ⦄) :
    loop body (⟨0#usize, alloc.vec.Vec.len v⟩, alloc.vec.Vec.new Str) ⦃ r => strings r = (nats v.val).map F ⦄ := by
  refine index_loop body (fun k o => strings o = ((nats v.val).take k).map F ∧ o.val.length = k) _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro i it it' o hi e ⟨h1, h2⟩
    have hi : i.val < v.val.length := by simpa using hi
    refine spec_mono (hs i it it' o hi e (by have := v.property; omega)) ?_
    rintro _ ⟨x, o', rfl, h, hx⟩
    refine ⟨_, rfl, ?_, by rw [h, List.length_append, h2]; rfl⟩
    rw [take_succ_getD _ 0 (by simpa using hi), nats_at _ hi, List.map_append, ← h1]
    simp [strings, h, hx]
  · rintro it it' o e ⟨h, -⟩
    exact spec_mono (hd it it' o e) fun _ e => ⟨o, e, by rw [h, List.take_of_length_le (by simp)]⟩
theorem statement_eq (d : Party.Lead) (b : Bytes) : d.statement O b =
    O.digest 17 (Party.byte (leadKind d) :: d.batch.sid ++ (if leadKind d = 7 then Party.zeros 64 else d.view) ++ b) := rfl
theorem statement_spec (hA : Answers O) (hi : Mirrors c d) (hk : leadKind d = kindOf c.stage) (body : Array U8 64#usize) :
    Coordinator.statement c body ⦃ y => bytes y.val = d.statement O (bytes body.val) ⦄ := by
  unfold Coordinator.statement
  refine spec_bind (Pₘ := fun k : U8 => k.val = kindOf c.stage) ?_ fun k ek => ?_
  · split <;> rename_i e <;> rw [e] <;> refine (spec_ok _).2 ?_ <;>
      simp only [message.ON_VOTE, message.ON_VIEW, message.ON_ENDS, message.ON_USE, message.ON_FIRST, message.ON_SECOND, message.ON_THIRD] <;> rfl
  have e7 : k = message.ON_VOTE ↔ leadKind d = 7 := by rw [hk, ← ek, UScalar.eq_equiv]; unfold message.ON_VOTE; rfl
  refine spec_bind (Pₘ := fun v : Array U8 64#usize => bytes v.val = if leadKind d = 7 then Party.zeros 64 else d.view) ?_ fun v ev => ?_
  · split <;> rename_i q
    · exact (spec_ok _).2 (by rw [if_pos (e7.1 q)]; rfl)
    · exact (spec_ok _).2 (by rw [if_neg (mt e7.2 q)]; exact hi.view)
  refine spec_mono (topic_on_spec hA _ body) fun y hy => ?_
  rw [hy, statement_eq, ← ev, hk, ← ek, byte_val_eq, ← hi.batch.sid]
theorem note_spec (hA : Answers O) (hi : Mirrors c d) (hk : leadKind d = kindOf c.stage) (a : Slice (U32 × Str)) (kept : Slice Usize) {g}
    (hp : Picks a kept.val g) (size at' : Usize) (hg : ∀ x ∈ g, 1 + size.val ≤ x.2.length) :
    Coordinator.note c a kept size at' ⦃ c' => Keeps c c' ∧ Mirrors c' { d with vouched := (d.log.length, g.map fun x => (x.1, d.statement O
      (if x.2.head? = some 4 then Party.zeros 64 else O.digest 19 (Party.cut x.2 1 size.val))), at'.val) } ⦄ := by
  unfold Coordinator.note Coordinator.note_loop
  generalize hF : (fun x : ℕ × Bytes => (x.1, d.statement O
      (if x.2.head? = some 4 then Party.zeros 64 else O.digest 19 (Party.cut x.2 1 size.val)))) = F
  refine spec_bind (index_loop _ (fun k (s : alloc.vec.Vec U32 × alloc.vec.Vec (Array U8 64#usize)) =>
      nats s.1.val = ((g.take k).map F).map (·.1) ∧ s.2.val.map (bytes ·.val) = ((g.take k).map F).map (·.2) ∧ s.1.val.length = k ∧ s.2.val.length = k)
    (fun s : alloc.vec.Vec U32 × alloc.vec.Vec (Array U8 64#usize) =>
      nats s.1.val = (g.map F).map (·.1) ∧ s.2.val.map (bytes ·.val) = (g.map F).map (·.2)) _ _ _ (by simp) ⟨rfl, rfl, rfl, rfl⟩ ?_ ?_) ?_
  · rintro k it it' ⟨s, t⟩ hk' e ⟨h1, h2, h3, h4⟩
    have hk' : k.val < kept.val.length := by simpa using hk'
    obtain ⟨lt, mem, tk⟩ := hp.get hk'
    have len := hg _ mem
    have := kept.property; have := a.val[kept.val[k.val].val].2.property
    dsimp only at h1 h2 h3 h4
    rw [bytes_length] at len
    simp only [Coordinator.note_loop.body, e, bind_tc_ok]
    refine spec_bind (slice_get _ k hk') ?_
    rintro _ rfl
    refine spec_bind (slice_get a _ lt) ?_
    rintro ⟨p, b⟩ q
    rw [← q] at tk len
    refine spec_bind (kind_byte b fun z => by rw [← bytes_length, z] at len; simp at len) fun x hx => ?_
    have t4 : x = message.TAGS ↔ (bytes b.val).head? = some 4 := by rw [hx]; unfold message.TAGS; rfl
    refine spec_bind (Pₘ := fun y : Array U8 64#usize => bytes y.val =
      if (bytes b.val).head? = some 4 then Party.zeros 64 else O.digest 19 (Party.cut (bytes b.val) 1 size.val)) ?_ fun y hy => ?_
    · split <;> rename_i w
      · exact (spec_ok _).2 (by rw [if_pos (t4.1 w)]; rfl)
      · have := b.property
        step as ⟨i, ei⟩
        refine spec_bind (str_cut b _ i rfl ei len) fun z hz => spec_mono (hA.digest _ z) fun r hr => ?_
        rw [if_neg (mt t4.2 w), hr, hz, of_body_val]; rfl
    refine spec_bind (slice_get _ k hk') ?_
    rintro _ rfl
    refine spec_bind (slice_get a _ lt) ?_
    rintro ⟨p', b'⟩ q'
    obtain rfl : p' = p := congrArg Prod.fst (q'.trans q.symm)
    refine spec_bind (vec_push _ _ (by omega)) fun s' es => spec_bind (statement_spec hA hi hk y) fun z hz =>
      spec_bind (vec_push _ _ (by omega)) fun t' et => (spec_ok _).2 ⟨_, rfl, ?_, ?_, by simp [es, h3], by simp [et, h4]⟩
    · dsimp only; rw [es, nats_append, h1, tk, ← hF]; simp [nats]
    · dsimp only; rw [et, List.map_append, h2, tk, ← hF]; simp [hz, hy]
  · rintro it it' ⟨s, t⟩ e ⟨h1, h2, -⟩
    simp only [Coordinator.note_loop.body, e, bind_tc_ok]
    rw [List.take_of_length_le (by simp [hp.length_eq])] at h1 h2
    exact (spec_ok _).2 ⟨_, rfl, h1, h2⟩
  rintro ⟨s, t⟩ ⟨h1, h2⟩
  exact (spec_ok _).2 ⟨⟨rfl, rfl⟩, { hi with vouched := ⟨by simpa using hi.length, h1, h2, rfl⟩ }⟩
theorem idxOf_lt {l : List ℕ} (h : l.Pairwise (· < ·)) {i j : ℕ} (hi : i ∈ l) (hj : j ∈ l) (ij : i < j) : l.idxOf i < l.idxOf j := by
  by_contra k
  have a := List.idxOf_lt_length_of_mem hi
  have b := List.idxOf_lt_length_of_mem hj
  rcases (not_lt.1 k).lt_or_eq with k | k
  · have := List.pairwise_iff_getElem.1 h _ _ b a k
    simp only [List.getElem_idxOf] at this; omega
  · exact ij.ne' ((List.idxOf_inj hj).1 k)
theorem put_tags_spec (hW : Words64) (hi : nats c.members.val = d.members) (hf : Firm O d) (out : Str) (a : Slice (U32 × Str)) (kept : Slice Usize) {g}
    (hp : Picks a kept.val g) (at' : Usize) (p : U32) (hm : p.val ∈ d.members) (hl : g.length ≤ 128) (ho : out.val.length < 2 ^ 50)
    (hg : ∀ x ∈ g, x.1 ∈ d.members ∧ at'.val + 32 * (d.members.length - 1) ≤ x.2.length) :
    Coordinator.put_tags c out a kept at' p ⦃ o => bytes o.val = bytes out.val ++ d.tagsFor g at'.val p.val ⦄ := by
  unfold Coordinator.put_tags Coordinator.put_tags_loop Party.Lead.tagsFor
  have := links_max hW
  have kl := hp.length_eq
  generalize hF : (fun x : ℕ × Bytes => Party.cut x.2 (at'.val + 32 * (d.members.idxOf p.val - if x.1 < p.val then 1 else 0)) 32) = F
  refine spec_bind (index_loop _ (fun k (s : alloc.vec.Vec U32 × Str) =>
      nats s.1.val = ((g.take k).filter (·.1 ≠ p.val)).map (·.1) ∧ bytes s.2.val = ((g.take k).filter (·.1 ≠ p.val)).flatMap F ∧
      s.1.val.length ≤ k ∧ s.2.val.length ≤ 32 * k)
    (fun s : alloc.vec.Vec U32 × Str => nats s.1.val = (g.filter (·.1 ≠ p.val)).map (·.1) ∧ bytes s.2.val = (g.filter (·.1 ≠ p.val)).flatMap F ∧
      s.1.val.length ≤ 128 ∧ s.2.val.length ≤ 32 * 128) _ _ _ (by simp) ⟨rfl, rfl, by simp, by simp⟩ ?_ ?_) ?_
  · rintro k it it' ⟨s, t⟩ hk' e ⟨h1, h2, h3, h4⟩
    have hk' : k.val < kept.val.length := by simpa using hk'
    obtain ⟨lt, mem, tk⟩ := hp.get hk'
    obtain ⟨m, len⟩ := hg _ mem
    dsimp only at h1 h2 h3 h4
    rw [bytes_length] at len
    simp only [Coordinator.put_tags_loop.body, e, bind_tc_ok]
    refine spec_bind (slice_get _ k hk') ?_
    rintro _ rfl
    refine spec_bind (slice_get a _ lt) ?_
    rintro ⟨x, b⟩ q
    rw [← q] at tk len m
    dsimp only at m len tk
    rw [tk, List.filter_append]
    change (if (x != p) = true then _ else _) ⦃ _ ⦄
    split <;> rename_i w
    swap
    · have w : x.val = p.val := by simpa using w
      rw [List.filter_cons_of_neg (by simp [w]), List.filter_nil, List.append_nil]
      exact (spec_ok _).2 ⟨_, rfl, h1, h2, Nat.le_succ_of_le h3, by dsimp only; omega⟩
    have w : x.val ≠ p.val := by simpa [UScalar.eq_equiv] using w
    rw [List.filter_cons_of_pos (by simpa using w), List.filter_nil]
    refine spec_bind (Pₘ := fun n : Usize => n.val = if x.val < p.val then 1 else 0) ?_ fun n en => ?_
    · split <;> rename_i z <;> refine (spec_ok _).2 ?_
      · rw [if_pos (by scalar_tac)]; rfl
      · rw [if_neg (by scalar_tac)]; rfl
    have ip := List.idxOf_lt_length_of_mem hm
    have ix := List.idxOf_lt_length_of_mem m
    have b1 : n.val ≤ d.members.idxOf p.val ∧ d.members.idxOf p.val - n.val + 1 ≤ d.members.length - 1 := by
      rw [en]; split <;> rename_i z
      · have := idxOf_lt hf.members.1 m hm z; omega
      · have := idxOf_lt hf.members.1 hm m (by omega); omega
    refine spec_bind (vec_push _ _ (by omega)) fun s' es => spec_bind (slice_get _ k hk') ?_
    rintro _ rfl
    refine spec_bind (slice_get a _ lt) ?_
    rintro ⟨x', b'⟩ q'
    obtain rfl : b' = b := congrArg Prod.snd (q'.trans q.symm)
    refine spec_bind (place_member hi hf p) fun i ei => ?_
    have := b'.property
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    refine spec_bind (seed_at_spec _ i5 (by rw [deref_val]; omega)) fun z hz => ?_
    simp only [lift, bind_tc_ok]
    refine spec_bind (Rust.extend_spec _ _ (by simp; omega)) fun t' et => (spec_ok _).2 ⟨_, rfl, ?_, ?_, by simp [es]; omega, by simp [et]; omega⟩
    · dsimp only; rw [es, nats_append, h1]; simp [nats]
    · dsimp only; rw [et, bytes_append, h2, to_slice_val, hz, deref_val, e5, e4, e3, ei, en, ← hF]; simp
  · rintro it it' ⟨s, t⟩ e ⟨h1, h2, h3, h4⟩
    simp only [Coordinator.put_tags_loop.body, e, bind_tc_ok]
    rw [List.take_of_length_le (by simp [kl])] at h1 h2
    have : (Slice.len kept).val ≤ 128 := by simp; omega
    exact (spec_ok _).2 ⟨_, rfl, h1, h2, h3.trans this, h4.trans (by omega)⟩
  rintro ⟨s, t⟩ ⟨h1, h2, h3, h4⟩
  dsimp only at h1 h2 h3 h4 ⊢
  refine spec_bind (put_parties_spec _ _ (by rw [deref_val]; omega)) fun o eo => ?_
  have lo : o.val.length = out.val.length + (s.val.length + 1) := by
    rw [← bytes_length, eo]; simp [Party.putParties]
  refine spec_mono (Rust.extend_spec _ _ (by rw [deref_val]; omega)) fun r er => ?_
  rw [er, bytes_append, eo, deref_val, deref_val, h1, h2, List.append_assoc]
end Refine.Gyre
