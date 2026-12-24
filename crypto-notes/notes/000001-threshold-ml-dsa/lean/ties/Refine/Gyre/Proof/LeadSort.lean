import Refine.Gyre.Proof.LeadFile
/-! # coordinator.rs: the replies of a round are arranged and sorted -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common gyre Rust Classical
open _root_.Gyre
open gyre.coordinator (Coordinator Stage)
variable [ofRecord : OfRecord] [Ext] {O : Party.Oracles} {c : Coordinator} {d : Party.Lead}

/-- The first reply of party `i`. -/
def firstOf (i : ℕ) (l : List (ℕ × Option Bytes)) : Option Bytes := (l.filter (·.1 = i)).findSome? (·.2)
theorem firstOf_snoc (i : ℕ) (l) (x : ℕ × Option Bytes) : firstOf i (l ++ [x]) = (firstOf i l).or (if x.1 = i then x.2 else none) := by
  unfold firstOf
  rw [List.filter_append, List.findSome?_append]
  by_cases h : x.1 = i <;> simp [h]
theorem filter_set {α : Type} (P : α → Bool) (l : List α) {j : ℕ} (hj : j < l.length) {y : α} (h1 : P l[j] = false) (h2 : P y = false) :
    (l.set j y).filter P = l.filter P := by
  conv_rhs => rw [← List.take_append_drop j l, List.drop_eq_getElem_cons hj]
  rw [List.set_eq_take_append_cons_drop, if_pos hj, List.filter_append, List.filter_append, List.filter_cons_of_neg (by simp [h2]),
    List.filter_cons_of_neg (by simp [h1])]
theorem heard_get (l : List (U32 × Option Str)) {j : ℕ} (hj : j < l.length) :
    (heard l)[j]'(by simpa [heard] using hj) = (l[j].1.val, l[j].2.map (bytes ·.val)) := by simp [heard]
theorem take_option {T : Type} (o : Option T) : core.mem.take (core.option.Option.Insts.CoreDefaultDefault T) o ⦃ a b => a = o ∧ b = none ⦄ :=
  spec_mono (core.mem.take_spec _ o none rfl) fun _ h => by cases h; exact ⟨rfl, rfl⟩
theorem take_vec {T : Type} (o : alloc.vec.Vec T) : core.mem.take (alloc.vec.Vec.Insts.CoreDefaultDefault T) o ⦃ a b => a = o ∧ b.val = [] ⦄ :=
  spec_mono (core.mem.take_spec _ o (alloc.vec.Vec.new T) rfl) fun _ h => by cases h; exact ⟨rfl, rfl⟩
theorem find_reply (r : alloc.vec.Vec (U32 × Option Str)) (v : alloc.vec.Vec U32) (k : Usize) (hk : k.val < v.val.length) :
    Coordinator.arrange_loop0_loop0 ⟨0#usize, alloc.vec.Vec.len r⟩ r v k none ⦃ r' o =>
      o.map (bytes ·.val) = firstOf v.val[k.val].val (heard r.val) ∧
      ∀ i ≠ v.val[k.val].val, firstOf i (heard r'.val) = firstOf i (heard r.val) ⦄ := by
  unfold Coordinator.arrange_loop0_loop0
  refine index_loop _ (fun j (s : alloc.vec.Vec (U32 × Option Str) × Option Str) => s.1.val.length = r.val.length ∧
    (∀ n, j ≤ n → s.1.val[n]? = r.val[n]?) ∧ s.2.map (bytes ·.val) = firstOf v.val[k.val].val ((heard r.val).take j) ∧
    ∀ i ≠ v.val[k.val].val, firstOf i (heard s.1.val) = firstOf i (heard r.val)) _ _ _ _ (by simp) ⟨rfl, fun _ _ => rfl, rfl, fun _ _ => rfl⟩ ?_ ?_
  · rintro j it it' ⟨w, o⟩ hj e ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4
    have hj : j.val < r.val.length := by simpa using hj
    have hw : j.val < w.val.length := by omega
    have ej : w.val[j.val] = r.val[j.val] := by simpa [hj, hw] using h2 j.val le_rfl
    rw [take_succ_getElem _ (by simpa [heard] using hj), heard_get _ hj, firstOf_snoc, ← h3]
    simp only [Coordinator.arrange_loop0_loop0.body, e, bind_tc_ok]
    refine spec_bind (vec_get _ j hw) ?_
    rintro ⟨p, x⟩ ex
    rw [ej] at ex
    rw [← ex]
    refine spec_bind (vec_get _ k hk) ?_
    rintro _ rfl
    have keep : ∀ n, j.val + 1 ≤ n → w.val[n]? = r.val[n]? := fun n hn => h2 n (by omega)
    refine when_both (fun q => when_both (fun n => spec_bind (vec_set _ j hw) ?_) fun n => (spec_ok _).2 ⟨_, rfl, h1, keep, ?_, h4⟩)
      fun q => (spec_ok _).2 ⟨_, rfl, h1, keep, ?_, h4⟩
    · rintro ⟨⟨p', x'⟩, back⟩ ⟨e1, hb⟩
      rw [ej, ← ex] at e1
      cases e1
      refine spec_bind (take_option x) ?_
      rintro ⟨x, _⟩ ⟨rfl, rfl⟩
      refine (spec_ok _).2 ⟨_, rfl, by rw [hb, List.length_set, h1], fun n hn => ?_, ?_, fun i hi => ?_⟩
      · rw [hb, List.getElem?_set_ne (by omega)]; exact keep n hn
      · obtain rfl : o = none := by cases o <;> simp_all
        simp [q]
      · rw [← h4 i hi, hb, firstOf, firstOf, heard, List.map_set]
        congr 1
        exact filter_set _ _ (by simpa using hw) (by simp [ej, ← ex, q, hi.symm]) (by simp [q, hi.symm])
    · cases o
      · exact absurd rfl n
      · rfl
    · rw [if_neg (fun h => q (UScalar.eq_of_val_eq h)), Option.or_none]
  · rintro it it' ⟨w, o⟩ e ⟨-, -, h3, h4⟩
    simp only [Coordinator.arrange_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [heard])] at h3, h4⟩
theorem arrange_spec (hi : Mirrors c d) (hf : Firm O d) (r : alloc.vec.Vec (U32 × Option Str)) :
    Coordinator.arrange c r ⦃ o => heard o.val = arranged d (heard r.val) ⦄ := by
  unfold Coordinator.arrange Coordinator.arrange_loop0 arranged
  refine spec_bind (served_spec hi hf) fun v hv => ?_
  have nd := hv ▸ hf.served.nodup
  rw [← hv]
  refine index_loop _ (fun k (s : alloc.vec.Vec (U32 × Option Str) × alloc.vec.Vec (U32 × Option Str)) =>
    heard s.2.val = ((nats v.val).take k).map (fun i => (i, (firstOf i (heard r.val)).filter (· ≠ []))) ∧
    ∀ i ∈ (nats v.val).drop k, firstOf i (heard s.1.val) = firstOf i (heard r.val)) _ _ _ _ (by simp) ⟨rfl, fun _ _ => rfl⟩ ?_ ?_
  · rintro k it it' ⟨w, o⟩ hk e ⟨h1, h2⟩
    have hk : k.val < v.val.length := by simpa using hk
    have hn : k.val < (nats v.val).length := by simpa using hk
    have en : (nats v.val)[k.val] = v.val[k.val].val := by simp [nats]
    rw [List.drop_eq_getElem_cons hn, en] at h2
    have nd' := nd.sublist (List.drop_sublist k.val _)
    rw [List.drop_eq_getElem_cons hn, en, List.nodup_cons] at nd'
    simp only [Coordinator.arrange_loop0.body, e, bind_tc_ok]
    refine spec_bind (find_reply w v k hk) ?_
    rintro ⟨w', x⟩ ⟨a1, a2⟩
    refine spec_bind (Pₘ := fun b : Bool => (if b then none else x).map (bytes ·.val) = (x.map (bytes ·.val)).filter (· ≠ [])) (by
      cases x with
      | none => exact (spec_ok _).2 rfl
      | some y => exact spec_mono (alloc.vec.Vec.is_empty_spec _ y) fun b e => by
                    cases q : y.val <;> simp [e, q, Option.filter_some]) fun b eb => spec_bind (vec_get _ k hk) ?_
    rintro _ rfl
    have lo : o.val.length < Usize.max := by
      have := congrArg List.length h1
      simp [heard] at this
      have := v.property; omega
    have go (z) (ez : z = if b then none else x) : (do let o' ← alloc.vec.Vec.push o (v.val[k.val], z); ok (cont (it', w', o')) :
        Result (ControlFlow _ (alloc.vec.Vec (U32 × Option Str)))) ⦃ y => ∃ s', y = cont (it', s') ∧
          heard s'.2.val = ((nats v.val).take (k.val + 1)).map (fun i => (i, (firstOf i (heard r.val)).filter (· ≠ []))) ∧
          ∀ i ∈ (nats v.val).drop (k.val + 1), firstOf i (heard s'.1.val) = firstOf i (heard r.val) ⦄ := by
      refine spec_bind (vec_push _ _ lo) fun o' eo => (spec_ok _).2 ⟨_, rfl, ?_, fun i hi => ?_⟩
      · rw [take_succ_getElem _ hn, en, List.map_append, ← h1, List.map_singleton, ← h2 _ (List.mem_cons_self ..), ← a1, ← eb, eo, ez]
        simp [heard]
      · exact (a2 i fun q => nd'.1 (q ▸ hi)).trans (h2 i (List.mem_cons_of_mem _ hi))
    exact when_both (fun q => go _ (if_pos q).symm) fun q => go _ (if_neg q).symm
  · rintro it it' ⟨w, o⟩ e ⟨h, -⟩
    simp only [Coordinator.arrange_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at h⟩
theorem nats_set {ty} (l : List (UScalar ty)) (i : ℕ) (x) : nats (l.set i x) = (nats l).set i x.val := List.map_set
theorem read_nat {v : alloc.vec.Vec Usize} {l : List ℕ} (h : nats v.val = l) (i : Usize) (hi : i.val < l.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) v i ⦃ x => x.val = l.getD i.val 0 ⦄ := by
  subst h
  exact spec_mono (vec_get v i (by simpa using hi)) fun x e => by rw [e, nats_at _ (by simpa using hi)]
theorem back_spec (hW : Words64) (hi : Mirrors c d) (hf : Firm O d) (p : U32) (hp : p.val ∈ d.batch.listed) (i : Usize) (ei : i.val = d.place p.val)
    (b : Slice U8) : Coordinator.back c i b ⦃ c' => Mirrors c' (d.back p.val (bytes b.val)) ∧ Keeps c c' ⦄ := by
  unfold Coordinator.back Party.Lead.back
  have pl := ei ▸ hf.place hp
  refine when_both (fun l5 => ?_) fun l5 => (spec_ok _).2 ⟨by rwa [if_neg (fun h => l5 (by have := h.1; rw [bytes_length] at this; scalar_tac))], .refl c⟩
  have l5 : b.val.length = 5 := by scalar_tac
  obtain ⟨a0, a1, a2, a3, a4, eb⟩ : ∃ a0 a1 a2 a3 a4, b.val = [a0, a1, a2, a3, a4] := by
    generalize b.val = l at l5
    obtain _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | _⟩⟩⟩⟩⟩ := l <;> simp at l5
    exact ⟨_, _, _, _, _, rfl⟩
  have rd (k : Usize) (x : U8) (h : [a0, a1, a2, a3, a4][k.val]? = some x) : Slice.index_usize b k ⦃ y => y = x ⦄ := by
    rw [← eb] at h
    obtain ⟨h, e⟩ := List.getElem?_eq_some_iff.1 h
    exact spec_mono (slice_get b k h) fun _ q => q.trans e
  have main (h : (bytes b.val).head? = some 9 ∨ (bytes b.val).head? = some 13) : (do
      let i3 ← Slice.index_usize b 1#usize
      let i4 ← Slice.index_usize b 2#usize
      let i5 ← Slice.index_usize b 3#usize
      let i6 ← Slice.index_usize b 4#usize
      let i7 ← lift (core.num.U32.from_le_bytes (Array.make 4#usize [ i3, i4, i5, i6 ]))
      let seen ← lift (UScalar.cast .Usize i7)
      let i8 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) c.seen i
      if seen < i8 then do
        let i9 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) c.shape.listed i
        Coordinator.name c i9
      else do
        let i9 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Usize) c.sent i
        if seen > i9 then do
          let i10 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) c.shape.listed i
          Coordinator.name c i10
        else do
          let (_, index_mut_back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Usize) c.seen i
          let (_, index_mut_back1) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Bool) c.away i
          ok { c with seen := index_mut_back seen, away := index_mut_back1 false }) ⦃ c' => Mirrors c' (d.back p.val (bytes b.val)) ∧ Keeps c c' ⦄ := by
    refine spec_bind (rd _ a1 rfl) fun _ e1 => spec_bind (rd _ a2 rfl) fun _ e2 => spec_bind (rd _ a3 rfl) fun _ e3 => spec_bind (rd _ a4 rfl) fun _ e4 => ?_
    subst e1 e2 e3 e4
    simp only [lift, bind_tc_ok]
    generalize en : UScalar.cast .Usize (core.num.U32.from_le_bytes _) = n
    have en : n.val = Party.number (bytes b.val).tail := by
      rw [← en, cast_usize_u32, u32_from_le, eb]; simp [Rust.number, Party.number, Array.make, Nat.ofDigits_cons]
    have named : (do let i9 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) c.shape.listed i; Coordinator.name c i9) ⦃ c' =>
        Mirrors c' (d.name [p.val]) ∧ Keeps c c' ⦄ := by
      have hl : i.val < c.shape.listed.val.length := hi.batch.length ▸ pl
      refine spec_bind (vec_get _ i hl) fun x ex => ?_
      obtain rfl : x = p := UScalar.eq_of_val_eq (by
        rw [ex, ← nats_at _ hl, hi.batch.listed, List.getD_eq_getElem _ _ pl]; simp only [ei]; exact List.getElem_idxOf _)
      exact name_spec hi hf x hp
    unfold Party.Lead.back
    rw [if_pos ⟨by simp [l5], h⟩, ← en, ← ei]
    refine spec_bind (read_nat hi.seen i (hf.seen ▸ pl)) fun s es => when_both (fun q => ?_) fun q =>
      spec_bind (read_nat hi.sent i (hf.sent ▸ pl)) fun t et => when_both (fun q' => ?_) fun q' => ?_
    · rw [if_pos (.inl (by scalar_tac))]; exact named
    · rw [if_pos (.inr (by scalar_tac))]; exact named
    rw [if_neg (by rintro (h | h) <;> scalar_tac)]
    refine spec_bind (vec_set _ i (by rw [← nats_length, hi.seen, hf.seen]; exact pl)) ?_
    rintro ⟨_, b1⟩ ⟨-, h1⟩
    refine spec_bind (vec_set _ i (by rw [hi.away, hf.away]; exact pl)) ?_
    rintro ⟨_, b2⟩ ⟨-, h2⟩
    exact (spec_ok _).2 ⟨{ hi with seen := by show nats (b1 n).val = _; rw [h1, nats_set, hi.seen]
                                   away := by show (b2 false).val = _; rw [h2, hi.away] }, rfl, rfl⟩
  have hd : (bytes b.val).head? = some (byte a0) := by rw [eb]; rfl
  have s9 : byte message.SEEN = 9 := by unfold message.SEEN; rfl
  have s13 : byte message.LACK = 13 := by unfold message.LACK; rfl
  refine spec_bind (rd _ a0 rfl) fun _ e => e ▸ when_both (fun q => main (.inl (by rw [hd, q, s9]))) fun q =>
    spec_bind (rd _ a0 rfl) fun _ e => e ▸ when_both (fun q => main (.inr (by rw [hd, q, s13]))) fun q' => (spec_ok _).2 ⟨?_, .refl c⟩
  rwa [if_neg (by rw [hd, ← s9, ← s13]; simp [byte_injective.eq_iff, q, q'])]
theorem may_lack_spec (hi : Mirrors c d) (hf : Firm O d) (k : Usize) : Coordinator.may_lack c k ⦃ r =>
    r = true ↔ ∃ e ∈ d.log[k.val]?, e.common.head? ∈ [some 5, some 6, some 9, some 7, some 10] ⦄ := by
  unfold Coordinator.may_lack
  have := hi.length
  refine when_both (fun q => (spec_ok _).2 (by rw [List.getElem?_eq_none (by scalar_tac)]; simp)) fun q => ?_
  have hk : k.val < c.log.val.length := by scalar_tac
  refine spec_bind (vec_get _ k hk) fun x ex => ?_
  have he : d.log[k.val]? = some (entry x) := by rw [← hi.log, List.getElem?_map, List.getElem?_eq_getElem hk, ex]; rfl
  refine spec_bind (first_byte _ (hf.log _ (List.mem_of_getElem? he)).1) fun a ha => ?_
  have : (∃ e ∈ d.log[k.val]?, e.common.head? ∈ [some 5, some 6, some 9, some 7, some 10]) ↔ a = message.ECHOED ∨ a = message.OPENED ∨
      a = message.VOTED ∨ a = message.SIGN ∨ a = message.SIGN_APPROVED := by
    unfold message.ECHOED message.OPENED message.VOTED message.SIGN message.SIGN_APPROVED
    simp [he, entry, ha, Fin.ext_iff, UScalar.eq_equiv]
  rw [this]
  split_ifs <;> simp [*]
theorem replied_spec (hA : Answers O) (hi : Mirrors c d) (hf : Firm O d) (b : Str) {p : ℕ} (hp : p ∈ d.batch.listed) (i last next : Usize)
    (ei : i.val = d.place p) (el : last.val = d.log.length - 1) (en : next.val = d.log.length - 1 + 1) (back : Usize → alloc.vec.Vec Usize)
    (hb : ∀ y, (back y).val = c.seen.val.set i.val y) : (if last > 0#usize then do
        let a ← hash.digest message.OF_REPLY b.deref
        let (e, index_mut_back2) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice coordinator.Entry) c.log last
        let (_, index_mut_back3) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Option (Array U8 64#usize))) e.replies i
        ok (index_mut_back2 { e with replies := index_mut_back3 (some a) }, back next)
      else ok (c.log, back next)) ⦃ v1 v2 => Mirrors { c with log := v1, seen := v2 } { d with
        seen := d.seen.set (d.place p) (d.log.length - 1 + 1)
        log := if d.log.length - 1 = 0 then d.log else d.log.modify (d.log.length - 1) fun e =>
          { e with replies := e.replies.set (d.place p) (some (O.digest 24 (bytes b.val))) } } ⦄ := by
  have s : nats (back next).val = d.seen.set (d.place p) (d.log.length - 1 + 1) := by rw [hb, nats_set, hi.seen, ei, en]
  refine when_both (fun q => spec_bind (digest_spec hA _ _) fun a ea => ?_) fun q =>
    (spec_ok _).2 { hi with seen := s, log := by rw [if_pos (by scalar_tac)]; exact hi.log }
  have l1 : last.val < c.log.val.length := by have := hi.length; have := hf.some_log; omega
  refine spec_bind (vec_set _ _ l1) ?_
  rintro ⟨y, b1⟩ ⟨ey, h1⟩
  have he : d.log[last.val]? = some (entry y) := by rw [← hi.log, List.getElem?_map, ey, List.getElem?_eq_getElem l1]; rfl
  have rl : y.replies.val.length = d.batch.listed.length := by simpa [entry] using (hf.log _ (List.mem_of_getElem? he)).2.2
  refine spec_bind (vec_set _ i (by rw [rl, ei]; exact hf.place hp)) ?_
  rintro ⟨_, b2⟩ ⟨-, h2⟩
  refine (spec_ok _).2 { hi with seen := s, log := ?_ }
  show (b1 _).val.map entry = _
  rw [if_neg (by scalar_tac), h1, List.map_set, hi.log, ← el, List.modify_eq_set_getElem?, he]
  simp [entry, h2, List.map_set, ei, ea]
theorem sort_spec (hW : Words64) (hA : Answers O) (hi : Mirrors c d) (hf : Firm O d) (r : alloc.vec.Vec (U32 × Option Str))
    (hr : Among ((heard r.val).map (·.1)) d.members) : Coordinator.sort c r ⦃ a c' =>
      said a.val = (d.sort O (heard r.val)).1 ∧ Mirrors c' (d.sort O (heard r.val)).2 ∧ Keeps c c' ⦄ := by
  unfold Coordinator.sort Coordinator.sort_loop
  have := hf.some_log; have ll := hi.length
  refine spec_bind (Usize.sub_spec (by simp; omega)) fun last ⟨el, _⟩ => ?_
  replace el : last.val = d.log.length - 1 := by simpa [ll] using el
  have en : (alloc.vec.Vec.len c.log).val = d.log.length - 1 + 1 := by simp [ll]; omega
  generalize alloc.vec.Vec.len c.log = next at en
  refine index_loop _ (fun k (s : Coordinator × alloc.vec.Vec (U32 × Option Str) × alloc.vec.Vec (U32 × Str)) =>
    s.2.1.val.length = r.val.length ∧ (∀ n, k ≤ n → s.2.1.val[n]? = r.val[n]?) ∧ said s.2.2.val = (d.sort O ((heard r.val).take k)).1 ∧
    Mirrors s.1 (d.sort O ((heard r.val).take k)).2 ∧ Keeps c s.1) _ _ _ _ (by simp)
    ⟨rfl, fun _ _ => rfl, rfl, { hi with lacking := rfl }, rfl, rfl⟩ ?_ ?_
  swap
  · rintro it it' ⟨x, w, a⟩ e ⟨-, -, h⟩
    simp only [Coordinator.sort_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [heard])] at h⟩
  rintro k it it' ⟨x, w, a⟩ hk e ⟨h1, h2, h3, m, kp⟩
  dsimp only at h1 h2 h3 m kp
  have hk : k.val < r.val.length := by simpa using hk
  have hw : k.val < w.val.length := by omega
  have ek : w.val[k.val] = r.val[k.val] := by simpa [hk, hw] using h2 k.val le_rfl
  have sb := sorted_by (O := O) d ((heard r.val).take k.val)
  have sub := hr.sub ((List.take_sublist k.val _).map _)
  have f := hf.noted sb.noted (sub.sub sb.lacking)
  have la : a.val.length ≤ 128 := by
    have := (sub.sub sb.answers).length_le; have := hf.small; have := congrArg List.length h3; simp [said] at *; omega
  have lx : x.lacking.val.length ≤ 128 := by have := f.lacking.length_le; have := f.small; rw [← nats_length, m.lacking]; omega
  have pm : r.val[k.val].1.val ∈ (d.sort O ((heard r.val).take k.val)).2.batch.listed := by
    rw [sb.noted.rest]
    exact hf.members.2 _ (hr.2 _ (List.mem_map.2 ⟨_, List.getElem_mem (by simpa [heard] using hk), congrArg Prod.fst (heard_get _ hk)⟩))
  rw [← sb.noted.length] at el en
  rw [take_succ_getElem _ (by simpa [heard] using hk), heard_get _ hk, sort_eq, List.foldl_append, ← sort_eq, List.foldl_cons, List.foldl_nil]
  generalize d.sort O _ = s at h3 m f pm el en
  obtain ⟨_, y⟩ := s
  subst h3
  dsimp only at m f pm el en
  have big := usize_big
  simp only [Coordinator.sort_loop.body, e, bind_tc_ok]
  refine spec_bind (vec_get _ k hw) ?_
  rintro ⟨p, o⟩ ep
  rw [ek] at ep
  rw [← ep] at pm ⊢
  refine spec_bind (place_listed m.batch f p) fun i ei => spec_bind (vec_set _ k hw) ?_
  rintro ⟨⟨p', o'⟩, back⟩ ⟨e1, hb⟩
  rw [ek, ← ep] at e1
  cases e1
  refine spec_bind (take_option o) ?_
  rintro ⟨o, _⟩ ⟨rfl, rfl⟩
  have pl := ei ▸ f.place pm
  refine spec_bind (Pₘ := fun b : Str => bytes b.val = (o.map (bytes ·.val)).getD []) (by cases o <;> exact (spec_ok _).2 rfl) fun b eb => ?_
  have away (x : Coordinator) (h : x.away.val = y.away) : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Bool) x.away i ⦃ b =>
      b = y.away.getD (y.place p.val) false ⦄ := spec_mono (vec_getD _ i false (by rw [h, f.away]; exact pl)) fun _ e => by rw [e, h, ei]
  refine spec_bind (away x m.away) ?_
  rintro _ rfl
  unfold sortStep
  dsimp only
  rw [← eb]
  generalize hy : (if y.away.getD (y.place p.val) false = true then y else { y with sent := y.sent.set (y.place p.val) (y.log.length - 1 + 1) }) = z
  refine spec_bind (Pₘ := fun s : alloc.vec.Vec Usize × alloc.vec.Vec (U32 × Option Str) => s.2 = back (p, none) ∧
    Mirrors { x with sent := s.1 } z) ?_ ?_
  · subst hy
    split
    · exact (spec_ok _).2 ⟨rfl, m⟩
    · refine spec_bind (vec_set _ i (by rw [← nats_length, m.sent, f.sent]; exact pl)) ?_
      rintro ⟨_, b1⟩ ⟨-, h⟩
      exact (spec_ok _).2 ⟨rfl, { m with sent := by show nats (b1 next).val = _; rw [h, nats_set, m.sent, ei, en] }⟩
  rintro ⟨v, _⟩ ⟨rfl, mz⟩
  obtain ⟨t, rfl, lt⟩ : ∃ t, z = { y with sent := t } ∧ t.length = y.sent.length := by
    subst hy; split
    exacts [⟨_, rfl, rfl⟩, ⟨_, rfl, List.length_set⟩]
  have fz : Firm O { y with sent := t } := { f with sent := lt.trans f.sent }
  have w1 : (back (p, none)).val.length = r.val.length := by rw [hb, List.length_set, h1]
  have w2 (n) (hn : k.val + 1 ≤ n) : (back (p, none)).val[n]? = r.val[n]? := by rw [hb, List.getElem?_set_ne (by omega)]; exact h2 n (by omega)
  refine spec_bind (alloc.vec.Vec.is_empty_spec _ b) fun b1 e1 => when_both (fun q => ?_) fun q => ?_
  · rw [if_pos (by simpa [e1, ← List.length_eq_zero_iff] using q)]
    refine spec_bind (vec_set _ i (by rw [m.away, f.away]; exact pl)) ?_
    rintro ⟨_, b2⟩ ⟨-, h2⟩
    refine less_one p (f.entry pm).1 fun j ej => spec_bind (vec_set _ j (by rw [m.silent, ej]; exact (f.lied pm).2)) ?_
    rintro ⟨_, b3⟩ ⟨-, h3⟩
    exact (spec_ok _).2 ⟨_, rfl, w1, w2, rfl, { mz.hushed (h3 true |>.trans (by rw [m.silent, ej])) with
      away := by show (b2 true).val = _; rw [h2, m.away, ei] }, kp⟩
  have ne : bytes b.val ≠ [] := by simpa [e1, ← List.length_eq_zero_iff] using q
  rw [if_neg ne]
  have ek : y.task.kind = kind x.task.kind := m.task.kind
  refine when_ended b x.task.kind (fun q => ?_) fun q => ?_
  · rw [if_pos (show Party.Lead.Ended _ _ from ⟨q.1, ek ▸ q.2⟩)]
    refine spec_bind (vec_set _ i (by rw [m.behind, f.behind]; exact pl)) ?_
    rintro ⟨_, b2⟩ ⟨-, h2⟩
    refine less_one p (f.entry pm).1 fun j ej => spec_bind (vec_set _ j (by rw [m.gone, ej]; exact f.gone pm)) ?_
    rintro ⟨_, b3⟩ ⟨-, h3⟩
    exact (spec_ok _).2 ⟨_, rfl, w1, w2, rfl, { mz.left (h3 true |>.trans (by rw [m.gone, ej])) with
      behind := by show (b2 true).val = _; rw [h2, m.behind, ei] }, kp⟩
  rw [if_neg (show ¬ Party.Lead.Ended { y with sent := t } (bytes b.val) from fun h => q ⟨h.1, ek ▸ h.2⟩)]
  have bk := back_spec hW mz fz p pm i ei b.deref
  rw [deref_val] at bk
  refine spec_bind (away x m.away) ?_
  rintro _ rfl
  refine when_both (fun q => ?_) fun q => ?_
  · rw [if_pos q]
    exact spec_bind bk fun c' h => (spec_ok _).2 ⟨_, rfl, w1, w2, rfl, h.1, kp.trans h.2⟩
  rw [if_neg q]
  have s13 : byte message.LACK = 13 := by unfold message.LACK; rfl
  refine when_both (fun l5 => spec_bind (first_byte b ne) fun a0 hd => when_both (fun q => ?_) fun q => ?_) fun l5 => ?_
  rotate_left
  iterate 2
    rw [if_neg (by first | (rw [hd, ← s13]; simp [byte_injective.eq_iff, q]; done) | exact fun h => l5 (by
      have := h.1; rw [bytes_length] at this; scalar_tac))]
    refine spec_bind (vec_set x.seen i (by rw [← nats_length, m.seen, f.seen]; exact pl)) ?_
    rintro ⟨_, b1⟩ ⟨-, h⟩
    refine spec_bind (replied_spec hA mz fz b pm i last next ei el en b1 h) ?_
    rintro ⟨v1, v2⟩ h
    exact spec_bind (vec_push a (p, b) (by omega)) fun a' ea => (spec_ok _).2 ⟨_, rfl, w1, w2, by rw [ea]; simp [said], h, kp⟩
  rw [if_pos ⟨by rw [bytes_length]; scalar_tac, by rw [hd, q, s13]⟩]
  refine spec_bind bk fun c' ⟨mb, kb⟩ => ?_
  have nb := noted_back { y with sent := t } p.val (bytes b.val)
  have lb := back_lacking { y with sent := t } p.val (bytes b.val)
  generalize Party.Lead.back _ _ _ = u at mb nb lb
  have fu := fz.noted nb (lb ▸ fz.lacking)
  have bu : u.batch = y.batch := by rw [nb.rest]
  have rd := read_nat mb.seen i (by rw [fu.seen, bu]; exact pl)
  rw [ei] at rd
  refine spec_bind rd fun s es => spec_bind (may_lack_spec mb fu s) fun b3 e3 => when_both (fun q => ?_) fun q => ?_
  swap
  · rw [if_pos (es ▸ mt e3.2 q)]
    exact spec_bind (name_spec mb fu p (bu ▸ pm)) fun c'' h => (spec_ok _).2 ⟨_, rfl, w1, w2, rfl, h.1, (kp.trans kb).trans h.2⟩
  rw [if_neg (not_not.2 (es ▸ e3.1 q))]
  refine spec_bind rd fun s es => when_both (fun q => ?_) fun q => ?_
  · rw [if_pos (by rw [← es, q, el])]
    refine spec_bind (vec_push _ _ (by have := fu.lacking.length_le; have := fu.small; rw [← nats_length, mb.lacking]; omega)) fun v1 e1 =>
      (spec_ok _).2 ⟨_, rfl, w1, w2, rfl, { mb with lacking := ?_ }, kp.trans kb⟩
    show nats v1.val = _
    rw [e1, nats_append, mb.lacking]; rfl
  · rw [if_neg (fun h => q (UScalar.eq_of_val_eq (by rw [es, h, el])))]
    refine spec_bind (vec_set _ i (by rw [mb.behind, fu.behind, bu]; exact pl)) ?_
    rintro ⟨_, b4⟩ ⟨-, h⟩
    exact (spec_ok _).2 ⟨_, rfl, w1, w2, rfl, { mb with behind := by show (b4 true).val = _; rw [h, mb.behind, ei] }, kp.trans kb⟩
end Refine.Gyre
