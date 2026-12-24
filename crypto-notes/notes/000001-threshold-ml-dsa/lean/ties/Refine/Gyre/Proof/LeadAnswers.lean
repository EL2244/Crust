import Refine.Gyre.Proof.LeadGather
/-! # coordinator.rs: the loops on answers to objections -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common gyre Rust Classical
open _root_.Gyre
open gyre.coordinator (Coordinator Stage)
variable [ofRecord : OfRecord] [Ext] {O : Party.Oracles} {c : Coordinator} {d : Party.Lead}

def against (L : List (ℕ × ℕ)) (i : ℕ) : List (ℕ × ℕ) := L.filter (·.2 = i)
def sealedBy (L : List (ℕ × ℕ)) (a : Party.Answers) (y : ℕ × ℕ) : Option Bytes :=
  (a.find? fun x => x.1 = y.2 ∧ x.2.head? = some 12 ∧ x.2.length = 1 + (against L y.2).length * Party.sealBytes).map
    fun x => Party.cut x.2 (1 + (against L y.2).idxOf y * Party.sealBytes) Party.sealBytes
def missing (L : List (ℕ × ℕ)) (a : Party.Answers) (c : Party.Lead) (y : ℕ × ℕ) : Party.Lead :=
  if (sealedBy L a y).isSome then c else c.missed a y.2
theorem fold_missing (L a) (l : List (ℕ × ℕ)) : ∀ {d : Party.Lead}, Open O d →
    Open O (l.foldl (missing L a) d) ∧ l.foldl (missing L a) d = { d with book := (l.foldl (missing L a) d).book } := by
  induction l with
  | nil => exact fun h => ⟨h, rfl⟩
  | cons y l ih =>
    intro d h
    have : Open O (missing L a d y) ∧ missing L a d y = { d with book := (missing L a d y).book } := by
      unfold missing; split
      · exact ⟨h, rfl⟩
      · exact ⟨h.missed _ _, by unfold Party.Lead.missed; split_ifs <;> rfl⟩
    obtain ⟨h1, h2⟩ := ih this.1
    exact ⟨h1, by rw [List.foldl_cons, h2, this.2]⟩
theorem Firm.codes (hf : Firm O d) : d.objections.Nodup ∧ d.objections.length ≤ 65536 ∧ ∀ y ∈ d.objections, y.1 ≤ 128 ∧ y.2 ≤ 128 := by
  have b (y) (hy : y ∈ d.objections) : y.1 ≤ 128 ∧ y.2 ≤ 128 :=
    ⟨(hf.entry (hf.members.2 _ (hf.objections.2 y hy).1)).2.2, (hf.entry (hf.members.2 _ (hf.objections.2 y hy).2)).2.2⟩
  have n : (d.objections.map codeOf).Nodup := hf.objections.1.imp Nat.ne_of_lt
  refine ⟨n.of_map _, ?_, b⟩
  have := n.length_le_of_subset (l₂ := List.range 65536) fun x hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    have := b y hy; rw [List.mem_range, codeOf]; omega
  rwa [List.length_map, List.length_range] at this
theorem code_at {v : List U32} {L : List (ℕ × ℕ)} (h : nats v = L.map codeOf) {k : ℕ} (hk : k < v.length) (hk' : k < L.length) :
    v[k].val = 256 * L[k].1 + L[k].2 := by
  have := congrArg (·[k]?) h
  simpa [nats, hk, hk', codeOf] using this
theorem against_push {L : List (ℕ × ℕ)} {j : ℕ} (hj : j < L.length) (i : ℕ) :
    (against (L.take (j + 1)) i).length = (against (L.take j) i).length + if L[j].2 = i then 1 else 0 := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, against, against, List.filter_append, List.length_append]
  congr 1; split <;> simp [*]
theorem modify_nil {α : Type} (l : List (List α)) (t : ℕ) : l = l.modify t (· ++ []) := by
  rw [show (fun x : List α => x ++ []) = id from funext List.append_nil, List.modify_id]
theorem filter_idx {α : Type} [BEq α] [LawfulBEq α] {L : List α} (hn : L.Nodup) (p : α → Bool) {k : ℕ} (hk : k < L.length) (hp : p L[k]) :
    (L.filter p).idxOf L[k] = ((L.take k).filter p).length := by
  have e : L.filter p = (L.take k).filter p ++ L[k] :: (L.drop (k + 1)).filter p := by
    conv_lhs => rw [← List.take_append_drop k L, List.drop_eq_getElem_cons hk]
    rw [List.filter_append, List.filter_cons_of_pos hp]
  have nm : L[k] ∉ (L.take k).filter p := fun h => by
    obtain ⟨j, hj, e⟩ := List.mem_iff_getElem.1 (List.mem_filter.1 h).1
    rw [List.getElem_take] at e
    have := (hn.getElem_inj_iff).1 e
    simp at hj; omega
  rw [e, List.idxOf_append_of_notMem nm, List.idxOf_cons_self, Nat.add_zero]
theorem answer_place_spec (hW : Words64) (ho : nats c.objections.val = d.objections.map codeOf) (hf : Firm O d) (k : Usize)
    (hk : k.val < d.objections.length) : Coordinator.answer_place c k ⦃ before all =>
      before.val = (against d.objections d.objections[k.val].2).idxOf d.objections[k.val] ∧
      all.val = (against d.objections d.objections[k.val].2).length ⦄ := by
  unfold Coordinator.answer_place Coordinator.answer_place_loop
  have hmax := links_max hW
  obtain ⟨n1, n2, n3⟩ := hf.codes
  have l : c.objections.val.length = d.objections.length := by simpa using congrArg List.length ho
  refine index_loop _ (fun j (x : Usize × Usize) => x.1.val = (against (d.objections.take (min j k.val)) d.objections[k.val].2).length ∧
    x.2.val = (against (d.objections.take j) d.objections[k.val].2).length ∧ x.1.val ≤ j ∧ x.2.val ≤ j) _ _ _ _ (by simp) (by simp [against]) ?_ ?_
  · rintro j it it' ⟨b, a⟩ hj e ⟨h1, h2, h3, h4⟩
    have hj : j.val < d.objections.length := by simpa [l] using hj
    dsimp only at h1 h2 h3 h4
    simp only [Coordinator.answer_place_loop.body, e, bind_tc_ok]
    step as ⟨i, ei⟩
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    have c1 := code_at ho (l ▸ hj) hj
    have c2 := code_at ho (l ▸ hk) hk
    have := n3 _ (List.getElem_mem hj)
    have := n3 _ (List.getElem_mem hk)
    have e1 : i1.val = d.objections[j.val].2 := by rw [e1, ei, c1]; omega
    have e3 : i3.val = d.objections[k.val].2 := by rw [e3, e2, c2]; omega
    have tk := against_push hj d.objections[k.val].2
    have mn : j.val < k.val → min (j.val + 1) k.val = j.val + 1 ∧ min j.val k.val = j.val := by omega
    have mx : ¬ j.val < k.val → min (j.val + 1) k.val = min j.val k.val := by omega
    split
    · rename_i q
      have q : d.objections[j.val].2 = d.objections[k.val].2 := by rw [← e1, ← e3, q]
      step as ⟨i4, e4⟩
      have e4 : i4.val = if j.val < k.val then 1 else 0 := by rw [e4]; split <;> simp [*]
      have : i4.val ≤ 1 := by rw [e4]; split <;> omega
      step as ⟨b', eb⟩
      step as ⟨a', ea⟩
      refine ⟨_, rfl, ?_, by dsimp only; rw [tk, if_pos q, ea, h2], by dsimp only; omega, by dsimp only; omega⟩
      by_cases s : j.val < k.val
      · rw [(mn s).2] at h1; dsimp only; rw [(mn s).1, tk, if_pos q, eb, h1, e4, if_pos s]
      · dsimp only; rw [mx s, eb, h1, e4, if_neg s]; rfl
    · rename_i q
      have q : ¬ d.objections[j.val].2 = d.objections[k.val].2 := fun z => q (UScalar.eq_of_val_eq (by rw [e1, e3, z]))
      refine (spec_ok _).2 ⟨_, rfl, ?_, by dsimp only; rw [tk, if_neg q, h2]; rfl, by dsimp only; omega, by dsimp only; omega⟩
      by_cases s : j.val < k.val
      · rw [(mn s).2] at h1; dsimp only; rw [(mn s).1, tk, if_neg q, h1]; rfl
      · dsimp only; rw [mx s, h1]
  · rintro it it' ⟨b, a⟩ e ⟨h1, h2, -⟩
    simp only [Coordinator.answer_place_loop.body, e, bind_tc_ok]
    have : (alloc.vec.Vec.len c.objections).val = d.objections.length := by simpa using l
    rw [this] at h1 h2
    rw [min_eq_right hk.le] at h1
    rw [List.take_length] at h2
    exact (spec_ok _).2 ⟨_, rfl, h1.trans (filter_idx n1 (fun y => decide (y.2 = d.objections[k.val].2)) hk (by simp)).symm, h2⟩
def lists (v : alloc.vec.Vec (alloc.vec.Vec U32)) : List (List ℕ) := v.val.map (nats ·.val)
/-- An answer that was found has joined the lists at place `t`. -/
def Joins (r : Option Bytes) (t i : ℕ) (fr fr' : alloc.vec.Vec (alloc.vec.Vec U32)) (se se' : alloc.vec.Vec Str) (found : Bool) : Prop :=
  found = r.isSome ∧ lists fr' = (lists fr).modify t (· ++ r.elim [] fun _ => [i]) ∧ strings se' = (strings se).modify t (· ++ r.getD [])
theorem find_answer (hW : Words64) (hA : Answers O) (a : Slice (U32 × Str)) (ha : ((said a.val).map (·.1)).Nodup ∧ ∀ x ∈ said a.val, x.2 ≠ [])
    (fr : alloc.vec.Vec (alloc.vec.Vec U32)) (se : alloc.vec.Vec Str) (t : Usize) (h1 : t.val < fr.val.length) (h2 : t.val < se.val.length)
    (h3 : fr.val[t.val].val.length ≤ 2 ^ 40) (h4 : se.val[t.val].val.length ≤ 2 ^ 40) (i : U32) (before all : Usize)
    (hb : before.val < all.val) (hl : all.val ≤ 65536) :
    Coordinator.answered_loop0_loop0 ⟨0#usize, Slice.len a⟩ a fr se t i before all false ⦃ fr' se' found =>
      Joins (((said a.val).find? fun x => x.1 = i.val ∧ x.2.head? = some 12 ∧ x.2.length = 1 + all.val * Party.sealBytes).map
        fun x => Party.cut x.2 (1 + before.val * Party.sealBytes) Party.sealBytes) t.val i.val fr fr' se se' found ⦄ := by
  unfold Coordinator.answered_loop0_loop0
  have hmax := links_max hW
  refine index_loop _ (fun j (x : alloc.vec.Vec (alloc.vec.Vec U32) × alloc.vec.Vec Str × Bool) =>
    Joins ((((said a.val).take j).find? fun x => x.1 = i.val ∧ x.2.head? = some 12 ∧ x.2.length = 1 + all.val * Party.sealBytes).map
      fun x => Party.cut x.2 (1 + before.val * Party.sealBytes) Party.sealBytes) t.val i.val fr x.1 se x.2.1 x.2.2 ∧
    (x.2.2 = false → x.1 = fr ∧ x.2.1 = se)) _ _ _ _ (by simp) ⟨⟨rfl, modify_nil .., modify_nil ..⟩, fun _ => ⟨rfl, rfl⟩⟩ ?_ ?_
  · rintro j it it' ⟨f, s, o⟩ hj e ⟨h, h'⟩
    have hj : j.val < a.val.length := by simpa using hj
    dsimp only at h h'
    simp only [Coordinator.answered_loop0_loop0.body, e, bind_tc_ok]
    have rd : Slice.index_usize a j = ok a.val[j.val] := by
      obtain ⟨y, e1, e2⟩ := spec_imp_exists (Slice.index_usize_spec a j hj); rw [e1, e2]
    have ne := ha.2 _ (List.mem_map.2 ⟨_, List.getElem_mem hj, rfl⟩)
    have fresh : ∀ x ∈ (said a.val).take j.val, x.1 ≠ a.val[j.val].1.val := fun x hx e => by
      have := (ha.1.sublist ((List.take_sublist (j.val + 1) _).map _))
      rw [said_grow hj, List.map_append, List.nodup_append] at this
      exact this.2.2 _ (List.mem_map_of_mem hx) _ (List.mem_singleton.2 rfl) e
    rw [said_grow hj, List.find?_append]
    show (Slice.index_usize a j >>= _) ⦃ _ ⦄
    simp only [rd, bind_tc_ok]
    generalize a.val[j.val] = y at *
    obtain ⟨p, b⟩ := y
    dsimp only at ne fresh
    have pos : 0 < b.val.length := List.length_pos_iff.2 fun q => ne (by rw [q]; rfl)
    have skip (q : ¬ (p.val = i.val ∧ (bytes b.val).head? = some 12 ∧ (bytes b.val).length = 1 + all.val * Party.sealBytes)) :
        (ok (cont (it', f, s, o)) : Result (ControlFlow (Span × alloc.vec.Vec (alloc.vec.Vec U32) × alloc.vec.Vec Str × Bool)
          (alloc.vec.Vec (alloc.vec.Vec U32) × alloc.vec.Vec Str × Bool))) ⦃ r => ∃ s', r = cont (it', s') ∧
          Joins (((((said a.val).take j.val).find? fun x => x.1 = i.val ∧ x.2.head? = some 12 ∧ x.2.length = 1 + all.val * Party.sealBytes).or
            ([(p.val, bytes b.val)].find? fun x => x.1 = i.val ∧ x.2.head? = some 12 ∧ x.2.length = 1 + all.val * Party.sealBytes)).map
            fun x => Party.cut x.2 (1 + before.val * Party.sealBytes) Party.sealBytes) t.val i.val fr s'.1 se s'.2.1 s'.2.2 ∧
          (s'.2.2 = false → s'.1 = fr ∧ s'.2.1 = se) ⦄ :=
      (spec_ok _).2 ⟨_, rfl, by rw [List.find?_singleton, if_neg (by simpa using q), Option.or_none]; exact h, h'⟩
    show (if _ then _ else _) ⦃ _ ⦄
    split
    swap
    · rename_i q; exact skip fun z => q (UScalar.eq_of_val_eq z.1)
    rename_i q1
    step as ⟨x, ex⟩
    have hd : (bytes b.val).head? = some 12 ↔ x = message.ANSWER := by
      rw [ex]; exact head_byte pos 12 (by omega) _ (by unfold message.ANSWER; rfl)
    split
    swap
    · rename_i q; exact skip fun z => q (hd.1 z.2.1)
    rename_i q2
    refine spec_bind (seal_bytes_spec hA) fun n en => ?_
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    have lb : alloc.vec.Vec.len b = i5 ↔ (bytes b.val).length = 1 + all.val * Party.sealBytes := by
      rw [bytes_length, show Party.sealBytes = n.val from en.symm, ← e4, ← e5]
      exact ⟨fun z => by rw [← z]; simp, fun z => UScalar.eq_of_val_eq (by simpa using z)⟩
    split
    swap
    · rename_i q; exact skip fun z => q (lb.2 z.2.2)
    rename_i q3
    have q3 := lb.1 q3
    have none : (((said a.val).take j.val).find? fun x => x.1 = i.val ∧ x.2.head? = some 12 ∧ x.2.length = 1 + all.val * Party.sealBytes) = none :=
      List.find?_eq_none.2 fun x hx z => fresh x hx (by rw [q1]; exact (of_decide_eq_true z).1)
    rw [none] at h ⊢
    obtain ⟨rfl, rfl⟩ := h' h.1
    rw [bytes_length, show Party.sealBytes = 1600 from rfl] at q3
    step as ⟨v, back, ev, eb⟩
    refine spec_bind (vec_push v i (by rw [ev]; omega)) fun v1 e1 => ?_
    step as ⟨w, back1, ew, eb1⟩
    refine spec_bind (seal_bytes_spec hA) fun n1 en1 => ?_
    step as ⟨i7, e7⟩
    step as ⟨i8, e8⟩
    step as ⟨i9, e9⟩
    refine spec_bind (seal_bytes_spec hA) fun n2 en2 => ?_
    step as ⟨i11, e11⟩
    have : i11.val = before.val * 1600 + 1600 := by rw [e11, e9, en2]; ring
    step as ⟨i12, e12⟩
    rw [en1] at e7
    step as ⟨z, ez, _⟩
    have lz : z.val.length ≤ 1600 := by rw [ez]; simp [List.slice]; omega
    refine spec_bind (Rust.extend_spec w z (by rw [ew]; omega)) fun w1 ew1 => (spec_ok _).2 ⟨_, rfl, ?_, nofun⟩
    rw [Option.none_or, List.find?_singleton, if_pos (decide_eq_true ⟨by rw [q1], hd.2 q2, by rw [bytes_length, q3]⟩)]
    refine ⟨rfl, ?_, ?_⟩
    · simp only [lists, eb, alloc.vec.Vec.set_val_eq, List.map_set, e1, ev, nats_append, List.modify_eq_set_getElem? ]
      simp [h1, nats]
    · simp only [strings, eb1, alloc.vec.Vec.set_val_eq, List.map_set, ew1, ew, bytes_append, ez, List.modify_eq_set_getElem?]
      rw [slice_cut _ _ _ 1600 (by omega), e8, e7]; simp [h2]
  · rintro it it' ⟨f, s, o⟩ e ⟨h, -⟩
    simp only [Coordinator.answered_loop0_loop0.body, e, bind_tc_ok]
    have : (said a.val).take (Slice.len a).val = said a.val := List.take_of_length_le (by simp [said])
    rw [this] at h
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem modify_at {α : Type} {M : List ℕ} (hn : M.Nodup) (G : ℕ → List α) (l : ℕ) (s : List α) :
    (M.map G).modify (M.idxOf l) (· ++ s) = M.map fun x => G x ++ if l = x then s else [] := by
  refine List.ext_getElem (by simp) fun j h1 h2 => ?_
  have hj : j < M.length := by simpa using h2
  rw [List.getElem_modify]
  simp only [List.getElem_map]
  by_cases e : l = M[j]
  · rw [if_pos e, if_pos (by rw [e, hn.idxOf_getElem])]
  · rw [if_neg e, if_neg (fun z => e (by subst z; exact (List.getElem_idxOf hj).symm)), List.append_nil]
theorem collect_spec (hW : Words64) (hA : Answers O) (hi : Mirrors c d) (ho : Open O d) (a : Slice (U32 × Str)) (ha : Ans d (said a.val))
    (fr : alloc.vec.Vec (alloc.vec.Vec U32)) (se : alloc.vec.Vec Str) (h1 : lists fr = d.members.map fun _ => [])
    (h2 : strings se = d.members.map fun _ => []) :
    Coordinator.answered_loop0 ⟨0#usize, alloc.vec.Vec.len c.objections⟩ c a fr se true ⦃ c' fr' se' whole =>
      Mirrors c' (d.objections.foldl (missing d.objections (said a.val)) d) ∧ Keeps c c' ∧
      lists fr' = d.members.map (fun l => (d.objections.filter fun y => y.1 = l ∧ (sealedBy d.objections (said a.val) y).isSome).map (·.2)) ∧
      strings se' = d.members.map (fun l => (d.objections.filter (·.1 = l)).flatMap fun y => (sealedBy d.objections (said a.val) y).getD []) ∧
      (whole = true ↔ ∀ y ∈ d.objections, (sealedBy d.objections (said a.val) y).isSome) ⦄ := by
  unfold Coordinator.answered_loop0
  have hf := ho.toFirm
  obtain ⟨n1, n2, n3⟩ := hf.codes
  have l : c.objections.val.length = d.objections.length := by simpa using congrArg List.length hi.objections
  refine index_loop _ (fun k (x : Coordinator × alloc.vec.Vec (alloc.vec.Vec U32) × alloc.vec.Vec Str × Bool) =>
    Mirrors x.1 ((d.objections.take k).foldl (missing d.objections (said a.val)) d) ∧ Keeps c x.1 ∧
      lists x.2.1 = d.members.map (fun l => ((d.objections.take k).filter fun y => y.1 = l ∧
        (sealedBy d.objections (said a.val) y).isSome).map (·.2)) ∧
      strings x.2.2.1 = d.members.map (fun l => ((d.objections.take k).filter (·.1 = l)).flatMap fun y =>
        (sealedBy d.objections (said a.val) y).getD []) ∧
      (x.2.2.2 = true ↔ ∀ y ∈ d.objections.take k, (sealedBy d.objections (said a.val) y).isSome))
    _ _ _ _ (by simp) ⟨hi, .refl _, h1, h2, by simp⟩ ?_ ?_
  · rintro k it it' ⟨x, f, s, w⟩ hk e ⟨i1, i2, i3, i4, i5⟩
    have hk : k.val < d.objections.length := by simpa [l] using hk
    dsimp only at i1 i2 i3 i4 i5
    obtain ⟨o1, o2⟩ := fold_missing d.objections (said a.val) (d.objections.take k.val) ho
    have tk : d.objections.take (k.val + 1) = d.objections.take k.val ++ [d.objections[k.val]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hk]; rfl
    have xo : nats x.objections.val = d.objections.map codeOf := by rw [i1.objections, o2]
    have xm : nats x.members.val = d.members := by rw [i1.members, o2]
    have lx : x.objections.val.length = d.objections.length := by simpa using congrArg List.length xo
    have cd := code_at xo (lx ▸ hk) hk
    have b := n3 _ (List.getElem_mem hk)
    obtain ⟨m1, m2⟩ := hf.objections.2 _ (List.getElem_mem hk)
    simp only [Coordinator.answered_loop0.body, e, bind_tc_ok]
    step as ⟨i, ei⟩
    step as ⟨j, ej⟩
    have ej : j.val = d.objections[k.val].1 := by rw [ej, ei, cd]; omega
    refine spec_bind (place_member xm hf j) fun t et => ?_
    step as ⟨i', ei'⟩
    step as ⟨p, ep⟩
    have ep : p.val = d.objections[k.val].2 := by rw [ep, ei', cd]; omega
    refine spec_bind (answer_place_spec hW xo hf k hk) fun ⟨bf, al⟩ ⟨eb, ea⟩ => ?_
    rw [ej] at et
    have tl : t.val < d.members.length := et ▸ List.idxOf_lt_length_of_mem m1
    have lf : f.val.length = d.members.length := by simpa [lists] using congrArg List.length i3
    have ls : s.val.length = d.members.length := by simpa [strings] using congrArg List.length i4
    have z1 : f.val[t.val].val.length ≤ 2 ^ 40 := by
      have := congrArg (fun z => (z.getD t.val []).length) i3
      simp only [lists, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem tl,
        List.getElem?_eq_getElem (lf ▸ tl : t.val < f.val.length), Option.map_some, Option.getD_some, nats_length, List.length_map] at this
      have := (List.length_filter_le _ _).trans ((List.length_take_le' k.val d.objections).trans n2) |>.trans' this.le
      omega
    have z2 : s.val[t.val].val.length ≤ 2 ^ 40 := by
      have := congrArg (fun z => (z.getD t.val []).length) i4
      simp only [strings, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem tl,
        List.getElem?_eq_getElem (ls ▸ tl : t.val < s.val.length), Option.map_some, Option.getD_some, bytes_length] at this
      have q (L : List (ℕ × ℕ)) : (L.flatMap fun y => (sealedBy d.objections (said a.val) y).getD []).length ≤ L.length * 1600 := by
        induction L with
        | nil => simp
        | cons y L ih =>
          have : ((sealedBy d.objections (said a.val) y).getD []).length ≤ 1600 := by
            unfold sealedBy; cases List.find? _ _ <;> simp [Party.cut]
          rw [List.flatMap_cons, List.length_append, List.length_cons]; omega
      have := (q _).trans' this.le
      have := (List.length_filter_le (fun y => decide (y.1 = d.members[t.val])) _).trans ((List.length_take_le' k.val d.objections).trans n2)
      omega
    have mem : d.objections[k.val] ∈ against d.objections d.objections[k.val].2 := List.mem_filter.2 ⟨List.getElem_mem hk, by simp⟩
    refine spec_bind (find_answer hW hA a ⟨ha.1.nodup, fun x hx => (ha.2 x hx).1⟩ f s t (by omega) (by omega) z1 z2 p bf al
      (by rw [eb, ea]; exact List.idxOf_lt_length_of_mem mem) (ea ▸ (List.length_filter_le _ _).trans n2)) fun ⟨f', s', o⟩ hj => ?_
    have hj : Joins (sealedBy d.objections (said a.val) d.objections[k.val]) t.val p.val f f' s s' o := by
      unfold sealedBy; rw [← eb, ← ea, ← ep]; exact hj
    obtain ⟨j1, j2, j3⟩ := hj
    rw [i3, et, modify_at hf.members.nodup] at j2
    rw [i4, et, modify_at hf.members.nodup] at j3
    have k2 : lists f' = d.members.map (fun l => ((d.objections.take (k.val + 1)).filter fun y => y.1 = l ∧
        (sealedBy d.objections (said a.val) y).isSome).map (·.2)) := by
      rw [j2, tk, ep]; refine List.map_congr_left fun l _ => ?_
      rw [List.filter_append, List.map_append]; congr 1
      cases q : sealedBy d.objections (said a.val) d.objections[k.val] <;> by_cases r : d.objections[k.val].1 = l <;>
        simp [q, r]
    have k3 : strings s' = d.members.map (fun l => ((d.objections.take (k.val + 1)).filter (·.1 = l)).flatMap fun y =>
        (sealedBy d.objections (said a.val) y).getD []) := by
      rw [j3, tk]; refine List.map_congr_left fun l _ => ?_
      rw [List.filter_append, List.flatMap_append]; congr 1
      by_cases r : d.objections[k.val].1 = l <;> simp [r]
    show (if _ then _ else _) ⦃ _ ⦄
    split
    · rename_i q
      refine (spec_ok _).2 ⟨_, rfl, ?_, i2, k2, k3, ?_⟩
      · rw [tk, List.foldl_append, List.foldl_cons, List.foldl_nil, missing, if_pos (j1 ▸ q)]; exact i1
      · rw [tk, List.forall_mem_append, List.forall_mem_singleton, ← j1, q]; simpa using i5
    · rename_i q
      refine spec_bind (missed_spec i1 o1.toFirm p (by rw [o2, ep]; exact hf.members.2 _ m2) a) fun x' ⟨u1, u2⟩ =>
        (spec_ok _).2 ⟨_, rfl, ?_, i2.trans u2, k2, k3, ?_⟩
      · rw [tk, List.foldl_append, List.foldl_cons, List.foldl_nil, missing, if_neg (j1 ▸ q), ← ep]; exact u1
      · rw [tk, List.forall_mem_append, List.forall_mem_singleton, ← j1]; simp [q]
  · rintro it it' ⟨x, f, s, w⟩ e h
    simp only [Coordinator.answered_loop0.body, e, bind_tc_ok]
    rw [show (alloc.vec.Vec.len c.objections).val = d.objections.length by simpa using l, List.take_length] at h
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem pass_on (hW : Words64) (v v1 : alloc.vec.Vec U32) {m : Party.Request} (hr : RequestIs ⟨v, v1⟩ m)
    (hm : m.active.length ≤ 128 ∧ m.blocks.length ≤ 128) (fr : alloc.vec.Vec (alloc.vec.Vec U32)) (se : alloc.vec.Vec Str) (n : Usize)
    {M : List ℕ} (hn : n.val = M.length) (few : M.length ≤ 128) {F : ℕ → List ℕ} {G : ℕ → Bytes} (h1 : lists fr = M.map F) (h2 : strings se = M.map G)
    (hz : ∀ l, (F l).length ≤ 2 ^ 40 ∧ (G l).length ≤ 2 ^ 40) :
    Coordinator.answered_loop1 ⟨0#usize, n⟩ v v1 fr se (alloc.vec.Vec.new Str) ⦃ own =>
      strings own = M.map fun l => Party.putParties (F l) ++ G l ++ m.bytes ⦄ := by
  unfold Coordinator.answered_loop1
  have hmax := links_max hW
  have lf : fr.val.length = M.length := by simpa [lists] using congrArg List.length h1
  have ls : se.val.length = M.length := by simpa [strings] using congrArg List.length h2
  refine index_loop _ (fun k (x : alloc.vec.Vec Str) => strings x = (M.take k).map fun l => Party.putParties (F l) ++ G l ++ m.bytes)
    _ _ _ _ (by simp) rfl ?_ ?_
  · intro k it it' x hk e h
    have hk : k.val < M.length := hn ▸ hk
    have lx : x.val.length = k.val := by have := congrArg List.length h; simp [strings] at this; omega
    simp only [Coordinator.answered_loop1.body, e, bind_tc_ok]
    step as ⟨p, ep⟩
    have e1 : nats p.val = F M[k.val] := by have := congrArg (·[k.val]?) h1; simpa [lists, hk, lf, ep] using this
    have := hz M[k.val]
    have l1 : p.val.length = (F M[k.val]).length := by rw [← e1, nats_length]
    refine spec_bind (put_parties_spec _ _ (by rw [deref_val]; simp; omega)) fun o eo => ?_
    rw [deref_val, e1] at eo
    have lo : o.val.length = 1 + (F M[k.val]).length := by have := congrArg List.length eo; simp [Party.putParties] at this; omega
    step as ⟨q, eq⟩
    have e2 : bytes q.val = G M[k.val] := by have := congrArg (·[k.val]?) h2; simpa [strings, hk, ls, eq] using this
    have l2 : q.val.length = (G M[k.val]).length := by rw [← e2, bytes_length]
    refine spec_bind (Rust.extend_spec o _ (by rw [deref_val]; omega)) fun o1 eo1 => ?_
    rw [deref_val] at eo1
    refine spec_bind (request_put_spec _ m hr o1 (by rw [eo1, List.length_append]; omega)) fun o2 eo2 => ?_
    refine spec_bind (vec_push x o2 (by omega)) fun x' ex => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [List.take_add_one, List.getElem?_eq_getElem hk, List.map_append, ← h, strings, strings, ex, List.map_append]
    simp [eo2, eo1, eo, e2, Party.Request.bytes]
  · intro it it' x e h
    simp only [Coordinator.answered_loop1.body, e, bind_tc_ok]
    rw [hn, List.take_length] at h
    exact (spec_ok _).2 ⟨_, rfl, h⟩
end Refine.Gyre
