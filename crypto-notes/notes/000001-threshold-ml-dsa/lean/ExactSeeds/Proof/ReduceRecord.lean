import ExactSeeds.Proof.ReduceLedger
/-! # What a record keeps, and what a well formed ledger implies -/
noncomputable section
namespace ExactSeeds.Proof.Reduce
open Classical Finset Function Common Protocol
variable {X : Ctx}

section Parts
variable {N : ℕ} {r : BatchReq N} {i : ℕ}
theorem length_kept (r : BatchReq N) : (partsOf r .kept).length = r.attempts.length := List.length_map _
theorem length_fresh (r : BatchReq N) : (partsOf r .fresh).length = r.attempts.length := List.length_map _
theorem kept_mem (h : i < r.attempts.length) : r.attempts[i].1 ∈ partsOf r .kept :=
  List.mem_map_of_mem (List.getElem_mem h)
theorem fresh_mem (h : i < r.attempts.length) : r.attempts[i].2 ∈ partsOf r .fresh :=
  List.mem_map_of_mem (List.getElem_mem h)
theorem idxOf_kept (hn : (partsOf r .kept).Nodup) (h : i < r.attempts.length) :
    (partsOf r .kept).idxOf r.attempts[i].1 = i := by
  have := hn.idxOf_getElem i ((length_kept r).symm ▸ h)
  simpa [partsOf] using this
theorem idxOf_fresh (hn : (partsOf r .fresh).Nodup) (h : i < r.attempts.length) :
    (partsOf r .fresh).idxOf r.attempts[i].2 = i := by
  have := hn.idxOf_getElem i ((length_fresh r).symm ▸ h)
  simpa [partsOf] using this
/-- A named kept part is the part of the attempt at its index. -/
theorem of_mem_kept {x : Name} (h : x ∈ partsOf r .kept) :
    ∃ h' : (partsOf r .kept).idxOf x < r.attempts.length, r.attempts[(partsOf r .kept).idxOf x].1 = x := by
  have l := List.idxOf_lt_length_of_mem h
  exact ⟨length_kept r ▸ l, (List.getElem_map Prod.fst).symm.trans (List.getElem_idxOf l)⟩
/-- A named fresh part is the part of the attempt at its index. -/
theorem of_mem_fresh {x : Name} (h : x ∈ partsOf r .fresh) :
    ∃ h' : (partsOf r .fresh).idxOf x < r.attempts.length, r.attempts[(partsOf r .fresh).idxOf x].2 = x := by
  have l := List.idxOf_lt_length_of_mem h
  exact ⟨length_fresh r ▸ l, (List.getElem_map Prod.snd).symm.trans (List.getElem_idxOf l)⟩
end Parts

/-- An update at an empty entry keeps the full ones. -/
theorem update_keeps {ι β : Type} [DecidableEq ι] {f : ι → Option β} {i j : ι} {v : Option β} {e : β} (h : f i = none)
    (hj : f j = some e) : update f i v j = some e := by
  rw [update_of_ne (fun q => by rw [q, h] at hj; cases hj), hj]
/-- The same for entries with two indices. -/
theorem update_keeps₂ {ι κ β : Type} [DecidableEq ι] [DecidableEq κ] {f : ι → κ → Option β} {i j : ι} {k l : κ}
    {v : Option β} {e : β} (h : f i k = none) (hj : f j l = some e) : update f i (update (f i) k v) j l = some e := by
  by_cases q : j = i
  · subst q; rw [update_self]; exact update_keeps h hj
  · rw [update_of_ne q, hj]
theorem update₂_apply {ι κ β : Type} [DecidableEq ι] [DecidableEq κ] (f : ι → κ → β) (i j : ι) (k l : κ) (v : β) :
    update f i (update (f i) k v) j l = if j = i ∧ l = k then v else f j l := by
  by_cases q : j = i
  · subst q; by_cases p : l = k <;> simp [p]
  · simp [q]

namespace Ledger
variable {L L' : Ledger X} {a a' g x : Name} {b : ℕ} {k : Item} {side : Bool}

/-! ## What persists -/

/-- `L'` holds all that `L` holds. -/
structure Le (L L' : Ledger X) : Prop where
  batch : ∀ {b e}, L.batch b = some e → L'.batch b = some e
  spoils : ∀ {b y}, L.spoils b = some y → L'.spoils b = some y
  used : ∀ {b}, L.used b → L'.used b
  owner : ∀ {x}, L.owner x ≠ none → L'.owner x ≠ none
  settled : ∀ {a e}, L.settled a = some e → L'.settled a = some e
  shift : ∀ {a side e}, L.shift a side = some e → L'.shift a side = some e
  mark : ∀ {a side e}, L.mark a side = some e → L'.mark a side = some e
  low : ∀ {a g}, L.low a = some g → L'.low a = some g
  shown : ∀ {a k e}, L.shown a k = some e → L'.shown a k = some e
  whole : ∀ {a e}, L.whole a = some e → L'.whole a = some e
  response : ∀ {a e}, L.response a = some e → L'.response a = some e
theorem Le.refl (L : Ledger X) : L.Le L := ⟨id, id, id, id, id, id, id, id, id, id, id⟩
theorem Le.trans {L'' : Ledger X} (h : L.Le L') (h' : L'.Le L'') : L.Le L'' :=
  ⟨h'.batch ∘ h.batch, h'.spoils ∘ h.spoils, h'.used ∘ h.used, h'.owner ∘ h.owner, h'.settled ∘ h.settled,
    h'.shift ∘ h.shift, h'.mark ∘ h.mark, h'.low ∘ h.low, h'.shown ∘ h.shown, h'.whole ∘ h.whole, h'.response ∘ h.response⟩
/-- An admitted call overwrites nothing but the owner of a kept part. -/
theorem Allowed.le {c : VCall X} (h : L.Allowed c) (y : c.Ans) : L.Le (L.record c y) := by
  cases c with
  | go b r z named =>
    refine ⟨update_keeps h.1, id, .inl, fun {x} o => ?_, id, id, id, id, id, id, id⟩
    simp only [record]; split_ifs
    · exact Option.some_ne_none _
    · exact o
  | spoil b r => exact ⟨id, update_keeps h.2.1, id, id, id, id, id, id, id, id, id⟩
  | settle a msg => exact ⟨id, id, .inl, id, update_keeps h.2.2.2, id, id, id, id, id, id⟩
  | shift a side c δ => exact ⟨id, id, id, id, id, update_keeps₂ h.2.2.2, id, id, id, id, id⟩
  | mark a side w c v => exact ⟨id, id, id, id, id, id, update_keeps₂ h.2.2.2, id, id, id, id⟩
  | low a g w c P =>
    refine ⟨id, id, .inl, id, id, id, id, fun {a' g'} e => ?_, fun {a' k v} e => ?_, fun {a' v} e => ?_, id⟩ <;>
      simp only [record] <;> by_cases q : a' = a
    · subst q; rw [update_self, h.2.2.2.2.2.1 g' e]
    · rw [update_of_ne q, e]
    · subst q; rw [update_self, merge, e]; rfl
    · rw [update_of_ne q, e]
    · subst q; rw [update_self, e]; rfl
    · rw [update_of_ne q, e]
  | release a c => exact ⟨id, id, id, id, id, id, id, id, id, id, update_keeps h.2.2.1⟩
/-- From entries with a value to entries that are not empty. -/
theorem ne_none_of {β : Type} {o o' : Option β} (h : ∀ {e}, o = some e → o' = some e) (n : o ≠ none) : o' ≠ none := by
  obtain ⟨e, q⟩ := Option.ne_none_iff_exists'.1 n
  rw [h q]; exact Option.some_ne_none _
theorem req_eq_some {r} : L.req b = some r ↔ ∃ z named, L.batch b = some (r, z, named) := by
  rcases e : L.batch b with _ | ⟨r', z, n⟩ <;> simp [req, e]
theorem Le.batch_eq (h : L.Le L') (n : L.batch b ≠ none) : L'.batch b = L.batch b := by
  obtain ⟨e, q⟩ := Option.ne_none_iff_exists'.1 n
  rw [h.batch q, q]
theorem Le.req (h : L.Le L') {r} (e : L.req b = some r) : L'.req b = some r := by
  obtain ⟨z, n, q⟩ := req_eq_some.1 e
  exact req_eq_some.2 ⟨z, n, h.batch q⟩
theorem Le.att (h : L.Le L') : L.Att a → L'.Att a := fun ⟨r, e, l⟩ => ⟨r, h.req e, l⟩
theorem Le.made (h : L.Le L') : L.Made k x → L'.Made k x := fun ⟨r, e, l⟩ => ⟨r, h.req e, l⟩
theorem Att.batch (h : L.Att a) : L.batch a.1 ≠ none := by
  obtain ⟨r, e, -⟩ := h; obtain ⟨z, n, q⟩ := req_eq_some.1 e; simp [q]
theorem Made.batch (h : L.Made k x) : L.batch x.1 ≠ none := by
  obtain ⟨r, e, -⟩ := h; obtain ⟨z, n, q⟩ := req_eq_some.1 e; simp [q]
theorem Att.ne (h : L.Att a) (n : L.batch b = none) : a.1 ≠ b := fun q => h.batch (q ▸ n)
theorem Made.ne (h : L.Made k x) (n : L.batch b = none) : x.1 ≠ b := fun q => h.batch (q ▸ n)
theorem Le.parts (h : L.Le L') (n : L.batch a.1 ≠ none) : L'.parts a = L.parts a := by
  simp only [Ledger.parts, Ledger.req, h.batch_eq n]
theorem Le.named (h : L.Le L') (n : L.batch g.1 ≠ none) : L'.named g = L.named g := by
  simp only [Ledger.named, h.batch_eq n]
theorem Le.clean (h : L.Le L') : L.Clean a side → L'.Clean a side :=
  fun ⟨m, w, v, e1, e2, e3⟩ => ⟨m, w, v, h.settled e1, h.shift e2, h.mark e3⟩
theorem parts_eq {r} (e : L.req a.1 = some r) (l : a.2 < r.attempts.length) : L.parts a = r.attempts[a.2] := by
  simp [parts, e, l]

/-! ## Calls other than `go` keep batches and owners -/

/-- The call lets a batch go on. -/
def _root_.ExactSeeds.Proof.Reduce.VCall.isGo : VCall X → Bool | .go .. => true | _ => false
section Other
variable {c : VCall X} (h : c.isGo = false) (L : Ledger X) (y : c.Ans)
include h
theorem record_batch : (L.record c y).batch = L.batch := by cases c <;> first | rfl | cases h
theorem record_owner : (L.record c y).owner = L.owner := by cases c <;> first | rfl | cases h
theorem record_req : (L.record c y).req = L.req := by cases c <;> first | rfl | cases h
theorem record_parts : (L.record c y).parts = L.parts := by cases c <;> first | rfl | cases h
theorem record_att : (L.record c y).Att = L.Att := by cases c <;> first | rfl | cases h
theorem record_made : (L.record c y).Made = L.Made := by cases c <;> first | rfl | cases h
theorem record_named : (L.record c y).named = L.named := by cases c <;> first | rfl | cases h
theorem record_owns : (L.record c y).Owns = L.Owns := by cases c <;> first | rfl | cases h
end Other

/-! ## After `go` -/

section Go
variable (L) {r : BatchReq X.Γ.N} {z : X.ρ.Z} {n : ℕ → Vec 6 ℤ} {y : Unit} {b' i : ℕ}
theorem go_batch_self : (L.record (.go b r z n) y).batch b = some (r, z, n) := update_self ..
theorem go_batch_ne (q : b' ≠ b) : (L.record (.go b r z n) y).batch b' = L.batch b' := update_of_ne q ..
theorem go_req_self : (L.record (.go b r z n) y).req b = some r := by rw [req, go_batch_self]; rfl
theorem go_req_ne (q : b' ≠ b) : (L.record (.go b r z n) y).req b' = L.req b' := by rw [req, go_batch_ne L q]; rfl
theorem go_parts_self (l : i < r.attempts.length) : (L.record (.go b r z n) y).parts (b, i) = r.attempts[i] :=
  parts_eq (a := (b, i)) (go_req_self L) l
theorem go_parts_ne (q : a.1 ≠ b) : (L.record (.go b r z n) y).parts a = L.parts a := by rw [parts, go_req_ne L q]; rfl
theorem go_named_self : (L.record (.go b r z n) y).named (b, i) = n i := by rw [named, go_batch_self]; rfl
theorem go_named_ne (q : g.1 ≠ b) : (L.record (.go b r z n) y).named g = L.named g := by rw [named, go_batch_ne L q]; rfl
theorem go_att : (L.record (.go b r z n) y).Att a ↔ (a.1 = b ∧ a.2 < r.attempts.length) ∨ (a.1 ≠ b ∧ L.Att a) := by
  by_cases q : a.1 = b
  · simp [Att, q, go_req_self]
  · simp [Att, q, go_req_ne L q]
theorem go_made : (L.record (.go b r z n) y).Made k x ↔ (x.1 = b ∧ x.2 < newOf r k) ∨ (x.1 ≠ b ∧ L.Made k x) := by
  by_cases q : x.1 = b
  · simp [Made, q, go_req_self]
  · simp [Made, q, go_req_ne L q]
theorem go_owner (x : Name) : (L.record (.go b r z n) y).owner x =
    if x ∈ partsOf r .kept then some (b, (partsOf r .kept).idxOf x) else L.owner x := rfl
theorem go_owner_new (hn : (partsOf r .kept).Nodup) (l : i < r.attempts.length) :
    (L.record (.go b r z n) y).owner r.attempts[i].1 = some (b, i) := by
  rw [go_owner, if_pos (kept_mem l), idxOf_kept hn l]
end Go

/-! ## Consequences of a well formed ledger -/

namespace Wf
variable (w : L.Wf)
include w
/-- Nothing owns a part of a batch that has not gone on. -/
theorem owner_new (n : L.batch b = none) (q : x.1 = b) : L.owner x = none := by
  by_contra o
  obtain ⟨a, e⟩ := Option.ne_none_iff_exists'.1 o
  obtain ⟨h, rfl⟩ := w.owner x a e
  exact (w.kept a h).1.ne n q
theorem owns_iff : L.Owns a ↔ L.owner (L.parts a).1 = some a :=
  ⟨fun ⟨y, e⟩ => (w.owner y a e).2.symm ▸ e, fun e => ⟨_, e⟩⟩
theorem owns_att (h : L.Owns a) : L.Att a := let ⟨y, e⟩ := h; (w.owner y a e).1
/-- An attempt on whose nonce Shift has run keeps its kept part. -/
theorem owns_of_shift (h : L.shift a true ≠ none) : L.Owns a := by
  obtain ⟨a', e, rfl | q⟩ := w.owned a (w.settled a (w.shift a true h).1).1
  · exact ⟨_, e⟩
  · exact absurd q.2 h
/-- So does an attempt of a batch that nothing has used. -/
theorem owns_of_unused (h : L.Att a) (u : ¬ L.used a.1) : L.Owns a := by
  obtain ⟨a', e, rfl | q⟩ := w.owned a h
  · exact ⟨_, e⟩
  · exact absurd q.1 u
/-- Two attempts that own one kept part are equal. -/
theorem owns_unique (h : L.Owns a) (h' : L.Owns a') (e : (L.parts a).1 = (L.parts a').1) : a = a' := by
  have := w.owns_iff.1 h
  rw [e, w.owns_iff.1 h'] at this
  exact (Option.some.inj this).symm
theorem mark_shift (h : L.mark a side ≠ none) : L.shift a side ≠ none := by
  obtain ⟨⟨w', c, v, φ⟩, e⟩ := Option.ne_none_iff_exists'.1 h
  obtain ⟨m, w1, δ, v₀, -, -, q⟩ := w.mark a side w' c v φ e
  simp [q]
theorem mark_settled (h : L.mark a side ≠ none) : L.settled a ≠ none := (w.shift a side (w.mark_shift h)).1
theorem low_settled (h : L.low a ≠ none) : L.settled a ≠ none := by
  obtain ⟨g, e⟩ := Option.ne_none_iff_exists'.1 h
  exact w.mark_settled (w.low a g e).2.1
theorem whole_low (h : L.whole a ≠ none) : L.low a ≠ none := by
  obtain ⟨⟨V, m⟩, e⟩ := Option.ne_none_iff_exists'.1 h
  exact w.shown a ⟨0, by decide⟩ (by simp [w.whole a V m e])
/-- The batches of a settled attempt and of its parts are used, so they are not spoiled. -/
theorem settled_used (h : L.settled a ≠ none) : L.used a.1 ∧ L.used (L.parts a).1.1 ∧ L.used (L.parts a).2.1 := by
  obtain ⟨t, u⟩ := w.settled a h
  exact ⟨u, (w.kept a t).2.elim (fun q => q ▸ u) id, (w.fresh a t).2.elim (fun q => q ▸ u) id⟩
theorem settled_live (h : L.settled a ≠ none) :
    L.spoils a.1 = none ∧ L.spoils (L.parts a).1.1 = none ∧ L.spoils (L.parts a).2.1 = none :=
  let ⟨u1, u2, u3⟩ := w.settled_used h
  ⟨(w.used _ u1).2, (w.used _ u2).2, (w.used _ u3).2⟩
/-- Nothing has read the attempts of a batch that is not used. -/
theorem unused_settled (u : ¬ L.used b) (q : a.1 = b) : L.settled a = none :=
  not_not.1 fun h => u (q ▸ (w.settled a h).2)
theorem unused_shift (u : ¬ L.used b) (q : a.1 = b) : L.shift a side = none :=
  not_not.1 fun h => (w.shift a side h).1 (w.unused_settled u q)
theorem unused_mark (u : ¬ L.used b) (q : a.1 = b) : L.mark a side = none :=
  not_not.1 fun h => w.mark_shift h (w.unused_shift u q)
/-- No attempt reads its gates. -/
theorem unused_gate (u : ¬ L.used b) (q : g.1 = b) : L.low a ≠ some g := fun e => u (q ▸ (w.low a g e).2.2.2)
/-- Only its own attempts name its parts. -/
theorem unused_kept (u : ¬ L.used b) (h : L.Att a) (q : (L.parts a).1.1 = b) : a.1 = b :=
  (w.kept a h).2.elim (fun e => e ▸ q) fun e => absurd (q ▸ e) u
theorem unused_fresh (u : ¬ L.used b) (h : L.Att a) (q : (L.parts a).2.1 = b) : a.1 = b :=
  (w.fresh a h).2.elim (fun e => e ▸ q) fun e => absurd (q ▸ e) u
theorem nodup {r} (e : L.req b = some r) (k : Item) : (partsOf r k).Nodup :=
  let ⟨z, n, q⟩ := req_eq_some.1 e; (w.range b r z n q).2 k
/-- The adversary's summands of a gate lie in range. -/
theorem named_range (h : L.Made .gate g) (k : Place) : 0 ≤ L.named g k ∧ L.named g k ≤ X.Γ.f * 1023 := by
  obtain ⟨r, e, -⟩ := h
  obtain ⟨z, n, q⟩ := req_eq_some.1 e
  simpa [named, q] using (w.range _ r z n q).1 g.2 k
end Wf
/-- Once Mark has run on a side, later records do not change whether it is clean. -/
theorem Le.clean_iff (h : L.Le L') (w : L.Wf) (n : L.mark a side ≠ none) : L'.Clean a side ↔ L.Clean a side := by
  refine ⟨fun ⟨m, w', v, e1, e2, e3⟩ => ⟨m, w', v, ?_, ?_, ?_⟩, h.clean⟩
  · obtain ⟨e, q⟩ := Option.ne_none_iff_exists'.1 (w.mark_settled n); rw [q, ← h.settled q, e1]
  · obtain ⟨e, q⟩ := Option.ne_none_iff_exists'.1 (w.mark_shift n); rw [q, ← h.shift q, e2]
  · obtain ⟨e, q⟩ := Option.ne_none_iff_exists'.1 n; rw [q, ← h.mark q, e3]
theorem Le.doubtOf (h : L.Le L') (w : L.Wf) (n : L.mark a true ≠ none) (w' : Tops) (c : Chal) (V : Vec 6 Fq) :
    L'.doubtOf a w' c V = L.doubtOf a w' c V := by
  simp only [Ledger.doubtOf, h.clean_iff w n]
theorem Clean.mark (h : L.Clean a side) : L.mark a side ≠ none := by obtain ⟨m, w, v, -, -, e⟩ := h; simp [e]
end Ledger
end ExactSeeds.Proof.Reduce
