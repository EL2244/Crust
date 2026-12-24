import Refine.RimeOpen.Proof.Face.List
/-! # link.rs: requests and replies -/
noncomputable section
namespace Rime.Tie.OpenTie.Face
attribute [local instance] plainForm
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime Rime.Encoding
open Common hiding fixed
set_option linter.unusedSectionVars false

/-! ## Lists -/
section
variable {T ι : Type} {P : T → ι → Prop}
theorem vec_at {a : alloc.vec.Vec T} {i : Usize} {x : T} (h : a.val[i.val]? = some x) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) a i = ok x := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 h
  have : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice T) a i ⦃ y => y = a.val[i.val] ⦄ := by
    step as ⟨y, hy⟩
    exact hy
  obtain ⟨y, e, rfl⟩ := spec_imp_exists this
  exact e
theorem slice_at {a : Slice T} {i : Usize} {x : T} (h : a.val[i.val]? = some x) : a.index_usize i = ok x := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 h
  have : a.index_usize i ⦃ y => y = a.val[i.val] ⦄ := by
    step as ⟨y, hy⟩
    exact hy
  obtain ⟨y, e, rfl⟩ := spec_imp_exists this
  exact e
theorem after {α β : Type} {x : Result α} {a : α} {f : α → Result β} {Q : β → Prop} (e : x = ok a) (h : f a ⦃ Q ⦄) : (x >>= f) ⦃ Q ⦄ := by
  rw [e, bind_tc_ok]; exact h
theorem some_at (l : List T) {m : ℕ} (h : m < l.length) : ∃ x, l[m]? = some x := ⟨_, List.getElem?_eq_getElem h⟩
theorem lt_of_at {l : List T} {m : ℕ} {x} (h : l[m]? = some x) : m < l.length := (List.getElem?_eq_some_iff.1 h).1
theorem pairs_at {l : List T} {L : List ι} (h : List.Forall₂ P l L) {m : ℕ} {j} (hj : L[m]? = some j) : ∃ a, l[m]? = some a ∧ P a j := by
  obtain ⟨hm, rfl⟩ := List.getElem?_eq_some_iff.1 hj
  have hl := h.length_eq
  exact ⟨l[m]'(by omega), List.getElem?_eq_getElem _, (List.forall₂_iff_get.1 h).2 m (by omega) hm⟩
theorem pairs_of {l : List T} {L : List ι} (hl : l.length = L.length) (h : ∀ (m : ℕ) a j, l[m]? = some a → L[m]? = some j → P a j) :
    List.Forall₂ P l L :=
  List.forall₂_iff_get.2 ⟨hl, fun m h1 h2 => h m _ _ (List.getElem?_eq_getElem h1) (List.getElem?_eq_getElem h2)⟩
theorem pairs_push {l : List T} {L : List ι} {k : ℕ} {a j} (h : List.Forall₂ P l (L.take k)) (hj : L[k]? = some j) (ha : P a j) :
    List.Forall₂ P (l ++ [a]) (L.take (k + 1)) := by
  rw [List.take_add_one, hj]
  exact List.rel_append h (.cons ha .nil)
theorem pairs_len {l : List T} {L : List ι} {k} (h : List.Forall₂ P l (L.take k)) : l.length ≤ k := by
  rw [h.length_eq]; exact List.length_take_le ..
theorem each_of_pairs {v : List Text} {L : List ι} {f : ι → Bytes} (h : List.Forall₂ (fun (b : Text) j => bytes b.val = f j) v L) : Each v L f := by
  induction h with
  | nil => rfl
  | cons a _ ih => exact congrArg₂ List.cons a ih
end

variable {φ : Fns} {ℓ : Line} {κ : Caps (rowOf ℓ).n} {O : Oracles φ κ} {g : Group (G φ κ)}
theorem slot_at {u : Table ℓ} {v : List Text} {m : ℕ} {j} {b : Text} (hj : (listOf u.signers)[m]? = some j) (hb : v[m]? = some b) : u.slot v j = bytes b.val := by
  rw [Table.slot, entry, idxOf_of_get (listOf_nodup _) hj, owned, List.getD_eq_getElem?_getD, List.getElem?_map, hb]; rfl
theorem signer_at {S : Finset (Fin ℓ.n)} {m : ℕ} {j} (hj : (listOf S)[m]? = some j) : j ∈ S := (rank_listOf hj).1
theorem place_inj {S : Finset (Fin ℓ.n)} {m m' : ℕ} {j} (hj : (listOf S)[m]? = some j) (hj' : (listOf S)[m']? = some j) : m = m' :=
  (rank_listOf hj).2.symm.trans (rank_listOf hj').2
theorem gid_eq {d : link.Desk} {u : Table ℓ} (h : IsDesk O g d u) (y : group.Group) : d.gid = y.gid ↔ dig y.gid = g.gid := by
  rw [← h.gid, ← Sess.dig_inj]
  exact ⟨fun e => by rw [e], fun e => Aeneas.Std.Array.ext _ _ e.symm⟩
/-- The desk with other entries. -/
theorem IsDesk.asks {d : link.Desk} {u : Table ℓ} (h : IsDesk O g d u) (a : alloc.vec.Vec link.Asked) (w : Fin ℓ.n → Wait)
    (hw : List.Forall₂ (fun a j => IsWait O g a j (w j)) a.val (listOf u.signers))
    (one : ∀ j ∈ u.signers, ∀ j' ∈ u.signers, ∀ q q', w j = .due .Pair q → w j' = .due .Pair q' → j = j') :
    IsDesk O g { d with asked := a } { u with waits := some w } :=
  ⟨h.gid, h.t, h.perm, h.order, h.handles, h.whole, h.gone, h.suspects, hw, by
    rintro j j' ⟨hj, _, e, q, hq⟩ ⟨hj', _, e', q', hq'⟩
    cases e; cases e'
    exact one j hj j' hj' q q' hq hq'⟩
theorem IsDesk.pairs {d : link.Desk} {u : Table ℓ} (h : IsDesk O g d u) {w} (hw : u.waits = some w) :
    List.Forall₂ (fun a j => IsWait O g a j (w j)) d.asked.val (listOf u.signers) := by
  have := h.asked; rwa [hw] at this
theorem IsDesk.none {d : link.Desk} {u : Table ℓ} (h : IsDesk O g d u) (hw : u.waits = none) : d.asked.val = [] := by
  have := h.asked; rwa [hw] at this
/-- What an entry answers is what the table says. -/
theorem answers_iff {u : Table ℓ} {w} (hw : u.waits = some w) {j} (hj : j ∈ u.signers) {a : link.Asked} (ha : IsWait O g a j (w j)) (b : List U8) :
    (a.due = true ∧ 64 < b.length ∧ bytes a.head.val <+: bytes b) ↔ u.Answers O g j (bytes b) := by
  unfold Table.Answers
  rw [and_iff_right hj, hw, Rust.bytes_length]
  cases e : w j with
  | due step q =>
    rw [e] at ha
    refine ⟨fun ⟨_, c, p⟩ => ⟨w, rfl, step, q, e, c, ha.2.2.2.1 ▸ p⟩, ?_⟩
    rintro ⟨_, ⟨⟩, step', q', e', c, p⟩
    rw [e] at e'; cases e'
    exact ⟨ha.1, c, ha.2.2.2.1 ▸ p⟩
  | held x =>
    rw [e] at ha
    refine ⟨fun a => absurd (ha.1 ▸ a.1) nofun, ?_⟩
    rintro ⟨_, ⟨⟩, step', q', e', -⟩
    rw [e] at e'; cases e'
theorem step_eq (a b : host.Step) : host.Step.Insts.CoreCmpPartialEqStep.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [host.Step.Insts.CoreCmpPartialEqStep.eq, read_discriminant, host.Step.read_discriminant]

variable [X : rime.Ext] (hℓ : ℓ ∈ lines) {d : link.Desk} {u : Table ℓ} {y : group.Group}
theorem new_wait (hX : Computes φ O) (h : IsDesk O g d u) (l : U16) {j : Fin ℓ.n} (hl : l.val = j.val + 1) (step : host.Step) (q : Slice U8)
    (h0 : q.val ≠ []) (hr : Room q.length) (hr' : step = .Reveal → Room (q.length + 8192)) :
    link.Asked.new d.gid l step q ⦃ a => IsWait O g a j (.due step (bytes q.val)) ⦄ :=
  spec_mono (Host.new_spec hX step hr d.gid l) fun a ⟨h1, h2, h3, h4⟩ =>
    ⟨by rw [h1, decide_eq_true h0], h2, by rw [h3], by rw [h4, h.gid, hl], by simpa [bytes] using h0, fun e => by simpa using hr' e⟩
include hℓ
theorem list_len (h : IsDesk O g d u) : (listOf u.signers).length = ℓ.t := by rw [listOf_length, signers_card hℓ h.perm]
theorem asked_len (h : IsDesk O g d u) : d.asked.val.length = if u.waits.isSome then ℓ.t else 0 := by
  cases hw : u.waits with
  | none => rw [h.none hw]; rfl
  | some w => rw [(h.pairs hw).length_eq, list_len hℓ h]; rfl
theorem members_of {s : U16} (hs : s.val = setNo u.signers) :
    sets.members s ⦃ r => List.Forall₂ (fun (l : U16) (j : Fin ℓ.n) => l.val = j.val + 1) r.val (listOf u.signers) ⦄ := by
  refine spec_mono (members_model (line_sizes hℓ).2.2 hs) fun r hr => ?_
  have hl : r.val.length = (listOf u.signers).length := by simpa [nats] using congrArg List.length hr
  refine pairs_of hl fun m a j ha hj => ?_
  have := congrArg (·[m]?) hr
  simpa [nats, ha, hj] using this
theorem offer_to_spec (hX : Computes φ O) (h : IsDesk O g d u) (l : U16) {j : Fin ℓ.n} (hl : l.val = j.val + 1) (nm : Array U8 32#usize) (tail : Slice U8)
    (ht : tail.val = []) : link.Desk.offer_to d l 0#u8 nm tail ⦃ a =>
      IsWait O g a j (if u.handle j = [] then .due .Offer (key nm).bytes else .held (u.handle j)) ⦄ := by
  have := (line_sizes hℓ).2.2
  have := j.isLt
  have := usize_big
  have slot : link.slot l 0#u8 ⦃ s => s.val = 2 * j.val ⦄ := by
    unfold link.slot
    simp only [lift, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    scalar_tac
  unfold link.Desk.offer_to
  refine spec_bind slot fun s hs => spec_bind (vec_index d.handles s (by rw [h.handles.1]; omega)) fun v hv =>
    spec_bind (alloc.vec.Vec.is_empty_spec _ v) fun b hb => ?_
  have e : bytes v.val = u.handle j := by rw [hv, hs]; exact h.handles.2 j
  have empty : b = true ↔ u.handle j = [] := by rw [hb, List.isEmpty_iff, ← e]; simp [bytes]
  refine Sess.spec_ite (fun c => ?_) fun c => ?_
  · rw [if_pos (empty.1 c)]
    simp only [lift, bind_tc_ok]
    refine spec_bind (pack_join_spec _ _ (by simp [ht]; omega)) fun q hq => ?_
    rw [ht, List.append_nil, to_slice_val] at hq
    have len : q.deref.val.length = 32 := by rw [deref_val, hq]; exact nm.property
    refine spec_mono (new_wait hX h l hl .Offer q.deref (fun z => by rw [z] at len; cases len)
      (by unfold Room; simp only [Slice.length, len]; omega) nofun) fun a ha => ?_
    rwa [deref_val, hq, ← Sess.key_bytes] at ha
  · rw [if_neg (mt empty.2 c), Rust.vec_clone, bind_tc_ok]
    exact (spec_ok _).2 ⟨rfl, nofun, e⟩
theorem offer_spec (hX : Computes φ O) (h : IsDesk O g d u) (hy : dig y.gid = g.gid) (names : Slice (Array U8 32#usize)) (tail : Slice U8)
    (ht : tail.val = []) (hn : names.length = ℓ.t) (hw : u.waits = none) : link.Desk.offer d y 0#u8 names tail ⦃ r d' => r = .Ok () ∧
      IsDesk O g d' { u with gone := ∅, waits := some fun j => (if u.handle j = [] then
        Wait.due .Offer ((names.val.map key).getD ((listOf u.signers).idxOf j) 0).bytes else .held (u.handle j)) } ⦄ := by
  have := line_sizes hℓ
  have := usize_big
  have len := list_len hℓ h
  have hn : names.val.length = ℓ.t := hn
  unfold link.Desk.offer
  rw [array_ne, bind_tc_ok, if_neg (by simpa using (gid_eq h y).2 hy), if_neg (by have := h.t; scalar_tac)]
  refine spec_bind (alloc.vec.Vec.is_empty_spec _ d.asked) fun b hb => ?_
  rw [if_pos (by rw [hb, h.none hw]; rfl)]
  refine spec_bind (signers_spec hℓ h) fun s hs => spec_bind (members_of hℓ hs) fun ms hm => ?_
  have ml := hm.length_eq
  unfold link.Desk.offer_loop
  refine spec_bind (Pₘ := fun r : alloc.vec.Vec link.Asked => List.Forall₂ (fun a j => IsWait O g a j (if u.handle j = [] then
      Wait.due .Offer ((names.val.map key).getD ((listOf u.signers).idxOf j) 0).bytes else .held (u.handle j))) r.val (listOf u.signers))
    (index_loop _ (fun k (r : alloc.vec.Vec link.Asked) => List.Forall₂ (fun a j => IsWait O g a j (if u.handle j = [] then
      Wait.due .Offer ((names.val.map key).getD ((listOf u.signers).idxOf j) 0).bytes else .held (u.handle j))) r.val ((listOf u.signers).take k))
      _ _ _ _ (by simp) (by simp) ?_ ?_) fun r hr => (spec_ok _).2 ⟨rfl, ?_⟩
  · intro i it it' x hi e hx
    have hi : i.val < ℓ.t := by scalar_tac
    obtain ⟨j, hj⟩ := some_at (listOf u.signers) (m := i.val) (by omega)
    obtain ⟨l, hl, el⟩ := pairs_at hm hj
    obtain ⟨a, ha⟩ := some_at names.val (m := i.val) (by omega)
    have := pairs_len hx
    unfold link.Desk.offer_loop.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp only [bind_tc_ok]
    refine after (vec_at hl) (after (slice_at ha) (spec_bind (offer_to_spec hℓ hX h l el a tail ht) fun z hz =>
      spec_bind (alloc.vec.Vec.push_spec _ _ (by scalar_tac)) fun x' hx' => (spec_ok _).2 ⟨_, rfl, ?_⟩))
    rw [hx']
    refine pairs_push hx hj ?_
    rwa [idxOf_of_get (listOf_nodup _) hj, List.getD_eq_getElem?_getD, List.getElem?_map, ha]
  · intro it it' x e hx
    unfold link.Desk.offer_loop.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by scalar_tac)] at hx⟩
  · have k := h.asks r _ hr fun j _ j' _ q q' a _ => by split_ifs at a; cases a
    exact ⟨k.gid, k.t, k.perm, k.order, k.handles, k.whole, by ext j; simp [parts], k.suspects, k.asked, k.one⟩
theorem offer_refused (h : IsDesk O g d u) (names : Slice (Array U8 32#usize)) (mode tail) (hn : dig y.gid ≠ g.gid ∨ u.waits.isSome ∨ names.length ≠ ℓ.t) :
    link.Desk.offer d y mode names tail = ok (.Err .Refused, d) := by
  unfold link.Desk.offer
  rw [array_ne, bind_tc_ok]
  by_cases c : d.gid = y.gid
  swap; · rw [if_pos (by simpa using c)]
  rw [if_neg (by simpa using c)]
  by_cases n : names.length = ℓ.t
  swap; · rw [if_pos (by have := h.t; scalar_tac)]
  rw [if_neg (by have := h.t; scalar_tac)]
  obtain ⟨b, e, hb⟩ := spec_imp_exists (alloc.vec.Vec.is_empty_spec Global d.asked)
  have len := asked_len hℓ h
  rw [if_pos ((hn.resolve_left (not_not.2 ((gid_eq h y).1 c))).resolve_right (not_not.2 n))] at len
  have two := (line_sizes hℓ).1
  rw [e, bind_tc_ok, if_neg (by rw [hb, List.isEmpty_iff]; intro z; rw [z, List.length_nil] at len; omega)]
theorem ask_spec (hX : Computes φ O) (h : IsDesk O g d u) (step : host.Step) (hs : step ≠ .Pair) (v : Slice Text) (hv : v.length = ℓ.t)
    (hq : ∀ b ∈ v.val, b.val ≠ [] ∧ Room (b.val.length + 8192)) :
    link.Desk.ask d step v ⦃ d' => IsDesk O g d' { u with waits := some fun j => .due step (u.slot v.val j) } ⦄ := by
  have := line_sizes hℓ
  have := usize_big
  have len := list_len hℓ h
  have hv : v.val.length = ℓ.t := hv
  unfold link.Desk.ask
  refine spec_bind (signers_spec hℓ h) fun s hs => spec_bind (members_of hℓ hs) fun ms hm => ?_
  have ml := hm.length_eq
  unfold link.Desk.ask_loop
  refine spec_bind (Pₘ := fun r : link.Desk × alloc.vec.Vec link.Asked => r.1 = d ∧
      List.Forall₂ (fun a j => IsWait O g a j (.due step (u.slot v.val j))) r.2.val (listOf u.signers))
    (index_loop _ (fun k (r : alloc.vec.Vec link.Asked) =>
      List.Forall₂ (fun a j => IsWait O g a j (.due step (u.slot v.val j))) r.val ((listOf u.signers).take k)) _ _ _ _ (by simp) (by simp) ?_ ?_) ?_
  · intro i it it' x hi e hx
    have hi : i.val < ℓ.t := by scalar_tac
    obtain ⟨j, hj⟩ := some_at (listOf u.signers) (m := i.val) (by omega)
    obtain ⟨l, hl, el⟩ := pairs_at hm hj
    obtain ⟨b, hb⟩ := some_at v.val (m := i.val) (by omega)
    obtain ⟨b0, b1⟩ := hq b (List.mem_of_getElem? hb)
    have := pairs_len hx
    unfold link.Desk.ask_loop.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp only [bind_tc_ok]
    refine after (vec_at hl) (after (slice_at hb) ?_)
    refine spec_bind (new_wait hX h l el step b.deref (by simpa using b0) (by unfold Room at b1 ⊢; simp; omega) fun _ => by simpa using b1)
      fun z hz => spec_bind (alloc.vec.Vec.push_spec _ _ (by scalar_tac)) fun x' hx' => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hx']
    refine pairs_push hx hj ?_
    rwa [slot_at hj hb, ← deref_val]
  · intro it it' x e hx
    unfold link.Desk.ask_loop.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, by rwa [List.take_of_length_le (by scalar_tac)] at hx⟩
  · rintro ⟨d', r⟩ ⟨rfl, hr⟩
    exact (spec_ok _).2 (h.asks r _ hr fun j _ j' _ q q' a _ => by cases a; exact absurd rfl hs)
theorem rest_spec (h : IsDesk O g d u) : link.Desk.rest d ⦃ d' => IsDesk O g d' { u with waits := none } ⦄ :=
  (spec_ok _).2 ⟨h.gid, h.t, h.perm, h.order, h.handles, h.whole, h.gone, h.suspects, rfl, fun _ _ ⟨_, _, e, _⟩ => nomatch e⟩
omit hℓ X in
/-- The entries after a write at the place of j. -/
theorem pairs_set {S : Finset (Fin ℓ.n)} {l : List link.Asked} {w : Fin ℓ.n → Wait} (h : List.Forall₂ (fun a j => IsWait O g a j (w j)) l (listOf S))
    {m : ℕ} {j} (hj : (listOf S)[m]? = some j) {a z} (ha : IsWait O g a j z) :
    List.Forall₂ (fun a i => IsWait O g a i (if i = j then z else w i)) (l.set m a) (listOf S) := by
  refine pairs_of (by rw [List.length_set, h.length_eq]) fun k b i hb hi => ?_
  by_cases c : i = j
  · subst c
    obtain rfl := place_inj hi hj
    rw [List.getElem?_set_self (by rw [h.length_eq]; exact lt_of_at hj)] at hb
    cases hb; rwa [if_pos rfl]
  · rw [List.getElem?_set_ne fun e => c (by subst e; exact Option.some.inj (hi.symm.trans hj))] at hb
    obtain ⟨b', e, hb'⟩ := pairs_at h hi
    cases hb.symm.trans e; rwa [if_neg c]
omit hℓ in
theorem write_spec (v : alloc.vec.Vec link.Asked) (m : Usize) (hm : m.val < v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice link.Asked) v m ⦃ _ back => ∀ a, (back a).val = v.val.set m.val a ⦄ := by
  step as ⟨x, back, hx, hb⟩
  rw [hb]; simp
theorem hold_spec (h : IsDesk O g d u) {w} (hw : u.waits = some w) (m : Usize) {j} (hj : (listOf u.signers)[m.val]? = some j) (hp : ¬ u.Peer j)
    (v : Text) : link.Desk.hold d m v ⦃ d' => IsDesk O g d' { u with waits := some fun l => if l = j then .held (bytes v.val) else w l } ⦄ := by
  obtain ⟨a, ha, wa⟩ := pairs_at (h.pairs hw) hj
  have step : a.step ≠ .Pair := by
    cases e : w j with
    | due s q => rw [e] at wa; exact fun c => hp ⟨signer_at hj, w, hw, q, by rw [e, ← wa.2.1, c]⟩
    | held x => rw [e] at wa; exact wa.2.1
  unfold link.Desk.hold link.Asked.held
  rw [vec_at ha]; simp only [bind_tc_ok]
  refine spec_bind (write_spec d.asked m (lt_of_at ha)) ?_
  rintro ⟨_, back⟩ hb
  refine (spec_ok _).2 (h.asks _ _ ?_ fun i hi i' hi' q q' c c' => ?_)
  · rw [hb]; exact pairs_set (h.pairs hw) hj ⟨rfl, step, rfl⟩
  · split_ifs at c c'
    exact h.one i i' ⟨hi, w, hw, q, c⟩ ⟨hi', w, hw, q', c'⟩
theorem mute_spec (h : IsDesk O g d u) (s : U16) : link.Desk.mute d s ⦃ d' =>
    IsDesk O g d' { u with waits := u.waits.map fun w j => if j ∈ parts ℓ s then .held [] else w j } ⦄ := by
  have len := list_len hℓ h
  have al := asked_len hℓ h
  unfold link.Desk.mute
  refine spec_bind (signers_spec hℓ h) fun t ht => spec_bind (members_of hℓ ht) fun ms hm => ?_
  unfold link.Desk.mute_loop
  cases hw : u.waits with
  | none =>
    rw [hw] at al
    refine spec_bind (Pₘ := fun r : alloc.vec.Vec link.Asked => r.val = [])
      (index_loop _ (fun _ (r : alloc.vec.Vec link.Asked) => r.val = []) _ _ _ _ (by simp) (h.none hw) ?_ ?_) fun r hr => (spec_ok _).2
        ⟨h.gid, h.t, h.perm, h.order, h.handles, h.whole, h.gone, h.suspects, hr, fun _ _ ⟨_, _, e, _⟩ => nomatch e⟩
    · intro i it it' x hi
      exact absurd hi (by simp at al; scalar_tac)
    · intro it it' x e hx
      unfold link.Desk.mute_loop.body
      dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp only [bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hx⟩
  | some w =>
    rw [hw] at al
    replace al : d.asked.val.length = ℓ.t := al
    refine spec_bind (Pₘ := fun r : alloc.vec.Vec link.Asked => List.Forall₂ (fun a j => IsWait O g a j
        (if j ∈ parts ℓ s then .held [] else w j)) r.val (listOf u.signers))
      (index_loop _ (fun k (r : alloc.vec.Vec link.Asked) => List.Forall₂ (fun a j => IsWait O g a j
        (if j ∈ parts ℓ s ∧ rank u.signers j < k then .held [] else w j)) r.val (listOf u.signers)) _ _ _ _ (by simp) (by simpa using h.pairs hw) ?_ ?_)
      fun r hr => (spec_ok _).2 (h.asks r _ hr fun i hi i' hi' q q' c c' => ?_)
    · intro i it it' x hi e hx
      have hi : i.val < ℓ.t := by scalar_tac
      obtain ⟨j, hj⟩ := some_at (listOf u.signers) (m := i.val) (by omega)
      obtain ⟨l, hl, el⟩ := pairs_at hm hj
      have rj := (rank_listOf hj).2
      have mem : (decide (1 ≤ l.val) && s.val.testBit (l.val - 1)) = true ↔ j ∈ parts ℓ s := by rw [el]; simp [parts]
      have other (k : ℕ) (j') (hk : (listOf u.signers)[k]? = some j') (n : j' ≠ j ∨ j ∉ parts ℓ s) :
          (j' ∈ parts ℓ s ∧ rank u.signers j' < i.val + 1) ↔ (j' ∈ parts ℓ s ∧ rank u.signers j' < i.val) := by
        refine and_congr_right fun p => ⟨fun c => lt_of_le_of_ne (by omega) fun z => ?_, fun c => by omega⟩
        have r' := (rank_listOf hk).2
        obtain rfl : j' = j := Option.some.inj (hk.symm.trans (by rw [← r', z]; exact hj))
        exact n.elim (· rfl) (· p)
      unfold link.Desk.mute_loop.body
      dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp only [bind_tc_ok]
      refine after (vec_at hl) (spec_bind (has_spec s l) fun b hb => Sess.spec_ite (fun c => ?_) fun c => (spec_ok _).2 ⟨_, rfl, ?_⟩)
      · unfold link.Asked.held
        simp only [bind_tc_ok]
        refine spec_bind (write_spec x i (by rw [hx.length_eq]; omega)) ?_
        rintro ⟨_, back⟩ hback
        refine (spec_ok _).2 ⟨_, rfl, ?_⟩
        rw [hback]
        have set := pairs_set hx hj (a := ⟨false, .Offer, alloc.vec.Vec.new U8, Array.repeat 64#usize 0#u8⟩) (z := .held []) ⟨rfl, nofun, rfl⟩
        refine pairs_of set.length_eq fun k a j' ha hk => ?_
        obtain ⟨a', e', wa⟩ := pairs_at set hk
        cases ha.symm.trans e'
        by_cases z : j' = j
        · subst z; rw [if_pos rfl] at wa; rwa [if_pos ⟨mem.1 (hb ▸ c), by omega⟩]
        · rw [if_neg z] at wa; simpa only [other k j' hk (.inl z)] using wa
      · refine pairs_of hx.length_eq fun k a j' ha hk => ?_
        obtain ⟨a', e', wa⟩ := pairs_at hx hk
        cases ha.symm.trans e'
        simpa only [other k j' hk (.inr fun p => c (hb ▸ mem.2 p))] using wa
    · intro it it' x e hx
      unfold link.Desk.mute_loop.body
      dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp only [bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, pairs_of hx.length_eq fun k a j ha hk => ?_⟩
      obtain ⟨a', e', wa⟩ := pairs_at hx hk
      cases ha.symm.trans e'
      have : rank u.signers j < d.asked.len.val := by have := lt_of_at hk; rw [(rank_listOf hk).2]; scalar_tac
      simpa only [this, and_true] using wa
    · dsimp only at c c'
      split_ifs at c c'
      exact h.one i i' ⟨hi, w, hw, q, c⟩ ⟨hi', w, hw, q', c'⟩
theorem requests_spec (h : IsDesk O g d u) {w} (hw : u.waits = some w) :
    link.Desk.requests d ⦃ out => u.Lists out.val fun j => (w j).request ⦄ := by
  have := line_sizes hℓ
  have := usize_big
  have len := list_len hℓ h
  have al := (h.pairs hw).length_eq
  unfold link.Desk.requests link.Desk.requests_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec Text) =>
    List.Forall₂ (fun (b : Text) j => bytes b.val = (w j).request) r.val ((listOf u.signers).take k)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' x hi e hx
    obtain ⟨j, hj⟩ := some_at (listOf u.signers) (m := i.val) (by scalar_tac)
    obtain ⟨a, ha, wa⟩ := pairs_at (h.pairs hw) hj
    have := pairs_len hx
    have := lt_of_at hj
    unfold link.Desk.requests_loop.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp only [bind_tc_ok]
    refine after (vec_at ha) ?_
    cases z : w j with
    | due s q =>
      rw [z] at wa
      rw [if_pos wa.1]
      refine after (vec_at ha) (after (Rust.vec_clone _) ?_)
      refine spec_bind (alloc.vec.Vec.push_spec _ _ (by scalar_tac)) fun x' hx' => (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [hx']; exact pairs_push hx hj (by rw [z]; exact wa.2.2.1)
    | held b =>
      rw [z] at wa
      rw [if_neg (by rw [wa.1]; nofun)]
      refine spec_bind (alloc.vec.Vec.push_spec _ _ (by scalar_tac)) fun x' hx' => (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [hx']; exact pairs_push hx hj (by rw [z]; rfl)
  · intro it it' x e hx
    unfold link.Desk.requests_loop.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, each_of_pairs (by rwa [List.take_of_length_le (by scalar_tac)] at hx)⟩
theorem answers_spec (h : IsDesk O g d u) (j : U16) (b : Slice U8) : link.Desk.answers d y j b ⦃ a => a = true ↔
    dig y.gid = g.gid ∧ ∃ i : Fin ℓ.n, j.val = i.val + 1 ∧ u.Answers O g i (bytes b.val) ⦄ := by
  unfold link.Desk.answers
  refine spec_bind (signers_spec hℓ h) fun s hs => spec_bind (Rime.Tie.place_spec s j) fun m hm => ?_
  rw [array_eq, bind_tc_ok]
  refine Sess.spec_ite (fun c => ?_) fun c => (spec_ok _).2 (iff_of_false nofun fun a => c (decide_eq_true ((gid_eq h y).2 a.1)))
  rw [and_iff_right ((gid_eq h y).1 (of_decide_eq_true c))]
  refine spec_bind (has_spec s j) fun z hz => Sess.spec_ite (fun c => ?_) fun c => (spec_ok _).2 (iff_of_false nofun ?_)
  swap
  · rintro ⟨i, hi, a, -⟩
    exact c (hz.trans ((IsSet.bit hs hi).trans (decide_eq_true a)))
  rw [hz, Bool.and_eq_true, decide_eq_true_iff, hs, testBit_setNo] at c
  obtain ⟨c1, c2, c3⟩ := c
  have hi : j.val = (⟨j.val - 1, c2⟩ : Fin ℓ.n).val + 1 := by simp; omega
  generalize (⟨j.val - 1, c2⟩ : Fin ℓ.n) = i at c3 hi
  have one : (∃ i' : Fin ℓ.n, j.val = i'.val + 1 ∧ u.Answers O g i' (bytes b.val)) ↔ u.Answers O g i (bytes b.val) :=
    ⟨fun ⟨i', e, a⟩ => (Fin.ext (by omega) : i' = i) ▸ a, fun a => ⟨i, hi, a⟩⟩
  rw [hs, hi, Nat.add_sub_cancel, ones_rank] at hm
  have hj := hm ▸ listOf_rank c3
  rw [one]
  cases hw : u.waits with
  | none =>
    rw [if_neg (by have := h.none hw; simp [this])]
    exact (spec_ok _).2 (iff_of_false nofun fun ⟨_, _, e, _⟩ => by rw [hw] at e; cases e)
  | some w =>
    obtain ⟨a, ha, wa⟩ := pairs_at (h.pairs hw) hj
    rw [if_pos (by have := lt_of_at ha; scalar_tac), vec_at ha, bind_tc_ok]
    exact spec_mono (Host.answers_spec a b) fun r hr => hr.trans (answers_iff hw c3 wa b.val)
theorem take_spec (h : IsDesk O g d u) (v : Slice Text) : link.Desk.take d y v ⦃ r =>
    if dig y.gid = g.gid ∧ u.Fits O g v.val then Gives r (fun w => u.Holds w.deref (u.value v.val)) else r = .Err .Refused ⦄ := by
  have := line_sizes hℓ
  have := usize_big
  have len := list_len hℓ h
  have al := asked_len hℓ h
  unfold link.Desk.take
  rw [array_ne, bind_tc_ok]
  refine Sess.spec_ite (fun c => (spec_ok _).2 ((if_neg fun a => of_decide_eq_true c ((gid_eq h y).2 a.1)).mpr rfl)) fun c => ?_
  have hy : dig y.gid = g.gid := (gid_eq h y).1 (by simpa using c)
  refine Sess.spec_ite (fun c => (spec_ok _).2 ((if_neg fun a => ?_).mpr rfl)) fun c => ?_
  · have := a.2.1; scalar_tac
  have vl : v.val.length = d.asked.val.length := by scalar_tac
  cases hw : u.waits with
  | none =>
    have v0 : v.val = [] := List.eq_nil_of_length_eq_zero (by rw [vl, h.none hw]; rfl)
    unfold link.Desk.take_loop
    refine spec_bind (Pₘ := fun r : alloc.vec.Vec Text × Bool => r.1.val = [] ∧ r.2 = true)
      (index_loop _ (fun _ (r : alloc.vec.Vec Text × Bool) => r.1.val = [] ∧ r.2 = true) _ _ _ _ (by simp) ⟨rfl, rfl⟩ ?_ ?_) ?_
    · intro i _ _ _ hi; simp [v0] at hi
    · rintro it it' ⟨x, f⟩ e hx
      unfold link.Desk.take_loop.body
      dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp only [bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hx⟩
    · rintro ⟨x, f⟩ ⟨hx, rfl⟩
      refine (spec_ok _).2 ((if_pos ⟨hy, by rw [v0, hw]; rfl, fun j _ => .inl (by rw [v0]; rfl)⟩).mpr ⟨_, rfl, ?_⟩)
      unfold Table.Holds; rw [hw]; exact (deref_val _).trans hx
  | some w =>
    have pl := (h.pairs hw).length_eq
    have lv : (Slice.len v).val = v.val.length := by simp
    unfold link.Desk.take_loop
    refine spec_bind (Pₘ := fun r : alloc.vec.Vec Text × Bool => u.Lists r.1.val (u.value v.val) ∧
        (r.2 = true ↔ ∀ j ∈ u.signers, u.slot v.val j = [] ∨ u.Answers O g j (u.slot v.val j)))
      (index_loop _ (fun k (r : alloc.vec.Vec Text × Bool) =>
        List.Forall₂ (fun (b : Text) j => bytes b.val = u.value v.val j) r.1.val ((listOf u.signers).take k) ∧
        (r.2 = true ↔ ∀ j ∈ (listOf u.signers).take k, u.slot v.val j = [] ∨ u.Answers O g j (u.slot v.val j))) _ _ _ _ (Nat.zero_le _) ⟨.nil, iff_of_true rfl nofun⟩ ?_ ?_) ?_
    · rintro i it it' ⟨x, f⟩ hi e ⟨hx, hf⟩
      obtain ⟨j, hj⟩ := some_at (listOf u.signers) (m := i.val) (by omega)
      obtain ⟨a, ha, wa⟩ := pairs_at (h.pairs hw) hj
      obtain ⟨b, hb⟩ := some_at v.val (m := i.val) (by omega)
      have : x.val.length ≤ i.val := pairs_len hx
      have := lt_of_at hj
      unfold link.Desk.take_loop.body
      dsimp only at hx hf ⊢; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp only [bind_tc_ok]
      refine after (vec_at ha) (after (slice_at hb) (spec_bind (Host.fits_spec a b.deref) fun z hz => after (vec_at ha) (after (slice_at hb)
        (spec_bind (Host.value_spec a b.deref) fun p hp => spec_bind (alloc.vec.Vec.push_spec _ _ (by omega)) fun x' hx' =>
          (spec_ok _).2 ⟨_, rfl, ?_, ?_⟩))))
      · dsimp only; rw [hx']
        refine pairs_push hx hj ?_
        rw [hp, Table.value, hw, Option.elim_some, slot_at hj hb, deref_val]
        cases e : w j with
        | due s q => rw [e] at wa; rw [if_pos wa.1]; simp [bytes]
        | held x => rw [e] at wa; rw [if_neg (by rw [wa.1]; nofun)]; exact wa.2.2
      · dsimp only
        rw [show (alloc.vec.Vec.deref b).length = b.val.length by simp, deref_val, answers_iff hw (signer_at hj) wa b.val] at hz
        rw [Bool.and_eq_true, hf, hz, List.take_add_one, hj, List.forall_mem_append]
        simp [slot_at hj hb, bytes]
    · rintro it it' ⟨x, f⟩ e ⟨hx, hf⟩
      unfold link.Desk.take_loop.body
      dsimp only at hx hf ⊢; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp only [bind_tc_ok]
      rw [List.take_of_length_le (by omega)] at hx hf
      exact (spec_ok _).2 ⟨_, rfl, each_of_pairs hx, by simpa only [mem_listOf] using hf⟩
    · rintro ⟨x, f⟩ ⟨hx, hf⟩
      dsimp only at hx hf ⊢
      refine Sess.spec_ite (fun c => (spec_ok _).2 ((if_pos ⟨hy, vl.trans al, hf.1 c⟩).mpr ⟨_, rfl, ?_⟩))
        fun c => (spec_ok _).2 ((if_neg fun a => c (hf.2 a.2.2)).mpr rfl)
      unfold Table.Holds; rw [hw]; exact (if_pos rfl).mpr (by rw [deref_val]; exact hx)
/-- Early without its clause on the batch. -/
def Due (O : Oracles φ κ) (g : Group (G φ κ)) (u : Table ℓ) (own : U16) (b : Bytes) (i j : Fin ℓ.n) (q : Bytes) : Prop :=
  u.signers = {i, j} ∧ i ≠ j ∧ own.val = i.val + 1 ∧ (∃ w ∈ u.waits, (∃ q', w i = .due .Reveal q') ∧ w j = .due .Reveal q) ∧ (b = [] ∨ u.Answers O g i b)
omit hℓ X in
/-- In a set of two, the other member stands at the other place. -/
theorem other_place {S : Finset (Fin ℓ.n)} {i j : Fin ℓ.n} (hS : S = {i, j}) (hij : i ≠ j) {m : ℕ} (hi : (listOf S)[m]? = some i) :
    m ≤ 1 ∧ (listOf S)[1 - m]? = some j := by
  have len : (listOf S).length = 2 := by rw [listOf_length, hS, Finset.card_pair hij]
  have := lt_of_at hi
  have hj := listOf_rank (S := S) (j := j) (by simp [hS])
  have := lt_of_at hj
  have ne : rank S j ≠ m := fun e => hij (Option.some.inj (hi.symm.trans (e ▸ hj)))
  exact ⟨by omega, (show rank S j = 1 - m by omega) ▸ hj⟩
omit hℓ X in
theorem pair_of {S : Finset (Fin ℓ.n)} (len : (listOf S).length = 2) {i j : Fin ℓ.n} {m : ℕ} (hi : (listOf S)[m]? = some i)
    (hj : (listOf S)[1 - m]? = some j) : S = {i, j} ∧ i ≠ j := by
  have := lt_of_at hi
  refine ⟨?_, fun e => by subst e; have := place_inj hi hj; omega⟩
  ext k
  rw [Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun hk => ?_, fun a => a.elim (· ▸ signer_at hi) (· ▸ signer_at hj)⟩
  have r := listOf_rank hk
  have := lt_of_at r
  by_cases c : rank S k = m
  · exact .inl (Option.some.inj ((c ▸ r).symm.trans hi))
  · exact .inr (Option.some.inj (((show rank S k = 1 - m by omega) ▸ r).symm.trans hj))
omit hℓ X in
theorem due_iff {a : link.Asked} {j : Fin ℓ.n} {z : Wait} (ha : IsWait O g a j z) (s : host.Step) : (a.due = true ∧ a.step = s) ↔ ∃ q, z = .due s q := by
  cases z with
  | due s' q => exact ⟨fun c => ⟨q, by rw [← c.2, ha.2.1]⟩, fun ⟨_, e⟩ => by cases e; exact ⟨ha.1, ha.2.1⟩⟩
  | held x => exact ⟨fun c => absurd (ha.1 ▸ c.1) nofun, nofun⟩
theorem early_spec (h : IsDesk O g d u) (own : U16) (b : Slice U8) : link.Desk.early d y own b ⦃ r =>
    ((dig y.gid ≠ g.gid ∨ ∀ i j q, ¬ Due O g u own (bytes b.val) i j q) → r = .Err .Refused) ∧
    (dig y.gid = g.gid → ∀ i j q, Due O g u own (bytes b.val) i j q → Gives r fun e => (listOf u.signers)[e.at.val]? = some i ∧
      e.value.val = b.val.drop 64 ∧ bytes e.request.val = q ∧ q ≠ [] ∧ Room (q.length + 8192)) ⦄ := by
  have len := list_len hℓ h
  have al := asked_len hℓ h
  have no (c : dig y.gid = g.gid → ∀ i j q, ¬ Due O g u own (bytes b.val) i j q) : (ok (.Err .Refused) : Result (Res link.Early)) ⦃ r =>
      ((dig y.gid ≠ g.gid ∨ ∀ i j q, ¬ Due O g u own (bytes b.val) i j q) → r = .Err .Refused) ∧
      (dig y.gid = g.gid → ∀ i j q, Due O g u own (bytes b.val) i j q → Gives r fun e => (listOf u.signers)[e.at.val]? = some i ∧
        e.value.val = b.val.drop 64 ∧ bytes e.request.val = q ∧ q ≠ [] ∧ Room (q.length + 8192)) ⦄ :=
    (spec_ok _).2 ⟨fun _ => rfl, fun e i j q a => absurd a (c e i j q)⟩
  unfold link.Desk.early
  refine Sess.spec_ite (fun c => no ?_) fun c => ?_
  · rintro - i j q ⟨hS, hij, -, ⟨w, hw, -⟩, -⟩
    rw [show u.waits = some w from hw] at al
    rw [listOf_length, hS, Finset.card_pair hij] at len
    have : d.asked.val.length = 2 := al.trans len.symm
    scalar_tac
  have two : d.asked.val.length = 2 := by scalar_tac
  obtain ⟨w, hw⟩ : ∃ w, u.waits = some w := by
    cases e : u.waits with
    | none => rw [h.none e] at two; cases two
    | some w => exact ⟨w, rfl⟩
  have pl := (h.pairs hw).length_eq
  refine spec_bind (signers_spec hℓ h) fun s hs => spec_bind (has_spec s own) fun z hz => Sess.spec_ite (fun c => ?_) fun c => no ?_
  swap
  · rintro - i j q ⟨hS, -, ho, -⟩
    exact c (hz.trans ((IsSet.bit hs ho).trans (decide_eq_true (by simp [hS]))))
  rw [hz, Bool.and_eq_true, decide_eq_true_iff, hs, testBit_setNo] at c
  obtain ⟨c1, c2, c3⟩ := c
  have ho : own.val = (⟨own.val - 1, c2⟩ : Fin ℓ.n).val + 1 := by simp; omega
  generalize (⟨own.val - 1, c2⟩ : Fin ℓ.n) = i at c3 ho
  rw [array_ne, bind_tc_ok]
  refine Sess.spec_ite (fun c => no fun e => absurd ((gid_eq h y).2 e) (of_decide_eq_true c)) fun c => ?_
  have hy : dig y.gid = g.gid := (gid_eq h y).1 (by simpa using c)
  refine spec_bind (signers_spec hℓ h) fun s hs => spec_bind (place_model hs ho) fun m hm => ?_
  have hi := hm ▸ listOf_rank c3
  have := lt_of_at hi
  obtain ⟨a, ha, wa⟩ := pairs_at (h.pairs hw) hi
  refine after (vec_at ha) ?_
  step as ⟨m', hm'⟩
  replace hm' : m'.val = 1 - m.val := by scalar_tac
  obtain ⟨j, hj⟩ := some_at (listOf u.signers) (m := 1 - m.val) (by omega)
  obtain ⟨a', ha', wa'⟩ := pairs_at (h.pairs hw) hj
  obtain ⟨hS, hij⟩ := pair_of (by omega) hi hj
  have due (i' j' q) : Due O g u own (bytes b.val) i' j' q ↔ i' = i ∧ j' = j ∧ (a.due = true ∧ a.step = .Reveal) ∧ w j = .due .Reveal q ∧
      (b.val = [] ∨ a.due = true ∧ 64 < b.length ∧ bytes a.head.val <+: bytes b.val) := by
    rw [due_iff wa, show b.length = b.val.length from rfl, answers_iff hw c3 wa]
    constructor
    · rintro ⟨hS', hij', ho', ⟨_, e, p1, p2⟩, p3⟩
      obtain rfl : i' = i := Fin.ext (by omega)
      obtain rfl : j' = j := Option.some.inj ((other_place hS' hij' hi).2.symm.trans hj)
      cases hw.symm.trans e
      exact ⟨rfl, rfl, p1, p2, by simpa [bytes] using p3⟩
    · rintro ⟨rfl, rfl, p1, p2, p3⟩
      exact ⟨hS, hij, ho, ⟨w, hw, p1, p2⟩, p3.imp_left fun e => by rw [e]; rfl⟩
  refine after (vec_at (hm' ▸ ha')) (Sess.spec_ite (fun d1 => Sess.spec_ite (fun d2 => ?_) fun d2 => no fun _ i' j' q x => ?_)
    fun d1 => no fun _ i' j' q x => d1 ((due ..).1 x).2.2.1.1)
  swap
  · exact d2 ((due_iff wa' _).2 ⟨q, ((due ..).1 x).2.2.2.1⟩).1
  refine after (step_eq ..) (Sess.spec_ite (fun d3 => after (step_eq ..) (Sess.spec_ite (fun d4 => ?_) fun d4 => no fun _ i' j' q x => ?_))
    fun d3 => no fun _ i' j' q x => d3 (decide_eq_true ((due ..).1 x).2.2.1.2))
  swap
  · exact d4 (decide_eq_true ((due_iff wa' _).2 ⟨q, ((due ..).1 x).2.2.2.1⟩).2)
  refine spec_bind (Host.fits_spec a b) fun f hf => Sess.spec_ite (fun d5 => ?_) fun d5 => no fun _ i' j' q x => d5 (hf.2 ((due ..).1 x).2.2.2.2)
  obtain ⟨q, hq⟩ := (due_iff wa' .Reveal).1 ⟨d2, of_decide_eq_true d4⟩
  refine spec_bind (Host.value_spec a b) fun v hv => after (Rust.vec_clone _) ((spec_ok _).2 ⟨fun c => ?_, fun _ i' j' q' x => ?_⟩)
  · exact absurd ((due i j q).2 ⟨rfl, rfl, ⟨d1, of_decide_eq_true d3⟩, hq, hf.1 d5⟩) (c.resolve_left (not_not.2 hy) i j q)
  · obtain ⟨rfl, rfl, -, e, -⟩ := (due ..).1 x
    rw [e] at wa'
    exact ⟨_, rfl, hi, by rw [hv, if_pos d1], wa'.2.2.1, wa'.2.2.2.2.1, wa'.2.2.2.2.2 rfl⟩
theorem pair_spec (hX : Computes φ O) (h : IsDesk O g d u) {own b i j q} (hd : Due O g u own b i j q) (e : link.Early)
    (he : (listOf u.signers)[e.at.val]? = some i) (c : Slice U8) (hc : c.val ≠ [] ∧ Room c.length) : link.Desk.pair d e c ⦃ d' =>
      IsDesk O g d' { u with waits := some fun l => if l = i then .held (bytes e.value.val) else .due .Pair (bytes c.val) } ⦄ := by
  obtain ⟨hS, hij, -, ⟨w, hw, ⟨q', wi⟩, wj⟩, -⟩ := hd
  replace hw : u.waits = some w := hw
  obtain ⟨le, hj⟩ := other_place hS hij he
  have mem (k) (hk : k ∈ u.signers) : k = i ∨ k = j := by simpa [hS] using hk
  unfold link.Desk.pair
  have sub : (1#usize - e.at : Result Usize) ⦃ m => m.val = 1 - e.at.val ⦄ := by
    step as ⟨m, hm⟩
    scalar_tac
  refine spec_bind sub fun m hm => ?_
  refine spec_bind (member_spec hℓ h m (hm ▸ hj)) fun l hl => spec_bind (new_wait hX h l hl .Pair c hc.1 hc.2 nofun) fun a ha => ?_
  refine spec_bind sub fun m' hm' => ?_
  refine spec_bind (write_spec d.asked m' (by rw [(h.pairs hw).length_eq, hm']; exact lt_of_at hj)) ?_
  rintro ⟨_, back⟩ hb
  have k := h.asks (back a) (fun l => if l = j then .due .Pair (bytes c.val) else w l) (by rw [hb, hm']; exact pairs_set (h.pairs hw) hj ha)
    fun k hk k' hk' p p' x x' => by
      have sole (k p) (hk : k ∈ u.signers) (x : (if k = j then Wait.due .Pair (bytes c.val) else w k) = .due .Pair p) : k = j :=
        (mem k hk).resolve_left fun z => by subst z; rw [if_neg hij, wi] at x; cases x
      exact (sole k p hk x).trans (sole k' p' hk' x').symm
  refine spec_mono (hold_spec hℓ k rfl e.at he ?_ e.value) fun d' k' => ?_
  · rintro ⟨-, _, ⟨⟩, p, x⟩
    cases wi.symm.trans ((if_neg hij).symm.trans x)
  · refine ⟨k'.gid, k'.t, k'.perm, k'.order, k'.handles, k'.whole, k'.gone, k'.suspects, ?_, ?_⟩
    · refine pairs_of (k'.pairs rfl).length_eq fun n z l hz hl => ?_
      obtain ⟨z', hz', p⟩ := pairs_at (k'.pairs rfl) hl
      cases hz.symm.trans hz'
      rcases mem l (signer_at hl) with rfl | rfl
      · simpa only [if_true] using p
      · simpa only [if_true, if_neg hij.symm] using p
    · rintro k k' ⟨hk, _, ⟨⟩, p, x⟩ ⟨hk', _, ⟨⟩, p', x'⟩
      have sole (k p) (hk : k ∈ u.signers) (x : (if k = i then Wait.held (bytes e.value.val) else .due .Pair (bytes c.val)) = .due .Pair p) : k = j :=
        (mem k hk).resolve_left fun z => by rw [if_pos z] at x; cases x
      exact (sole k p hk x).trans (sole k' p' hk' x').symm
theorem paired_spec (h : IsDesk O g d u) : link.Desk.paired d ⦃ m =>
    ((∀ j, ¬ u.Peer j) → m.val = if u.waits.isSome then ℓ.t else 0) ∧ ∀ j, u.Peer j → (listOf u.signers)[m.val]? = some j ⦄ := by
  have al := asked_len hℓ h
  have lv : (alloc.vec.Vec.len d.asked).val = d.asked.val.length := by simp
  have peer (k : ℕ) (a) (ha : d.asked.val[k]? = some a) : ∃ j, (listOf u.signers)[k]? = some j ∧ (a.step = .Pair ↔ u.Peer j) := by
    cases hw : u.waits with
    | none => rw [h.none hw] at ha; cases ha
    | some w =>
      obtain ⟨j, hj⟩ := some_at (listOf u.signers) (m := k) ((h.pairs hw).length_eq ▸ lt_of_at ha)
      obtain ⟨a', ha', wa⟩ := pairs_at (h.pairs hw) hj
      cases ha.symm.trans ha'
      refine ⟨j, hj, fun c => ⟨signer_at hj, w, hw, ?_⟩, ?_⟩
      · cases z : w j with
        | due s q => rw [z] at wa; exact ⟨q, by rw [← wa.2.1, c]⟩
        | held x => rw [z] at wa; exact absurd c wa.2.1
      · rintro ⟨-, _, e, q, z⟩
        cases hw.symm.trans e
        exact ((due_iff wa _).2 ⟨q, z⟩).2
  unfold link.Desk.paired link.Desk.paired_loop
  refine index_loop _ (fun k (m : Usize) => ((∀ j, ¬ u.Peer j) → m.val = d.asked.val.length) ∧
    ∀ j, u.Peer j → rank u.signers j < k → (listOf u.signers)[m.val]? = some j) _ _ _ _ (Nat.zero_le _) ⟨fun _ => lv, fun _ _ c => absurd c (Nat.not_lt_zero _)⟩ ?_ ?_
  · rintro i it it' m hi e ⟨h1, h2⟩
    obtain ⟨a, ha⟩ := some_at d.asked.val (m := i.val) (by omega)
    obtain ⟨j, hj, p⟩ := peer _ a ha
    unfold link.Desk.paired_loop.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp only [bind_tc_ok]
    refine after (vec_at ha) (after (step_eq ..) (Sess.spec_ite (fun c => (spec_ok _).2 ⟨_, rfl, fun n => ?_, fun j' pj _ => ?_⟩)
      fun c => (spec_ok _).2 ⟨_, rfl, h1, fun j' pj r => h2 j' pj ?_⟩))
    · exact absurd (p.1 (of_decide_eq_true c)) (n j)
    · rwa [h.one j' j pj (p.1 (of_decide_eq_true c))]
    · refine lt_of_le_of_ne (by omega) fun z => c (decide_eq_true (p.2 ?_))
      have r := listOf_rank pj.1
      rw [z, hj] at r
      exact Option.some.inj r ▸ pj
  · rintro it it' m e ⟨h1, h2⟩
    unfold link.Desk.paired_loop.body
    dsimp only; rw [show core.iter.range.IteratorRange.next _ it = _ from e]; simp only [bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, fun n => (h1 n).trans al, fun j pj => h2 j pj ?_⟩
    obtain ⟨hj, w, hw, -⟩ := pj
    rw [lv, (h.pairs hw).length_eq]
    exact lt_of_at (listOf_rank hj)
end Rime.Tie.OpenTie.Face
