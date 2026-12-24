import Refine.Yedoma.Proof.Layout.RepliesShape
import Refine.Yedoma.Proof.Layout.PureLots
import Refine.Yedoma.Proof.Deal.Lanes
import Refine.Yedoma.Proof.Pieces.Follow
/-! # The code reads places and digits as the specification does -/
namespace Refine.Yedoma
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust yedoma
open Refine.SeedEngine (Words64)
open Deal (Lines pairs)
variable {σ α β γ S : Type} {I : sign.Shown S} {s : S}

/-- A loop from 0 follows a fold that may fail. -/
theorem opt_follows (body : Span × σ → Result (ControlFlow (Span × σ) β)) (f : α → γ → Option α) (l : List γ)
    (J : σ → α → Prop) (post : β → Prop) (b : Usize) (x : σ) {y y' : α} (len : l.length = b.val)
    (run : l.foldlM f y = some y') (h0 : J x y)
    (hs : ∀ (i : Usize) it it' x y z (h : i.val < l.length), nextOf it = ok (some i, it') → J x y → f y l[i.val] = some z →
      body (it, x) ⦃ r => ∃ x', r = cont (it', x') ∧ J x' z ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → J x y' → body (it, x) ⦃ r => ∃ z, r = done z ∧ post z ⦄) :
    loop body (⟨0#usize, b⟩, x) ⦃ post ⦄ := by
  refine index_loop body (fun k x => ∃ z, J x z ∧ (l.drop k).foldlM f z = some y') post 0#usize b x (by simp) ⟨y, h0, by simpa using run⟩ ?_ ?_
  · rintro i it it' x hi e ⟨z, hJ, rest⟩
    have h : i.val < l.length := by omega
    rw [List.drop_eq_getElem_cons h, List.foldlM_cons] at rest
    obtain ⟨z', e', rest⟩ := Option.bind_eq_some_iff.1 rest
    refine spec_mono (hs i it it' x z z' h e hJ e') ?_
    rintro _ ⟨x', rfl, hJ'⟩
    exact ⟨x', rfl, z', hJ', rest⟩
  · rintro it it' x e ⟨z, hJ, rest⟩
    rw [List.drop_of_length_le (by omega)] at rest
    cases rest
    exact hd it it' x e hJ
theorem none_val : seed_engine.program.NONE.val = noLane := by simp [seed_engine.program.NONE, noLane, core.num.U32.MAX, U32.rMax]
noncomputable abbrev repliesOf (I : sign.Shown S) (s : S) : Replies := .of (I.bits s) (I.residues s)

theorem kept_f (l : deal.Lines) (top : Slice Usize) (pool count : Usize) (hs : (Lines.of l).Sized)
    (hp : pool.val < (Lines.of l).pools.length) {out} (e : (repliesOf I s).kept (.of l) top.val pool.val count.val = some out) :
    layout.kept I s l top pool count ⦃ r => nats r.val = out ⦄ := by
  obtain ⟨z, run, rfl⟩ := kept_iff.1 e
  have hp' : pool.val < l.pools.val.length := by simpa [Lines.of, pairs] using hp
  have ep : (Lines.of l).pools[pool.val]! = ((l.pools.val[pool.val]).1.val, (l.pools.val[pool.val]).2.val) := by simp [Lines.of, pairs, hp']
  have hb := hs.2.2 _ (show (Lines.of l).pools[pool.val]! ∈ _ by simp [hp])
  have hc : l.groups.val * l.each.val < lanes := hs.1
  have hL := lanes_le
  have h32 : lanes < 2 ^ 32 := by simp [lanes]
  unfold layout.kept layout.kept_loop
  step as ⟨a, g, hg⟩
  have eg : (Lines.of l).pools[pool.val]!.2 = g.val := by rw [ep, ← hg]
  have : g.val * l.each.val ≤ l.groups.val * l.each.val := Nat.mul_le_mul_right _ (by rw [eg] at hb; exact (Nat.le_add_left _ _).trans hb)
  step as ⟨n, hn⟩
  refine spec_bind (opt_follows _ _ _ (fun x z => nats x.val = z ∧ z.length ≤ count.val) (fun r => nats r.val = z ∧ z.length ≤ count.val)
    n _ (by rw [List.length_range, hn, eg]; rfl) run ⟨rfl, by simp⟩ ?_ ?_) ?_
  · rintro i it it' x _ z hi e ⟨rfl, hx⟩ r
    simp only [List.length_range, List.getElem_range] at hi r
    have hlt := hs.lane hp hi
    simp only [layout.kept_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step with Deal.lane_spec l pool i hp (Nat.pos_of_ne_zero fun c => by rw [c] at hi; omega) (by have := hs.1; omega) as ⟨k, hk⟩
    unfold keptStep at r
    have hl : (nats x.val).length = x.val.length := by simp [nats]
    split
    · rw [if_pos (by scalar_tac), ← hk] at r
      obtain ⟨v, ev, rfl⟩ := Option.map_eq_some_iff.1 r
      step with Pieces.number_follows I s top k v ev as ⟨w, hw, _⟩
      split
      · step as ⟨c, hc'⟩
        step as ⟨o, ho⟩
        have : c.val = k.val := by have := hs.1; scalar_tac
        exact ⟨_, rfl, by rw [if_neg (by scalar_tac), ho]; simp [nats, this], by rw [if_neg (by scalar_tac)]; simp; scalar_tac⟩
      · exact (spec_ok _).2 ⟨_, rfl, by rw [if_pos (by scalar_tac)], by rw [if_pos (by scalar_tac)]; exact hx⟩
    · rw [if_neg (by scalar_tac)] at r
      cases r
      exact (spec_ok _).2 ⟨_, rfl, rfl, hx⟩
  · rintro it it' x e h
    simp only [layout.kept_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
  · rintro x ⟨rfl, hx⟩
    refine spec_mono (alloc.vec.Vec.resize_spec _ x count _ rfl) fun r hr => ?_
    have hl : (nats x.val).length = x.val.length := by simp [nats]
    rw [hr, List.resize, if_pos (Nat.zero_le _), List.take_of_length_le (by omega)]
    simp [nats, none_val]

theorem size_val {x : layout.Sort} {sh : profile.Shape} (e : Shape.of sh = shape x.kind) : sh.places.val = (Lot.of x).size :=
  congrArg Shape.places e
theorem size_le (x : Lot) : 0 < x.size ∧ x.size ≤ 1536 := by unfold Lot.size; cases x.kind <;> simp [shape]

theorem row_put (v : alloc.vec.Vec U32) (a b : Usize) (hab : a.val ≤ b.val) (hb : b.val ≤ v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U32) v ⟨a, b⟩ ⦃ s back => s.val.length = b.val - a.val ∧
      ∀ y : Slice U32, (back y).val = v.val.setSlice! a.val y.val ⦄ := by
  step as ⟨s, back, h1, h2, h3⟩
  exact ⟨h2, fun y => by rw [h3]; simp [alloc.vec.Vec.setSlice!, Slice.setSlice!, alloc.vec.Vec.val]⟩
theorem hand_f (sorts : Slice layout.Sort) (parts : Slice (Usize × Usize)) (list : Slice U32) (out : Slice (alloc.vec.Vec U32)) {sizes}
    (h : RowLists (fun _ => True) sizes (natLists out.val)) (hn : placesOf (sorts.val.map .of) (pairs parts.val) ≤ list.val.length)
    (hx : ∀ x ∈ pairs parts.val, x.1 < sorts.val.length ∧ x.1 < sizes.length ∧ (x.2 + 1) * (sorts.val.map Lot.of)[x.1]!.size ≤ sizes[x.1]!) :
    layout.hand sorts parts list out ⦃ r =>
      natLists r.val = ((pairs parts.val).foldl (handStep (sorts.val.map .of)) (natLists out.val, nats list.val)).1 ⦄ := by
  unfold layout.hand layout.hand_loop
  refine index_loop _ (fun k x => RowLists (fun _ => True) sizes (natLists x.1.val) ∧
      x.2.val + placesOf (sorts.val.map .of) ((pairs parts.val).drop k) ≤ list.val.length ∧
      ((pairs parts.val).drop k).foldl (handStep (sorts.val.map .of)) (natLists x.1.val, (nats list.val).drop x.2.val) =
        (pairs parts.val).foldl (handStep (sorts.val.map .of)) (natLists out.val, nats list.val)) _ 0#usize _ _ (by simp)
    ⟨h, by simpa using hn, by simp⟩ ?_ ?_
  · rintro i it it' ⟨x, a⟩ hi e ⟨h1, h2, h3⟩
    have hi : i.val < parts.val.length := by simpa using hi
    have hi' : i.val < (pairs parts.val).length := by simpa [pairs] using hi
    rw [List.drop_eq_getElem_cons hi'] at h2 h3
    obtain ⟨b1, b2, b3⟩ := hx _ (List.getElem_mem hi')
    simp only [layout.hand_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨g, j, hg⟩
    have eg : (pairs parts.val)[i.val] = (g.val, j.val) := by simp [pairs, ← hg]
    rw [eg] at h2 h3 b1 b2 b3
    dsimp only at h1 h2 h3 b1 b2 b3
    step as ⟨st, hst⟩
    step with Proof.shape_spec as ⟨sh, hsh⟩
    have es : (sorts.val.map Lot.of)[g.val]!.size = sh.places.val := by rw [size_val hsh, hst]; simp [b1]
    have hg' : g.val < x.val.length := by have := congrArg List.length h1.1; simp at this; omega
    step as ⟨v, back, hv, hb⟩
    have hv' : sizes[g.val]! = v.val.length := by rw [h1.length (row := nats v.val) (by simp [hg', hv])]; simp [nats]
    simp only [placesOf, List.map_cons, List.sum_cons] at h2
    rw [es] at h2 b3
    have b4 := b3
    rw [Nat.add_mul] at b4
    have hp := size_le (Lot.of st)
    rw [← size_val hsh] at hp
    have : j.val + 1 ≤ (j.val + 1) * sh.places.val := Nat.le_mul_of_pos_right _ hp.1
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    rw [← e2, ← e3] at b3
    rw [← e1, Nat.one_mul] at b4
    have e3' : i3.val = i1.val + sh.places.val := by rw [e3, e2, e1, Nat.add_mul, Nat.one_mul]
    step with row_put v i1 i3 (by omega) (by omega) as ⟨s2, back1, l2, hb1⟩
    step as ⟨a1, ea⟩
    step as ⟨s3, h3a, h3b⟩
    step with core.slice.Slice.copy_from_slice.step_spec core.marker.CopyU32 s2 s3 (by simp only [Slice.length] at h3b ⊢; omega) as ⟨s4, e4⟩
    subst e4
    have key : handStep (sorts.val.map .of) (natLists x.val, (nats list.val).drop a.val) (g.val, j.val) =
        (natLists (back (back1 s4)).val, (nats list.val).drop a1.val) := by
      simp only [handStep, es, List.drop_drop, ea, Prod.mk.injEq, and_true, hb, Slice.set_val_eq, List.map_set]
      rw [List.modify_eq_set_get _ (by simpa using hg')]
      congr 1
      simp only [hb1, h3a, List.setSlice!, nats, List.get_eq_getElem, List.getElem_map, ← hv, ← e1, ← e2, ← e3, List.slice]
      simp [List.map_take, List.map_drop, ea, e3', show min sh.places.val (list.val.length - a.val) = sh.places.val by omega,
        show min sh.places.val (v.val.length - i1.val) = sh.places.val by omega, List.take_take]
    step as ⟨a2, ea2⟩
    obtain rfl : a2 = a1 := by scalar_tac
    refine ⟨_, rfl, ?_, by simp only [placesOf]; omega, by rw [← h3, List.foldl_cons, key]⟩
    have := handStep_rows (lots := sorts.val.map .of) (z := (natLists x.val, (nats list.val).drop a.val)) (x := (g.val, j.val)) h1
      (fun _ _ => trivial) (by simp only [es, List.length_drop, nats, List.length_map]; omega) (by simp only [es]; rw [← e2, ← e3]; exact b3)
    rwa [key] at this
  · rintro it it' ⟨x, a⟩ e ⟨-, -, h⟩
    simp only [layout.hand_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    rw [List.drop_of_length_le (l := pairs parts.val) (by simp [pairs])] at h
    exact (spec_ok _).2 ⟨_, rfl, congrArg Prod.fst h⟩

theorem lot_get (v : alloc.vec.Vec layout.Sort) {g : ℕ} (h : g < v.val.length) : (v.val.map Lot.of)[g]! = Lot.of v.val[g] := by simp [h]
theorem small_of {p} {l : layout.Slot} (h : (Slot.of l).Formed p) : Pure.SmallLots (l.sorts.val.map .of) := h.lots
theorem count_le {p} {l : layout.Slot} (h : (Slot.of l).Formed p) {g : ℕ} (hg : g < l.sorts.val.length) : l.sorts.val[g].count.val ≤ 64 := by
  have := (h.lots.2 (.of l.sorts.val[g]) (List.mem_map_of_mem (List.getElem_mem hg))).2
  exact (Nat.le_add_left _ _).trans this

theorem places_f {p} (l : layout.Slot) (h : (Slot.of l).Formed p) {out} (e : (Slot.of l).places (repliesOf I s) = some out) :
    layout.Slot.places I l s ⦃ r => natLists r.val = out ⦄ := by
  have h3 : l.sorts.val.length ≤ 3 := by simpa [Slot.of] using h.lots.1
  have hU := usize_big
  unfold layout.Slot.places layout.Slot.places_loop0 layout.Slot.places_loop1
  refine spec_bind (index_loop _ (fun k x => natLists x.val = ((l.sorts.val.map Lot.of).take k).map fun x => .replicate (roomOf x) noLane)
    (fun r => natLists r.val = (l.sorts.val.map Lot.of).map fun x => .replicate (roomOf x) noLane) 0#usize _ _ (by simp) (by simp) ?_ ?_) ?_
  · intro i it it' x hi e hx
    have hi : i.val < l.sorts.val.length := by simpa using hi
    have hl : x.val.length = i.val := by simpa [hi.le] using congrArg List.length hx
    simp only [layout.Slot.places_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨st, hst⟩
    step with Pure.room_spec st (hst ▸ count_le h hi) as ⟨n, hn⟩
    step with alloc.vec.from_elem_spec core.clone.CloneU32 seed_engine.program.NONE n rfl as ⟨v, hv, _⟩
    step as ⟨o, ho⟩
    refine ⟨_, rfl, ?_⟩
    rw [List.take_succ_eq_append_getElem (by simpa using hi), ho]
    simp only [natLists, List.map_append] at hx ⊢
    rw [hx]
    simp [hv, nats, none_val, hn, roomOf, hst]
  · intro it it' x e hx
    simp only [layout.Slot.places_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at hx⟩
  · intro x hx
    rw [places_eq] at e
    refine opt_follows _ _ _ (fun x z => natLists x.val = z ∧ RowLists (fun k => k = noLane ∨ k < (Slot.of l).nonces.count)
      ((Slot.of l).lots.map roomOf) z) _ _ x (by simp [Slot.of]) e ⟨hx, rows_replicate (.inl rfl)⟩ ?_ ?_
    · rintro i it it' x _ z hi e ⟨rfl, hx⟩ r
      have hz := placesStep_rows h (List.getElem_mem hi) hx r
      have hi' : i.val < l.pools.val.length := by simpa [Slot.of] using hi
      have ei : (Slot.of l).pools.zipIdx[i.val] = (pairs l.pools.val[i.val].val, i.val) := by simp [Slot.of]
      have hm : pairs l.pools.val[i.val].val ∈ (Slot.of l).pools := List.mem_map_of_mem (f := fun x => pairs x.val) (List.getElem_mem hi')
      rw [ei] at r
      obtain ⟨list, e1, e2⟩ := Option.bind_eq_some_iff.1 r
      cases e2
      have hk := h.pools.2.2 _ hm
      have hp : i.val < (Lines.of l.nonces).pools.length := by have := h.pools.2.1; simp only [Slot.of, List.length_map] at this; omega
      simp only [layout.Slot.places_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
      step as ⟨v, hv⟩
      subst hv
      step with Pure.places_of_spec (alloc.vec.Vec.deref l.sorts) (alloc.vec.Vec.deref l.pools.val[i.val])
        (by have := hk.1; simp [pairs] at this ⊢; omega)
        (fun y m => by simpa [Slot.of] using (hk.2 (y.1.val, y.2.val) (List.mem_map_of_mem (by simpa using m))).1) as ⟨n, hn, _⟩
      simp only [deref_val] at hn
      step with kept_f l.nonces (alloc.vec.Vec.deref l.top) i n h.pools.1 hp (by rw [hn, deref_val]; exact e1) as ⟨w, hw⟩
      have hl := (kept_shape h.pools.1 hp e1).1
      step as ⟨v, hv⟩
      subst hv
      simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
      step with hand_f (alloc.vec.Vec.deref l.sorts) (alloc.vec.Vec.deref l.pools.val[i.val]) (alloc.vec.Vec.deref w) x.slice
        (sizes := (Slot.of l).lots.map roomOf) ⟨hx.1, fun _ _ _ _ => trivial⟩
        (by rw [← hw] at hl; simp only [deref_val]; simp only [nats, List.length_map] at hl; exact hl.ge)
        (fun y m => by
          simp only [deref_val] at m ⊢
          exact ⟨by simpa [Slot.of] using (hk.2 y m).1, by simpa using (hk.2 y m).1, h.part hm m⟩) as ⟨o, ho⟩
      refine ⟨_, rfl, ?_, hz⟩
      simp only [deref_val, hw] at ho
      exact ho
    · rintro it it' x e hx
      simp only [layout.Slot.places_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, hx.1⟩

end Refine.Yedoma
