import Refine.Yedoma.Proof.Layout.RepliesPicked
import Refine.Yedoma.Proof.Layout.RepliesReturn
/-! # The code finds the whole parts as the specification does -/
namespace Refine.Yedoma
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust yedoma
open Refine.SeedEngine (Words64)
open Deal (Lines pairs)
open profile (Kind)
variable {S : Type} {I : sign.Shown S} {s : S}

/-- The marks b are those of a that also meet P. -/
def Clears (P : ℕ → Prop) (a b : List Bool) : Prop := b.length = a.length ∧ ∀ i < a.length, (b[i]! = true ↔ a[i]! = true ∧ P i)
theorem Clears.refl {P} (a) (h : ∀ i, P i) : Clears P a a := ⟨rfl, fun i _ => by simp [h i]⟩
theorem Clears.congr {P Q a b} (h : Clears P a b) (e : ∀ i, P i ↔ Q i) : Clears Q a b := ⟨h.1, fun i hi => by rw [h.2 i hi, e i]⟩
theorem Clears.trans {P Q a b d} (h : Clears P a b) (h' : Clears Q b d) : Clears (fun i => P i ∧ Q i) a d :=
  ⟨h'.1.trans h.1, fun i hi => by rw [h'.2 i (h.1 ▸ hi), h.2 i hi, and_assoc]⟩
theorem Clears.set {a : List Bool} {k : ℕ} (hk : k < a.length) (c : Bool) : Clears (fun i => k = i → c = true) a (a.set k (a[k] && c)) := by
  refine ⟨by simp, fun i hi => ?_⟩
  by_cases e : k = i
  · subst e; simp [hk]
  · simp [e, hi]

theorem lack_places_f (x : layout.Sort) (places : Slice U32) (good : Slice Bool)
    (h : ∀ n < places.val.length, x.first.val + n / (Lot.of x).size < good.val.length) :
    layout.lack_places x places good ⦃ r => Clears (Placed (.of x) (nats places.val)) good.val r.val ⦄ := by
  unfold layout.lack_places layout.lack_places_loop
  step with Proof.shape_spec as ⟨sh, hsh⟩
  have es := size_val hsh
  have hp := (size_le (Lot.of x)).1
  refine index_loop _ (fun k y => Clears (fun i => ∀ n < k, x.first.val + n / (Lot.of x).size = i → (nats places.val)[n]! ≠ noLane) good.val y.val)
    _ 0#usize _ _ (by simp) (.refl _ (by simp)) ?_ ?_
  · intro n it it' y hn e hy
    have hn : n.val < places.val.length := by simpa using hn
    have hb := h _ hn
    rw [← hy.1, ← es] at hb
    simp only [layout.lack_places_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨w, hw⟩
    step as ⟨d, hd⟩
    step as ⟨k, hk⟩
    step as ⟨b, hb'⟩
    step as ⟨o, ho⟩
    have := hy.trans (Clears.set (a := y.val) (k := k.val) (by omega) (w != seed_engine.program.NONE))
    refine ⟨_, rfl, ?_⟩
    rw [ho, hb', Slice.set_val_eq]
    refine this.congr fun i => ?_
    have ew : (w != seed_engine.program.NONE) = true ↔ (nats places.val)[n.val]! ≠ noLane := by
      rw [← none_val]; simp [nats, hn, hw, UScalar.eq_equiv]
    rw [ew, hk, hd, es, Nat.forall_lt_succ_right]
  · intro it it' y e hy
    simp only [layout.lack_places_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hy.congr fun i => by simp [Placed, nats, Lot.of]⟩

theorem lack_digits_f (x : layout.Sort) (picked : Both) (good : Slice Bool) (hc : 0 < x.count.val) (hc' : x.count.val ≤ 64)
    (h : x.first.val + x.count.val ≤ good.val.length) {P} (hr : RowLists P [(Lot.of x).lanes, (Lot.of x).lanes] (natLists picked.val)) :
    layout.lack_digits x picked good ⦃ r => Clears (Digited (.of x) (natLists picked.val)) good.val r.val ⦄ := by
  unfold layout.lack_digits layout.lack_digits_loop
  step with Pure.lanes_spec x hc' as ⟨m, hm⟩
  have h2 : picked.val.length = 2 := by simp
  have l0 := hr.length (g := 0) (row := nats picked.val[0].val) (by simp)
  have l1 := hr.length (g := 1) (row := nats picked.val[1].val) (by simp)
  simp only [nats, List.length_map, List.getElem!_cons_zero, List.getElem!_cons_succ] at l0 l1
  refine index_loop _ (fun k y => Clears (fun i => ∀ n < k, x.first.val + n % x.count.val = i →
      ((natLists picked.val)[0]!)[n]! ≠ noLane ∧ ((natLists picked.val)[1]!)[n]! ≠ noLane) good.val y.val)
    _ 0#usize _ _ (by simp) (.refl _ (by simp)) ?_ ?_
  · intro n it it' y hn e hy
    have hmod := Nat.mod_lt n.val hc
    have hl := hy.1
    simp only [layout.lack_digits_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨v, hv⟩
    subst hv
    step as ⟨w, hw⟩
    refine spec_bind (Pₘ := fun b : Bool => b = true ↔
      ((natLists picked.val)[0]!)[n.val]! ≠ noLane ∧ ((natLists picked.val)[1]!)[n.val]! ≠ noLane) ?_ fun b hb => ?_
    · have e0 : ((natLists picked.val)[0]!)[n.val]! = w.val := by simp [nats, hw, show n.val < picked.val[0].val.length by omega]
      rw [e0, ← none_val]
      split
      · step as ⟨v, hv⟩
        subst hv
        step as ⟨w', hw'⟩
        have e1 : ((natLists picked.val)[1]!)[n.val]! = w'.val := by simp [nats, hw', show n.val < picked.val[1].val.length by omega]
        rw [e1]
        scalar_tac
      · exact (spec_ok _).2 (by scalar_tac)
    · step as ⟨d, hd⟩
      step as ⟨k, hk⟩
      step as ⟨a, ha⟩
      step as ⟨o, ho⟩
      have := hy.trans (Clears.set (a := y.val) (k := k.val) (by omega) b)
      refine ⟨_, rfl, ?_⟩
      rw [ho, ha, Slice.set_val_eq]
      refine this.congr fun i => ?_
      rw [hb, hk, hd, Nat.forall_lt_succ_right]
  · intro it it' y e hy
    simp only [layout.lack_digits_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hy.congr fun i => by rw [hm]; rfl⟩

abbrev Three := Array (alloc.vec.Vec Bool) 3#usize
/-- The same on the three lists, by kind. -/
def ClearsAll (P : Kind → ℕ → Prop) (a b : Three) : Prop := ∀ k, Clears (P k) a.val[side k]!.val b.val[side k]!.val
theorem side_lt (k : Kind) : side k < 3 := by cases k <;> decide
theorem side_inj {k k' : Kind} (h : side k = side k') : k = k' := by cases k <;> cases k' <;> simp_all [side]
theorem ClearsAll.set {P k} {a : Three} {j : Usize} (hj : j.val = side k) {v : alloc.vec.Vec Bool} (h : Clears P a.val[side k]!.val v.val) :
    ClearsAll (fun k' i => k = k' → P i) a (a.set j v) := by
  intro k'
  have := side_lt k
  have := side_lt k'
  by_cases e : k = k'
  · subst e
    rw [show (a.set j v).val[side k]! = v by simp [hj, *]]
    exact h.congr (by simp)
  · rw [show (a.set j v).val[side k']! = a.val[side k']! by
      have : side k ≠ side k' := fun c => e (side_inj c)
      simp [hj, *]]
    exact .refl _ fun _ c => absurd c e
theorem ClearsAll.trans {P Q a b d} (h : ClearsAll P a b) (h' : ClearsAll Q b d) : ClearsAll (fun k i => P k i ∧ Q k i) a d :=
  fun k => (h k).trans (h' k)
theorem ClearsAll.congr {P Q a b} (h : ClearsAll P a b) (e : ∀ k i, P k i ↔ Q k i) : ClearsAll Q a b := fun k => (h k).congr (e k)
/-- The lists have one mark for each part and attempt. -/
def Sized3 (o : Order) (a : Three) : Prop := ∀ k, a.val[side k]!.val.length = [o.kept.length, o.fresh.length, o.attempts.length][side k]!
theorem ClearsAll.sized {P o a b} (h : ClearsAll P a b) (ha : Sized3 o a) : Sized3 o b := fun k => (h k).1.trans (ha k)
theorem good_take {l : List Read} {g : ℕ} (h : g < l.length) (k i) :
    AllPlaced (l.take (g + 1)) k i ↔ AllPlaced (l.take g) k i ∧ (l[g].1.kind = k → Placed l[g].1 l[g].2.1 i) ∧ (l[g].1.kind = k → Digited l[g].1 l[g].2.2 i) := by
  rw [List.take_succ_eq_append_getElem h]
  unfold AllPlaced
  rw [List.forall_mem_append, List.forall_mem_singleton, imp_and]

theorem Order.Formed.smallLists {o : Order} (h : o.Formed) : o.Small := by
  have := h.counts
  simp only [Order.Small, lanes]; omega

theorem lacking_f (h64 : Words64) {x : layout.Layout} {L} (hx : IsLayout x L) (hf : L.Formed) (i : Usize) (hi : i.val < L.slots.length)
    {read} (e : slotRead L (repliesOf I s) L.slots[i.val] = some read) (out : Three) (ho : Sized3 L.order out) :
    layout.Layout.lacking I x i s out ⦃ r => ClearsAll (AllPlaced read) out r ⦄ := by
  obtain ⟨a, ea, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨b, eb, e⟩ := Option.bind_eq_some_iff.1 e
  cases e
  obtain ⟨hs, hl⟩ := hf.2.2 _ (List.getElem_mem hi)
  have ep : L.profile = .of x.profile := by rw [hx.2]
  have eo : L.order = .of x.order := by rw [hx.2]
  have es : L.slots = slotsOf x.slots.val := by rw [hx.2]
  have hi' : i.val < x.slots.val.length := by simpa [es, slotsOf] using hi
  unfold layout.Layout.lacking layout.Layout.lacking_loop
  step as ⟨n, l, hn⟩
  have el : L.slots[i.val].2 = Slot.of l := by simp [es, slotsOf, ← hn]
  rw [el] at ea eb hs hl ⊢
  rw [ep, eo] at eb
  rw [ep] at hs
  step with places_f l hs ea as ⟨pl, hpl⟩
  step with picked_f h64 (ep ▸ hf.1) (eo ▸ hf.2.1.smallLists) l hs eb as ⟨pk, hpk⟩
  have ra := places_rows hs ea
  have rb := picked_pairs hs eb
  have la : pl.val.length = l.sorts.val.length := by simpa [← hpl, Slot.of] using congrArg List.length ra.1
  have lb : pk.val.length = l.sorts.val.length := by simpa [← hpk, Slot.of] using rb.1
  subst hpl hpk
  refine index_loop _ (fun k y => ClearsAll (AllPlaced (((Slot.of l).lots.zip ((natLists pl.val).zip (bothOf pk.val))).take k)) out y)
    _ 0#usize _ _ (by simp) (fun k => .refl _ (by simp [AllPlaced])) ?_ ?_
  · intro g it it' y hg e hy
    have hg : g.val < l.sorts.val.length := by simpa using hg
    have hm : Lot.of l.sorts.val[g.val] ∈ (Slot.of l).lots := List.mem_map_of_mem (List.getElem_mem hg)
    have hb := hl _ hm
    have hc := hs.lots.2 _ hm
    have hk := side_lt l.sorts.val[g.val].kind
    simp only [layout.Layout.lacking_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨st, hst⟩
    subst hst
    step with Pure.side_spec as ⟨j, hj⟩
    step as ⟨st, hst⟩
    subst hst
    step as ⟨v, hv⟩
    subst hv
    step as ⟨v2, back, hv2, hb2⟩
    have e2 : y.val[side l.sorts.val[g.val].kind]! = v2 := by simp [hv2, hj, hk]
    have l2 := hy.sized ho l.sorts.val[g.val].kind
    rw [e2] at l2
    simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
    have hrow := ra.length (g := g.val) (row := nats pl.val[g.val].val) (by simp [la, hg])
    rw [show ((Slot.of l).lots.map roomOf)[g.val]! = roomOf (.of l.sorts.val[g.val]) by simp [Slot.of, hg]] at hrow
    have hin : ∀ m < (alloc.vec.Vec.deref pl.val[g.val]).val.length,
        l.sorts.val[g.val].first.val + m / (Lot.of l.sorts.val[g.val]).size < v2.slice.val.length := fun m hm' => by
      have : m < (Lot.of l.sorts.val[g.val]).count * (Lot.of l.sorts.val[g.val]).size := by
        simp only [deref_val] at hm'
        simp only [nats, List.length_map, roomOf] at hrow
        split at hrow <;> omega
      have := Nat.div_lt_of_lt_mul (Nat.mul_comm _ _ ▸ this)
      change _ < v2.val.length
      rw [l2]
      exact lt_of_lt_of_le (Nat.add_lt_add_left this _) hb
    refine spec_bind (lack_places_f l.sorts.val[g.val] (alloc.vec.Vec.deref pl.val[g.val]) v2.slice hin) fun s4 h4 => ?_
    step as ⟨st, hst⟩
    subst hst
    step as ⟨a, ha⟩
    subst ha hb2
    have c1 := ClearsAll.set (a := y) hj (v := ⟨s4⟩) (by rw [e2]; exact h4)
    step as ⟨v4, back1, hv4, hb4⟩
    have e4 : (y.set j ⟨s4⟩).val[side l.sorts.val[g.val].kind]! = v4 := by simp [hv4, hj, hk]
    have l4 := c1.sized (hy.sized ho) l.sorts.val[g.val].kind
    rw [e4] at l4
    refine spec_bind (lack_digits_f l.sorts.val[g.val] pk.val[g.val] v4.slice hc.1 (count_le hs hg) (by change _ ≤ v4.val.length; rw [l4]; exact hb)
      (by simpa only [show (Slot.of l).lots[g.val]! = .of l.sorts.val[g.val] from lot_get _ hg] using
        rb.2 g.val (natLists pk.val[g.val].val) (by simp [lb, hg]))) fun s7 h7 => ?_
    have c2 := ClearsAll.set (a := y.set j ⟨s4⟩) hj (v := ⟨s7⟩) (by rw [e4]; exact h7)
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hb4]
    refine (hy.trans (c1.trans c2)).congr fun k i => ?_
    rw [good_take (by simp [Slot.of, la, lb, hg])]
    simp [Slot.of, Lot.of]
  · intro it it' y e hy
    simp only [layout.Layout.lacking_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [Slot.of])] at hy⟩

theorem opt_mapM_get {α β : Type} {f : α → Option β} {L : List α} {m} (e : L.mapM f = some m) :
    m.length = L.length ∧ ∀ i (h : i < L.length) (h' : i < m.length), f L[i] = some m[i] := by
  induction L generalizing m with
  | nil => cases e; simp
  | cons x L ih =>
    rw [List.mapM_cons] at e
    obtain ⟨b, eb, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨m', em, e⟩ := Option.bind_eq_some_iff.1 e
    cases e
    refine ⟨by simp [(ih em).1], fun i h h' => ?_⟩
    cases i
    exacts [eb, (ih em).2 _ (by simpa using h) (by simpa using h')]

theorem all_lacking_f (h64 : Words64) {x : layout.Layout} {L} (hx : IsLayout x L) (hf : L.Formed) {all}
    (e : L.slots.mapM (slotRead L (repliesOf I s)) = some all) (out : Three) (ho : Sized3 L.order out) :
    layout.Layout.all_lacking I x s out ⦃ r => ClearsAll (fun k i => ∀ l ∈ all, AllPlaced l k i) out r ⦄ := by
  obtain ⟨hl, hg⟩ := opt_mapM_get e
  have es : L.slots.length = x.slots.val.length := by rw [hx.2]; simp [slotsOf]
  unfold layout.Layout.all_lacking layout.Layout.all_lacking_loop
  refine index_loop _ (fun k y => ClearsAll (fun k' i => ∀ l ∈ all.take k, AllPlaced l k' i) out y) _ 0#usize _ _ (by simp)
    (fun k => .refl _ (by simp)) ?_ ?_
  · intro i it it' y hi e hy
    have hi : i.val < L.slots.length := by simpa [es] using hi
    simp only [layout.Layout.all_lacking_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step with lacking_f h64 hx hf i hi (hg _ hi (hl ▸ hi)) y (hy.sized ho) as ⟨z, hz⟩
    refine ⟨_, rfl, (hy.trans hz).congr fun k j => ?_⟩
    rw [List.take_succ_eq_append_getElem (hl ▸ hi)]
    simp only [List.forall_mem_append, List.forall_mem_singleton]
  · intro it it' y e hy
    simp only [layout.Layout.all_lacking_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [hl, es])] at hy⟩

theorem stands_f (part : items.Named) (made : Slice Bool) (g : ℕ → Bool) (n : ℕ) (hm : made.val = (List.range n).map g)
    (h : ∀ i, Named.of part = .new i → i < n) : layout.stands part made ⦃ b => b = standsOf g (.of part) ⦄ := by
  unfold layout.stands
  cases part with
  | New i =>
    have := h i.val rfl
    have hl : made.val.length = n := by simp [hm]
    dsimp only
    step as ⟨b, hb⟩
    simp [hb, hm, standsOf, Named.of]
  | Carried y => exact (spec_ok _).2 rfl
theorem clears_true {P : ℕ → Prop} {g : ℕ → Bool} (hg : ∀ i, g i = true ↔ P i) {n b} (h : Clears P (.replicate n true) b) :
    b = (List.range n).map g := by
  have hl : b.length = n := by simpa using h.1
  refine List.ext_getElem (by simp [hl]) fun i h1 h2 => ?_
  have := h.2 i (by simp; omega)
  rw [Bool.eq_iff_iff]
  simpa [h1, show i < n by omega, hg] using this

theorem whole_f (h64 : Words64) {x : layout.Layout} {L} (hx : IsLayout x L) (hf : L.Formed) {b} (e : L.whole (repliesOf I s) = some b) :
    layout.Layout.whole I x s ⦃ a => columnsOf a.val = [b.1, b.2.1, b.2.2] ⦄ := by
  rw [whole_eq] at e
  obtain ⟨all, e', rfl⟩ := Option.map_eq_some_iff.1 e
  have eo : L.order = .of x.order := by rw [hx.2]
  have k0 : L.order.kept.length = x.order.kept.val.length := by simp [eo, Order.of]
  have k1 : L.order.fresh.length = x.order.fresh.val.length := by simp [eo, Order.of]
  have k2 : L.order.attempts.length = x.order.attempts.val.length := by simp [eo, Order.of]
  unfold layout.Layout.whole layout.Layout.whole_loop
  step with alloc.vec.from_elem_spec core.clone.CloneBool true _ rfl as ⟨v0, h0, _⟩
  step with alloc.vec.from_elem_spec core.clone.CloneBool true _ rfl as ⟨v1, h1, _⟩
  step with alloc.vec.from_elem_spec core.clone.CloneBool true _ rfl as ⟨v2, h2, _⟩
  simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length, ← k0, ← k1, ← k2] at h0 h1 h2
  step with all_lacking_f h64 hx hf e' (Array.make 3#usize [v0, v1, v2]) (fun k => by cases k <;> simp [side, Array.make, h0, h1, h2]) as ⟨out, ho⟩
  have hg (k i) : good all k i = true ↔ ∀ l ∈ all, AllPlaced l k i := by simp [good]
  have g0 := clears_true (hg .Kept) (n := L.order.kept.length) (by simpa [side, Array.make, h0] using ho .Kept)
  have g1 := clears_true (hg .Fresh) (n := L.order.fresh.length) (by simpa [side, Array.make, h1] using ho .Fresh)
  have g2 := clears_true (hg .Low) (n := L.order.attempts.length) (by simpa [side, Array.make, h2] using ho .Low)
  let f (a : ℕ) : Bool := standsOf (good all .Kept) L.order.attempts[a]!.1 && standsOf (good all .Fresh) L.order.attempts[a]!.2
  refine index_loop _ (fun k y => y.val[0]!.val = (List.range L.order.kept.length).map (good all .Kept) ∧
      y.val[1]!.val = (List.range L.order.fresh.length).map (good all .Fresh) ∧
      y.val[2]!.val = (List.range L.order.attempts.length).map fun a => good all .Low a && (decide (k ≤ a) || f a))
    _ 0#usize _ _ (by simp) ⟨by simpa using g0, by simpa using g1, by simpa using g2⟩ ?_ ?_
  · rintro a it it' y ha e ⟨y0, y1, y2⟩
    have ha : a.val < x.order.attempts.val.length := by simpa using ha
    have h3 : y.val.length = 3 := by simp
    rw [getElem!_pos y.val _ (by omega)] at y0 y1 y2
    simp only [layout.Layout.whole_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨p, hp⟩
    step as ⟨kept, hk⟩
    step as ⟨fresh, hfr⟩
    have ea : L.order.attempts[a.val]! = (.of kept, .of fresh) := by simp [eo, Order.of, ha, ← hp, hk, hfr]
    have hm : (Named.of kept, Named.of fresh) ∈ L.order.attempts := by rw [← ea]; simp [k2, ha]
    have r0 := hf.2.1.range (.of kept, .Kept) (List.mem_flatMap.2 ⟨_, hm, by simp⟩)
    have r1 := hf.2.1.range (.of fresh, .Fresh) (List.mem_flatMap.2 ⟨_, hm, by simp⟩)
    step as ⟨w0, hw0⟩
    step with stands_f kept (alloc.vec.Vec.deref w0) (good all .Kept) L.order.kept.length (by rw [deref_val, hw0]; exact y0) (fun i e => by rw [e] at r0; simpa [Order.news] using r0) as ⟨b0, hb0⟩
    step as ⟨w1, hw1⟩
    step with stands_f fresh (alloc.vec.Vec.deref w1) (good all .Fresh) L.order.fresh.length (by rw [deref_val, hw1]; exact y1) (fun i e => by rw [e] at r1; simpa [Order.news] using r1) as ⟨b1, hb1⟩
    step as ⟨w2, back, hw2, hb2⟩
    have e2 : w2.val = _ := hw2 ▸ y2
    have l2 : w2.val.length = x.order.attempts.val.length := by simp [e2, k2]
    step as ⟨old, back1, ho1, hb3⟩
    refine ⟨_, rfl, by simpa [hb2] using y0, by simpa [hb2] using y1, ?_⟩
    rw [show (back (back1 (old && (b0 && b1)))).val[2]! = back1 (old && (b0 && b1)) by simp [hb2], hb3, alloc.vec.Vec.set_val_eq]
    refine List.ext_getElem (by simp [l2, k2]) fun i i1 i2 => ?_
    by_cases c : a.val = i
    · subst c; simp only [List.getElem_set_self, List.getElem_map, List.getElem_range, f, ea]; simp [ho1, e2, hb0, hb1]
    · simp [c, e2, show (a.val ≤ i) = (a.val + 1 ≤ i) from propext (by omega)]
  · rintro it it' y e ⟨y0, y1, y2⟩
    simp only [layout.Layout.whole_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    have h3 : y.val.length = 3 := by simp
    obtain ⟨a, b, d, ey⟩ := List.length_eq_three.1 h3
    simp only [ey, List.getElem!_cons_zero, List.getElem!_cons_succ] at y0 y1 y2
    simp only [columnsOf, ey, List.map_cons, List.map_nil, wholeOf, y0, y1, y2, List.cons.injEq, true_and, and_true]
    refine List.ext_getElem (by simp) fun i i1 i2 => ?_
    have : i < L.order.attempts.length := by simpa using i1
    simp [f, this, this.not_ge, ← k2, Bool.and_assoc]

theorem Proof.repliesFollow : RepliesFollow := fun h64 =>
  ⟨fun _ count a n hp h ha hn => spec_mono (Pure.rounded_spec hp count a n h ha hn) fun _ h => h.1, Pure.product_spec, Pure.side_spec,
    fun _ k i x e => by
      obtain ⟨h, rfl⟩ := List.getElem?_eq_some_iff.1 e
      exact spec_mono (Pure.new_part_spec k i h) fun _ h' => by simp [h', h],
    fun x h => ⟨Pure.lanes_spec x h, fun _ _ lane hp ho hc hf hl => spec_mono (Pure.lot_slot_spec h64 hp ho x lane hc hf hl) fun _ h => h.1⟩,
    fun _ _ _ => ⟨fun _ _ l hp ho h => ⟨fun _ e => places_f l h e, fun _ e => picked_f h64 hp ho l h e⟩, fun _ _ hx hf _ e => whole_f h64 hx hf e⟩⟩

end Refine.Yedoma
