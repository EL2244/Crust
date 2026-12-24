import Refine.OutsideTables.Proof.Signer.Fit
/-! # The calls of a signer that only read -/
noncomputable section
namespace Refine.OutsideTables.Proof.Sign
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust outside_tables Refine.SeedEngine Refine.SeedEngine.Proof Classical
open outside_tables.profile (Profile)
open outside_tables.forms (Both)
open outside_tables.list (Lasting Attempt Step)
open seed_engine (Abort)
open Common (Bytes)
open Refine.Mldsa (Gives read)
open Refine.SeedEngine.Large (P Fp)
open Refine.Frazil (signed residues chunk Chosen Try must drawn Sized)
open outside_tables.order (Order)
open outside_tables.signer (Signer Approval Held)
open Refine.Frazil (alter)
open ControlFlow

/-- A loop that runs to its end and sets a flag where the test p holds. -/
theorem any_loop {β : Type} (body : Span × Bool → Result (ControlFlow (Span × Bool) β)) (p : ℕ → Prop) (b : Usize) (s : Bool) (fin : Bool → β)
    (hs : ∀ (i : Usize) it it' x, i.val < b.val → nextOf it = ok (some i, it') →
      body (it, x) ⦃ r => ∃ y, r = cont (it', x || y) ∧ (y = true ↔ p i.val) ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) = ok (done (fin x))) :
    loop body (⟨0#usize, b⟩, s) ⦃ r => ∃ x, r = fin x ∧ (x = true ↔ s = true ∨ ∃ j < b.val, p j) ⦄ := by
  refine index_loop body (fun k x => x = true ↔ s = true ∨ ∃ j < k, p j) _ _ b s (by simp) (by simp) ?_ ?_
  · intro i it it' x hi e h
    refine spec_mono (hs i it it' x hi e) ?_
    rintro _ ⟨y, rfl, e'⟩
    exact ⟨_, rfl, by rw [Bool.or_eq_true, h, e', Nat.exists_lt_succ_right, or_assoc]⟩
  · intro it it' x e h
    rw [hd it it' x e]; exact (spec_ok _).2 ⟨_, rfl, x, rfl, h⟩
/-- A loop that keeps the first place where the test p holds. -/
theorem first_loop {α : Type} (body : Span × Option Usize → Result (ControlFlow (Span × Option Usize) (Option Usize))) (L : List α) (p : α → Bool)
    (b : Usize) (hb : b.val = L.length)
    (hs : ∀ (i : Usize) it it' x (h : i.val < L.length), nextOf it = ok (some i, it') →
      body (it, x) ⦃ r => r = cont (it', if x = none ∧ p L[i.val] then some i else x) ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) = ok (done x)) :
    loop body (⟨0#usize, b⟩, none) ⦃ r => r.map (·.val) = L.findIdx? p ⦄ := by
  refine index_loop body (fun k x => x.map (·.val) = (L.take k).findIdx? p) _ _ b none (by simp) (by simp) ?_ ?_
  · intro i it it' x hi e h
    refine spec_mono (hs i it it' x (hb ▸ hi) e) fun _ q => ⟨_, q, ?_⟩
    rw [List.take_add_one, List.getElem?_eq_getElem (hb ▸ hi), List.findIdx?_append, ← h]
    cases x <;> cases c : p L[i.val] <;> simp [c, List.findIdx?_cons, show min i.val L.length = i.val by omega]
  · intro it it' x e h
    rw [hd it it' x e]; exact (spec_ok _).2 ⟨_, rfl, by rwa [hb, List.take_length] at h⟩

theorem mul_ok (a b : Usize) (h : a.val * b.val < 2 ^ 32) : a * b ⦃ r => r.val = a.val * b.val ⦄ := by
  have := usize_big
  step as ⟨r, hr⟩; exact hr
theorem val_ne {k c : U8} (h : k = c → False) : k.val ≠ c.val := fun e => h (UScalar.eq_of_val_eq e)
theorem three (a : Array Usize 3#usize) (k : Usize) (h : k.val < 3) : a.index_usize k ⦃ r => r.val = (nats a.val)[k.val]! ⦄ := by
  step as ⟨r, hr⟩
  rw [hr, nats_at rfl]
theorem told_bytes_spec (W : Words64) {p} (h : Row p) (k : U8) : signer.told_bytes p k ⦃ r => r.val = toldBytes p k.val ∧ r.val ≤ 289 ⦄ := by
  have := sizes h
  unfold signer.told_bytes
  split
  · refine spec_bind (keepers_spec W h) fun n hn => ?_
    step as ⟨r, hr⟩; exact ⟨by rw [hr, hn]; rfl, by omega⟩
  · exact (spec_ok _).2 ⟨rfl, by simp⟩
  · exact (spec_ok _).2 ⟨rfl, by simp⟩
  · refine spec_bind (keepers_spec W h) fun n hn => ?_
    step as ⟨r, hr⟩
    step as ⟨r', hr'⟩; exact ⟨by rw [hr', hr, hn]; rfl, by omega⟩
  · rename_i a b c d
    have : k.val ≠ 1 ∧ k.val ≠ 3 ∧ k.val ≠ 4 ∧ k.val ≠ 6 := ⟨val_ne a, val_ne b, val_ne c, val_ne d⟩
    refine (spec_ok _).2 ⟨?_, by simp⟩
    unfold toldBytes
    split <;> first | rfl | omega
theorem free_spec (h : Held) (k : U8) (i : Usize) : Held.free h k i ⦃ r => (r = true ↔ Free h k.val i.val) ⦄ := by
  unfold Held.free
  split
  · show _ ⦃ r => r = true ↔ (h.attempts.val[i.val]?.join).isSome ⦄
    dsimp only
    split
    · step as ⟨o, e⟩; rw [List.getElem?_eq_getElem (by scalar_tac), e]; rfl
    · rw [List.getElem?_eq_none (by scalar_tac)]; simp
  · show _ ⦃ r => r = true ↔ h.kits.val[i.val]? = some true ⦄
    dsimp only
    split
    · step as ⟨o, e⟩; rw [List.getElem?_eq_getElem (by scalar_tac), e]; simp
    · rw [List.getElem?_eq_none (by scalar_tac)]; simp
  · rename_i a b
    have : k.val ≠ 0 ∧ k.val ≠ 1 := ⟨val_ne a, val_ne b⟩
    rw [free_two h (by omega)]
    show _ ⦃ r => r = true ↔ (h.coins.val[i.val]?.join).isSome ⦄
    dsimp only
    split
    · step as ⟨o, e⟩; rw [List.getElem?_eq_getElem (by scalar_tac), e]; rfl
    · rw [List.getElem?_eq_none (by scalar_tac)]; simp
theorem index_spec (b : Slice U8) (h : b.val.length = 2) : signer.index b ⦃ r => r.val = number (bytes b.val) ⦄ := by
  unfold signer.index
  step as ⟨x, hx⟩
  simp only [lift, bind_tc_ok]
  step as ⟨y, hy⟩
  step as ⟨z, hz⟩
  step as ⟨r, hr⟩
  match e : b.val, h with
  | [u, v], _ => simp only [e, List.getElem_cons_zero, List.getElem_cons_succ] at hx hy; simp [hr, hz, hx, hy, number, Nat.ofDigits]
theorem tail_index (short : Slice U8) (h : short.val.length = 10) {β} {f : Usize → Result β} {P}
    (k : ∀ i : Usize, i.val = number ((bytes short.val).drop 8) → f i ⦃ P ⦄) : (do
      let s ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8) short { start := 8#usize }
      let i ← signer.index s
      f i) ⦃ P ⦄ := by
  step as ⟨t, ht, lt⟩
  exact spec_bind (index_spec t (by simp [ht, h])) fun i hi => k i (by rw [hi, ht, bytes_drop])
theorem batch_spec (G : Signer) (short : Slice U8) (h : 8 ≤ short.val.length) :
    Signer.batch G short ⦃ r => r.map (·.val) = Store.find G.stock.val (bytes short.val) ⦄ := by
  unfold Signer.batch Signer.batch_loop
  refine first_loop _ G.stock.val _ _ (by simp) (fun i it it' x hi e => ?_) fun it it' x e => by simp only [Signer.batch_loop.body, e, bind_tc_ok]; rfl
  simp only [Signer.batch_loop.body, e, bind_tc_ok, slice_eq]
  cases x with
  | some _ => exact (spec_ok _).2 (by simp)
  | none =>
    simp only [core.option.Option.is_none, Option.isNone_none, if_true, uncurry_apply_pair]
    step as ⟨y, hy⟩
    step as ⟨u, hu⟩
    step as ⟨v, hv⟩
    rw [← apply_ite ok, spec_ok, ← apply_ite cont, ← apply_ite (Prod.mk it')]
    simp only [hu, hv, hy, ridOf, ← bytes_take, bytes_inj, List.slice, List.drop_zero, Nat.sub_zero, Array.val_to_slice]
theorem find_spec (W : Words64) {G : Signer} {L} (h : List.Forall₂ (IsList G.s) G.lists.val L) (short : Slice U8) :
    Signer.find G short ⦃ r => r.map (·.val) = L.findIdx? (·.coin.short = bytes short.val) ⦄ := by
  unfold Signer.find Signer.find_loop
  refine first_loop _ L _ _ (by simp [h.length_eq]) (fun i it it' x hi e => ?_) fun it it' x e => by simp only [Signer.find_loop.body, e, bind_tc_ok]; rfl
  simp only [Signer.find_loop.body, e, bind_tc_ok, same_bytes]
  cases x with
  | some _ => exact (spec_ok _).2 (by simp)
  | none =>
    obtain ⟨_, q⟩ := forall₂_at h (List.getElem?_eq_getElem hi)
    simp only [core.option.Option.is_none, Option.isNone_none, if_true, uncurry_apply_pair]
    step as ⟨y, hy⟩
    refine spec_bind (short_spec W _) fun a ha => ?_
    rw [← apply_ite ok, spec_ok, ← apply_ite cont, ← apply_ite (Prod.mk it'), ha, hy, q.coin.1]

/-- Item number i of a list. -/
theorem item_at {s l o} (h : IsList s l o) (i : Usize) (hi : i.val < 2 * l.positions.val.length) {β} {f : view.Name → Result β} {P}
    (k : ∀ n, o.items[i.val]? = some (item n) → f n ⦃ P ⦄) : (do
      let i1 ← i / 2#usize
      let p ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice list.Position) l.positions i1
      let i2 ← i % 2#usize
      let n ← Array.index_usize p.names i2
      f n) ⦃ P ⦄ := by
  step as ⟨a, ha⟩
  step as ⟨x, hx⟩
  step as ⟨b, hb⟩
  step as ⟨n, hn⟩
  refine k n ?_
  have : o.items = (l.positions.val.flatMap (·.names.val)).map item := by
    have := h.places
    unfold Opened.items
    generalize l.positions.val = u, o.places = v at this
    induction this with
    | nil => rfl
    | cons a _ ih => rw [List.flatMap_cons, List.flatMap_cons, List.map_append, ih, a.names.1]
  rw [this, List.getElem?_map, show i.val = 2 * a.val + b.val by omega, hn, hx]
  have two : ∀ (u : List list.Position) (a : ℕ) (ha : a < u.length) (b : ℕ), b < 2 → (u.flatMap (·.names.val))[2 * a + b]? = u[a].names.val[b]? := by
    intro u
    induction u with
    | nil => simp
    | cons y u ih =>
      have ly : y.names.val.length = 2 := y.names.property
      intro a ha b hb
      rw [List.flatMap_cons]
      cases a with
      | zero => rw [List.getElem?_append_left (by omega)]; simp
      | succ a => rw [List.getElem?_append_right (by omega), ly, show 2 * (a + 1) + b - 2 = 2 * a + b by omega, ih a (by simpa using ha) b hb]; rfl
  rw [two _ _ (by omega) _ (by omega), List.getElem?_eq_getElem]; rfl
theorem items_length (o : Opened) : o.items.length = 2 * o.places.length := by
  simp [Opened.items, List.length_flatMap, Nat.mul_comm]
theorem any_item {o : Opened} {P : Item → Prop} : (∃ j < 2 * o.places.length, ∃ x ∈ o.items[j]?, P x) ↔ ∃ x ∈ o.items, P x :=
  ⟨fun ⟨_, _, x, a, b⟩ => ⟨x, List.mem_of_getElem? a, b⟩, fun ⟨x, a, b⟩ =>
    let ⟨j, e⟩ := List.mem_iff_getElem?.1 a; ⟨j, items_length o ▸ (List.getElem?_eq_some_iff.1 e).1, x, e, b⟩⟩
theorem same_short (W : Words64) (n : view.Name) (short : Slice U8) (h : short.val.length = 10) (len : Usize) (kind : ℕ)
    (hl : len.val = if kind = 3 then 8 else 10) : (do
      let a ← view.Name.short n
      let s ← core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeToUsizeSlice U8)) a { «end» := len }
      let s1 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice U8) short { «end» := len }
      core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s s1) ⦃ r => r = true ↔
        if kind = 3 then (item n).short.take 8 = (bytes short.val).take 8 else (item n).short = bytes short.val ⦄ := by
  have : len.val ≤ 10 := by split at hl <;> omega
  refine spec_bind (short_spec W n) fun a ha => ?_
  have la : a.val.length = 10 := a.property
  step as ⟨u, hu⟩
  step as ⟨v, hv⟩
  rw [slice_eq, spec_ok, decide_eq_true_eq, hu, hv, ← ha]
  simp only [List.slice, List.drop_zero, Nat.sub_zero, Array.val_to_slice, hl, ← bytes_take, bytes_inj]
  split
  · rfl
  · rw [List.take_of_length_le la.le, List.take_of_length_le h.le]
theorem names_spec (W : Words64) {s l o} (h : IsList s l o) (fit : FitList s.record.profile o) (short : Slice U8) (ls : short.val.length = 10) (kind : U8) :
    signer.names l short kind ⦃ r => r = true ↔ o.Names (bytes short.val) kind.val ⦄ := by
  have lp := h.places.length_eq
  have := fit.places.2.1
  unfold signer.names
  refine spec_bind (Pₘ := fun len => len.val = if kind.val = 3 then 8 else 10) ?_ fun len hl => ?_
  · split <;> refine (spec_ok _).2 ?_
    exacts [by rw [if_pos (by scalar_tac)]; rfl, by rw [if_neg (by scalar_tac)]; rfl]
  refine spec_bind (Pₘ := fun r => r.1 = l ∧ (r.2 = true ↔ 2 ≤ kind.val ∧
    if kind.val = 3 then o.coin.short.take 8 = (bytes short.val).take 8 else o.coin.short = bytes short.val)) ?_ fun ⟨l', out⟩ ⟨q, ho⟩ => ?_
  · have c2 : view.COIN.val = 2 := by simp [view.COIN]
    split
    · have := same_short W l.coin short ls len kind.val hl
      simp only [← bind_assoc_eq] at this ⊢
      exact spec_bind this fun r hr => (spec_ok _).2 ⟨rfl, by rw [hr, h.coin.1]; exact (and_iff_right (by scalar_tac)).symm⟩
    · exact (spec_ok _).2 ⟨rfl, by simp; scalar_tac⟩
  dsimp only at q ho
  subst q
  step as ⟨n, hn⟩
  unfold signer.names_loop
  refine spec_mono (any_loop _ (fun j => ∃ x ∈ o.items[j]?, (kind.val = 3 ∨ kind.val = x.kind) ∧
    if kind.val = 3 then x.short.take 8 = (bytes short.val).take 8 else x.short = bytes short.val) n out id (fun i it it' x hi e => ?_)
    fun it it' x e => by simp only [signer.names_loop.body, e, bind_tc_ok]; rfl) ?_
  · simp only [signer.names_loop.body, e, bind_tc_ok]
    refine item_at h i (by scalar_tac) fun y ey => ?_
    have := same_short W y short ls len kind.val hl
    simp only [ey, Option.mem_def, Option.some.injEq, exists_eq_left']
    split
    · simp only [← bind_assoc_eq] at this ⊢
      rw [bind_assoc_eq]
      refine spec_bind this fun r hr => ?_
      rw [bind_tc_ok]
      exact (spec_ok _).2 ⟨r, rfl, hr.trans (and_iff_right (Or.inl (by scalar_tac))).symm⟩
    · rename_i c
      have c : kind.val ≠ 3 := by scalar_tac
      simp only [bind_assoc_eq, bind_tc_ok, uncurry_apply_pair]
      split
      · simp only [← bind_assoc_eq] at this ⊢
        exact spec_bind this fun r hr => (spec_ok _).2 ⟨r, rfl, by
          rw [hr, if_neg c]; exact (and_iff_right (Or.inr (congrArg UScalar.val ‹kind = _›))).symm⟩
      · rw [bind_tc_ok]
        exact (spec_ok _).2 ⟨false, rfl, iff_of_false nofun fun q => q.1.elim c fun q => ‹¬ _› (UScalar.eq_of_val_eq q)⟩
  · rintro _ ⟨x, rfl, hx⟩
    rw [hx, ho, hn, alloc.vec.Vec.len_val, alloc.vec.Vec.length, lp, any_item]; rfl

theorem used_spec {G : Signer} {m} (h : IsMemory G m) (f : FitMemory G.s.record.profile m) (b : Usize) (hb : b.val < m.stock.length) :
    Signer.used G b ⦃ r => r = true ↔ (∃ kind < 3, ∃ i < count m.stock[b.val].order kind, Free m.stock[b.val] kind i) ∨
      ∃ o ∈ m.lists, ∃ x ∈ o.items, x.rid = ridOf m.stock[b.val] ⦄ := by
  have st := h.stock
  unfold Signer.used
  step as ⟨y, hy⟩
  obtain rfl : y = m.stock[b.val] := by simp only [hy, st]
  generalize m.stock[b.val] = y
  unfold Signer.used_loop0
  refine spec_bind (any_loop _ (fun kind => ∃ i < count y.order kind, Free y kind i) _ false (y, ·) (fun k it it' x hk e => ?_)
    fun it it' x e => by simp only [Signer.used_loop0.body, e, bind_tc_ok]; rfl) ?_
  · simp only [Signer.used_loop0.body, e, bind_tc_ok]
    refine spec_bind (three _ k hk) fun n hn => ?_
    unfold Signer.used_loop0_loop0
    refine spec_bind (any_loop _ (Free y k.val) n x id (fun i it it' x hi e => ?_)
      fun it it' x e => by simp only [Signer.used_loop0_loop0.body, e, bind_tc_ok]; rfl) ?_
    · simp only [Signer.used_loop0_loop0.body, e, bind_tc_ok, lift]
      refine spec_bind (free_spec ..) fun r hr => (spec_ok _).2 ⟨r, rfl, ?_⟩
      rwa [show (UScalar.cast .U8 k).val = k.val by scalar_tac] at hr
    · rintro _ ⟨r, rfl, hr⟩
      refine (spec_ok _).2 ⟨decide (∃ i < count y.order k.val, Free y k.val i), ?_, by simp⟩
      refine congrArg (fun t => cont (it', t)) (Bool.eq_iff_iff.2 ?_)
      rw [hr, Bool.or_eq_true, decide_eq_true_eq, hn]; rfl
  rintro _ ⟨out, rfl, ho⟩
  simp only [uncurry_apply_pair, Signer.used_loop1]
  refine index_loop _ (fun k (x : Held × Bool) => x.1 = y ∧ (x.2 = true ↔ out = true ∨ ∃ o ∈ m.lists.take k, ∃ x ∈ o.items, x.rid = ridOf y)) _ _ _ _
    (by simp) (by simp) ?_ ?_
  · rintro k it it' ⟨y', x⟩ hk e ⟨q0, hx⟩
    obtain rfl : y = y' := q0.symm
    have hk : k.val < m.lists.length := by rw [← h.lists.length_eq]; simpa using hk
    obtain ⟨hk', q⟩ := forall₂_at h.lists (List.getElem?_eq_getElem hk)
    have := (f.lists _ (List.getElem_mem hk)).1.places.2.1
    have lp := q.places.length_eq
    simp only [Signer.used_loop1.body, e, bind_tc_ok]
    step as ⟨l, hl⟩
    subst hl
    step as ⟨n, hn⟩
    unfold Signer.used_loop1_loop0
    refine spec_bind (any_loop _ (fun j => ∃ x ∈ m.lists[k.val].items[j]?, x.rid = ridOf y) n x (y, ·) (fun i it it' x hi e => ?_)
      fun it it' x e => by simp only [Signer.used_loop1_loop0.body, e, bind_tc_ok]; rfl) ?_
    · simp only [Signer.used_loop1_loop0.body, e, bind_tc_ok, array_eq]
      step as ⟨l, hl⟩
      subst hl
      refine item_at q i (by scalar_tac) fun n en => (spec_ok _).2 ⟨_, rfl, ?_⟩
      simp [en, item, ridOf, Array.eq_iff]
    · rintro _ ⟨r, rfl, hr⟩
      refine (spec_ok _).2 ⟨_, rfl, rfl, ?_⟩
      rw [hr, hx, hn, alloc.vec.Vec.len_val, alloc.vec.Vec.length, lp, any_item, List.take_add_one, List.getElem?_eq_getElem hk, or_assoc]
      simp only [List.mem_append, Option.toList_some, List.mem_singleton, or_and_right, exists_or, exists_eq_left]
  · rintro it it' ⟨_, x⟩ e ⟨rfl, hx⟩
    simp only [Signer.used_loop1.body, e, bind_tc_ok]
    rw [List.take_of_length_le (by simp [h.lists.length_eq]), ho] at hx
    exact (spec_ok _).2 ⟨_, rfl, by simpa using hx⟩

end Refine.OutsideTables.Proof.Sign
