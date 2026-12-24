import Refine.StatelessKeygen.Proof.SeedsMake3
/-! # Dealings and forwards -/
noncomputable section
namespace Refine.StatelessKeygen
open Aeneas Aeneas.Std Result Common Rust Classical nunatak_stateless Aeneas.Std.WP
open Refine.Stateless (Brief Words64 str8 ascii Gives)

attribute [local step] view_spec view_at_spec prf_spec
open Seeds
variable [Outside] {E : Setting} (law : Laws E.toCalls)
include law
@[step] theorem deal_body_spec (sigma) (i j : Usize) : keygen.seeds.deal_body sigma i j ⦃ r =>
    bytes r.val = (others i.val j.val).flatMap (E.contribution (bytes sigma.val)) ++ E.part (bytes sigma.val) j.val ∧
      r.val.length ≤ 160 ⦄ := by
  unfold keygen.seeds.deal_body keygen.seeds.deal_body_loop
  try unfold alloc.vec.Vec.deref
  have := usize_big
  have h4 := parties
  rw [deal_body_len, bind_tc_ok]
  have e0 : (alloc.vec.Vec.with_capacity U8 96#usize).val = [] := rfl
  have lc (l : ℕ) : (E.contribution (bytes sigma.val) l).length = 32 := by simp [Calls.contribution]
  have lp := append_to (·.val) (fun (x : Span × alloc.vec.Vec U8) => keygen.seeds.deal_body_loop.body sigma i j x.1 x.2)
    (fun l => if l ≠ i.val ∧ l ≠ j.val then E.contribution (bytes sigma.val) l else []) params.PARTIES
    (alloc.vec.Vec.with_capacity U8 96#usize) 32 (fun l _ => by split <;> simp [lc]) (by
      intro l it it' x hl e lx
      simp only [keygen.seeds.deal_body_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
      rw [e0] at lx
      split
      · split
        · have c : l.val ≠ i.val ∧ l.val ≠ j.val := by constructor <;> scalar_tac
          step*
          exact ⟨_, rfl, by simp_all⟩
        · simp_all
      · simp_all) (by intro it it' x e; simp [keygen.seeds.deal_body_loop.body, e])
  step with lp as ⟨b, eb, lb⟩
  rw [e0, h4] at eb lb
  step*
  exact ⟨by rw [others_flatMap]; simp_all, by simp_all⟩
/-- The item for peer j, from the first of its hellos. -/
def itemFor (E : Setting) (σ : Bytes) (i : ℕ) (ctx : Bytes) (hs : List Hello) (j : ℕ) : Option Item :=
  (hs.find? (·.src = j)).bind fun h =>
    E.encrypt σ i j h.keys[i]! "deal" ctx ((others i j).flatMap (E.contribution σ) ++ E.part σ j)
theorem item_spec (me : Usize) (sigma purpose) (hs : Slice keygen.seeds.Hello) (ctx) (hp : bytes purpose.val = E.π)
    (hm : me.val < 4) (hf : ∀ h ∈ hs.val, (toHello h).Fits) (items : alloc.vec.Vec keygen.seeds.Item) (seen : Std.Array Bool 4#usize)
    (j : Usize) (hj : j.val < 4) (fresh : seen.val[j.val]! = false) (hl : items.val.length ≤ 4) :
    keygen.seeds.Dealing.make_loop0_loop0 ⟨0#usize, hs.len⟩ me sigma purpose hs ctx items seen j ⦃ x y =>
      (∀ i, i ≠ j.val → y.val[i]! = seen.val[i]!) ∧ ∃ new, x.val = items.val ++ new ∧ (∀ z ∈ new, (toItem z).Fits) ∧
        new.map toItem = if j.val ≠ me.val then
          (itemFor E (bytes sigma.val) me.val (bytes ctx.val) (hs.val.map toHello) j.val).toList else [] ⦄ := by
  unfold keygen.seeds.Dealing.make_loop0_loop0
  try unfold alloc.vec.Vec.deref
  have := usize_big
  refine index_loop _ (fun k (x : alloc.vec.Vec keygen.seeds.Item × Std.Array Bool 4#usize) =>
    (∀ i, i ≠ j.val → x.2.val[i]! = seen.val[i]!) ∧
    (x.2.val[j.val]! = true ↔ j.val ≠ me.val ∧ ∃ h ∈ (hs.val.take k).map toHello, h.src = j.val) ∧
    ∃ new, x.1.val = items.val ++ new ∧ (∀ z ∈ new, (toItem z).Fits) ∧ new.map toItem = if j.val ≠ me.val then
      (itemFor E (bytes sigma.val) me.val (bytes ctx.val) ((hs.val.take k).map toHello) j.val).toList else []) _ _ _ _ (by simp)
    ⟨fun _ _ => rfl, by simp [fresh], [], by simp, by simp, by simp [itemFor]⟩ ?_ ?_
  · rintro k it it' ⟨x, y⟩ hk e ⟨h1, h2, new, h3, h4, h5⟩
    have hk : k.val < hs.val.length := by simpa using hk
    dsimp only at h1 h2 h3
    have tk : (hs.val.take (k.val + 1)).map toHello = (hs.val.take k.val).map toHello ++ [toHello hs.val[k.val]] := by
      rw [List.take_succ_eq_append_getElem hk, List.map_append]; rfl
    have fh := hf _ (List.getElem_mem hk)
    simp only [keygen.seeds.Dealing.make_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, slice_at hs k hk,
      array_at y j hj, tk]
    generalize hs.val[k.val] = h at fh ⊢
    generalize (hs.val.take k.val).map toHello = before at h2 h5 ⊢
    have keep : (toHello h).src ≠ j.val ∨ j.val = me.val ∨ y.val[j.val]! = true →
        (y.val[j.val]! = true ↔ j.val ≠ me.val ∧ ∃ g ∈ before ++ [toHello h], g.src = j.val) ∧
        new.map toItem = if j.val ≠ me.val then
          (itemFor E (bytes sigma.val) me.val (bytes ctx.val) (before ++ [toHello h]) j.val).toList else [] := by
      rintro (c | c | c)
      · exact ⟨by rw [h2]; simp [c], by simp [h5, c, itemFor, List.find?_append]⟩
      · exact ⟨by rw [h2]; simp [c], by simp [h5, c]⟩
      · obtain ⟨ne, g, hg, q⟩ := h2.1 c
        have : (before.find? (·.src = j.val)).isSome := List.find?_isSome.2 ⟨g, hg, by simpa using q⟩
        refine ⟨⟨fun _ => ⟨ne, g, by simp [hg], q⟩, fun _ => c⟩, ?_⟩
        rw [h5, itemFor, itemFor, List.find?_append, Option.or_of_isSome this]
    split
    · have ej : (toHello h).src = j.val := by simp_all [toHello]
      split
      · have ne : j.val ≠ me.val := by scalar_tac
        split
        · obtain ⟨k1, k2⟩ := keep (.inr (.inr ‹_›))
          exact (spec_ok _).2 ⟨_, rfl, h1, k1, new, h3, h4, by simpa [ne] using k2⟩
        · rename_i unseen
          have no : before.find? (·.src = j.val) = none :=
            List.find?_eq_none.2 fun g hg q => unseen (h2.2 ⟨ne, g, hg, by simpa using q⟩)
          have n0 : new = [] := by simpa [ne, itemFor, no] using h5
          step as ⟨_, back, _, eb⟩
          step as ⟨body, e1, l1⟩
          rw [array_at h.keys me hm, bind_tc_ok]
          have lk := fits_keys fh me hm
          have dk := congrArg List.length (deref_val h.keys.val[me.val]!)
          step as ⟨s1, es1⟩
          step as ⟨made, fm, em⟩
          replace em := em "deal" (by rw [es1]; rfl)
          step
          have now : itemFor E (bytes sigma.val) me.val (bytes ctx.val) (before ++ [toHello h]) j.val = made.map toItem := by
            rw [em, itemFor, List.find?_append, no]
            simp only [Option.none_or, List.find?_cons, ej, decide_true, Option.bind_some, deref_val, Seeds.from_val, e1]
            simp only [toHello, owned_getElem!]
          have y1 : ∀ i, i ≠ j.val → (back true).val[i]! = seen.val[i]! := fun i q => by
            rw [← h1 i q, eb]; simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm q)]
          have y2 : (back true).val[j.val]! = true ↔ j.val ≠ me.val ∧ ∃ g ∈ before ++ [toHello h], g.src = j.val := by
            rw [eb]; simp [hj, ne, ej]
          have l96 : body.val.length ≤ 256 := by omega
          cases made with
          | none => exact (spec_ok _).2 ⟨_, rfl, y1, y2, [], by simp [h3, n0], by simp, by simp [now]⟩
          | some z =>
            obtain ⟨f1, f2, f3⟩ := fm z rfl
            have lx : x.val.length ≤ 4 := by simp [h3, n0, hl]
            step as ⟨x1, ex⟩
            refine ⟨_, rfl, y1, y2, [z], by simp [ex, h3, n0], ?_, by simp [now, ne]⟩
            simp only [List.mem_singleton, forall_eq]
            exact ⟨by simpa [toItem, f1] using hj, by simpa [toItem] using f2, by simpa [toItem, f3] using l96⟩
      · have c : j.val = me.val := by scalar_tac
        exact (spec_ok _).2 ⟨_, rfl, h1, (keep (.inr (.inl c))).1, new, h3, h4, (keep (.inr (.inl c))).2⟩
    · have c : (toHello h).src ≠ j.val := by simp only [toHello]; scalar_tac
      exact (spec_ok _).2 ⟨_, rfl, h1, (keep (.inl c)).1, new, h3, h4, (keep (.inl c)).2⟩
  · rintro it it' ⟨x, y⟩ e ⟨h1, -, new, h3, h4, h5⟩
    simp only [keygen.seeds.Dealing.make_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    rw [List.take_of_length_le (by simp)] at h5
    exact ⟨_, rfl, h1, new, h3, h4, h5⟩
theorem items_spec (me : Usize) (sigma purpose) (hs : Slice keygen.seeds.Hello) (ctx) (hp : bytes purpose.val = E.π)
    (hm : me.val < 4) (hf : ∀ h ∈ hs.val, (toHello h).Fits) :
    keygen.seeds.Dealing.make_loop0 ⟨0#usize, params.PARTIES⟩ me sigma purpose hs ctx (.new _) (Array.repeat 4#usize false) ⦃ x =>
      x.val.map toItem = (others me.val me.val).filterMap
        (itemFor E (bytes sigma.val) me.val (bytes ctx.val) (hs.val.map toHello)) ∧
      (∀ z ∈ x.val, (toItem z).Fits) ∧ x.val.length ≤ 3 ⦄ := by
  unfold keygen.seeds.Dealing.make_loop0
  try unfold alloc.vec.Vec.deref
  have h4 := parties
  set f := itemFor E (bytes sigma.val) me.val (bytes ctx.val) (hs.val.map toHello)
  refine index_loop _ (fun k (x : alloc.vec.Vec keygen.seeds.Item × Std.Array Bool 4#usize) =>
    (∀ i, k ≤ i → i < 4 → x.2.val[i]! = false) ∧ (∀ z ∈ x.1.val, (toItem z).Fits) ∧ x.1.val.length ≤ k ∧
    x.1.val.map toItem = (List.range k).flatMap fun j => if j ≠ me.val ∧ j ≠ me.val then (f j).toList else []) _ _ _ _ (by simp)
    ⟨fun i _ hi => by interval_cases i <;> rfl, by simp, by simp, by simp⟩ ?_ ?_
  · rintro j it it' ⟨x, y⟩ hj e ⟨h1, h2, h3, h5⟩
    dsimp only at h1 h2 h3 h5
    simp only [keygen.seeds.Dealing.make_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step with item_spec law me sigma purpose hs ctx hp hm hf x y j (by omega) (h1 _ le_rfl (by omega)) (by omega)
      as ⟨x1, y1, g1, new, g2, g3, g4⟩
    have ln : new.length ≤ 1 := by
      have := congrArg List.length g4
      rw [List.length_map] at this
      rw [this]; split
      · exact Option.length_toList_le
      · simp
    refine ⟨_, rfl, fun i a b => by rw [g1 i (by omega), h1 i (by omega) b], fun z hz => ?_, by simp [g2]; omega, ?_⟩
    · rcases List.mem_append.1 (g2 ▸ hz) with q | q
      exacts [h2 z q, g3 z q]
    · simp only [g2, List.map_append, h5, g4, List.range_succ, List.flatMap_append, List.flatMap_singleton, and_self]; rfl
  · rintro it it' ⟨x, y⟩ e ⟨-, h2, -, h5⟩
    simp only [keygen.seeds.Dealing.make_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    rw [h4, ← others_flatMap, ← List.filterMap_eq_flatMap_toList] at h5
    refine ⟨_, rfl, h5, h2, ?_⟩
    have := congrArg List.length h5
    rw [List.length_map] at this
    exact this ▸ (List.length_filterMap_le ..).trans (others_three hm _)
@[step] theorem dealing_make_spec (me : Usize) (draw : U8) (sigma) (sk : Slice U8) (ids purpose) (hs : Slice keygen.seeds.Hello)
    (hi : owned ids.val = E.ids) (hp : bytes purpose.val = E.π) (hm : me.val < 4) (hf : ∀ h ∈ hs.val, (toHello h).Fits) :
    keygen.seeds.Dealing.make me draw sigma sk ids purpose hs ⦃ r =>
      Gives r (E.deal (bytes sk.val) (bytes sigma.val) me.val draw.val (hs.val.map toHello)) fun a b =>
        (toHeader a.header, a.items.val.map toItem) = b ∧ GoodReply (.Deal a) ⦄ := by
  unfold keygen.seeds.Dealing.make
  try unfold alloc.vec.Vec.deref
  have := usize_big
  step as ⟨t, et⟩
  step as ⟨ctx, ec⟩
  step with items_spec law me sigma purpose hs ctx hp hm hf as ⟨items, ei, fi, li⟩
  have lp : keygen.seeds.Dealing.make_loop1 ⟨0#usize, items.len⟩ items (.new _) ⦃ v =>
      strings v.val = (items.val.map toItem).map E.itemHash ⦄ := by
    unfold keygen.seeds.Dealing.make_loop1
    refine index_loop _ (fun k (v : alloc.vec.Vec (Std.Array U8 64#usize)) =>
      strings v.val = ((items.val.take k).map toItem).map E.itemHash) _ _ _ _ (by simp) (by simp [strings]) ?_ ?_
    · intro k it it' v hk e hv
      have hk : k.val < items.val.length := by simpa using hk
      have lv : v.val.length ≤ 3 := by have := congrArg List.length hv; simp at this; omega
      have := fi _ (List.getElem_mem hk)
      simp only [keygen.seeds.Dealing.make_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair, vec_at items k hk]
      step as ⟨a, ea⟩
      step as ⟨v1, e1⟩
      refine ⟨_, rfl, ?_⟩
      rw [List.take_succ_eq_append_getElem hk, List.map_append, List.map_append, ← hv, e1]
      simp [strings, ea]
    · intro it it' v e hv
      simp only [keygen.seeds.Dealing.make_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
      exact ⟨_, rfl, by rw [hv, List.take_of_length_le (by simp)]⟩
  step with lp as ⟨v, ev⟩
  have lv : v.val.length ≤ 3 := by have := congrArg List.length ev; simp at this; omega
  step as ⟨s, es⟩
  step as ⟨v1, e1, l1⟩
  step as ⟨r, er⟩
  replace er := er "deal" (by rw [es]; rfl)
  rw [Seeds.from_val, e1] at er
  have d : E.deal (bytes sk.val) (bytes sigma.val) me.val draw.val (hs.val.map toHello) =
      (E.sig (bytes sk.val) me.val "deal" (E.dealt ⟨me.val, draw.val, strings t.val, strings v.val, []⟩)).map fun s =>
        (⟨me.val, draw.val, strings t.val, strings v.val, s⟩, items.val.map toItem) := by
    rw [ev, ei, ec, et]; rfl
  rw [d]
  simp only [toHeader, show bytes (alloc.vec.Vec.new U8).val = [] from rfl] at er
  revert er
  cases r <;> cases E.sig (bytes sk.val) me.val "deal" (E.dealt ⟨me.val, draw.val, strings t.val, strings v.val, []⟩) <;>
    simp [Gives, Stateless.branch_ok, Stateless.branch_err, Stateless.try_err, Except.map, toHeader, GoodReply, Header.Fits]
  intro h1 h2
  exact ⟨h1, hm, lv, h2, li, fi⟩
/-- A holder of all shared bytes forwards them, or gives none if the receiver's key fails. -/
@[step] theorem make_forward_spec (me : Usize) (sigma) (sk : Slice U8) (ids purpose L held hello) (hi : owned ids.val = E.ids)
    (hp : bytes purpose.val = E.π) (hm : me.val < 4) (hL : (toList L).Fits) (hh : (toHello hello).Fits) (hb : GoodHeld held) (ne : hello.from.val ≠ me.val)
    (all : ∀ x ∈ shared (toList L) me.val hello.from.val, toHeld held x.1 x.2 ≠ none) :
    keygen.seeds.make_forward me sigma sk ids purpose L held hello ⦃ r =>
      let y := E.forward (bytes sk.val) (bytes sigma.val) me.val (toList L) (toHeld held) (toHello hello)
      match r with
      | .Ok (some w) => y = .ok (toForward w) ∧ (toForward w).Fits
      | .Ok none => y = .error .Order
      | .Err a => y = .error a ⦄ := by
  unfold keygen.seeds.make_forward
  try unfold alloc.vec.Vec.deref
  have := usize_big
  have hs : hello.from.val < 4 := hh.1
  have lL : L.val.length ≤ 4 := by simpa [toList] using hL.1
  rw [if_neg (by scalar_tac)]
  step as ⟨keys, ek, lk⟩
  have l8 : keys.val.length ≤ 8 := by
    have := shared_le (toList L) hL.1 hm hs ne.symm
    rwa [← ek, toPairs, List.length_map] at this
  step as ⟨n, en⟩
  have lp : keygen.seeds.make_forward_loop ⟨0#usize, keys.len⟩ held keys (alloc.vec.Vec.with_capacity U8 n) true ⦃ b k =>
      k = true ∧ bytes b.val = (toPairs keys.val).flatMap (toHeld held).get ∧ b.val.length ≤ 256 ⦄ := by
    unfold keygen.seeds.make_forward_loop
    refine index_loop _ (fun k (x : keygen.seeds.Bytes × alloc.vec.Vec U8 × Bool) => x.1 = held ∧ x.2.2 = true ∧
      bytes x.2.1.val = ((toPairs keys.val).take k).flatMap (toHeld held).get ∧ x.2.1.val.length ≤ 32 * k) _ _ _ _ (by simp)
      (by simp [alloc.vec.Vec.with_capacity]) ?_ ?_
    · rintro k it it' ⟨h, b, c⟩ hk e ⟨rfl, rfl, h1, h2⟩
      have hk : k.val < keys.val.length := by simpa using hk
      obtain ⟨i, l, il⟩ : ∃ i l, keys.val[k.val] = (i, l) := ⟨_, _, rfl⟩
      have tk : (toPairs keys.val).take (k.val + 1) = (toPairs keys.val).take k.val ++ [(i.val, l.val)] := by
        rw [List.take_succ_eq_append_getElem (by simpa [toPairs] using hk)]; simp [toPairs, il]
      have m : (i.val, l.val) ∈ shared (toList L) me.val hello.from.val :=
        ek ▸ List.mem_map.2 ⟨_, List.getElem_mem hk, by rw [il]⟩
      obtain ⟨hi, hl⟩ := shared_lt hL _ m
      have held' : (h.held.val[i.val]!).val[l.val]! = true := by
        by_contra q; exact all _ m (if_neg fun z => q z.2.2)
      simp only [keygen.seeds.make_forward_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, vec_at keys k hk, il, if_true,
        array_at h.held i hi, array_at h.b i hi, array_at (N := 4#usize) _ l hl, held']
      dsimp only at h1 h2
      step*
      refine ⟨_, rfl, rfl, rfl, ?_, by simp_all; omega⟩
      rw [body1_post, bytes_append, h1, s_post, to_slice_val, hb _ hi _ hl, tk]
      simp
    · rintro it it' ⟨h, b, c⟩ e ⟨-, h0, h1, h2⟩
      simp only [keygen.seeds.make_forward_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
      rw [vec_len_val] at h1 h2
      exact ⟨_, rfl, h0, by rw [h1, List.take_of_length_le (by simp [toPairs])], by dsimp only at h2; omega⟩
  step with lp as ⟨body, k, hk, eb, lb⟩
  subst hk
  step as ⟨lambda, el⟩
  rw [array_at hello.keys me hm, bind_tc_ok]
  have lkey := fits_keys hh me hm
  step as ⟨s1, es1⟩
  step as ⟨made, fm, em⟩
  replace em := em "forward" (by rw [es1]; rfl)
  step
  simp only [deref_val, Seeds.from_val, eb, ek, el] at em
  simp only [Setting.forward, toHello, owned_getElem!, ← em]
  cases made with
  | none => simp
  | some x =>
    obtain ⟨f1, f2, f3⟩ := fm x rfl
    have fx : (toItem x).Fits := ⟨by simpa [toItem, f1] using hs, by simpa [toItem] using f2, by simpa [toItem, f3] using lb⟩
    simp only [if_true]
    step as ⟨s3, es3⟩
    step as ⟨a, ea⟩
    step as ⟨v1, e1, l1⟩
    step as ⟨r, er⟩
    replace er := er "forward" (by rw [es3]; rfl)
    rw [Seeds.from_val, e1, el, ea] at er
    simp only [Option.map_some]
    revert er
    cases r <;> cases E.sig (bytes sk.val) me.val "forward" (E.lambda (toList L) ++ E.itemHash (toItem x)) <;>
      simp [Gives, Stateless.branch_ok, Stateless.branch_err, Stateless.try_err, Except.map, toForward, Forward.Fits, el]
    · intro h1 h2
      exact ⟨h1.symm, hm, fx, h2⟩
    · exact Eq.symm
end Refine.StatelessKeygen
