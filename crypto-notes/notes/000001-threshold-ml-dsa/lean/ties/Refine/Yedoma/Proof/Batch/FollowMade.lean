import Refine.Yedoma.Proof.Batch.FollowNear
/-! # The code forms the outputs -/
namespace Refine.Yedoma.Proof.Batch
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma Refine.Yedoma.Points Refine.Yedoma.Play
open Common (q)
variable [X : Engine]

theorem still_parts (b : Mind) (s l x good hot zeta) : Still (b.parts s l x good hot zeta) := .mapM (fun _ => (Still.entry _ _).bind fun _ =>
  .ite ((still_near _ _ _ _ _ _ _).bind fun _ => (Still.entry _ _).bind fun _ => (Still.entry _ _).bind fun _ => (still_origin _ _).bind fun _ =>
    (Still.entry _ _).bind fun _ => .pure _) (.pure _)) _
theorem still_lows (b : Mind) (s l x good hot zeta) : Still (b.lows s l x good hot zeta) := .mapM (fun _ => (Still.entry _ _).bind fun _ =>
  .ite ((still_origin _ _).bind fun _ => .optM (fun _ => (still_near _ _ _ _ _ _ _).bind fun _ => (still_top _ _ _).bind fun _ => .pure _) _)
    (.pure _)) _
omit X in
theorem to_vec_val {T : Type} (I : core.clone.Clone T) (h : ∀ x, I.clone x = ok x) (v : alloc.vec.Vec T) :
    alloc.slice.Slice.to_vec I v.deref ⦃ r => r.val = v.val ⦄ := by
  step as ⟨r, hr⟩
  rw [← deref_val v, hr]; rfl
omit X in
theorem clone_vec (v : alloc.vec.Vec U32) : (core.clone.CloneallocvecVec core.clone.CloneU32).clone v = ok v := by
  obtain ⟨s', e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := core.clone.CloneU32.clone) (s := v.slice) fun _ _ => rfl)
  simp [alloc.vec.CloneVec.clone, e, ← h]

section
variable (B : Below) {c : batch.Batch} {b : Mind} (h : Has c b) {i g : Usize} {s : Usize} {l : layout.Slot} {x : layout.Sort}
  (hi : c.layout.slots.val[i.val]? = some (s, l)) (hg : l.sorts.val[g.val]? = some x)
include h hi hg
theorem lot_small : 0 < x.count.val ∧ x.first.val + x.count.val ≤ 64 := by
  have : (s.val, Slot.of l) ∈ b.layout.slots := by rw [h.slots]; exact List.mem_map.2 ⟨_, List.mem_of_getElem? hi, rfl⟩
  exact (h.formed.2.2 _ this).1.lots.2 (.of x) (List.mem_map.2 ⟨_, List.mem_of_getElem? hg, rfl⟩)
omit h in
theorem slot_eq : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Usize × layout.Slot)) c.layout.slots i ⦃ r => r = (s, l) ⦄ := by
  obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 hi
  step as ⟨r, hr⟩
  rw [hr, h2]
omit h in
theorem sort_eq : batch.Batch.sort c i g ⦃ r => r = x ⦄ := by
  obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 hg
  unfold batch.Batch.sort
  refine spec_bind (slot_eq hi hg) ?_
  rintro _ rfl
  step as ⟨r, hr⟩
  rw [hr, h2]
include B
theorem made_parts_follows {m t} (good : Slice Bool) (read : batch.Read) (out : alloc.vec.Vec (Option items.Part)) (ho : out.val.length < 2 ^ 32)
    (e : b.parts s.val (.of l) (.of x) good.val (read.hot.val.map Deal.secret) (Deal.secret read.zeta) c.run = some (m, t)) :
    batch.Batch.made_parts c i g good read out ⦃ r => r.val.map (·.map Part.of) = out.val.map (·.map Part.of) ++ m ⦄ := by
  have M := B.max
  obtain ⟨hl, hm⟩ := at_range (Still.all (fun _ => (Still.entry _ _).bind fun _ =>
    .ite ((still_near _ _ _ _ _ _ _).bind fun _ => (Still.entry _ _).bind fun _ => (Still.entry _ _).bind fun _ => (still_origin _ _).bind fun _ =>
      (Still.entry _ _).bind fun _ => .pure _) (.pure _)) e)
  have hx := lot_small h hi hg
  unfold batch.Batch.made_parts
  refine spec_bind (sort_eq hi hg) ?_
  rintro x rfl
  refine pushes _ (Option.map Part.of) m _ _ hl.symm (fun a it it' y ha en hy => ?_) fun it it' y en => by
    simp [batch.Batch.made_parts_loop.body, en]
  have ha' : a.val < x.count.val := lt_of_lt_of_eq ha hl
  simp only [batch.Batch.made_parts_loop.body, en, bind_tc_ok]
  refine spec_bind (Pₘ := fun o => o.map Part.of = m[a.val]) ?_ fun o ho' => ?_
  swap
  · step as ⟨z, hz⟩
    exact ⟨z, o, rfl, hz, ho'⟩
  obtain ⟨gd, e1, e⟩ := (Still.entry _ _).run (hm a ha)
  obtain ⟨h1, e1⟩ := run_entry.1 e1
  simp only [Lot.of] at h1 e1
  unfold batch.Batch.made_part
  refine spec_bind (slot_eq hi hg) ?_
  rintro _ rfl
  refine spec_bind (slot_eq hi hg) ?_
  rintro _ rfl
  refine spec_bind (sort_eq hi hg) ?_
  rintro x rfl
  step as ⟨k, hk⟩
  step as ⟨gd', hgd⟩
  obtain rfl : gd = gd' := by rw [hgd, (Prod.mk.inj e1).1]; simp [hk]
  cases gd with
  | false => simpa using (Prod.mk.inj (Option.some.inj e)).1
  | true =>
    obtain ⟨nr, e2, e⟩ := (still_near _ _ _ _ _ _ _).run e
    obtain ⟨row, e3, e⟩ := (Still.entry _ _).run e
    obtain ⟨hd, e4, e⟩ := (Still.entry _ _).run e
    obtain ⟨og, e5, e⟩ := (still_origin _ _).run e
    obtain ⟨nw, e6, e⟩ := (Still.entry _ _).run e
    obtain ⟨h3, e3⟩ := run_entry.1 e3
    obtain ⟨h4, e4⟩ := run_entry.1 e4
    obtain ⟨h6, e6⟩ := run_entry.1 e6
    simp only [if_true]
    step as ⟨z, hz⟩
    refine spec_bind (near_follows B h s l x a _ _ hx.2 ha' (by rw [deref_val, deref_val, hz]; exact e2)) fun near hn => ?_
    step as ⟨k', hk'⟩
    have hk2 : (Lot.of x).first + a.val = k'.val := by simp only [Lot.of]; omega
    simp only [hk2] at h4 e4 e5 h6 e6
    unfold batch.Batch.new_item
    simp only [bind_assoc]
    refine spec_bind ((B.replies B.words).2.2.1 x.kind) fun sd hsd => ?_
    have hrow : row = b.held[side x.kind] := (Prod.mk.inj e3).1
    have hsd' : sd.val < 3 := by rw [hsd]; cases x.kind <;> simp [side]
    step as ⟨v, hv⟩
    have hv' : row = v.val.map Held.of := by simp [hrow, h.held, hv, hsd]
    have h4' := h4
    rw [hv', List.length_map] at h4'
    step as ⟨hh, hhh⟩
    have hd' : hd = Held.of hh := by simpa [hhh, hv'] using (Prod.mk.inj e4).1
    step as ⟨y1, hy1⟩
    refine spec_bind (to_vec_val _ (fun _ => rfl) y1) fun y2 hy2 => ?_
    step as ⟨y3, hy3⟩
    refine spec_bind (to_vec_val _ clone_vec y3) fun y4 hy4 => ?_
    step as ⟨y5, hy5⟩
    refine spec_bind (to_vec_val _ (fun _ => rfl) y5) fun y6 hy6 => ?_
    refine spec_bind ((((B.orders B.words).2.2 _ h.small).2.2.2.1 k' (by omega)).1 x.kind) fun n hn' => ?_
    refine spec_bind (origin_follows h n (by rw [hn', ← h.o]; exact e5)) fun og' hog => ?_
    refine spec_bind ((B.replies B.words).2.2.2.1 _ x.kind k' nw (by
      rw [← h.o, (Prod.mk.inj e6).1]; exact List.getElem?_eq_getElem h6)) fun nw' hnw => ?_
    simp only [bind_tc_ok, spec_ok]
    rw [← (Prod.mk.inj (Option.some.inj e)).1, hd']
    simp [Part.of, Held.of, Deal.secret, hog, hnw, hn, hy1, hy2, hy3, hy4, hy5, hy6, Lot.of]
theorem made_lows_follows {m t} (good : Slice Bool) (read : batch.Read) (out : alloc.vec.Vec (Option items.Low)) (ho : out.val.length < 2 ^ 32)
    (e : b.lows s.val (.of l) (.of x) good.val (read.hot.val.map Deal.secret) (Deal.secret read.zeta) c.run = some (m, t)) :
    batch.Batch.made_lows c i g good read out ⦃ r => r.val.map (·.map Low.of) = out.val.map (·.map Low.of) ++ m ⦄ := by
  have M := B.max
  obtain ⟨hl, hm⟩ := at_range (Still.all (fun _ => (Still.entry _ _).bind fun _ => .ite ((still_origin _ _).bind fun _ =>
    .optM (fun _ => (still_near _ _ _ _ _ _ _).bind fun _ => (still_top _ _ _).bind fun _ => .pure _) _) (.pure _)) e)
  have hx := lot_small h hi hg
  unfold batch.Batch.made_lows
  refine spec_bind (sort_eq hi hg) ?_
  rintro x rfl
  refine pushes _ (Option.map Low.of) m _ _ hl.symm (fun a it it' y ha en hy => ?_) fun it it' y en => by
    simp [batch.Batch.made_lows_loop.body, en]
  have ha' : a.val < x.count.val := lt_of_lt_of_eq ha hl
  simp only [batch.Batch.made_lows_loop.body, en, bind_tc_ok]
  refine spec_bind (Pₘ := fun o => o.map Low.of = m[a.val]) ?_ fun o ho' => ?_
  swap
  · step as ⟨z, hz⟩
    exact ⟨z, o, rfl, hz, ho'⟩
  obtain ⟨gd, e1, e⟩ := (Still.entry _ _).run (hm a ha)
  obtain ⟨h1, e1⟩ := run_entry.1 e1
  simp only [Lot.of] at h1 e1
  unfold batch.Batch.made_low
  refine spec_bind (slot_eq hi hg) ?_
  rintro _ rfl
  refine spec_bind (slot_eq hi hg) ?_
  rintro _ rfl
  refine spec_bind (sort_eq hi hg) ?_
  rintro x rfl
  step as ⟨k, hk⟩
  step as ⟨gd', hgd⟩
  obtain rfl : gd = gd' := by rw [hgd, (Prod.mk.inj e1).1]; simp [hk]
  cases gd with
  | false => simpa using (Prod.mk.inj (Option.some.inj e)).1
  | true =>
    obtain ⟨og, e5, e⟩ := (still_origin _ _).run e
    simp only [if_true]
    step as ⟨k', hk'⟩
    refine spec_bind ((((B.orders B.words).2.2 _ h.small).2.2.2.1 k' (by omega)).1 .Low) fun n hn' => ?_
    refine spec_bind (origin_follows h n (by rw [hn', ← h.o, hk']; exact e5)) fun og' hog => ?_
    cases hr : l.rounding with
    | none => simp only [Slot.of, hr] at e; simpa using (Prod.mk.inj (Option.some.inj e)).1
    | some r =>
      have er : (Slot.of l).rounding = some (.of r) := by simp [Slot.of, hr]
      rw [er] at e
      obtain ⟨lw, u, e, e'⟩ := run_map.1 e
      obtain ⟨nr, e2, e⟩ := (still_near _ _ _ _ _ _ _).run e
      obtain ⟨tp, e3, e⟩ := (still_top _ _ _).run e
      dsimp only
      step as ⟨z, hz⟩
      refine spec_bind (near_follows B h s l x a _ _ hx.2 ha' (by rw [deref_val, deref_val, hz]; exact e2)) fun near hn => ?_
      refine spec_bind (top_follows B h r a (by simp only [lanes]; omega) e3) fun w hw => ?_
      rw [spec_ok, (Prod.mk.inj e').1, ← (Prod.mk.inj (Option.some.inj e)).1]
      simp [Low.of, hog, hn, hw]
end

/-- The lists of outputs hold at most n items. -/
def Few (x : Outputs) (n : ℕ) : Prop := x.kept.length ≤ n ∧ x.fresh.length ≤ n ∧ x.attempts.length ≤ n

variable (B : Below) {c : batch.Batch} {b : Mind} {r : X.Run}
include B

theorem made_follows {g out} (h : IsBatch c ⟨c.run, b⟩) (e : b.made g c.run = some (out, r)) :
    batch.Batch.made c g ⦃ x => Outputs.of x = out ⦄ := by
  have M := B.max
  obtain ⟨_, e0, e⟩ := (Still.need _).run e
  obtain ⟨hf, hs⟩ := (run_need.1 e0).1
  obtain ⟨y, e1, e⟩ := Still.shown.run e
  cases e1
  obtain ⟨good, e1, e⟩ := (Still.may _).run e
  obtain ⟨gates, e2, e⟩ := (Still.mapM (fun _ => (Still.need _).bind fun _ => (still_origin _ _).bind fun _ => .pure _) _).run e
  obtain ⟨hot, e3, e⟩ := (still_hot _).run e
  have H := Has.of h hf
  unfold batch.Batch.made
  refine spec_bind (((B.replies B.words).2.2.2.2.2 _ seed_engine.run.Run.Insts.YedomaSignShown c.run).2 _ _ h.2.1 hf good (run_may.1 e1).1)
    fun whole hw => spec_bind (made_gates_follows B H e2) fun gs hgs => spec_bind (all_hot_follows B H e3) fun ht hht => ?_
  step as ⟨z, hz⟩
  refine spec_bind (Pₘ := fun p => Outputs.of p.2 = out) ?_ (by rintro ⟨_, _⟩ h; simpa using h)
  rw [H.slots] at e hs
  simp only [slotsOf, List.length_map] at hs
  refine list_follows _ _ _ (fun k (p : batch.Read × items.Made) y t => t = c.run ∧ p.1.hot = ht ∧ Outputs.of p.2 = y ∧ Few y (192 * k)) _ _ _ _
    (by simp [slotsOf]) e ⟨rfl, rfl, by simp [Outputs.of, hgs], by simp [Few]⟩ ?_ ?_
  swap
  · rintro it it' ⟨rd, md⟩ en ⟨-, -, h3, -⟩
    simp [batch.Batch.made_all_loop.body, en, h3]
  rintro i it it' ⟨rd, md⟩ y _ y' u - hi en ⟨rfl, rfl, rfl, hfew⟩ hi' e
  simp only [slotsOf, List.length_map, List.getElem_map, show (0#usize).val = 0 from rfl, Nat.sub_zero] at hi' e hfew
  obtain ⟨zeta, e4, e⟩ := (Still.look _).run e
  obtain ⟨⟨t, e4⟩, -⟩ := run_look.1 e4
  obtain ⟨⟨s, l⟩, hsl⟩ : ∃ p, c.layout.slots.val[i.val]? = some p := ⟨_, List.getElem?_eq_getElem hi'⟩
  have hsl' := (List.getElem?_eq_some_iff.1 hsl).2
  rw [hsl'] at e e4
  have hl3 : l.sorts.val.length ≤ 3 := by
    have : (s.val, Slot.of l) ∈ b.layout.slots := by rw [H.slots]; exact List.mem_map.2 ⟨_, List.mem_of_getElem? hsl, rfl⟩
    simpa [Slot.of] using (hf.2.2 _ this).1.lots.1
  simp only [batch.Batch.made_all_loop.body, en, bind_tc_ok, batch.Batch.made_in, batch.Batch.mask_lines, batch.Batch.sorts, bind_assoc]
  step as ⟨p, hp⟩
  rw [hp, hsl']
  refine spec_bind ((B.plays B.words _ _ H.d c.run l.masks 0#usize (slice [])).2.1 _ e4) fun z hz => ?_
  step as ⟨p, hp⟩
  rw [hp, hsl']
  refine spec_bind (Pₘ := (· = l.sorts.len)) (by simp) ?_
  rintro _ rfl
  refine spec_bind (Pₘ := fun md' => u = c.run ∧ Outputs.of md' = y' ∧ Few y' (192 * i.val + 64 * l.sorts.val.length)) ?_ ?_
  swap
  · rintro md' ⟨h1, h2, h3⟩
    simp only [spec_ok]
    exact ⟨_, rfl, h1, rfl, h2, by unfold Few at *; omega⟩
  refine list_follows _ _ _ (fun k (md : items.Made) y t => t = c.run ∧ Outputs.of md = y ∧ Few y (192 * i.val + 64 * k)) _ _ _ _
    (by simp [Slot.of]) e ⟨rfl, rfl, hfew⟩ ?_ ?_
  swap
  · rintro it it' md en h3
    simpa [batch.Batch.made_in_loop.body, en] using h3
  rintro k it it' md y _ y' u - hk en ⟨rfl, rfl, hfew⟩ hk' e
  simp only [Slot.of, List.length_map, List.getElem_map, show (0#usize).val = 0 from rfl, Nat.sub_zero] at hk' e
  have hx := List.getElem?_eq_getElem hk'
  generalize l.sorts.val[k.val] = x at hx e
  have small := lot_small H hsl hx
  have w0 : whole.val.length = 3 := by simp
  have wv : ∀ j (hj : j < 3), (whole.val[j]'(by omega)).val = [good.1, good.2.1, good.2.2][j] := fun j hj => by simp [← hw, columnsOf]
  simp only [Few, Outputs.of, List.length_map] at hfew
  simp only [batch.Batch.made_in_loop.body, en, bind_tc_ok, batch.Batch.made_of, bind_assoc]
  refine spec_bind (sort_eq hsl hx) ?_
  rintro x rfl
  have ez : zeta = Deal.secret z := hz.symm
  subst ez hht
  cases hkind : x.kind <;> simp only [Lot.of, hkind] at e <;> simp only [bind_assoc, bind_tc_ok] <;> step as ⟨v, hv⟩
  · obtain ⟨m, e5, e⟩ := (still_lows _ _ _ _ _ _ _).run e
    have := mapM_length e5
    refine spec_bind (made_lows_follows B H hsl hx (m := m) (t := c.run) _ ⟨rd.hot, z⟩ _ (by omega)
      (by rw [deref_val, hv]; simp only [Lot.of, hkind]; exact (wv 2 (by simp)) ▸ e5)) fun o ho => ?_
    cases e
    simp only [spec_ok]
    exact ⟨_, rfl, trivial, by simp [Outputs.of, ho], by simp [Few, Outputs.of] at this ⊢; omega⟩
  · obtain ⟨m, e5, e⟩ := (still_parts _ _ _ _ _ _ _).run e
    have := mapM_length e5
    refine spec_bind (made_parts_follows B H hsl hx (m := m) (t := c.run) _ ⟨rd.hot, z⟩ _ (by omega)
      (by rw [deref_val, hv]; simp only [Lot.of, hkind]; exact (wv 0 (by simp)) ▸ e5)) fun o ho => ?_
    cases e
    simp only [spec_ok]
    exact ⟨_, rfl, trivial, by simp [Outputs.of, ho], by simp [Few, Outputs.of] at this ⊢; omega⟩
  · obtain ⟨m, e5, e⟩ := (still_parts _ _ _ _ _ _ _).run e
    have := mapM_length e5
    refine spec_bind (made_parts_follows B H hsl hx (m := m) (t := c.run) _ ⟨rd.hot, z⟩ _ (by omega)
      (by rw [deref_val, hv]; simp only [Lot.of, hkind]; exact (wv 1 (by simp)) ▸ e5)) fun o ho => ?_
    cases e
    simp only [spec_ok]
    exact ⟨_, rfl, trivial, by simp [Outputs.of, ho], by simp [Few, Outputs.of] at this ⊢; omega⟩

end Refine.Yedoma.Proof.Batch
