import Refine.SeedEngineFirm.Proof.Message.Shape
/-! # Masks, stars, covers and the parts of plain places -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Message
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Vectors Gather
variable {r : run.Run} {y : Party} {P : Plan} {a : Slice program.firm.Load}

/-- All that the party reads for the next round is there, and the masks of kept places stand. -/
def Needs (y : Party) : Prop := ∀ p ∈ places y.plan (y.done + 1), let s := step y.plan p; Sends s y.me → (IsLock s → (y.mem.handed p).There) ∧
  ∀ f ∈ s.form, ∀ a ∈ reads f ++ dotWires s ++ nats s.parts.val, (y.mem.points a).There
def Masked (y : Party) : Prop := ∀ p ∈ places y.plan (y.done + 1), (step y.plan p).kind = .Kept → ∀ a ∈ (step y.plan p).mask, (y.mem.points a.val).There
/-- After a refusal the core stands, on a memory with the same public vectors. -/
def Lost (r : run.Run) (y : Party) : Prop := ∃ (m : Mem) (b : Bytes), m.publics = y.mem.publics ∧ Core r { y with mem := m, lists := b }
theorem frame_z {r r' : run.Run} (f : Frame r r') : r'.z = r.z ∧ r'.firm = r.firm := by rw [f]; exact ⟨rfl, rfl⟩

theorem masks_stand_spec (h : Framed y.plan) (R : Core r y) (n : Usize) (hn : n.val = y.done + 1) (hd : y.done < rounds y.plan) :
    run.firm.Run.masks_stand r n ⦃ b => (b = true ↔ Masked y) ⦄ := by
  unfold run.firm.Run.masks_stand Masked
  rw [R.fixed.1, ← hn]
  step as ⟨i, hi⟩
  step with places_at (P := y.plan) i hi (by omega) (by omega) as ⟨v, hv⟩
  unfold run.firm.Run.masks_stand_loop
  refine spec_mono (all_loop _ (fun j => (step y.plan (places y.plan n.val)[j]!).kind = .Kept →
    ∀ a ∈ (step y.plan (places y.plan n.val)[j]!).mask, (y.mem.points a.val).There) _ _ _ (by simp) ?_ ?_) fun b hb => ?_
  · intro j it it' g _ hj e
    have hj : j.val < (places y.plan n.val).length := by rwa [len_nats hv] at hj
    simp only [run.firm.Run.masks_stand_loop.body, e, bind_tc_ok]
    refine place_at h n j (by omega) (by omega) hj fun p ep hp _ => spec_bind (step_at p hp) ?_
    rintro _ rfl
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hm, -⟩ := h.steps _ hp
    rw [getElem!_pos (places y.plan n.val) _ hj, ← ep]
    split <;> rename_i k <;> try exact (spec_ok _).2 ⟨_, rfl, by simp [k]⟩
    split <;> rename_i c
    · exact (spec_ok _).2 ⟨_, rfl, by simp [c]⟩
    · step with point_is R.store _ (hm _ c).1.1 as ⟨d, hd⟩
      step as ⟨b, hb⟩
      exact ⟨_, rfl, by simp [k, c, hb, hd.there]⟩
  · intro it it' g e
    simp [run.firm.Run.masks_stand_loop.body, e]
  · rw [hb, len_nats hv]
    refine ⟨fun c p hp => ?_, fun c => ⟨rfl, fun j _ hj => c _ (by rw [getElem!_pos (places y.plan n.val) _ hj]; exact List.getElem_mem hj)⟩⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
    have := c.2 j (by simp) hj
    rwa [getElem!_pos (places y.plan n.val) _ hj] at this

theorem sendable {p : ℕ} (hm : ∀ a ∈ (step P p).mask, (y.mem.points a.val).There) (hs : (step P p).form.isSome)
    (hf : ∀ f ∈ (step P p).form, ∀ a ∈ reads f ++ dotWires (step P p) ++ nats (step P p).parts.val, (y.mem.points a).There) :
    Sendable y.mem.points (step P p) .none := by
  obtain ⟨f, e⟩ := Option.isSome_iff_exists.1 hs
  exact ⟨hm, by rw [e]; exact fun a ha => hf f e a (List.mem_append_left _ ha)⟩

theorem keep_star_spec (W : Words64) (h : FirmOk y.plan) (R : Core r y) (p : Usize) (hp : p.val < y.plan.steps.val.length)
    (hf : (step y.plan p.val).packed.isSome → ∀ f ∈ (step y.plan p.val).form,
      ∀ a ∈ reads f ++ dotWires (step y.plan p.val) ++ nats (step y.plan p.val).parts.val, (y.mem.points a).There)
    (lt : y.mem.stars.length < 2 ^ 60) : run.firm.Run.keep_star r p ⦃ r' => Frame r r' ∧
      Core r' (more y (if (step y.plan p.val).packed.isSome then keptStar y.mem.points (step y.plan p.val) else [])) ⦄ := by
  have M := umax W
  have same (e : (step y.plan p.val).packed.isSome → keptStar y.mem.points (step y.plan p.val) = []) : Frame r r ∧
      Core r (more y (if (step y.plan p.val).packed.isSome then keptStar y.mem.points (step y.plan p.val) else [])) := by
    refine ⟨.refl _, ?_⟩
    rw [ite_eq_right_iff.2 e, more, List.append_nil]
    exact R
  unfold run.firm.Run.keep_star
  rw [R.fixed.1]
  refine spec_bind (step_at p hp) ?_
  rintro _ rfl
  dsimp only
  split <;> rename_i ef
  · exact (spec_ok _).2 (same fun _ => by simp [keptStar, ef])
  split <;> rename_i er <;> try exact (spec_ok _).2 (same fun _ => keptStar_plain (by simp [er]))
  refine ite_spec (fun c => ?_) fun c => (spec_ok _).2 (same fun d => (c d).elim)
  split <;> rename_i es
  · exact (spec_ok _).2 (same fun _ => by simp [keptStar, ef, es])
  rename_i f _ n _ s
  obtain ⟨u, v⟩ := s
  have se : Sendable y.mem.points (step y.plan p.val) .none := sendable
    (by rw [h.carried.wide _ (step_eq hp ▸ List.getElem_mem hp) n er]; nofun) (by simp [ef]) (hf c)
  obtain ⟨f', e', ok, -, t2, -⟩ := Bridge.place_z h.toFramed hp er se
  obtain rfl : f = f' := Option.some.inj (ef.symm.trans e')
  obtain ⟨⟨hc, k, hk, -, -, h2, h1⟩, -⟩ := Bridge.star_z h.toFramed R.store (ok.1 _ es) (t2 _ es).1 (t2 _ es).2
  have hm : 0 < deg y.plan := by have := h.toFramed.deg_bounds; omega
  have ep : Words.polys (deg y.plan) r.store.points.val (u, v) = k := by
    rw [Words.polys, h2.2, Nat.mul_div_cancel_left _ hm, Nat.mul_div_cancel_left _ (by norm_num)]
  refine Words.Rings.words_at r.store u h1.1 fun x ex => Words.Rings.words_at r.store v h2.1 fun z ez => ?_
  refine spec_bind ((products_holds W _ _ R.fixed.2.2.2.2 n).2 x z k _ hk hc (ez ▸ h2.2) (ex ▸ h1.2)) fun w ⟨l, b, g⟩ => ?_
  have := R.store.stars.length_eq
  refine spec_bind (alloc.vec.Vec.push_spec _ _ (by omega)) fun t et => (spec_ok _).2 ⟨by unfold Frame; rw [← R.fixed.1], ?_⟩
  rw [if_pos (show (step y.plan p.val).packed.isSome = true from c)]
  refine ⟨⟨rfl, R.fixed.2⟩, R.view, ⟨R.store.points, R.store.values, R.store.publics, R.store.handed, ?_, R.store.held⟩, R.panels, R.me⟩
  dsimp only [more]
  rw [et]
  refine List.rel_append R.store.stars (Bridge.kept_star h.toFramed R.store hp er se ?_)
  simp only [Words.starOf, ef, Option.bind_some, es, Option.map_some, Option.toList_some]
  refine .cons ⟨rfl, w, rfl, l, b, fun i hi => ?_⟩ .nil
  rw [g _ le_rfl i hi, ep, Words.Rings.Forms.ringAt_eq hm h1, Words.Rings.Forms.ringAt_eq hm h2, ex, ez]

/-- The stars of some places. -/
def starsOf (y : Party) (l : List ℕ) : List ((ℕ × ℕ) × Vec) := l.flatMap fun p => keptStar y.mem.points (step y.plan p)
theorem starsOf_le (l : List ℕ) : (starsOf y l).length ≤ l.length := by
  rw [starsOf, List.length_flatMap]
  refine (List.sum_le_card_nsmul _ 1 fun a ha => ?_).trans (by simp)
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 ha; exact keptStar_le ..
theorem sends_packed (h : FirmOk y.plan) (me : y.me ∈ allTargets y.plan) {p : ℕ} (hp : p < y.plan.steps.val.length)
    (c : (step y.plan p).packed.isSome) : Sends (step y.plan p) y.me ∧ (step y.plan p).form.isSome ∧
      ((step y.plan p).kind = .Kept ∨ (step y.plan p).kind = .Open) := by
  obtain ⟨k, e⟩ := Option.isSome_iff_exists.1 c
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hk, -⟩ := h.steps _ hp
  obtain ⟨-, -, s, f, -, kind⟩ := hk k e
  exact ⟨by rw [Sends, s]; exact (mem_listed.1 (h.targets ▸ me)).2, f, kind⟩
theorem keep_all_spec (W : Words64) (h : FirmOk y.plan) (R : Core r y) (n : Usize) (hn : n.val = y.done + 1) (hd : y.done < rounds y.plan)
    (need : Needs y) (lt : y.mem.stars.length < 2 ^ 57) (k : Usize) (hk : k.val = (places y.plan n.val).length) :
    run.firm.Run.places_firm_loop ⟨0#usize, k⟩ r n ⦃ r' => Frame r r' ∧
      Core r' (more y (starsOf y ((places y.plan n.val).filter fun p => (step y.plan p).packed.isSome))) ⦄ := by
  have len := (h.toFramed.places_le (r := n.val) (by omega) (by omega)).trans_lt h.lengths.2.1
  unfold run.firm.Run.places_firm_loop
  refine index_loop _ (fun j (r' : run.Run) => Frame r r' ∧
    Core r' (more y (starsOf y (((places y.plan n.val).take j).filter fun p => (step y.plan p).packed.isSome)))) _ _ _ _ (by simp)
    ⟨.refl _, by simpa [more, starsOf] using R⟩ ?_ ?_
  · rintro j it it' r1 hj e ⟨I1, I2⟩
    rw [hk] at hj
    simp only [run.firm.Run.places_firm_loop.body, e, bind_tc_ok]
    rw [show r1.plan = y.plan from I2.fixed.1]
    refine place_at h.toFramed n j (by omega) (by omega) hj fun p ep hp _ => ?_
    have le := (starsOf_le (y := y) _).trans ((List.filter_sublist (p := fun p => (step y.plan p).packed.isSome)).trans
      (List.take_sublist j.val (places y.plan n.val))).length_le
    refine spec_bind (keep_star_spec W (y := more y _) h I2 p hp
      (fun c => (need _ (hn ▸ ep ▸ List.getElem_mem hj) (sends_packed h R.me hp c).1).2)
      (by simp only [more, List.length_append]; rw [cap_eq] at len; omega)) fun r2 ⟨J1, J2⟩ => (spec_ok _).2 ⟨_, rfl, I1.trans J1, ?_⟩
    rw [List.take_succ_eq_append_getElem hj, ← ep, List.filter_append, List.filter_singleton]
    cases c : (step y.plan p.val).packed.isSome <;> simpa [more, starsOf, c] using J2
  · rintro it it' r1 e I
    simp only [run.firm.Run.places_firm_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [hk, List.take_length] at I⟩

/-- The covers modulo 2^n, one for each vector, if the party has keys of sets. -/
def Covered (y : Party) (crew : Option firm.crew.Crew) (all : List Load) (o : List store.Data) : Prop := crew.elim (o = []) fun c =>
  o.length = all.length ∧ ∀ i (h : i < o.length), if all[i]!.Packed ∧ ∃ n, all[i]!.ring = .Z n then IsPoints (deg y.plan) all[i]!.ring all[i]!.count o[i]
    (coverOf y.plan c y.setup (y.done + 1) y.g all[i]! (coverAt (deg y.plan) all i) y.me) else o[i] = .None
theorem covers_spec (W : Words64) (B : Below) (h : FirmOk y.plan) (R : Core r y) (n : Usize) (hn : n.val = y.done + 1) (hd : y.done < rounds y.plan)
    {s} (e : r.firm = some s) (hc : ∀ c ∈ s.crew, Manned y.plan.terms c ∧ y.plan.run = false)
    (F : List.Forall₂ IsLoad a.val (loads y.plan (y.done + 1))) :
    run.firm.Run.covers r n a ⦃ o => Covered y s.crew (loads y.plan (y.done + 1)) o.val ⦄ := by
  unfold run.firm.Run.covers
  simp only [state_eq e, bind_tc_ok, holds_eq, if_true]
  step as ⟨_, _⟩
  split <;> rename_i ec
  · exact (spec_ok _).2 (by rw [ec]; rfl)
  rename_i c
  obtain ⟨m, run⟩ := hc c ec
  unfold Covered
  rw [ec, R.fixed.1, ← R.fixed.2.1, ← R.fixed.2.2.1, ← R.view.1]
  have := (B.vectors W _ h.carried (y.done + 1) (by omega) hd).2 c r.me ⟨r.setup, n, r.g, .Wide⟩ a m (R.fixed.2.1 ▸ R.me_lt h.toFramed) rfl F
    (fun l hl l' hl' u v => same_slots h (by omega) hd run hl hl' u.1 v.1) fun l hl k ek => narrow h (by omega) hd hl ek
  rwa [hn] at this

/-- The part of a place that was not taken yet. -/
theorem take_part (W : Words64) (h : FirmOk y.plan) {L : List ℕ} (R : Core r (cleared y L)) (hz : Powers y.plan r.z.val)
    (hd : y.done < rounds y.plan) (need : Needs y) (p : Usize) (hp : p.val ∈ unpacked y.plan (y.done + 1)) (new : p.val ∉ L)
    (sd : Sends (step y.plan p.val) y.me) (nb : Valued (step y.plan p.val)) (lt : y.mem.stars.length + L.length < 2 ^ 60) :
    run.Run.part r p ⦃ o r' => Frame r r' ∧ if Own y.mem (step y.plan p.val) (y.mem.handed p.val) then
      (∃ u, o = .Ok u ∧ IsPart (step y.plan p.val).ring (step y.plan p.val).count.val u (y.part p.val)) ∧ Core r' (cleared y (L ++ [p.val]))
      else o = .Err .Order ∧ Lost r' y ⦄ := by
  obtain ⟨p1, p2, p3⟩ := mem_unpacked h (by omega) hd hp
  refine spec_mono (part_spec W (x := cleared y L) h.toFramed R hz p p2 nb (need _ p1 sd).2 ((cleared_le _).trans_lt lt)) ?_
  rintro ⟨o, r'⟩ ⟨f, ⟨ks, ek, C⟩, g⟩
  have hh : (cleared y L).mem.handed p.val = y.mem.handed p.val := if_neg new
  rw [hh] at ek g
  refine ⟨f, ?_⟩
  split <;> rename_i c
  · rw [Gave, if_pos (by exact c)] at g
    obtain rfl := ek c
    exact ⟨g, cleared_hand _ p.val ▸ C⟩
  · rw [Gave, if_neg (by exact c)] at g
    exact ⟨g, (more ((cleared y L).hand p.val .none) ks).mem, y.lists, rfl, C⟩

/-- The party holds a part for the vector. -/
def Owns (y : Party) (l : Load) : Prop := l.Plain ∧ l.senders.testBit y.me ∧ ¬ (y.plan.run ∧ l.ring = .Bit)
def takes (y : Party) (l : Load) : List ℕ := if Owns y l then one l else []
theorem plain_not_list {l : Load} {n p : ℕ} (hl : l ∈ loads P n) (e : l.carry = .plain p) :
    p ∈ unpacked P n ∧ l.ring = (step P p).ring ∧ l.senders = (step P p).senders.val ∧ ¬ IsList (step P p) ∧ ¬ IsBare P p ∧ ∃ w, l = single P p w := by
  obtain ⟨hp, w, rfl⟩ := of_one hl (show p ∈ one l by rw [one, e]; exact List.mem_singleton_self p)
  have c : ¬ IsList (step P p) := fun c => by rw [(single_list c).1] at e; cases e
  exact ⟨hp, single_fields.1, single_fields.2, c, fun d => (by rw [(single_bare c d).1] at e; cases e), w, rfl⟩
theorem fresh {all : List Load} (g : Load → List ℕ) (hg : ∀ l, g l ⊆ one l) {i p : ℕ} (hi : i < all.length)
    (ap : ∀ j < all.length, p ∈ one all[j]! → j = i) : p ∉ (all.take i).flatMap g := fun c => by
  obtain ⟨l, hl, c⟩ := List.mem_flatMap.1 c
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl
  rw [List.length_take] at hj
  rw [List.getElem_take] at c
  have := ap j (by omega) (by rw [getElem!_pos all j (by omega)]; exact hg _ c)
  omega
theorem takes_sub (l : Load) : takes y l ⊆ one l := by unfold takes; split <;> simp
theorem flat_le (g : Load → List ℕ) (hn : ∀ l, (g l).length ≤ 1) (all : List Load) : (all.flatMap g).length ≤ all.length := by
  rw [List.length_flatMap]
  refine (List.sum_le_card_nsmul _ 1 fun a ha => ?_).trans (by simp)
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 ha; exact hn t
theorem one_le (l : Load) : (one l).length ≤ 1 := by unfold one; split <;> simp
theorem takes_le (l : Load) : (takes y l).length ≤ 1 := by unfold takes; split; exacts [one_le l, by simp]

theorem plain_all_spec (W : Words64) (h : FirmOk y.plan) (R : Core r y) (hz : Powers y.plan r.z.val) (hd : y.done < rounds y.plan)
    (need : Needs y) (lt : y.mem.stars.length < 2 ^ 58) (F : List.Forall₂ IsLoad a.val (loads y.plan (y.done + 1)))
    (parts : alloc.vec.Vec (Option terms.Part)) (h0 : parts.val = []) : let all := loads y.plan (y.done + 1)
    run.firm.Run.plain_all r a parts ⦃ o r' u => Frame r r' ∧
      if ∀ p ∈ all.flatMap (takes y), Own y.mem (step y.plan p) (y.mem.handed p) then o = .Ok () ∧ Core r' (cleared y (all.flatMap (takes y))) ∧
        Parted all (fun i => Owns y all[i]!) (countAt y.plan (y.done + 1)) u.val fun i => y.part ((one all[i]!).headD 0)
      else o = .Err .Order ∧ Lost r' y ⦄ := by
  intro all
  have um := umax W
  have la : a.val.length = all.length := F.length_eq
  have top : all.length < 2 ^ 33 := (bytes_lt h (by omega) hd).2
  unfold run.firm.Run.plain_all run.firm.Run.plain_all_loop
  refine span_loop stepsSize _ (fun k (s : run.Run × alloc.vec.Vec (Option terms.Part)) => Frame r s.1 ∧
    (∀ p ∈ (all.take k).flatMap (takes y), Own y.mem (step y.plan p) (y.mem.handed p)) ∧ Core s.1 (cleared y ((all.take k).flatMap (takes y))) ∧
    s.2.val.length = k ∧ ∀ i (hi : i < s.2.val.length), if Owns y all[i]! then ∃ u, s.2.val[i] = some u ∧
      IsPart all[i]!.ring (countAt y.plan (y.done + 1) i) u (y.part ((one all[i]!).headD 0)) else s.2.val[i] = none) _ _ _ _
    ⟨.refl _, by simp, by simpa [cleared] using R, by simp [h0], by simp [h0]⟩ ?_ ?_
  · rintro i it it' ⟨r1, u⟩ - hi e ⟨I1, I2, I3, I4, I5⟩
    have hi : i.val < all.length := by simpa [la] using hi
    have mem : all[i.val]! ∈ all := by rw [getElem!_pos all _ hi]; exact List.getElem_mem hi
    have tk : (all.take (i.val + 1)).flatMap (takes y) = (all.take i.val).flatMap (takes y) ++ takes y all[i.val]! := by
      rw [List.take_succ_eq_append_getElem hi, List.flatMap_append, List.flatMap_singleton, getElem!_pos all _ hi]
    dsimp only at I1 I3 I4 I5
    simp only [run.firm.Run.plain_all_loop.body, e, bind_tc_ok]
    refine spec_bind (load_at F i hi) fun x hx => ?_
    obtain ⟨f1, f2, f3, -⟩ := fields hx
    have grow (o : Option terms.Part) (ho : if Owns y all[i.val]! then ∃ u, o = some u ∧ IsPart all[i.val]!.ring (countAt y.plan (y.done + 1) i.val) u
        (y.part ((one all[i.val]!).headD 0)) else o = none) : u.push o ⦃ u' => u'.val.length = i.val + 1 ∧ ∀ j (hj : j < u'.val.length),
          if Owns y all[j]! then ∃ z, u'.val[j] = some z ∧ IsPart all[j]!.ring (countAt y.plan (y.done + 1) j) z (y.part ((one all[j]!).headD 0))
          else u'.val[j] = none ⦄ := by
      refine spec_mono (alloc.vec.Vec.push_spec u o (by omega)) fun u' e => ⟨by simp [e, I4], fun j hj => ?_⟩
      simp only [e, List.length_append, List.length_singleton] at hj ⊢
      by_cases c : j < u.val.length
      · rw [List.getElem_append_left c]; exact I5 j c
      · obtain rfl : j = i.val := by omega
        rw [List.getElem_append_right (by omega)]
        simpa only [List.getElem_singleton] using ho
    refine spec_bind (Pₘ := fun (z : core.result.Result (Option terms.Part) Abort × run.Run) => Frame r1 z.2 ∧
      if ∀ p ∈ takes y all[i.val]!, Own y.mem (step y.plan p) (y.mem.handed p) then
        Core z.2 (cleared y ((all.take (i.val + 1)).flatMap (takes y))) ∧ ∃ o, z.1 = .Ok o ∧ if Owns y all[i.val]! then ∃ u, o = some u ∧
          IsPart all[i.val]!.ring (countAt y.plan (y.done + 1) i.val) u (y.part ((one all[i.val]!).headD 0)) else o = none
      else z.1 = .Err .Order ∧ Lost z.2 y) ?_ ?_
    · have no (c : ¬ Owns y all[i.val]!) : Frame r1 r1 ∧ if ∀ p ∈ takes y all[i.val]!, Own y.mem (step y.plan p) (y.mem.handed p) then
          Core r1 (cleared y ((all.take (i.val + 1)).flatMap (takes y))) ∧ ∃ o, core.result.Result.Ok none = core.result.Result.Ok (E := Abort) o ∧
            if Owns y all[i.val]! then ∃ u, o = some u ∧ IsPart all[i.val]!.ring (countAt y.plan (y.done + 1) i.val) u
              (y.part ((one all[i.val]!).headD 0)) else o = none
          else core.result.Result.Ok (none : Option terms.Part) = .Err Abort.Order ∧ Lost r1 y := by
        rw [tk, takes, if_neg c, if_pos nofun, List.append_nil]
        exact ⟨.refl _, I3, _, rfl, by rw [if_neg c]⟩
      unfold run.firm.Run.plain
      refine spec_bind (Pₘ := fun z => z = (r1.plan.run, x, decide (y.plan.run ∧ all[i.val]!.ring = .Bit))) ?_ ?_
      · rw [← f2, ← show r1.plan = y.plan from I3.fixed.1]
        cases r1.plan.run <;> simp [ringEq_eq]
      rintro _ rfl
      simp only [Std.uncurry_apply_pair]
      cases ec : x.carry <;> rw [ec] at f1 <;> dsimp only <;> try exact (spec_ok _).2 (no fun ⟨⟨p, c⟩, _⟩ => by rw [c] at f1; cases f1)
      rename_i p
      refine sends_spec _ _ (Core.me_lt32 (x := cleared y _) h.toFramed I3) fun b hb _ => ?_
      rw [f3, show r1.me.val = y.me from I3.fixed.2.1] at hb
      refine ite_spec (fun c => ite_spec (fun d => (spec_ok _).2 (no fun g => g.2.2 (of_decide_eq_true d))) fun d => ?_)
        fun c => (spec_ok _).2 (no fun g => c (hb.2 g.2.1))
      have own : Owns y all[i.val]! := ⟨⟨_, f1.symm⟩, hb.1 c, fun g => d (decide_eq_true g)⟩
      obtain ⟨p1, p2, p3, p4, -⟩ := plain_not_list mem f1.symm
      have eo : one all[i.val]! = [p.val] := by rw [one, ← f1]; rfl
      have le := flat_le _ (takes_le (y := y)) (all.take i.val)
      refine spec_bind (take_part W h I3 ((frame_z I1).1 ▸ hz) hd need p p1
        (fresh _ takes_sub hi fun j hj g => apart h (by omega) hd hj hi g (by rw [eo]; simp)) (by rw [Sends, ← p3]; exact hb.1 c)
        (fun j k _ => p4 ⟨j, .inr k⟩) (by rw [List.length_take] at le; omega)) ?_
      rintro ⟨o, r2⟩ ⟨g1, g2⟩
      simp only [tk, takes, if_pos own, eo, List.mem_singleton, forall_eq, countAt, List.headD_cons, p2]
      by_cases g : Own y.mem (step y.plan p.val) (y.mem.handed p.val)
      · rw [if_pos g] at g2
        obtain ⟨⟨z, rfl, hz⟩, C⟩ := g2
        simp only [Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, if_pos g]
        exact (spec_ok _).2 ⟨g1, C, _, rfl, z, rfl, by rw [show loads y.plan (y.done + 1) = all from rfl, eo]; exact hz⟩
      · rw [if_neg g] at g2
        obtain ⟨rfl, C⟩ := g2
        simp only [Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, fromRes, if_neg g]
        exact (spec_ok _).2 ⟨g1, by trivial, C⟩
    rintro ⟨o, r2⟩ ⟨g1, g2⟩
    dsimp only at g1 g2 ⊢
    split at g2 <;> rename_i c
    · obtain ⟨C, o, rfl, ho⟩ := g2
      simp only [Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
      refine spec_bind (grow o ho) fun u' hu => (spec_ok _).2 (.inl ⟨_, rfl, I1.trans g1, fun p hp => ?_, C, hu⟩)
      exact (List.mem_append.1 (tk ▸ hp)).elim (I2 p) (c p)
    · obtain ⟨rfl, C⟩ := g2
      simp only [Std.uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, fromRes]
      refine (spec_ok _).2 (.inr ⟨_, rfl, I1.trans g1, ?_⟩)
      rw [if_neg fun g => c fun p hp => g p (List.mem_flatMap.2 ⟨_, mem, hp⟩)]
      exact ⟨rfl, C⟩
  · rintro it it' ⟨r1, u⟩ e ⟨I1, I2, I3, I4, I5⟩
    simp only [run.firm.Run.plain_all_loop.body, e, bind_tc_ok]
    have : max (0#usize).val a.len.val = all.length := by simp [la]
    rw [this, List.take_length] at I2 I3
    exact (spec_ok _).2 ⟨_, rfl, I1, by rw [if_pos I2]; exact ⟨rfl, I3, this ▸ I4, I5⟩⟩

end Refine.SeedEngineFirm.Proof.Message
