import Refine.NunatakCores.Proof.Batch.Safe.Turns
/-! # Pass finds what it reads -/
noncomputable section
namespace Refine.NunatakCores.Prep.Sound
open Aeneas Aeneas.Std Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Batch Classical
open seed_engine (Abort keys.Keys)
open seed_engine.program (Plan Wire Public Family)
open nunatak_cores.profile (Profile Roles)
open nunatak_cores.layout (Layout Slot Fresh Piece Origin)
open Common (Bytes)
open Refine.NunatakCores.Proof Refine.SeedEngine.Batch.Proof.Safe
variable {sh : key.Share} {y : State} {p : Profile} {o : items.Order} {A : U32} {l : Layout} {P : Plan}

theorem flatten_at {α : Type} {n : ℕ} (hn : 0 < n) : ∀ (l : List (List α)), (∀ a ∈ l, a.length = n) → ∀ i, l.flatten[i]? = l[i / n]?.bind (·[i % n]?)
  | [], _, i => by simp
  | a :: l, h, i => by
    have e := h a List.mem_cons_self
    by_cases c : i < n
    · simp [List.getElem?_append_left (e ▸ c), Nat.div_eq_of_lt c, Nat.mod_eq_of_lt c]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt c)
      rw [List.flatten_cons, List.getElem?_append_right (by omega), e, Nat.add_sub_cancel_left,
        flatten_at hn l (fun b m => h b (List.mem_cons_of_mem _ m)), Nat.add_div_left _ hn, Nat.add_mod_left]
      simp
theorem news_tally (h : Lays p o A l P) {a : ℕ × ℕ} (m : a ∈ news o) : 0 < tally o (min (a.1 % (1 + p.stages.val)) 1) false := by
  obtain ⟨⟨u, i⟩, mu, e⟩ := List.mem_filterMap.1 m
  have t := h.row.block_eq
  have lens := carries_mem h.accepts.1.2.2.2.2
  rw [List.mem_zipIdx_iff_getElem?, flatten_at (n := 1 + p.stages.val) (by omega) _ (fun b mb => by
    obtain ⟨k, hk, rfl⟩ := List.mem_mapIdx.1 mb
    simpa using lens _ (List.getElem_mem hk))] at mu
  dsimp only at mu e
  obtain ⟨b, hb, hu⟩ := Option.bind_eq_some_iff.1 mu
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 hb
  replace hk : i / (1 + p.stages.val) < (carries o).length := by simpa [origins] using hk
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hu
  simp only [origins, List.getElem_mapIdx, List.length_map, List.length_range, List.getElem_map, List.getElem_range] at hi e
  have := origin_lt h.accepts.1.2.2.2.2 h.accepts.2.1 (by omega) hk (by rwa [getElem!_pos (carries o) _ hk])
  split at e
  · rename_i z ez
    cases e
    rw [ez] at this
    exact Nat.zero_lt_of_lt this
  · cases e
theorem slot_mem (h : Lays p o A l P) {s : ℕ} (hs : s < p.slots.val) : slot l s ∈ l.slots.val := bang_mem (h.slots.1 ▸ hs)
theorem latest_le (h : Plain P) : latest P ≤ rounds P := by
  have : ∀ l : List ℕ, (∀ a ∈ l, a ≤ rounds P) → l.foldr max 0 ≤ rounds P := fun l hl => by
    induction l with
    | nil => simp
    | cons a l ih => exact max_le (hl a List.mem_cons_self) (ih fun b m => hl b (List.mem_cons_of_mem _ m))
  refine this _ fun a m => ?_
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 m
  obtain ⟨q, hq, rfl⟩ := exists_step hs
  exact (h.steps q hq).2.2.2.2.1
theorem nats_mem {l : List Usize} {e : ℕ} (h : e < l.length) : ∃ w ∈ l, (nats l)[e]! = w.val :=
  ⟨l[e], List.getElem_mem h, by rw [getElem!_pos (nats l) e (by simpa [nats] using h)]; simp [nats]⟩
theorem sums_le (h : Lays p o A l P) (R : Plain P) : 1 ≤ sumsAt P l ∧ sumsAt P l ≤ rounds P :=
  ⟨(R.steps _ h.difference.1.1).2.2.2.1, (R.steps _ h.difference.1.1).2.2.2.2.1⟩
theorem tags_le (h : Lays p o A l P) (R : Plain P) : tagsAt P l ≤ rounds P := by
  have lt : 0 < l.tags.val.length := by rw [h.tags.1]; unfold T; omega
  have := (h.tags.2 0 lt).2.1
  exact this.2.2.2.2.2 ▸ (R.steps _ this.1).2.2.2.2.1
/-- The bits for void attempts, once the reply of the cut is there. -/
theorem voids_fine (h : Lays p o A l P) {v : ℕ → Vec} (t : ∀ u ∈ (Batch.step P l.difference.1.val).voids, (v u.val).There) :
    Fine (voids p o l P v) fun _ => True := by
  unfold voids
  cases e : l.voids with
  | none => exact .pure trivial
  | some u => exact .need ⟨(h.voids.2.2 u e).1, t u (h.voids.2.1.trans e)⟩ (.pure trivial)

/-- The state after a pass. -/
structure Past (sh : key.Share) (y : State) : Prop where
  fixed : Fixed sh y
  good : Good y.x
  extra : Extra y.x
  passed : y.x.stage = .Passed
  prepares : y.x.Prepares
theorem Past.planes (h : Past sh y) {s c : ℕ} (hs : s < sh.group.profile.slots.val) {w : Wire}
    (m : w ∈ (slot y.layout s).w.val ++ ((slot y.layout s).nonces.toList ++ (slot y.layout s).blocks.toList).flatMap (·.kept.val))
    (o : Output y.x.plan w c) : Fine (planes y.x w.val c) fun _ => True := by
  have sm := slot_mem h.fixed.lays hs
  obtain ⟨d, f⟩ := h.extra.final (.inr h.passed)
  exact .need ⟨o.1, f _ (h.fixed.lays.own.1 _ sm w m) (h.fixed.flow.kept _ sm w m) o.2.1
    (d ▸ o.2.2.trans (latest_le h.good.1.1.plain))⟩ (.pure trivial)
theorem byPlaces_fine {side count x : ℕ} {total wire : ℕ → ℕ}
    (h : ∀ s < p.slots.val, Fine (planes y.x (wire s) (total s)) fun _ => True) : Fine (byPlaces p y side count x total wire) fun _ => True :=
  each_fine (fun _ _ => True) trivial fun s hs _ _ => (h s hs).bind fun _ _ => .pure trivial
theorem item_fine (h : Past sh y) {k i x : ℕ} (t : 0 < tally y.order (min i 1) false) : Fine (item sh.group.profile y k i x) fun _ => True := by
  unfold item
  refine (mapM_fine (fun _ => True) fun e he => byPlaces_fine fun s hs => ?_).bind fun _ _ => .pure trivial
  have L := h.fixed.lays.lower hs
  have he := List.mem_range.1 he
  rcases Nat.eq_zero_or_pos i with rfl | c
  · obtain ⟨F, eF⟩ := Option.isSome_iff_exists.1 (L.nonces.1.2 t)
    have K := (L.nonces.2 F eF).kept
    obtain ⟨w, m, ew⟩ := nats_mem (l := F.kept.val) (e := e) (by rw [K.1]; simp at he ⊢; split at he <;> omega)
    simp only [fresh, min_eq_left, zero_le_one, if_true, eF, Option.elim, ew]
    exact h.planes hs (by simp [eF, m]) (K.2 w m)
  · rw [min_eq_right c] at t ⊢
    obtain ⟨F, eF⟩ := Option.isSome_iff_exists.1 (L.blocks.1.2 t)
    have K := (L.blocks.2 F eF).kept
    obtain ⟨w, m, ew⟩ := nats_mem (l := F.kept.val) (e := e) (by rw [K.1]; simpa [c] using he)
    simp only [fresh, one_ne_zero, if_false, eF, Option.elim, ew]
    exact h.planes hs (by simp [eF, m]) (K.2 w m)
/-- The mask of a loose place stays. -/
theorem Past.mask (h : Past sh y) {z ring c t u r} (L : Loose y.x.plan z ring c t u r) (hr : ring ≠ .Bit) (ho : z.2.val < y.x.plan.own_wires.val) :
    (y.x.mem.points z.2.val).There := by
  have la := h.good.2
  rw [h.passed] at la
  obtain ⟨R, F, -⟩ := h.good.1
  obtain ⟨dr, one⟩ := F.masks _ L.1.1 z.2 L.2.1
  replace dr := dr.resolve_right fun ⟨⟨b, e⟩, _⟩ => by
    have := (R.plain.nodes _ L.2.2.1).2.2.2.2
    simp only [e] at this
    exact hr (L.2.2.2.1 ▸ this.1)
  refine la.points h.prepares _ ho ⟨L.2.2.1, fun s hs => ⟨fun out e => ?_, fun b hb e => ?_⟩, fun _ _ _ => .inr dr⟩
    (.inr (.inr (source_drawn dr))) (.inl (L.2.2.2.1 ▸ hr))
  swap
  · obtain ⟨q, hq, rfl⟩ := exists_step hs
    by_cases c : q = z.1.val
    · have := ((R.plain.steps q hq).2.2.2.2.2.2.2.2.2.2.2.1.2 b hb).1
      rw [c, L.1.2.1] at this; cases this
    · exact spent_apart F hq L.1.1 c (List.mem_append_right _ (List.mem_map_of_mem hb)) (List.mem_append_left _ (by simp [L.2.1])) e
  obtain ⟨q, hq, rfl⟩ := exists_step hs
  obtain ⟨a, ha, e⟩ := Option.map_eq_some_iff.1 e
  obtain rfl : a = z.2 := UScalar.eq_of_val_eq e
  obtain rfl := one q hq ha
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, S⟩ := R.plain.steps _ hq
  rw [L.1.2.1] at S
  simp [S.2.2.2.2.1] at out
theorem attempt_fine (h : Past sh y) {j k : ℕ} (hj : y.rank = some j) (m : Masked y) (jo : Jointed sh.group.profile y)
    (d : y.difference.length = attempts y.order * 1536) : Fine (attempt sh.group.profile y j k) fun _ => True := by
  have L := h.fixed.lays
  have R := h.good.1.1.plain
  obtain ⟨lt, sj⟩ := h.fixed.rank j hj
  have e := (h.extra.final (.inr h.passed)).1
  have tl := tags_le L R
  have sl := sums_le L R
  have small : sh.me.val < 32 := by have := h.fixed.share.me; have := L.row.n_le; omega
  unfold attempt
  refine (mapM_fine (fun _ => True) fun c hc => byPlaces_fine fun s hs => ?_).bind fun _ _ => ?_
  · have U := (L.upper hs).w
    obtain ⟨w, mw, ew⟩ := nats_mem (l := (slot y.layout s).w.val) (e := c) (by rw [U.1]; exact List.mem_range.1 hc)
    rw [ew]
    exact h.planes hs (List.mem_append_left _ mw) (U.2 w mw).1
  have lj : j < y.layout.tags.val.length := L.tags.1 ▸ lt
  have loose {z ring c u} (t : Loose y.x.plan z ring c (signer y.layout.roles j) u (tagsAt y.x.plan y.layout)) : (y.x.mem.handed z.1.val).There :=
    h.extra.loose _ t.1.1 _ t.1.2.1 (by rw [sj, word_small small, h.fixed.me]) (by rw [t.1.2.2.2.2.2]; omega)
  refine .need ⟨fun t mt => ?_, ?_, ?_, by omega, m (by simp [hj]), d, jo⟩
    ((voids_fine L (h.extra.voids _ L.difference.1.1 (by show sumsAt _ _ ≤ _; omega))).bind fun _ _ => .pure trivial)
  · obtain ⟨v, hv, rfl⟩ := List.getElem_of_mem mt
    exact ⟨h.mask (L.tags.2 v hv).1 (by simp) (L.own.2 _ mt).1, h.mask (L.tags.2 v hv).2 (by simp) (L.own.2 _ mt).2⟩
  · rw [bang lj]; exact loose (L.tags.2 j lj).1
  · rw [bang lj]; exact loose (L.tags.2 j lj).2

theorem turn_sure {α : Type} {t : Halts (Move α)} {Q : α × Party → Prop} (h : Fine t fun a => ∀ u, a.1 = .ok u → Q (u, a.2)) :
    Sure (turn t) Q :=
  Fine.map (h.mono fun ⟨e, x⟩ t r c => by cases e <;> cases c; exact t _ rfl)
theorem finish_sure (h : Fixed sh y) (G : Good y.x) (E : Extra y.x) (pr : y.x.Prepares) (reply : Bytes)
    (v : y.x.stage = .Verdict → Masked y ∧ Jointed sh.group.profile y ∧ y.difference.length = attempts y.order * 1536) :
    Sure (finish sh.group.profile y reply) fun _ => True := by
  unfold finish
  refine Sure.bind (Q := fun a => Past sh { y with x := a.2 } ∧ y.x.stage = .Verdict) (turn_sure (.pure fun u e => ?_)) fun a ⟨t, s⟩ => ?_
  · obtain ⟨E', s, s', e1, e2, -⟩ := finish_extra E (reply := reply) (Prod.ext e rfl)
    exact ⟨⟨⟨h.share, e1 ▸ h.lays, e1 ▸ h.flow, e2.trans h.me, h.rank, h.lengths⟩, finish_good G reply, E', s',
      by unfold Party.Prepares at pr ⊢; rwa [e1, e2]⟩, s⟩
  obtain ⟨m, jo, d⟩ := v s
  refine (Sure.lift (mapM_fine (fun _ => True) fun i hi => .map (item_fine t (news_tally h.lays hi)))).bind fun _ _ =>
    Sure.bind (Q := fun _ => True) (Sure.lift ?_) fun _ _ => .pure trivial
  cases e : y.rank with
  | none => exact .pure trivial
  | some j => exact (mapM_fine (fun _ => True) fun k _ => attempt_fine t e m jo d).mono fun _ _ => trivial

end Refine.NunatakCores.Prep.Sound
