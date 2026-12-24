import Refine.SeedEngine.Proof.Draw.Short
import Refine.SeedEngine.Proof.Draw.Words
import Refine.SeedEngine.Proof.Draw.Strings
import Refine.SeedEngine.Proof.Draw.TensStrings
import Refine.SeedEngine.Proof.Draw.Regions
import Refine.SeedEngine.Proof.LargeDraw.Draw
/-! # All regions of a stream -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Draw
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Refine.SeedEngine.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.Mldsa (read)

variable {P : Plan} {k : keys.Keys} {u : Use} {rid : Bytes}

theorem vec_at {T : Type} [Inhabited T] (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) :
    v.index_usize i ⦃ x => x = v.val[i.val]! ⦄ :=
  spec_mono (alloc.vec.Vec.index_usize_spec v i h) fun _ e => by rw [e, getElem!_pos]
theorem region_get (r : Usize) (h : r.val < P.regions.val.length) : P.regions.index_usize r ⦃ x => x = region P r.val ⦄ := vec_at _ _ h
theorem plain_spec (G : Region) : draw.plain G ⦃ b => (b = true ↔ PlainUnit G.unit) ⦄ := by
  unfold draw.plain PlainUnit
  cases G.unit <;> simp
theorem region_lt (hp : Drawable P) {r : ℕ} (h : wiresOf P r ≠ []) : r < P.regions.val.length :=
  let ⟨_, hw⟩ := List.exists_mem_of_ne_nil _ h; (hp.piece hw).2.2.2
theorem unit_ne (a b : program.Unit) : core.cmp.PartialEq.ne.trait_default program.Unit.Insts.CoreCmpPartialEqUnit a b = ok (decide (a ≠ b)) := by
  rw [ne_of_eq _ (unit_eq a b)]; simp

theorem any_strings_spec (W : Words64) [X : Ext] {aes} (A : Aes X aes) [Fact (Aligns X)] (own : Bool) (reader : long.Reader) {form}
    (hr : Reads reader form) (streams : Slice (Array U8 64#usize)) (G : Region) (hu : G.unit = .String) (held : Slice draw.Held)
    (parts : Slice (draw.Part U32)) {S U e y l} (hl : Lists S U e y held.val) (hS : ∀ i ∈ S, i < streams.val.length)
    (hc : G.start.val < 2 ^ 50 ∧ G.len.val < cap)
    (h : Spread 1 own G.len.val (StringSum S y (fun i => residueAt aes form (keyAt streams.val i)) (4 * G.start.val)) l 0 0 parts.val) :
    draw.any_strings reader streams G held own parts ⦃ reader' parts' => Reads reader' form ∧ ∃ upto next, G.len.val ≤ upto ∧
      Spread 1 own G.len.val (StringSum S y (fun i => residueAt aes form (keyAt streams.val i)) (4 * G.start.val)) l upto next parts'.val ⦄ := by
  unfold draw.any_strings
  rw [unit_eq, hu]
  cases own <;> simpa using fill_strings_spec W A _ reader hr streams G held parts hl hS hc h
theorem any_tens_spec (W : Words64) [X : Ext] {aes} (A : Aes X aes) (own : Bool) (reader : long.Reader) {form}
    (hr : Reads reader form) (streams : Slice (Array U8 64#usize)) (G : Region) (hu : G.unit = .Short) (held : Slice draw.Held)
    (parts : Slice (draw.Part U32)) {S U e y z l} (hl : Lists S U e y held.val) (hS : ∀ i ∈ S, i < streams.val.length)
    (hn : streams.val.length ≤ 2 ^ 31) (hz : ∀ h ∈ held.val, IsS h.short (z h.at.val)) (hc : G.start.val < 2 ^ 50 ∧ G.len.val < cap)
    (h : Spread 1 own G.len.val (ShortSum S z (fun i => shortAt aes form (keyAt streams.val i)) (12 * G.start.val)) l 0 0 parts.val) :
    draw.any_strings reader streams G held own parts ⦃ reader' parts' => Reads reader' form ∧ ∃ upto next, G.len.val ≤ upto ∧
      Spread 1 own G.len.val (ShortSum S z (fun i => shortAt aes form (keyAt streams.val i)) (12 * G.start.val)) l upto next parts'.val ⦄ := by
  have same : ShortSum S z (fun i => shortAt aes form (keyAt streams.val i)) (12 * G.start.val) =
      Tens.TenSum held.val (fun i => shortAt aes form (keyAt streams.val i)) (12 * G.start.val) := by
    funext c p v
    rw [ShortSum, Tens.TenSum, hl.sum, sum_map_range]
    refine congrArg _ (Finset.sum_congr rfl fun j hj => ?_)
    rw [(hz _ (by rw [getElem!_pos held.val j (Finset.mem_range.1 hj)]; exact List.getElem_mem _)).2]
  have len : held.val.length ≤ streams.val.length := by
    simpa using (List.subperm_of_subset hl.once (l₂ := List.range streams.val.length) fun i hi => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hi
      exact List.mem_range.2 (hS _ (hl.mem hx))).length_le
  rw [cap_eq] at hc
  rw [same] at h ⊢
  unfold draw.any_strings
  rw [unit_eq, hu]
  simpa using Tens.fill_tens_spec W A own reader hr streams G held parts (fun x hx => ⟨hS _ (hl.mem hx), (hz x hx).1⟩) (by omega) (by omega)
    (by omega) h

theorem draw_slot_spec (W : Words64) [X : Ext] {aes} (A : Aes X aes) [Fact (Aligns X)] (streams : Slice (Array U8 64#usize)) (C : Ready P k u rid streams.val)
    (wires : Slice (alloc.vec.Vec Usize)) {T : ℕ → Prop} (hw : Wires P u T wires.val) (slot : Usize) (hs : slot.val < k.terms.slots.val)
    (reader : long.Reader) (hr : Reads reader k.terms.long) {s x} (h : Stands P s x) :
    draw.draw_slot k P wires slot streams reader s ⦃ reader' s' => Reads reader' k.terms.long ∧
      Stands P s' (drawnOn aes P k rid (fun r => T r ∧ (region P r).slot.val = slot.val ∧ PlainUnit (region P r).unit) x) ⦄ := by
  unfold draw.draw_slot
  step with small_spec k.terms C.fit.valid as ⟨e, he⟩
  step with order_shorts W (I := IsS) (pt := pointS) ⟨isS_one, fun a b _ _ => fp.mul_spec a b, fp.phi_at_spec⟩ C.fit slot hs as ⟨all, ha, hz⟩
  have hm : e.m.val = deg P := by rw [he.2.1, C.terms]; rfl
  have h8 := C.ok.deg_bounds
  have me : k.me.val < 32 := by have := C.fit.me; have := C.fit.valid.2.2.1; omega
  unfold draw.draw_slot_loop
  refine index_loop _ (fun i (z : long.Reader × store.Store) => Reads z.1 k.terms.long ∧
    Stands P z.2 (drawnOn aes P k rid (fun r => r < i ∧ T r ∧ (region P r).slot.val = slot.val ∧ PlainUnit (region P r).unit) x)) _ _ _ _ (by simp)
    ⟨hr, by simpa [drawnOn_none] using h⟩ ?_ ?_
  · rintro r it it' ⟨rd, st⟩ hi n ⟨g1, g2⟩
    have hi : r.val < P.regions.val.length := hi
    obtain ⟨-, o4, o5⟩ := C.ok.regions _ (region_mem hi)
    have skip (c : wiresOf P r.val ≠ [] → ¬ (T r.val ∧ (region P r.val).slot.val = slot.val ∧ PlainUnit (region P r.val).unit)) : Stands P st
        (drawnOn aes P k rid (fun j => j < r.val + 1 ∧ T j ∧ (region P j).slot.val = slot.val ∧ PlainUnit (region P j).unit) x) :=
      drawnOn_congr g2 fun j hj => and_congr_left fun t => by
        have : j ≠ r.val := fun e => c (e ▸ hj) (e ▸ t)
        omega
    simp only [draw.draw_slot_loop.body, n, bind_tc_ok]
    step with region_get r hi as ⟨G, hG⟩
    step with Residue.slice_at_spec wires r (hw.1 ▸ hi) as ⟨v, hv⟩
    step as ⟨b, hb⟩
    subst hG
    split
    · refine (spec_ok _).2 ⟨_, rfl, g1, skip fun c t => c ?_⟩
      rw [← ((hw.2 _ hi).1 t.1).2, ← hv, List.isEmpty_iff.1 (hb.symm.trans ‹b = true›)]; rfl
    have hT : T r.val := by_contra fun c => ‹¬ b = true› (by rw [hb, hv, (hw.2 _ hi).2 c]; rfl)
    obtain ⟨hu, hl⟩ := (hw.2 _ hi).1 hT
    split
    swap
    · exact (spec_ok _).2 ⟨_, rfl, g1, skip fun _ t => ‹¬ _ = slot› (UScalar.eq_of_val_eq t.2.1)⟩
    have es : (region P r.val).slot = slot := ‹_›
    step with plain_spec (region P r.val) as ⟨b2, hb2⟩
    split
    swap
    · exact (spec_ok _).2 ⟨_, rfl, g1, skip fun _ t => ‹¬ b2 = true› (hb2.2 t.2.2)⟩
    have o1 := hb2.1 ‹_›
    have done {st'} (g : Stands P st' (drawnOn aes P k rid (· = r.val) (drawnOn aes P k rid
        (fun j => j < r.val ∧ T j ∧ (region P j).slot.val = slot.val ∧ PlainUnit (region P j).unit) x))) : Stands P st'
        (drawnOn aes P k rid (fun j => j < r.val + 1 ∧ T j ∧ (region P j).slot.val = slot.val ∧ PlainUnit (region P j).unit) x) := by
      rw [drawnOn_twice] at g
      refine drawnOn_congr g fun j _ => ⟨?_, fun t => ?_⟩
      · rintro (t | rfl)
        exacts [⟨by omega, t.2⟩, ⟨by omega, hT, by rw [es], o1⟩]
      · by_cases c : j = r.val
        exacts [.inr c, .inl ⟨by omega, t.2⟩]
    step with family_among all.deref (region P r.val) (by simpa using ha) o5 as ⟨held, hh, sub⟩
    step with knows_spec k (region P r.val) me as ⟨own, ho⟩
    rw [← es] at hh hs hz
    have hS : ∀ i ∈ inFamily k (region P r.val), i < streams.val.length ∧ weightE k (region P r.val).slot.val i < 2 ^ e.m.val := fun i hi => by
      have := Finset.mem_range.1 (Finset.mem_filter.1 hi).1
      exact ⟨C.length ▸ this, he.2.1 ▸ (weightE_spec C.fit hs this).1⟩
    rw [unit_ne]
    have pl := o1
    rcases o1 with o1 | o1 | o1
    · simp only [o1, bind_tc_ok, ne_eq, not_true, decide_false, Bool.false_eq_true, if_false]
      step with Residue.slice_at_spec wires r (hw.1 ▸ hi) as ⟨v', hv'⟩
      step with parts_spec W C.ok core.marker.CopyU64 core.default.DefaultU64 rfl rfl v'.deref (r := r.val) (by simpa [hv'] using hl)
        (.inl pl) e.m
        (by omega) own (WordSum e.m.val (inFamily k (region P r.val)) (weightE k (region P r.val).slot.val)
          (fun i => longTape aes k.terms.long (keyAt streams.val i)) (2 * (region P r.val).start.val)) as ⟨parts, p1, p2⟩
      simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
      step with fill_words_spec W A e.m (by omega) rd g1 streams (region P r.val) held.deref parts.slice (by rw [deref_val]; exact hh) hS o4 p2
        as ⟨rd', parts', q1, upto, next, q2, q3⟩
      rw [hm] at q3
      step with keep_words_spec W C hi hu o1 ⟨parts'⟩ own ho p1 q3 q2 g2 as ⟨st', q4⟩
      exact ⟨_, rfl, q1, done q4⟩
    · simp only [o1, bind_tc_ok, ne_eq, reduceCtorEq, not_false_eq_true, decide_true, if_true]
      step with Residue.slice_at_spec wires r (hw.1 ▸ hi) as ⟨v', hv'⟩
      step with parts_spec W C.ok core.marker.CopyU32 core.default.DefaultU32 rfl rfl v'.deref (r := r.val) (by simpa [hv'] using hl)
        (.inl pl) 1#usize
        (by simp) own (StringSum (inFamily k (region P r.val)) (weightQ k (region P r.val).slot.val)
          (fun i => residueAt aes k.terms.long (keyAt streams.val i)) (4 * (region P r.val).start.val)) as ⟨parts, p1, p2⟩
      simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
      step with any_strings_spec W A own rd g1 streams (region P r.val) o1 held.deref parts.slice (by rw [deref_val]; exact hh) (fun i h => (hS i h).1) o4 p2
        as ⟨rd', parts', q1, upto, next, q2, q3⟩
      step with keep_residues_spec W C hi hu o1 ⟨parts'⟩ own ho p1 q3 q2 g2 as ⟨st', q4⟩
      exact ⟨_, rfl, q1, done q4⟩
    · simp only [o1, bind_tc_ok, ne_eq, reduceCtorEq, not_false_eq_true, decide_true, if_true]
      step with Residue.slice_at_spec wires r (hw.1 ▸ hi) as ⟨v', hv'⟩
      step with parts_spec W C.ok core.marker.CopyU32 core.default.DefaultU32 rfl rfl v'.deref (r := r.val) (by simpa [hv'] using hl)
        (.inl pl) 1#usize
        (by simp) own (ShortSum (inFamily k (region P r.val)) (weightS k (region P r.val).slot.val)
          (fun i => shortAt aes k.terms.long (keyAt streams.val i)) (12 * (region P r.val).start.val)) as ⟨parts, p1, p2⟩
      simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
      step with any_tens_spec W A own rd g1 streams (region P r.val) o1 held.deref parts.slice (by rw [deref_val]; exact hh) (fun i h => (hS i h).1)
        (C.length ▸ sets_lt C.fit) (fun x hx => hz x (by simpa using sub x (by simpa using hx))) o4 p2
        as ⟨rd', parts', q1, upto, next, q2, q3⟩
      step with keep_shorts_spec W C hi hu o1 ⟨parts'⟩ own ho p1 q3 q2 g2 as ⟨st', q4⟩
      exact ⟨_, rfl, q1, done q4⟩
  · rintro it it' ⟨rd, st⟩ n ⟨g1, g2⟩
    simp only [draw.draw_slot_loop.body, n, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g1, drawnOn_congr g2 fun j hj => and_iff_right (region_lt C.ok hj)⟩

/-- The wires of region r below w. -/
def wiresBelow (P : Plan) (r w : ℕ) : List ℕ := (List.range w).filter (From P r)
theorem wires_loop (hp : Drawable P) (these : Slice Bool) (hl : these.val.length = P.regions.val.length) (wires : alloc.vec.Vec (alloc.vec.Vec Usize))
    (h : wires.val = List.replicate P.regions.val.length (alloc.vec.Vec.new Usize)) :
    draw.draw_all_loop0 ⟨0#usize, P.nodes.len⟩ P.nodes these wires ⦃ v => v.val.length = P.regions.val.length ∧
      ∀ r < P.regions.val.length, nats (v.val[r]!).val = if these.val[r]! = true then wiresOf P r else [] ⦄ := by
  unfold draw.draw_all_loop0
  refine index_loop _ (fun w (v : alloc.vec.Vec (alloc.vec.Vec Usize)) => v.val.length = P.regions.val.length ∧
      ∀ r < P.regions.val.length, nats (v.val[r]!).val = if these.val[r]! = true then wiresBelow P r w else []) _ _ _ _ (by simp)
    ⟨by simp [h], fun r hr => by rw [h, getElem!_pos (List.replicate _ _) _ (by simpa)]; simp [wiresBelow, nats]⟩ ?_ ?_
  · rintro w it it' v hw n ⟨g1, g2⟩
    have hw : w.val < P.nodes.val.length := hw
    have next (r : ℕ) : wiresBelow P r (w.val + 1) = wiresBelow P r w.val ++
        if From P r w.val then [w.val] else [] := by
      rw [wiresBelow, List.range_succ, List.filter_append, List.filter_singleton]
      congr 1
      split <;> rename_i c
      · rw [decide_eq_true c]; rfl
      · rw [decide_eq_false c]; rfl
    simp only [draw.draw_all_loop0.body, n, bind_tc_ok]
    step with vec_at P.nodes w hw as ⟨nd, hn⟩
    have hn : nd = node P w.val := hn
    subst hn
    cases e : (node P w.val).op
    case Drawn r a | Second r a =>
      have fr : ∀ j, From P j w.val ↔ j = r.val := fun j => by simp [From, e, eq_comm]
      have hr : r.val < P.regions.val.length := (hp.piece (mem_wiresOf.2 ⟨hw, (fr _).2 rfl⟩)).2.2.2
      simp only [fr] at next
      step with Residue.slice_at_spec these r (hl ▸ hr) as ⟨b, hb⟩
      split
      · step as ⟨v1, back, q1, q2⟩
        have q1 : v1 = v.val[r.val]! := by rw [q1, getElem!_pos]
        have q3 := g2 _ hr
        rw [← hb, if_pos ‹_›, ← q1] at q3
        have : v1.val.length ≤ w.val := by
          rw [← nats_length, q3]; exact (List.length_filter_le ..).trans (by simp)
        have := P.nodes.property
        step as ⟨v2, q4⟩
        refine ⟨_, rfl, by simp [q2, g1], fun j hj => ?_⟩
        rw [q2, alloc.vec.Vec.set_val_eq, next]
        by_cases c : j = r.val
        · subst c
          rw [getElem!_pos (v.val.set _ _) _ (by simpa [g1]), List.getElem_set_self, q4, ← hb, if_pos ‹_›, nats_append, q3]
          simp [nats]
        · rw [if_neg c, List.append_nil, ← g2 j hj]
          simp [List.getElem!_eq_getElem?_getD, Ne.symm c]
      · refine (spec_ok _).2 ⟨_, rfl, g1, fun j hj => ?_⟩
        rw [g2 j hj, next]
        by_cases c : j = r.val
        · subst c; rw [← hb, if_neg ‹_›, if_neg ‹_›]
        · rw [if_neg c, List.append_nil]
    all_goals exact (spec_ok _).2 ⟨_, rfl, g1, fun j hj => by rw [g2 j hj, next]; simp [From, e]⟩
  · rintro it it' v n ⟨g1, g2⟩
    simp only [draw.draw_all_loop0.body, n, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g1, g2⟩

theorem used_loop (rest : alloc.vec.Vec Bool) (hl : rest.val.length = P.regions.val.length) (slot : Usize) :
    draw.draw_all_loop1_loop0 ⟨0#usize, P.regions.len⟩ P.regions rest slot false ⦃ b => b = false →
      ∀ r < P.regions.val.length, ¬ (rest.val[r]! = true ∧ (region P r).slot.val = slot.val ∧ PlainUnit (region P r).unit) ⦄ := by
  unfold draw.draw_all_loop1_loop0
  refine index_loop _ (fun i (b : Bool) => b = false → ∀ r < i, ¬ (rest.val[r]! = true ∧ (region P r).slot.val = slot.val ∧ PlainUnit (region P r).unit)) _ _ _ _
    (by simp) (by simp) ?_ ?_
  · rintro r it it' b hi n g
    have hi : r.val < P.regions.val.length := hi
    have last {c : Bool} (e : c = false → ¬ (rest.val[r.val]! = true ∧ (region P r.val).slot.val = slot.val ∧
        PlainUnit (region P r.val).unit)) : (b || c) = false →
        ∀ j < r.val + 1, ¬ (rest.val[j]! = true ∧ (region P j).slot.val = slot.val ∧ PlainUnit (region P j).unit) := fun z j hj => by
      rw [Bool.or_eq_false_iff] at z
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with c | rfl
      exacts [g z.1 j c, e z.2]
    simp only [draw.draw_all_loop1_loop0.body, n, bind_tc_ok]
    step with vec_at rest r (hl ▸ hi) as ⟨c, hc⟩
    split
    · step with region_get r hi as ⟨G, hG⟩
      subst hG
      split
      · step with region_get r hi as ⟨G, hG⟩
        subst hG
        step with plain_spec (region P r.val) as ⟨d, hd⟩
        exact ⟨_, rfl, last fun c t => by simp [hd.2 t.2.2] at c⟩
      · simp only [bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, last fun _ t => ‹¬ _ = slot› (UScalar.eq_of_val_eq t.2.1)⟩
    · simp only [bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, last fun _ t => ‹¬ c = true› (hc ▸ t.1)⟩
  · rintro it it' b n g
    simp only [draw.draw_all_loop1_loop0.body, n, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g⟩

theorem slots_loop (W : Words64) [X : Ext] {aes} (A : Aes X aes) [Fact (Aligns X)] (streams : alloc.vec.Vec (Array U8 64#usize)) (C : Ready P k u rid streams.val)
    (wires : alloc.vec.Vec (alloc.vec.Vec Usize)) (rest : alloc.vec.Vec Bool) (hl : rest.val.length = P.regions.val.length)
    (hw : Wires P u (rest.val[·]! = true) wires.val) (reader : long.Reader) (hr : Reads reader k.terms.long) {s x} (h : Stands P s x) :
    draw.draw_all_loop1 ⟨0#usize, k.terms.slots⟩ k.terms.n k.terms.f k.terms.holders k.terms.long k.terms.slots k.me k.name k.pairs k.sets
      k.seeds k.crews k.covers k.tag k.origin k.salt k.«seal» P.terms P.parties P.nodes P.steps P.publics P.lines P.regions P.ties P.numbers P.factors P.factors_ready
      P.own_wires P.link P.weighed P.folds P.run P.checks P.covered P.rounds P.firm P.seals s streams reader wires rest ⦃ s' rd =>
        Reads rd k.terms.long ∧ Stands P s' (drawnOn aes P k rid (fun r => rest.val[r]! = true ∧ PlainUnit (region P r).unit) x) ⦄ := by
  unfold draw.draw_all_loop1
  refine index_loop _ (fun i (z : store.Store × long.Reader) => Reads z.2 k.terms.long ∧
    Stands P z.1 (drawnOn aes P k rid (fun r => rest.val[r]! = true ∧ (region P r).slot.val < i ∧ PlainUnit (region P r).unit) x)) _ _ _ _ (by simp)
    ⟨hr, by simpa [drawnOn_none] using h⟩ ?_ ?_
  · rintro t it it' ⟨st, rd⟩ hi n ⟨g1, g2⟩
    simp only [draw.draw_all_loop1.body, n, bind_tc_ok]
    step with used_loop rest hl t as ⟨used, hu⟩
    split
    · step with draw_slot_spec W A streams.deref (by rw [deref_val]; exact C) wires.deref (by rw [deref_val]; exact hw) t hi rd g1 g2
        as ⟨rd', st', q1, q2⟩
      rw [drawnOn_twice] at q2
      exact ⟨_, rfl, q1, drawnOn_congr q2 fun j _ => by
        rw [← and_or_left, ← or_and_right]; exact and_congr_right fun _ => and_congr_left fun _ => by omega⟩
    · refine (spec_ok _).2 ⟨_, rfl, g1, drawnOn_congr g2 fun j hj => and_congr_right fun c => and_congr_left fun pl => ?_⟩
      have : (region P j).slot.val ≠ t.val := fun e => hu (by simpa using ‹¬ used = true›) j (region_lt C.ok hj) ⟨c, e, pl⟩
      omega
  · rintro it it' ⟨st, rd⟩ n ⟨g1, g2⟩
    simp only [draw.draw_all_loop1.body, n, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, g1, drawnOn_congr g2 fun j hj => and_congr_right fun _ => and_iff_right ?_⟩
    rw [C.terms]
    exact (C.ok.regions _ (region_mem (region_lt C.ok hj))).1

theorem others_loop (W : Words64) [X : Ext] [PrimeSums] {aes} (A : Aes X aes) (streams : alloc.vec.Vec (Array U8 64#usize))
    (C : Ready P k u rid streams.val)
    (N : WideCalls aes P k u rid streams.val) (wires : alloc.vec.Vec (alloc.vec.Vec Usize)) (rest : alloc.vec.Vec Bool)
    (hl : rest.val.length = P.regions.val.length) (hw : Wires P u (rest.val[·]! = true) wires.val)
    (hc : ∀ r < P.regions.val.length, rest.val[r]! = true → WideRegion P r → ∀ c ∈ (region P r).copy, rest.val[c.val]! = true)
    (reader : long.Reader) (hr : Reads reader k.terms.long) {s x} (h : Stands P s x) :
    draw.draw_all_loop2 ⟨0#usize, P.regions.len⟩ k.terms.n k.terms.f k.terms.holders k.terms.long k.terms.slots k.me k.name k.pairs k.sets
      k.seeds k.crews k.covers k.tag k.origin k.salt k.«seal» P.terms P.parties P.nodes P.steps P.publics P.lines P.regions P.ties P.numbers P.factors P.factors_ready
      P.own_wires P.link P.weighed P.folds P.run P.checks P.covered P.rounds P.firm P.seals s streams reader wires rest ⦃ s' =>
        Stands P s' (drawnOn aes P k rid (fun r => rest.val[r]! = true ∧ ¬ PlainUnit (region P r).unit) x) ⦄ := by
  have ho := C.ok
  have other : ∀ r < P.regions.val.length, ¬ PlainUnit (region P r).unit → WideRegion P r ∨ LargeRegion P r := fun r hr c => by
    rcases ho.units r hr with d | d | d | d
    exacts [absurd (.inl d) c, absurd (.inr (.inl d)) c, absurd (.inr (.inr d)) c, d]
  have wide : ∀ r < P.regions.val.length, ¬ PlainUnit (region P r).unit → ∀ y ∈ (region P r).copy, WideRegion P r := fun r hr c y o =>
    (other r hr c).resolve_right fun d => by simp [d.2.2] at o
  unfold draw.draw_all_loop2
  refine index_loop _ (fun i (z : store.Store × long.Reader) => Reads z.2 k.terms.long ∧ Stands P z.1 (drawnOn aes P k rid
    (fun r => rest.val[r]! = true ∧ ¬ PlainUnit (region P r).unit ∧ (region P r).copy.elim r (·.val) < i) x)) _ _ _ _ (by simp)
    ⟨hr, by simpa [drawnOn_none] using h⟩ ?_ ?_
  · rintro r it it' ⟨st, rd⟩ hi n ⟨g1, g2⟩
    have hi : r.val < P.regions.val.length := hi
    have skip (c : ¬ (rest.val[r.val]! = true ∧ ¬ PlainUnit (region P r.val).unit ∧ (region P r.val).copy = none)) : Stands P st (drawnOn aes P k rid
        (fun j => rest.val[j]! = true ∧ ¬ PlainUnit (region P j).unit ∧ (region P j).copy.elim j (·.val) < r.val + 1) x) :=
      drawnOn_congr g2 fun j hj => and_congr_right fun t => and_congr_right fun pl => by
        have lt := region_lt ho hj
        have : (region P j).copy.elim j (·.val) ≠ r.val := fun e => c <| by
          cases o : (region P j).copy with
          | none => rw [o] at e; exact e ▸ ⟨t, pl, o⟩
          | some y =>
            rw [o] at e
            exact e ▸ ⟨hc j lt t (wide j lt pl y o) y o, ho.copies _ (region_mem lt) y o ▸ pl, ((wide j lt pl y o).2.2.1 y o).2.1⟩
        omega
    simp only [draw.draw_all_loop2.body, n, bind_tc_ok]
    step with vec_at rest r (hl ▸ hi) as ⟨c, hc'⟩
    split
    swap
    · step with vec_at rest r (hl ▸ hi) as ⟨c', hc''⟩
      rw [if_neg (by rwa [hc'', ← hc'])]
      exact (spec_ok _).2 ⟨_, rfl, g1, skip fun t => ‹¬ c = true› (hc' ▸ t.1)⟩
    step with region_get r hi as ⟨G, hG⟩
    subst hG
    rw [unit_eq, bind_tc_ok]
    by_cases large : (region P r.val).unit = .Large
    · have pl : ¬ PlainUnit (region P r.val).unit := by simp [large, PlainUnit]
      have L : LargeRegion P r.val := (other _ hi pl).resolve_left fun d => by simpa [large, Numbered] using d.1
      obtain ⟨hs, hv⟩ := (hw.2 _ hi).1 (hc'.symm.trans ‹c = true›)
      rw [if_pos (by simpa using large)]
      step with vec_at wires r (hw.1 ▸ hi) as ⟨v, ev⟩
      refine spec_bind (LargeDraw.draw_spec W A streams.deref (by rw [deref_val]; exact C) r hi L hs v.deref (by rw [deref_val, ev]; exact hv)
        rd g1 g2) ?_
      rintro ⟨rd', st'⟩ ⟨q1, q2⟩
      rw [drawnOn_twice] at q2
      refine (spec_ok _).2 ⟨_, rfl, q1, drawnOn_congr q2 fun j hj => ⟨?_, fun ⟨t, a, b⟩ => ?_⟩⟩
      · rintro (a | rfl)
        · exact ⟨a.1, a.2.1, by omega⟩
        · exact ⟨hc' ▸ ‹c = true›, pl, by simp [L.2.2]⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 b with e | e
        · exact .inl ⟨t, a, e⟩
        · cases y : (region P j).copy with
          | none => rw [y] at e; exact .inr e
          | some z =>
            rw [y] at e
            have lt := region_lt ho hj
            have := ho.copies _ (region_mem lt) z y
            rw [show z.val = r.val from e, large] at this
            simpa [← this, Numbered] using (wide j lt a z y).1
    rw [if_neg (by simpa using large)]
    step with vec_at rest r (hl ▸ hi) as ⟨c', hc''⟩
    rw [if_pos (by rwa [hc'', ← hc'])]
    step with region_get r hi as ⟨G, hG⟩
    subst hG
    step with plain_spec (region P r.val) as ⟨d, hd⟩
    split
    · exact (spec_ok _).2 ⟨_, rfl, g1, skip fun t => t.2.1 (hd.1 ‹_›)⟩
    have pl : ¬ PlainUnit (region P r.val).unit := mt hd.2 ‹_›
    step with region_get r hi as ⟨G, hG⟩
    subst hG
    show (if (region P r.val).copy.isNone = true then _ else _) ⦃ _ ⦄
    by_cases o : (region P r.val).copy = none
    swap
    · rw [if_neg (by simpa using o)]
      exact (spec_ok _).2 ⟨_, rfl, g1, skip fun t => o t.2.2⟩
    rw [if_pos (by simp [o])]
    refine spec_bind (N.numbers r hi ((other _ hi pl).resolve_right fun d => large d.1) o streams.deref wires.deref _ rd st _ (deref_val _) (by rw [deref_val]; exact hw)
      (hc' ▸ ‹c = true›) g1 g2) ?_
    rintro ⟨rd', st'⟩ ⟨q1, q2⟩
    rw [drawnOn_twice] at q2
    refine (spec_ok _).2 ⟨_, rfl, q1, drawnOn_congr q2 fun j hj => ?_⟩
    rw [← and_or_left]
    refine and_congr_right fun t => ⟨?_, fun ⟨a, b⟩ => ?_⟩
    · rintro (a | rfl | a)
      · exact ⟨a.1, by omega⟩
      · exact ⟨pl, by simp [o]⟩
      · exact ⟨ho.copies _ (region_mem (region_lt ho hj)) r a ▸ pl, by simp [a]⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 b with e | e
      · exact .inl ⟨a, e⟩
      · cases y : (region P j).copy <;> rw [y] at e
        · exact .inr (.inl e)
        · exact .inr (.inr (congrArg _ (UScalar.eq_of_val_eq e)))
  · rintro it it' ⟨st, rd⟩ n ⟨g1, g2⟩
    simp only [draw.draw_all_loop2.body, n, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, drawnOn_congr g2 fun j hj => and_congr_right fun _ => and_iff_left_of_imp fun pl => ?_⟩
    have lt := region_lt ho hj
    cases y : (region P j).copy with
    | none => simpa using lt
    | some c => have := ((wide j lt pl c y).2.2.1 c y).1; simp; omega

theorem clear_loop (wires : alloc.vec.Vec (alloc.vec.Vec Usize)) (all : alloc.vec.Vec Usize) (rest : alloc.vec.Vec Bool) {n : ℕ}
    (hw : wires.val.length = n) (hr : rest.val.length = n) (ha : ∀ r ∈ nats all.val, r < n) :
    draw.draw_all_loop3 ⟨0#usize, all.len⟩ wires all rest ⦃ wires' rest' => wires'.val.length = n ∧ rest'.val.length = n ∧ ∀ r < n,
      if r ∈ nats all.val then (wires'.val[r]!).val = [] ∧ rest'.val[r]! = false
      else wires'.val[r]! = wires.val[r]! ∧ rest'.val[r]! = rest.val[r]! ⦄ := by
  unfold draw.draw_all_loop3
  refine index_loop _ (fun i (z : alloc.vec.Vec (alloc.vec.Vec Usize) × alloc.vec.Vec Bool) => z.1.val.length = n ∧ z.2.val.length = n ∧
    ∀ r < n, if r ∈ nats (all.val.take i) then (z.1.val[r]!).val = [] ∧ z.2.val[r]! = false
      else z.1.val[r]! = wires.val[r]! ∧ z.2.val[r]! = rest.val[r]!) _ _ _ _ (by simp) ⟨hw, hr, by simp [nats]⟩ ?_ ?_
  · rintro i it it' ⟨v, z⟩ hi e ⟨g1, g2, g3⟩
    have hi : i.val < all.val.length := hi
    have := ha all.val[i.val].val (List.mem_map_of_mem (List.getElem_mem hi))
    dsimp only at g1 g2 g3
    simp only [draw.draw_all_loop3.body, e, bind_tc_ok, alloc.vec.Vec.clear]
    step as ⟨r, hr⟩
    subst hr
    step as ⟨_, back, _, q1⟩
    step as ⟨r, hr⟩
    subst hr
    step as ⟨_, back', _, q2⟩
    refine ⟨_, rfl, by simp [q2, g1], by simp [q1, g2], fun j hj => ?_⟩
    have := g3 j hj
    rw [List.take_succ_eq_append_getElem hi, nats_append, q1, q2]
    by_cases c : j = all.val[i.val].val
    · subst c
      rw [if_pos (by simp [nats])]
      simp [g1, g2, hj]
    · simpa [nats, c, List.getElem!_eq_getElem?_getD, Ne.symm c] using this
  · rintro it it' ⟨v, z⟩ e g
    simp only [draw.draw_all_loop3.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using g⟩

theorem wipe_keys (v : alloc.vec.Vec (Array U8 64#usize)) : alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 64#usize
    (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) v ⦃ _ => True ⦄ := by
  unfold alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
  exact spec_bind (Reader.wipe_each _ (fun a => spec_mono (Reader.wipe_bytes a) fun _ _ => trivial) _) fun _ _ => (spec_ok _).2 trivial

theorem draw_all_spec (W : Words64) [X : Ext] {aes} (A : Aes X aes) [Fact (Aligns X)] {s x} (u : Use) (rid : Array U8 64#usize) (hp : Drawable P)
    (hk : Keyed k) (ht : k.terms = P.terms) (h : Stands P s x) (these : Slice Bool) (hl : these.val.length = P.regions.val.length)
    (N : ∀ streams, Ready P k u (bytes rid.val) streams → ∃ Q, @WideCalls X Q aes P k u (bytes rid.val) streams)
    (hu : ∀ r < P.regions.val.length, these.val[r]! = true → (region P r).stream = u)
    (hc : ∀ r < P.regions.val.length, these.val[r]! = true → WideRegion P r → ∀ c ∈ (region P r).copy, these.val[c.val]! = true) :
    draw.draw_all k P u these rid s ⦃ s' => Stands P s' (drawnOn aes P k (bytes rid.val) (these.val[·]! = true) x) ⦄ := by
  have hn := sets_lt hk
  have hs := hk.seeds
  unfold draw.draw_all
  step with kappas_holds W k.seeds.deref k.sets.deref u k.name rid (by simp [hs]) (by simp; omega) as ⟨streams, e⟩
  have C : Ready P k u (bytes rid.val) streams.val := by
    have l : streams.val.length = k.sets.val.length := by simpa [hs] using congrArg List.length e
    refine ⟨hp, hk, ht, l, fun i hi => ?_⟩
    have := congrArg (·[i]!) e
    simpa [keyAt, keyList, setAt, List.getElem!_eq_getElem?_getD, List.getElem?_zipWith, hi, hs, l] using this
  obtain ⟨Q, N⟩ := N _ C
  step with reader_new_spec k.terms.long as ⟨reader, hr⟩
  step with fromElem_spec (core.clone.CloneallocvecVec core.clone.CloneUsize) (alloc.vec.Vec.new Usize)
    (vecClone_eq _ (fun _ => rfl) _) these.len as ⟨w0, h0⟩
  step with wires_loop hp these hl w0 (by simpa [hl] using h0) as ⟨wires, w1, w2⟩
  step with regions_spec W hp these hl as ⟨short, hsh⟩
  step with toVec_spec core.clone.CloneBool (fun _ => rfl) these as ⟨rest, hrest⟩
  have on {r} (hr : r < P.regions.val.length) (c : these.val[r]! = true) : (region P r).stream = u ∧ nats (wires.val[r]!).val = wiresOf P r :=
    ⟨hu r hr c, by rw [w2 r hr, if_pos c]⟩
  have off {r} (hr : r < P.regions.val.length) (c : ¬ these.val[r]! = true) : (wires.val[r]!).val = [] := by
    have := w2 r hr
    rwa [if_neg c, nats, List.map_eq_nil_iff] at this
  cases short with
  | none =>
    dsimp only
    have hw : Wires P u (rest.val[·]! = true) wires.val := ⟨w1, fun r hr => by rw [hrest]; exact ⟨on hr, off hr⟩⟩
    refine spec_bind (slots_loop W A streams C wires rest (hrest ▸ hl) hw reader hr h) fun ⟨st, rd⟩ ⟨q0, q⟩ => ?_
    refine spec_bind (others_loop W A streams C N wires rest (hrest ▸ hl) hw (hrest ▸ hc) rd q0 q) fun st' q' => ?_
    step with wipe_keys
    rw [drawnOn_twice] at q'
    exact drawnOn_congr q' fun r c => by rw [hrest, ← and_or_left]; exact and_iff_left (Classical.em _)
  | some span =>
    obtain ⟨all, a, b⟩ := span
    have sp := hsh _ rfl
    dsimp only at sp ⊢
    step with short_draw_spec W A streams.deref (by rw [deref_val]; exact C) (by rw [deref_val]; exact N) all a b sp wires.deref (by simpa using w1)
      (fun r c => by rw [deref_val]; exact on (sp.each r c).1 (sp.each r c).2.1) reader hr h as ⟨rd, st, q1, q2⟩
    step with clear_loop wires all rest w1 (hrest ▸ hl) (fun r c => (sp.each r c).1) as ⟨wires', rest', c1, c2, c3⟩
    have hw : Wires P u (rest'.val[·]! = true) wires'.val := ⟨c1, fun r hr => by
      have := c3 r hr
      split at this
      · exact ⟨fun c => absurd (this.2.symm.trans c) (by decide), fun _ => this.1⟩
      · dsimp only
        rw [this.1, this.2, hrest]; exact ⟨on hr, off hr⟩⟩
    have left : ∀ r < P.regions.val.length, (rest'.val[r]! = true ↔ these.val[r]! = true ∧ r ∉ nats all.val) := fun r hr => by
      have := c3 r hr
      split at this <;> rename_i m
      · simp [this.2, m]
      · rw [this.2, hrest]; exact (and_iff_left m).symm
    refine spec_bind (slots_loop W A streams C wires' rest' c2 hw rd q1 q2) fun ⟨st', rd'⟩ ⟨q0, q⟩ => ?_
    refine spec_bind (others_loop W A streams C N wires' rest' c2 hw (fun r hr t w c o => ?_) rd' q0 q) fun st'' q' => ?_
    · obtain ⟨lt, -, un, -⟩ := w.2.2.1 c o
      refine (left _ (by omega)).2 ⟨hc r hr ((left r hr).1 t).1 w c o, fun m => ?_⟩
      have := sp.units _ m
      rw [hp.copies _ (region_mem hr) c o] at this
      rcases this with d | d | d <;> simp [d, Numbered] at un
    step with wipe_keys
    rw [drawnOn_twice, drawnOn_twice] at q'
    refine drawnOn_congr q' fun r c => ?_
    rw [left r (region_lt hp c)]
    have := fun m => (sp.each r m).2.1
    tauto

/-- The regions of one name in a range. N gives the calls on numbers and on strings of eight bytes. -/
theorem draw_among_spec (W : Words64) [X : Ext] {aes} (A : Aes X aes) [Fact (Aligns X)] {P k s x} (u : Use) (id a b : Usize)
    (rid : Array U8 64#usize) (hp : Drawable P) (hk : Keyed k) (ht : k.terms = P.terms) (h : Stands P s x) (hb : b.val ≤ P.regions.val.length)
    (N : ∀ streams, Ready P k u (bytes rid.val) streams → ∃ Q, @WideCalls X Q aes P k u (bytes rid.val) streams)
    (hc : ∀ r, a.val ≤ r → r < b.val → (region P r).stream = u → WideRegion P r → ∀ c ∈ (region P r).copy, a.val ≤ c.val) :
    draw.draw_among k P u (id, a, b) rid s ⦃ s' => Stands P s' (drawnOn aes P k (bytes rid.val)
      (fun r => a.val ≤ r ∧ r < b.val ∧ (region P r).stream = u ∧ (region P r).«name».1 = id) x) ⦄ := by
  unfold draw.draw_among
  dsimp only
  step with fromElem_spec core.clone.CloneBool false rfl P.regions.len as ⟨z, hz⟩
  step with among_loop u id a b hb z (by simpa using hz) as ⟨these, h1, h2⟩
  refine spec_mono (draw_all_spec W A u rid hp hk ht h these.deref (by simpa using h1) N (fun r hr t => ?_) fun r hr t w c o => ?_)
    fun _ q => drawnOn_congr q fun r c => by rw [deref_val]; exact h2 r (region_lt hp c)
  · exact ((h2 r hr).1 (by simpa using t)).2.2.1
  · obtain ⟨t1, t2, t3, t4⟩ := (h2 r hr).1 (by simpa using t)
    obtain ⟨lt, -, -, e⟩ := w.2.2.1 c o
    rw [deref_val, h2 _ (by omega)]
    exact ⟨hc r t1 t2 t3 w c o, by omega, (congrArg (·.stream) e).trans t3, (congrArg (·.«name».1) e).trans t4⟩

/-- A batch meets all that draws need. -/
theorem drawable (hp : Sourced P) (ho : DrawOk P) : Drawable P := by
  refine ⟨hp.terms, hp.lengths, fun w hw => ?_, hp.bits, ho.units, fun G m => ?_,
    ho.copies, ho.apart, ho.order, ho.second⟩
  · obtain ⟨h1, h2, h3, -, h5⟩ := hp.nodes w hw
    simp only [PieceOk]
    split <;> rename_i e <;> first | trivial | simp only [e] at h5
    · exact ⟨⟨h2, h3, h5.1, h5.2.1⟩, h1, h5.2.2.2.2⟩
    · exact ⟨⟨h2, h3, h5.1, h5.2.1⟩, h5.2.2.2.2⟩
  · obtain ⟨-, h2, h3, h4⟩ := ho.regions G m
    exact ⟨h2, by rw [cap_eq] at *; omega, h4⟩

theorem draw_spec (W : Words64) [X : Ext] {aes} (A : Aes X aes) [Fact (Aligns X)] {P k s x} (u : Use) (rid : Array U8 64#usize) (hp : Sourced P)
    (ho : DrawOk P) (hk : Keyed k) (ht : k.terms = P.terms) (h : Stands P s x)
    (N : ∀ streams, Ready P k u (bytes rid.val) streams → ∃ Q, @WideCalls X Q aes P k u (bytes rid.val) streams) :
    draw.draw k P u rid s ⦃ s' => Stands P s' (drawn aes P k u (bytes rid.val) x) ⦄ := by
  unfold draw.draw
  refine spec_mono (draw_among_spec W A u _ _ _ rid (drawable hp ho) hk ht h (by simp) N (by simp)) fun _ q => drawnOn_congr q fun r c => ?_
  have lt := region_lt (drawable hp ho) c
  exact ⟨fun t => t.2.2.1, fun t => ⟨by simp, by simpa using lt, t, UScalar.eq_of_val_eq (ho.regions _ (region_mem lt)).1⟩⟩

end Refine.SeedEngine.Batch.Proof.Draw
