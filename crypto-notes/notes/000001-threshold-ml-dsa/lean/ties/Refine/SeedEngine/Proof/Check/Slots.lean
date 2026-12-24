import Refine.SeedEngine.Proof.Check
import Refine.SeedEngine.Statement.CheckSlots
/-! # The claims by slot -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngine.Batch.Check.Slots.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof Classical
open seed_engine.program hiding Ring Unit
open Refine.Mldsa (Gives read)
open Refine.SeedEngine.Batch.Check.Proof
variable {P : Plan} {f : Folds} {s : store.Store} {x : Mem} {a : Alone}

theorem of_slot_eq (k : Usize) (h : f.by_slot.val[k.val]? = some a) : spread.Folds.of_slot f k = ok (ofSlot f a) := by
  obtain ⟨hk, e⟩ := List.getElem?_eq_some_iff.1 h
  obtain ⟨y, ey, hy⟩ := spec_imp_exists (alloc.vec.Vec.index_usize_spec f.by_slot k hk)
  unfold spread.Folds.of_slot
  rw [alloc.vec.Vec.index_slice_index, ey, hy, e]
  simp only [bind_tc_ok, vecClone_eq core.clone.CloneUsize fun _ => rfl, vecClone_eq Place.Insts.CoreCloneClone fun _ => rfl, lift]
  rfl

section Field
variable {R T : Type} [CommRing R] {C : Checks R} {good : T → Prop} {el : T → R} {B : check.Big T}
theorem fits (rg : Rings C) (ok : SpreadOk P f) (ring : f.ring = C.whole) (p : Placed P f a) (o : OverField P f C a) :
    All.FitsAs C P (ofSlot f a) true where
  small i m := ⟨(p.lines i (List.mem_append_left _ m)).1, o.1 i m⟩
  whole i m := ⟨(p.lines i (List.mem_append_right _ m)).1, o.2.1 i m⟩
  lines i m := by
    obtain ⟨-, sl, pa⟩ := p.lines i m
    refine line_fits (n := 2 ^ 64) rg (o.2.2.1 i m) ((List.mem_append.1 m).imp (o.1 i) (o.2.1 i)) (fun s e => ?_) (by simp [pa]) fun e => ?_
    · have r := (o.2.2.1 i m).2.2
      rw [RowOk, show (line P i).slot = some s from e] at r
      have := r.1
      have := ok.plan.1.2.2.1; have := ok.plan.1.2.2.2.2.2.1; have := ok.plan.1.2.1
      omega
    · rw [e] at sl; cases sl
  size := p.size.1
  places := ⟨⟨p.size.2.1, p.size.2.2, by simp [ofSlot, cap]⟩, ⟨ok.counts.1, ring ▸ p.last.1, p.last.2.1, ring ▸ p.last.2.2⟩⟩
  one := nofun
  bare _ i m := ⟨(p.lines i m).2.2, fun e => by have := (p.lines i m).2.1; rw [e] at this; cases this⟩
theorem blocksOf (ok : SpreadOk P f) (o : OverField P f C a) (k : f.split = true → C.whole = .K ∧ groups C P (ofSlot f a) = groups checkK P (ofSlot f a)) :
    All.Blocks C P (held P f a) where
  bounds := ok.counts.2.1
  first _ := o.2.2.2
  split e := by
    have e : f.split = true ∧ 0 < groups checkK P (ofSlot f a) := by simpa [held] using e
    exact ⟨(k e.1).1, (k e.1).2 ▸ e.2, fun _ => (ok.counts.2.2 e.1).2⟩
theorem resplit {c σ} (h : Sides C P f good el 0 c σ) (b : Bool) : Sides C P { f with split := b } good el 0 c σ := by
  have w : Waits { f with split := b } 0 ↔ Waits f 0 := by simp [Waits]
  exact ⟨h.fine, h.lengths, by simp only [w]; exact h.grouped, by simpa using h.first, h.others, h.main⟩
theorem first_spec (W : Words64) (h : BigLaws C good el B) (ok : SpreadOk P f) (ring : f.ring = C.whole) (p : Placed P f a) (o : OverField P f C a)
    (hs : Stands P s x) (ht : RowsThere P (ofSlot f a) x) {st t i σ j} (g : Gives st t i) (e : first P f x C a t i = some (σ, j)) (without : U64) :
    check.Side.batch B P (ofSlot f a) s st without ⦃ c st' => Sides C P (held P f a) good el 0 c σ ∧ Gives st' t j ⦄ := by
  obtain ⟨⟨w, j'⟩, ew, e⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  have ft := fits h.rings ok ring p o
  refine spec_mono (batch_raw W h ⟨ok.plan.1, ok.plan.2⟩ ft rfl hs ht g ew without) fun _ k => ⟨resplit (sides_alone h ft hs ht ok.counts.1 rfl
    (fun i m => ?_) k.1) _, k.2⟩
  have := (p.lines i m).2.1
  unfold slotOf
  cases e : (line P i).slot <;> rw [e] at this
  · cases this
  · exact Option.some.inj this
/-- With no group nothing waits. -/
theorem fold_idle (c : check.Side T) (h : c.groups.entries.val = []) (kept : Slice T) (z : T) :
    check.Side.fold B c P s true kept z = check.Side.fold B c P s false kept z := by
  unfold check.Side.fold
  simp only [alloc.vec.Vec.is_empty, h, List.isEmpty_nil, bind_tc_ok, if_true, Bool.false_eq_true, if_false]
theorem after_spec (W : Words64) (h : LevelLaws C good el B) (ok : SpreadOk P f) (hb : All.Blocks C P (held P f a))
    (k : f.split = true → groups C P (ofSlot f a) = groups checkK P (ofSlot f a)) (hs : Stands P s x) {l c σ}
    (hc : Sides C P (held P f a) good el l c σ) (hl : l < f.blocks.val.length) (hg : GroupsThere P (held P f a) x l) {kept : Slice T} {y}
    (hk : Are good el kept.val y) (lk : kept.val.length = 2 * blocks f l - 2) {coin z} (hz : Is good el coin z) :
    check.Side.fold B c P s (f.split && l == 0) kept coin ⦃ r c' => if Meets C.nodes z then r = false ∧ c' = c else
      r = true ∧ Sides C P (held P f a) good el (l + 1) c' (after P f x C a l y z σ) ⦄ := by
  have main := fold_spec W h ⟨ok.plan.1, ok.plan.2⟩ hb hs hc hl hg _ rfl hk lk hz
  by_cases e : (f.split && l == 0) = ((held P f a).split && l == 0)
  · rw [e]; exact main
  · have ⟨sp, l0, g0⟩ : f.split = true ∧ l = 0 ∧ groups checkK P (ofSlot f a) = 0 := by
      by_contra c
      apply e
      by_cases u : f.split = true <;> by_cases v : l = 0 <;> simp_all [held, Nat.pos_iff_ne_zero]
    have e0 : c.groups.entries.val = [] := List.eq_nil_of_length_eq_zero (by
      rw [hc.grouped.2.1]; split
      · exact (k sp).trans g0
      · rfl)
    have e1 : ((held P f a).split && l == 0) = false := by simp [held, g0]
    rw [show (f.split && l == 0) = true by simp [sp, l0], fold_idle c e0]
    conv at main => enter [1]; rw [e1]
    exact main
end Field

/-! ## The ring over 2^n -/
open Refine.SeedEngine.Polys.Ring (RingFit seen_eq has_points has_values point_vec public_vec vec_L vec_of_lams)
theorem ringFit {N : Usize} (ok : SpreadOk P f) (ring : f.ring = .L N) (h1 : 1 ≤ N.val) (p : Placed P f a) (o : OverTwo P f N.val a) (b : Bool) :
    RingFit N.val P { ofSlot f a with split := b } where
  ring := ⟨⟨N, ring, rfl⟩, h1, ok.plan.1⟩
  lines i m := by
    obtain ⟨o1, o2, o3⟩ := o.2.2 i m
    exact ⟨(p.lines i (List.mem_append_left _ m)).1, o1, o2, .inl rfl, o3⟩
  size := by
    refine ⟨lt_of_le_of_lt ?_ p.size.1, by simp [ofSlot, cap]⟩
    rw [show order (ofSlot f a) = nats a.small.val by simp [order, ofSlot, o.1, nats]]
    exact List.sum_le_sum fun i _ => Nat.le_add_right ..
  blocks := ⟨fun l hl => by
    have : l < (nats f.blocks.val).length := by rwa [nats_length]
    have := ok.counts.2.1 (blocks f l) (by rw [blocks, getElem!_pos (nats f.blocks.val) l this]; exact List.getElem_mem _)
    exact ⟨by show 1 ≤ blocks f l; omega, this.2⟩, fun _ => o.2.1⟩
  last := ⟨ok.counts.1, nofun, p.last.2.1, by obtain ⟨u, e, -⟩ := p.last.2.2; rw [show (step P a.opens.val).public = some u from e]; rfl⟩
section Two
variable {g : Folds} {n : ℕ} (hf : RingFit n P g) (hs : Stands P s x)
include hf hs
theorem rows_there (last : ∀ a ∈ g.last, IsWire P a.1.val g.ring 1) (h : RowsThere P g x) : Wide.RowsThere P g s := by
  refine ⟨fun i hi => ?_, fun a ha => ?_⟩
  · have hi' : i ∈ order g := List.mem_append_left _ hi
    have lo := hf.lines i hi
    obtain ⟨t1, t2, t3⟩ := h.1 i hi'
    have ⟨_, ⟨k, ring, _⟩, _, _, fw, ww, sh, st⟩ := lo
    rw [ring] at fw ww sh st
    refine ⟨fun w hw => has_points hs (fw w hw) (t1 w (List.mem_append_left _ hw)), fun a ha => has_points hs (ww a ha) (t2 a ha),
      fun u hu => has_values hs (sh u hu) (t3 u hu), fun a ha => ?_, Polys.Ring.kept hs lo t1 (h.2.2.1 i hi')⟩
    obtain ⟨G, p, -, -, ca, cb⟩ := st a ha
    have es : (line P i).form.star = some a := ha
    exact ⟨has_points hs ca (t1 _ (by simp [reads, starWires, es])), has_points hs cb (t1 _ (by simp [reads, starWires, es]))⟩
  · obtain ⟨k, ring, -⟩ := hf.ring.1
    obtain ⟨hw, r, c⟩ := last a ha
    obtain ⟨d, e, v⟩ := point_vec hs hw
    rw [r, c, ring] at v
    obtain ⟨l, rfl, ll, -⟩ := vec_L (n := n) v (h.2.1 a ha)
    exact ⟨l, e, List.ne_nil_of_length_pos (by omega)⟩
theorem groups_there {l : ℕ} (hl : l < g.blocks.val.length) (h : GroupsThere P g x l) : Wide.GroupsThere P g s l := fun l0 w hw => by
  have t := h ⟨List.ne_nil_of_length_pos (by omega), .inl l0⟩ w hw
  obtain ⟨i, hi, p, hp, e⟩ := hw
  obtain ⟨-, ⟨k, ring, -⟩, -, -, fw, -⟩ := hf.lines i hi
  exact has_points hs (ring ▸ fw w (List.mem_append_left _ (List.mem_flatMap.2 ⟨p, hp, by simpa using e⟩))) t
theorem open_there (last : ∀ a ∈ g.last, ∃ u ∈ (step P a.2.val).public, IsShown P u.val g.ring 1) (h : OpenThere P g x) :
    Wide.OpenThere P g s := fun a ha u hu => by
  obtain ⟨u', e', hu', ru, cu, np⟩ := last a ha
  obtain rfl : u' = u := Option.mem_unique e' hu
  obtain ⟨k, ring, -⟩ := hf.ring.1
  obtain ⟨d, e, v⟩ := public_vec hs hu' np
  rw [ru, cu, ring] at v
  have t := h a ha
  rw [shownAt, show (step P a.2.val).public = some u' from hu] at t
  obtain ⟨l, rfl, ll, -⟩ := vec_L (n := n) v t
  exact ⟨l, e, List.ne_nil_of_length_pos (by omega)⟩
end Two

/-! ## One claim -/
theorem ring_cases (ok : SpreadOk P f) (m : a ∈ f.by_slot.val) : f.ring = .K ∧ OverField P f checkK a ∨ f.ring = .F ∧ OverField P f checkF a ∨
    ∃ N, f.ring = .L N ∧ 1 ≤ N.val ∧ N.val ≤ 41 ∧ OverTwo P f N.val a := by
  have := (ok.each a m).2
  split at this <;> rename_i e
  exacts [.inl ⟨e, this⟩, .inr (.inl ⟨e, this⟩), .inr (.inr ⟨_, e, this⟩), this.elim]
theorem no_split (ok : SpreadOk P f) (r : f.ring ≠ .K) : f.split = false := by
  cases e : f.split
  · rfl
  · exact absurd (ok.counts.2.2 e).1 r
theorem blocksK (ok : SpreadOk P f) (o : OverField P f checkK a) : All.Blocks checkK P (held P f a) := blocksOf ok o fun _ => ⟨rfl, rfl⟩
theorem blocksF (ok : SpreadOk P f) (r : f.ring = .F) (o : OverField P f checkF a) : All.Blocks checkF P (held P f a) :=
  blocksOf ok o fun e => by rw [no_split ok (by simp [r])] at e; cases e
theorem overK (ok : SpreadOk P f) (m : a ∈ f.by_slot.val) (r : f.ring = .K) : OverField P f checkK a := by simpa [r] using (ok.each a m).2
theorem overF (ok : SpreadOk P f) (m : a ∈ f.by_slot.val) (r : f.ring = .F) : OverField P f checkF a := by simpa [r] using (ok.each a m).2
theorem overL (ok : SpreadOk P f) (m : a ∈ f.by_slot.val) {N} (r : f.ring = .L N) : 1 ≤ N.val ∧ N.val ≤ 41 ∧ RingFit N.val P (held P f a) := by
  have : 1 ≤ N.val ∧ N.val ≤ 41 ∧ OverTwo P f N.val a := by simpa [r] using (ok.each a m).2
  exact ⟨this.1, this.2.1, ringFit ok r this.1 (ok.each a m).1 this.2.2 _⟩

theorem two_batch {W : Type} {I : lam.Word W} {w val} (W64 : Words64) (A : Polys.Plain I w val) (hw : w ≤ 64) {N : Usize} (hn : N.val ≤ w)
    (ok : SpreadOk P f) (m : a ∈ f.by_slot.val) (r : f.ring = .L N) (hs : Stands P s x) (ht : RowsThere P (ofSlot f a) x) {st t i} (g : Gives st t i)
    (without : U64) : check.ring.Side.batch I P (ofSlot f a) s st without ⦃ c st' => Wide.Carries N.val P (held P f a) val 0 c
      ⟨Wide.claimIn P (ofSlot f a) (seenOf P x N.val) (Wide.drawL N.val t (Wide.Side.weights P (ofSlot f a)) i) (slotAt P a), [nothing]⟩ ∧
      Gives st' t (i + 32 * N.val * Wide.Side.weights P (ofSlot f a)) ⦄ := by
  have p := (ok.each a m).1
  obtain ⟨h1, h41, o⟩ : 1 ≤ N.val ∧ N.val ≤ 41 ∧ OverTwo P f N.val a := by simpa [r] using (ok.each a m).2
  have fit : RingFit N.val P (ofSlot f a) := ringFit ok r h1 p o f.split
  refine spec_mono (Polys.Ring.batch_raw W64 (by omega) fit A hw hn r (rows_there fit hs (by rintro _ ⟨⟩; exact p.last.1) ht) without g)
    fun _ k => ⟨?_, k.2⟩
  have c := Polys.Ring.carries_alone fit rfl ok.counts.1 rfl (a := slotAt P a) (fun i hi => by
    have := (p.lines i (List.mem_append_left _ hi)).2.1
    unfold slotOf
    cases e : (line P i).slot <;> rw [e] at this
    · cases this
    · exact Option.some.inj this) k.1
  rw [seen_eq h1 hs] at c
  exact ⟨c.ring, c.lengths, c.entries, c.others, c.main⟩
theorem one_batch (W : Words64) (ok : SpreadOk P f) (m : a ∈ f.by_slot.val) (hs : Stands P s x) (ht : RowsThere P (ofSlot f a) x) {st t i σ j}
    (g : Gives st t i) (e : one P f x a t i = some (σ, j)) (without : U64) :
    check.One.batch P (ofSlot f a) s st without ⦃ o st' => Claims P (held P f a) 0 (asClaim o) σ ∧ Gives st' t j ⦄ := by
  have p := (ok.each a m).1
  unfold check.One.batch
  rcases ring_cases ok m with ⟨r, o⟩ | ⟨r, o⟩ | ⟨N, r, h1, h41, o⟩ <;> simp only [one, r, show (ofSlot f a).ring = f.ring from rfl, Option.map_eq_some_iff] at e ⊢
  · obtain ⟨⟨σ, j⟩, e, ⟨⟩⟩ := e
    refine spec_bind (first_spec W (lawsK W) ok r p o hs ht g e without) ?_
    rintro ⟨c, st'⟩ hc
    exact (spec_ok _).2 ⟨⟨r, hc.1⟩, hc.2⟩
  · obtain ⟨⟨σ, j⟩, e, ⟨⟩⟩ := e
    refine spec_bind (first_spec W (lawsF W) ok r p o hs ht g e without) ?_
    rintro ⟨c, st'⟩ hc
    exact (spec_ok _).2 ⟨⟨r, hc.1⟩, hc.2⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj e)
    split
    · next k =>
      have k : N.val ≤ 32 := by scalar_tac
      refine spec_bind (two_batch W Polys.plain32 (by norm_num) k ok m r hs ht g without) ?_
      rintro ⟨c, st'⟩ hc
      exact (spec_ok _).2 ⟨⟨⟨N, r, rfl, k⟩, hc.1⟩, hc.2⟩
    · next k =>
      have k : 32 < N.val := by scalar_tac
      refine spec_bind (two_batch W Polys.plain64 le_rfl (by omega) ok m r hs ht g without) ?_
      rintro ⟨c, st'⟩ hc
      exact (spec_ok _).2 ⟨⟨⟨N, r, rfl, k⟩, hc.1⟩, hc.2⟩
theorem one_values (W : Words64) (ok : SpreadOk P f) (m : a ∈ f.by_slot.val) (hs : Stands P s x) {l o σ} (hl : l < f.blocks.val.length)
    (hc : Claims P (held P f a) l (asClaim o) σ) (hg : GroupsThere P (held P f a) x l) (b : Usize) (eb : b.val = blocks f l) :
    check.One.values o P s b ⦃ d => IsVec (deg P) 1 f.ring (2 * blocks f l - 2) d (values P f x l σ) ⦄ := by
  unfold check.One.values
  match o, σ, hc with
  | .K c, .k σ, ⟨r, hc⟩ =>
    refine spec_bind (values_of W (lawsK W).toLevelLaws ⟨ok.plan.1, ok.plan.2⟩ (blocksK ok (overK ok m r)) hs hc hl hg b eb) fun v hv => ?_
    refine spec_mono ((lawsK W).whole.wrap (deg P) 1 v hv.1) fun d hd => ?_
    rwa [hv.length, values_length, hv.2, eb, show checkK.whole = f.ring from r.symm] at hd
  | .F c, .f σ, ⟨r, hc⟩ =>
    refine spec_bind (values_of W (lawsF W).toLevelLaws ⟨ok.plan.1, ok.plan.2⟩ (blocksF ok r (overF ok m r)) hs hc hl hg b eb) fun v hv => ?_
    refine spec_mono ((lawsF W).whole.wrap (deg P) 1 v hv.1) fun d hd => ?_
    rwa [hv.length, values_length, hv.2, eb, show checkF.whole = f.ring from r.symm] at hd
  | .Narrow c, .two ⟨n, σ⟩, ⟨⟨N, r, en, k⟩, hc⟩ =>
    obtain rfl : N.val = n := en
    obtain ⟨h1, h41, fit⟩ := overL ok m r
    refine spec_mono (Polys.Ring.values_spec W Polys.plain32 (by norm_num) h1 k (by omega) fit hc hl (groups_there fit hs hl hg) b eb) fun d hd => ?_
    rw [show f.ring = .L N from r, values, ← seen_eq h1 hs, ← eb]
    exact vec_of_lams h1 h41 hd (by simp [Wide.Side.values, Parts.values])
  | .Wide c, .two ⟨n, σ⟩, ⟨⟨N, r, en, k⟩, hc⟩ =>
    obtain rfl : N.val = n := en
    obtain ⟨h1, h41, fit⟩ := overL ok m r
    refine spec_mono (Polys.Ring.values_spec W Polys.plain64 le_rfl h1 (by omega) (by omega) fit hc hl (groups_there fit hs hl hg) b eb) fun d hd => ?_
    rw [show f.ring = .L N from r, values, ← seen_eq h1 hs, ← eb]
    exact vec_of_lams h1 h41 hd (by simp [Wide.Side.values, Parts.values])
theorem one_left (W : Words64) (ok : SpreadOk P f) (m : a ∈ f.by_slot.val) (hs : Stands P s x) {o σ}
    (hc : Claims P (held P f a) f.blocks.val.length (asClaim o) σ) : check.One.left o ⦃ d => IsVec (deg P) 1 f.ring 1 d (left P x σ) ⦄ := by
  have h0 := ok.counts.1
  unfold check.One.left
  match o, σ, hc with
  | .K c, .k σ, ⟨q, hc⟩ =>
    obtain ⟨x0, eX, -⟩ := last_entry (blocksK ok (overK ok m q)) hc h0 x.points
    refine spec_bind (vec_at (are_self (el := elK) hc.goods.2.1) 0#usize (by simpa using x0)) fun a ha => ?_
    simp only [lift, bind_tc_ok]
    refine spec_mono ((lawsK W).whole.wrap (deg P) 1 _ (by simp)) fun d hd => ?_
    rw [left, Side.left, eX, show f.ring = .K from q]
    simpa [checkK, alloc.slice.Slice.into_vec, ha.2] using hd
  | .F c, .f σ, ⟨q, hc⟩ =>
    obtain ⟨x0, eX, -⟩ := last_entry (blocksF ok q (overF ok m q)) hc h0 x.points
    refine spec_bind (vec_at (are_self (el := elF) hc.goods.2.1) 0#usize (by simpa using x0)) fun a ha => ?_
    simp only [lift, bind_tc_ok]
    refine spec_mono ((lawsF W).whole.wrap (deg P) 1 _ (by simpa [alloc.slice.Slice.into_vec] using ha.1)) fun d hd => ?_
    rw [left, Side.left, eX, show f.ring = .F from q]
    simpa [checkF, alloc.slice.Slice.into_vec, ha.2] using hd
  | .Narrow c, .two ⟨n, σ⟩, ⟨⟨N, r, en, k⟩, hc⟩ =>
    obtain rfl : N.val = n := en
    obtain ⟨h1, h41, -⟩ := overL ok m r
    refine spec_mono (Polys.Ring.left_spec (n := N.val) Polys.plain32 (by omega) hc h0 (seenOf P x N.val)) fun d hd => ?_
    rw [show f.ring = .L N from r, left]
    exact vec_of_lams h1 h41 hd rfl
  | .Wide c, .two ⟨n, σ⟩, ⟨⟨N, r, en, k⟩, hc⟩ =>
    obtain rfl : N.val = n := en
    obtain ⟨h1, h41, -⟩ := overL ok m r
    refine spec_mono (Polys.Ring.left_spec (n := N.val) Polys.plain64 (by omega) hc h0 (seenOf P x N.val)) fun d hd => ?_
    rw [show f.ring = .L N from r, left]
    exact vec_of_lams h1 h41 hd rfl
theorem one_tested (W : Words64) (ok : SpreadOk P f) (m : a ∈ f.by_slot.val) (hs : Stands P s x) {o σ}
    (hc : Claims P (held P f a) f.blocks.val.length (asClaim o) σ) (ho : OpenThere P (ofSlot f a) x) :
    check.One.tested o P (ofSlot f a) s ⦃ d => IsVec (deg P) 1 f.ring 2 d (Check.tested P (ofSlot f a) x σ) ∧ (Check.tested P (ofSlot f a) x σ).There ⦄ := by
  have p := (ok.each a m).1
  have pl : ∀ {R} [CommRing R] (C : Checks R), f.ring = C.whole → All.Places C P (held P f a) := fun C r =>
    ⟨⟨p.size.2.1, p.size.2.2, by simp [held, ofSlot, cap]⟩, ⟨ok.counts.1, r ▸ p.last.1, p.last.2.1, r ▸ p.last.2.2⟩⟩
  unfold check.One.tested
  match o, σ, hc with
  | .K c, .k σ, ⟨q, hc⟩ =>
    refine spec_bind (tested_spec W (lawsK W).toLevelLaws (blocksK ok (overK ok m q)) (pl checkK q) hs hc ho) fun v ⟨y, hy, ly, ey⟩ => ?_
    refine spec_mono ((lawsK W).whole.wrap (deg P) 1 v hy.1) fun d hd => ⟨?_, nofun⟩
    rwa [hy.length, ly, hy.2, ← ey, show checkK.whole = f.ring from q.symm] at hd
  | .F c, .f σ, ⟨q, hc⟩ =>
    refine spec_bind (tested_spec W (lawsF W).toLevelLaws (blocksF ok q (overF ok m q)) (pl checkF q) hs hc ho) fun v ⟨y, hy, ly, ey⟩ => ?_
    refine spec_mono ((lawsF W).whole.wrap (deg P) 1 v hy.1) fun d hd => ⟨?_, nofun⟩
    rwa [hy.length, ly, hy.2, ← ey, show checkF.whole = f.ring from q.symm] at hd
  | .Narrow c, .two ⟨n, σ⟩, ⟨⟨N, r, en, k⟩, hc⟩ =>
    obtain rfl : N.val = n := en
    obtain ⟨h1, h41, fit⟩ := overL ok m r
    refine spec_mono (Polys.Ring.tested_spec W Polys.plain32 k (by omega) fit hc (open_there fit hs (by rintro _ ⟨⟩; exact p.last.2.2) ho))
      fun d hd => ⟨?_, nofun⟩
    rw [show f.ring = .L N from r, Check.tested, ← seen_eq h1 hs]
    exact vec_of_lams h1 h41 hd rfl
  | .Wide c, .two ⟨n, σ⟩, ⟨⟨N, r, en, k⟩, hc⟩ =>
    obtain rfl : N.val = n := en
    obtain ⟨h1, h41, fit⟩ := overL ok m r
    refine spec_mono (Polys.Ring.tested_spec W Polys.plain64 (by omega) (by omega) fit hc (open_there fit hs (by rintro _ ⟨⟩; exact p.last.2.2) ho))
      fun d hd => ⟨?_, nofun⟩
    rw [show f.ring = .L N from r, Check.tested, ← seen_eq h1 hs]
    exact vec_of_lams h1 h41 hd rfl

end Refine.SeedEngine.Batch.Check.Slots.Proof
