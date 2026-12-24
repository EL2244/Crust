import Refine.SeedEngine.Proof.Program.Spread.Check
import Refine.SeedEngine.Proof.Program.Closed
import Refine.SeedEngine.Statement.Spreads
/-! # The rules on the plans that finish gives -/
noncomputable section
namespace Refine.SeedEngine.Batch.Spread
open Aeneas Aeneas.Std Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
open Build hiding Built May finish outside check checked closed levelsOf Splits
open Check.Slots (ofSlot SpreadOk)
variable {c d e : Program} {n m : ℕ} {small whole : Ring} {pack : ℕ}

theorem Parted.regular {P P' : Plan} (k : Parted P P') (h : Regular P) : Regular P' := by
  obtain ⟨V, rfl⟩ : ∃ V, P' = { P with steps := V } := ⟨_, k.rest⟩
  have len : V.val.length = P.steps.val.length := k.length
  refine ⟨⟨h.terms, h.parties, ⟨h.lengths.1, len ▸ h.lengths.2.1, h.lengths.2.2.1, h.lengths.2.2.2.1, h.lengths.2.2.2.2.1,
    h.lengths.2.2.2.2.2.1, (congrArg List.sum ?_).trans_lt h.lengths.2.2.2.2.2.2⟩, h.nodes, fun p hp => ?_, h.publics, fun r a b => ?_⟩,
    h.batch, h.rings, h.kind⟩
  · refine List.ext_getElem (by simp [len]) fun p a b => ?_
    have hp : p < P.steps.val.length := by simpa using b
    have := congrArg (·.count.val) (k.bare hp)
    simpa only [step, getElem!_pos V.val p (len ▸ hp), getElem!_pos P.steps.val p hp, List.getElem_map] using this
  · have := h.steps p (len ▸ hp)
    unfold StepOk at this ⊢
    rw [k.bare (len ▸ hp)]
    exact this
  · refine (h.rounds r a b).trans ?_
    rw [show ({ P with steps := V } : Plan).steps.val.length = _ from len]
    exact List.filter_congr fun p hp => by rw [k.bare (List.mem_range.1 hp)]
def strip (s : Step) : Step := { s with unseen := 0#u32, part := 0#usize }
theorem strip_mem {l l' : List Step} (e : l'.map strip = l.map strip) {s : Step} (hs : s ∈ l') : ∃ u v, { s with unseen := u, part := v } ∈ l := by
  obtain ⟨t, m, q⟩ := List.mem_map.1 (e ▸ List.mem_map_of_mem (f := strip) hs)
  refine ⟨t.unseen, t.part, ?_⟩
  cases s; cases t
  simp only [strip, Step.mk.injEq, and_true] at q
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := q
  exact m
section
variable {P P' : Plan} (k : Parted P P')
include k
theorem Parted.strip : P'.steps.val.map strip = P.steps.val.map strip := List.ext_getElem (by simp [k.length]) fun p a b => by
  have hp : p < P.steps.val.length := by simpa using b
  rw [List.getElem_map, List.getElem_map, ← getElem!_pos P'.steps.val p (k.length ▸ hp), ← getElem!_pos P.steps.val p hp]
  exact (congrArg Spread.strip (k.bare hp) :)
theorem Parted.flat {α : Type} (g : Step → List α) (hg : ∀ s, g (Spread.strip s) = g s) : P'.steps.val.flatMap g = P.steps.val.flatMap g := by
  have e (l : List Step) : l.flatMap g = (l.map Spread.strip).flatMap g := by rw [List.flatMap_map]; simp only [hg]
  rw [e, k.strip, ← e]
theorem Parted.standsBy {w r} (h : StandsBy P w r) : StandsBy P' w r := by
  have t := fun s => strip_mem k.strip (s := s)
  obtain ⟨V, rfl⟩ : ∃ V, P' = { P with steps := V } := ⟨_, k.rest⟩
  exact ⟨h.1, h.2.1, fun s hs => let ⟨_, _, m⟩ := t s hs; (h.2.2.1 _ m :), h.2.2.2⟩
theorem Parted.readers (h : ReadersOk P) : ReadersOk P' := by
  have e := k.flat (fun s => (s.mask.toList ++ s.also.val.map (·.1)).map (·.val, Usize.max)) fun _ => rfl
  obtain ⟨V, rfl⟩ : ∃ V, P' = { P with steps := V } := ⟨_, k.rest⟩
  refine ⟨fun x hx => h.1 x ?_, h.2⟩
  unfold Batch.readers at hx ⊢
  rw [← e]; exact hx
theorem Parted.flowOk (h : FlowOk P) (hl : P.link = none) : FlowOk P' := by
  have sb := fun w r => k.standsBy (w := w) (r := r)
  have t := fun s => strip_mem k.strip (s := s)
  have f := fun s => strip_mem k.strip.symm (s := s)
  have fm := k.flat (fun s => s.mask.toList ++ s.also.val.map (·.1)) fun _ => rfl
  have b := fun p hp => k.bare (p := p) hp
  have len := k.length
  obtain ⟨V, rfl⟩ : ∃ V, P' = { P with steps := V } := ⟨_, k.rest⟩
  refine ⟨h.weighed, h.drawn, fun w hw e => ?_, fun p hp a ha => ?_, ⟨fm ▸ h.also.1, fun s hs => let ⟨_, _, m⟩ := t s hs; (h.also.2 _ m :)⟩,
    fun s hs => let ⟨_, _, m⟩ := t s hs; (h.forms _ m :), fun L hL => ⟨fun w hw => sb _ _ ((h.lines L hL).1 w hw), fun u hu => ?_⟩,
    fun g hg => ⟨fun a ha => sb _ _ ((h.folds g hg).1 a ha), (h.folds g hg).2⟩, fun l hl' => nomatch hl.symm.trans hl'⟩
  · obtain ⟨s, hs, y⟩ := h.shown w hw e
    obtain ⟨_, _, m⟩ := f s hs
    exact ⟨_, m, y⟩
  · rw [b p (len ▸ hp)] at ha ⊢
    refine ⟨(h.masks p (len ▸ hp) a ha).1, fun q hq y => (h.masks p (len ▸ hp) a ha).2 q (len ▸ hq) ?_⟩
    rw [b q (len ▸ hq)] at y; exact y
  · obtain ⟨s, hs, y⟩ := (h.lines L hL).2 u hu
    obtain ⟨_, _, m⟩ := f s hs
    exact ⟨_, m, y⟩
end
theorem asOne_of (h : Sound e m) (g : Core e) (r : Rest e) (nt : e.plan.ties.val = []) {b : Usize}
    (hi : ∀ L ∈ e.plan.lines.val, ¬ Build.Inner L.ring ∧ ∀ j, L.ring = .Z j → j.val ≤ b.val) {f : Folds}
    (hb : ∀ j, f.ring = .L j → j = b) (z : f.by_slot.val = [] ∧ f.alone = false) (F : Folded e f)
    (o : f.blocks.val ≠ [] → f.further.val = [] ∧ ∀ i ∈ Check.order f, slotAt e.plan i = 0) : AsOne e.plan f := by
  obtain ⟨small, pack, lv, pr, x⟩ := F.ok
  have s16 := h.slots_le
  have s1 := h.slots_some
  have lg : (Build.vec (List.replicate (e.plan.terms.slots.val - 1) 0#usize)).val.length + 1 = e.plan.terms.slots.val := by
    rw [vec_val (by simp; omega)]; simp; omega
  generalize Build.vec (List.replicate (e.plan.terms.slots.val - 1) 0#usize) = G at lg
  have hi' := fun L hL => (hi L hL).1
  have lt (i) (m : i ∈ Check.order f) : i < e.plan.lines.val.length := by
    rw [Check.order, x.lines.1, x.lines.2] at m
    exact (List.mem_append.1 m).elim (fun y => (mem_linesIn'.1 y).1) fun y => (mem_linesIn'.1 y).1
  have field {R : Type} [CommRing R] (C : Check.Checks R) (hw : C.small = .Bit ∧ C.whole = .K ∨ C.small = .Residue ∧ C.whole = .F)
      (q : small = C.small ∧ f.ring = C.whole ∧ pack = C.pack) : Check.FoldsOn e.plan f C := by
    obtain ⟨rfl, q2, rfl⟩ := q
    unfold Check.FoldsOn
    split <;> rename_i a
    · exact (Laid.foldsOk h (fun _ _ => .inr (.inl a)) r hi' (hw.imp_right .inl) pr.check.2 q2 x)
    · refine ⟨⟨G, (Laid.foldsOk (f := { f with further := G }) h (fun _ _ => .inr (.inr lg)) r hi' (hw.imp_right .inl) pr.check.2 q2
        ⟨x.lines, x.blocks, x.places, x.last, by show G.val.length < _; omega, fun y => ?_, fun _ _ _ _ => lg, x.further.2.2.2⟩)⟩,
        (o a).1, fun i m => ⟨fun s hs => ?_, ?_⟩⟩
      · rcases hw with u | u <;> rcases y with y | y <;> cases (q2.trans u.2).symm.trans y
      · have := (o a).2 i m
        rwa [slotAt, show (line e.plan i).slot = some s from hs] at this
      · show ∀ a ∈ (line e.plan i).parts.val, _
        rw [(h.lines _ (line_mem (lt i m))).2.2.1]; nofun
  refine ⟨⟨z.1, z.2, ?_⟩, ⟨?_, F.blinds.2⟩, fun j q => ?_⟩
  · rcases pr with y | y | ⟨j, y1, y2, y3, y4⟩ | y | y
    · rw [y.2.1]; exact field Check.checkK (.inl ⟨rfl, rfl⟩) y
    · rw [y.2.1]; exact field Check.checkF (.inr ⟨rfl, rfl⟩) y
    · obtain rfl := hb j y2
      subst y1 y3
      obtain ⟨x1, x2, x3, x4, x5⟩ := x
      have ew : (Check.Wide.checkL j.val).whole = .L j := congrArg Ring.L (word_of_val j)
      have some := x5.2.2.2 (by rw [y2]; nofun)
      rw [y2] at x1 x2
      rw [if_pos ⟨j, rfl⟩] at x2
      obtain ⟨k1, k2, -, k4, k5⟩ := wideOk_of h g r hi' (fun L hL => (hi L hL).2) { f with further := G } x1.1 x1.2 x2.1 lg
      replace k1 : f.whole.val = [] := k1
      have lb : f.blocks.val.length = (nats f.blocks.val).length := (nats_length _).symm
      have yes : f.blocks.val ≠ [] → f.small.val ≠ [] ∧ Check.blocks f 0 = 8 := fun a => by
        dsimp only at k5
        split at k5
        · rename_i y
          obtain ⟨l, q, -⟩ := k5
          exact ⟨fun o => by simp [Check.Wide.groups, o, nats] at y, by rw [Check.blocks, q]; rfl⟩
        · exact absurd k5 a
      rw [y2, ← ew] at x3
      rw [y2]
      refine ⟨⟨⟨⟨j, y2, rfl⟩, y4.1, h.terms⟩, fun i m => ?_, ⟨k4, by have := x5.1; rw [Proof.cap_eq]; omega⟩, ⟨fun l a => ?_, fun a _ => (yes a).2⟩, ?_⟩,
        some.elim (fun a o => a (by simp [Check.order, o, k1, nats])) fun a => (yes a).1,
        ⟨x3.1, x3.2.1, fun l a => (x3.2.2 l a).handed⟩, fun a ha => ?_⟩
      · obtain ⟨w1, w2, w3, w4, w5⟩ := k2 i m
        refine ⟨w1, w2, w3, ?_, w5⟩
        by_cases a : f.blocks.val = []
        · have := x5.2.2.1 (.inr (.inl a)) some (by rw [y2]; nofun) (by rw [y2]; nofun)
          exact w4.trans (by show G.val.length ≤ _; omega)
        · have := (o a).2 i (List.mem_append_left _ m)
          show (line e.plan i).slot.elim 0 _ ≤ _
          unfold slotAt at this
          cases s : (line e.plan i).slot <;> simp_all
      · have mm : Check.blocks f l ∈ nats f.blocks.val := get_mem (lb ▸ a)
        have := blocksIn_mem (x2.1 ▸ mm)
        omega
      · split <;> rename_i hs <;> rw [hs] at x4
        · exact x4
        · obtain ⟨a1, -, a3, _, a4, -⟩ := x4
          exact ⟨a1, (o a1).1, a4.1, a3⟩
      · rw [Option.mem_def.1 ha] at x4
        obtain ⟨-, a2, -, _, a4, a5⟩ := x4
        rw [y2, ← ew] at a4
        exact ⟨a2, a4.handed.1, a4.handed.2 ▸ a5⟩
    · obtain ⟨rfl, y, rfl⟩ := y
      rw [y]
      exact ⟨(Laid.foldsOk (C := Check.checkSix) h (fun a => absurd rfl a) r hi' (.inr (.inr (.inl ⟨rfl, rfl⟩))) (by decide) y x),
        x.further.2.1 (.inl y)⟩
    · obtain ⟨rfl, y, rfl⟩ := y
      have none : linesIn e.plan .Large6 = [] := List.eq_nil_iff_forall_not_mem.2 fun i m =>
        let y := (mem_linesIn (by simp [Binary])).1 m; hi' _ (line_mem y.1) (.inr (.inr y.2))
      rw [y]
      exact ⟨(Laid.foldsOk (C := Check.checkLarge) h (fun _ a => absurd rfl a) r hi' (.inr (.inr (.inr ⟨rfl, rfl⟩))) (by decide) y x),
        x.further.2.1 (.inr y), by simpa [nats, y, none] using x.lines.2⟩
  · rw [F.blinds.1, if_neg (show ¬ (f.ring = .F ∧ e.plan.ties.val ≠ []) by simp [nt]), if_neg (show ¬ ∃ t, GapIn _ f.ring t from
      fun ⟨t, a, _⟩ => by rw [show _ = [] from nt] at a; cases a)]
  · have none : linesIn e.plan f.ring = [] := List.eq_nil_iff_forall_not_mem.2 fun i m =>
      let y := (mem_linesIn (by simp [Binary, q])).1 m; hi' _ (line_mem y.1) (.inl ⟨j, y.2.trans q⟩)
    refine ⟨by simpa [nats, none] using x.lines.2, ?_⟩
    by_cases a : f.blocks.val = []
    · exact .inr (x.further.2.2.1 (.inr (.inl a)) (x.further.2.2.2 (by rw [q]; nofun)) (by rw [q]; nofun) (by rw [q]; nofun))
    · exact .inl (o a).1
theorem AsOne.settle {f} (x : AsOne e.plan f) : AsOne (settle e).plan f := by
  have on {R : Type} [CommRing R] {C : Check.Checks R} (y : Check.FoldsOn e.plan f C) : Check.FoldsOn (Build.settle e).plan f C := by
    unfold Check.FoldsOn at *
    split <;> rename_i a
    · rw [if_pos a] at y; exact foldsOk_settle y
    · rw [if_neg a] at y; exact ⟨y.1.imp fun _ => foldsOk_settle, y.2⟩
  refine ⟨⟨x.1.1, x.1.2.1, ?_⟩, x.2⟩
  have y := x.1.2.2
  generalize f.ring = ring at y ⊢
  cases ring <;> first | exact on y | exact ⟨foldsOk_settle y.1, y.2⟩ |
    exact ⟨⟨y.ring.ring, y.ring.lines, y.ring.size, y.ring.blocks, y.ring.last⟩, y.small, y.levels, y.last⟩
theorem Parted.asOne {P P' : Plan} (k : Parted P P') {f} (x : AsOne P f) : AsOne P' f := by
  have hd {R : Type} {C : Check.Checks R} {q kind n U} (y : Check.Handed C P q kind n U) :
      Check.Handed C P' q kind n U ∧ (step P' q).round = (step P q).round := by
    unfold Check.Handed
    rw [k.bare y.1]; exact ⟨⟨k.length ▸ y.1, y.2⟩, rfl⟩
  have pb {q} (y : q < P.steps.val.length) : q < P'.steps.val.length ∧ (step P' q).public = (step P q).public := ⟨k.length ▸ y, by rw [k.bare y]⟩
  obtain ⟨V, rfl⟩ : ∃ V, P' = { P with steps := V } := ⟨_, k.rest⟩
  have up {R : Type} [CommRing R] {C : Check.Checks R} {f} (y : Check.FoldsOk C P f) : Check.FoldsOk C { P with steps := V } f := by
    refine ⟨y.small, y.whole, y.all, y.lines, y.size, y.counts, ⟨y.levels.1, y.levels.2.1, fun l hl => let z := y.levels.2.2 l hl
      ⟨(hd z.1).1, (congrArg (·.val) (hd z.1).2).trans z.2⟩⟩, ?_, y.further⟩
    have := y.last
    split <;> rename_i a <;> rw [a] at this
    exacts [this, ⟨this.1, this.2.1, (hd this.2.2.1).1, this.2.2.2.trans_eq (congrArg (·.val) (hd this.2.2.1).2).symm⟩]
  have on {R : Type} [CommRing R] {C : Check.Checks R} (y : Check.FoldsOn P f C) : Check.FoldsOn { P with steps := V } f C := by
    unfold Check.FoldsOn at *
    split <;> rename_i a
    · rw [if_pos a] at y; exact up y
    · rw [if_neg a] at y; exact ⟨y.1.imp fun _ => up, y.2⟩
  have wide {n} (y : Check.WideOn P f n) : Check.WideOn { P with steps := V } f n := by
    refine ⟨⟨y.ring.ring, y.ring.lines, y.ring.size, y.ring.blocks, ?_⟩, y.small, ⟨y.levels.1, y.levels.2.1, fun l hl => let z := y.levels.2.2 l hl
      ⟨(hd z.1).1, (congrArg (·.val) (hd z.1).2).trans z.2⟩⟩, fun a ha => let z := y.last a ha
      ⟨z.1, (hd z.2.1).1, z.2.2.trans_eq (congrArg (·.val) (hd z.2.1).2).symm⟩⟩
    have := y.ring.last
    split <;> rename_i a <;> rw [a] at this
    exacts [this, ⟨this.1, this.2.1, (pb this.2.2.1).1, (congrArg Option.isSome (pb this.2.2.1).2).trans this.2.2.2⟩]
  refine ⟨⟨x.1.1, x.1.2.1, ?_⟩, x.2⟩
  have y := x.1.2.2
  generalize f.ring = ring at y ⊢
  cases ring <;> first | exact on y | exact ⟨up y.1, y.2⟩ | exact wide y
theorem claimed_head {P : Plan} (hv : Valid P.terms) (a b : Ring) : (claimed P a b).head? = some 0 := by
  obtain ⟨k, e⟩ : ∃ k, P.terms.slots.val = k + 1 := ⟨P.terms.slots.val - 1, by unfold Valid at hv; omega⟩
  unfold claimed
  rw [e, List.range_succ_eq_map, List.filter_cons_of_pos (by simp)]; rfl
theorem first_eight {P : Plan} (one : 1 < P.terms.slots.val) {s l : ℕ} (hs : s < P.terms.slots.val) (ne : blocks P small whole pack l ≠ [])
    (h : 0 < groupsOf P (inSlot P (List.range P.lines.val.length) s) small pack) : (blocks P small whole pack l)[0]! = 8 := by
  have : 0 < (counts P small whole pack).1 := by
    rw [show counts P small whole pack = (_, _) from if_pos one]
    exact h.trans_le (le_most (List.mem_map.2 ⟨s, List.mem_range.2 hs, rfl⟩))
  have y := blocks_ne.1 ne
  unfold blocks
  dsimp only
  rw [if_pos y, if_neg (show ¬ ((counts P small whole pack).1 = 0 ∧ (counts P small whole pack).2 < 8) by omega)]
  split <;> rfl

theorem bySlot_of (h : Sound e m) (g : Core e) (r : Rest e) (k : Code.Rows.Kept d e) {b : Usize}
    (hi : ∀ L ∈ e.plan.lines.val, L.slot.isSome ∧ ¬ Build.Inner L.ring ∧ ∀ j, L.ring = .Z j → j.val ≤ b.val) {P : Plan}
    (p : Parted (settle e).plan P) (R : Regular P) {f : Folds} (hb : ∀ j, f.ring = .L j → j = b) (A : Apiece d.plan e f) :
    SpreadOk P f ∧ Slots.SlotsOk P f ∧ (f.by_slot.val.map (Check.Slots.slotAt P)).Pairwise (· < ·) ∧
      (f.by_slot.val.map (Check.Slots.slotAt P)).head? = some 0 ∧ (∀ i ∈ Check.order f, ∃ a ∈ f.by_slot.val, i ∈ Check.order (ofSlot f a)) ∧
      (∀ l < f.blocks.val.length, let p := (nats f.levels.val)[l]!; (step P p).kind = .Kept ∧ (step P p).round.val = P.weighed.val + 1 + l) ∧
      ∀ a ∈ f.by_slot.val, (step P a.opens.val).kind = .Open ∧ StandsBy P a.mask.val 0 ∧ DrawnFrom P a.blinds.val .Blind ∧
        DrawnFrom P a.common.val .Blind := by
  obtain ⟨⟨small, pack, lv, pr, a1, a2, a3, a4, ⟨i0, m0, n0⟩, a6, a7⟩, ⟨kd, ne, t1, t2⟩, pl, ea, -, -, fw⟩ := A
  have sb (a) (ha : a ∈ f.by_slot.val) := p.standsBy (settle_stays h g (fw a ha).1)
  have hz := hi
  have hs := h.small
  have ll := h.lines_le
  have s16 := h.slots_le
  have el : line d.plan = line e.plan := (line_same k.lines).symm
  have e1 (u) : linesIn d.plan u = linesIn e.plan u := (linesIn_same k.lines u).symm
  have e2 : slotAt d.plan = slotAt e.plan := by funext i; unfold slotAt; rw [el]
  have e3 : inSlot d.plan = inSlot e.plan := by funext l s; unfold inSlot; rw [e2]
  have lt (i) (hi : i ∈ linesIn d.plan small ++ linesIn d.plan f.ring) : i < e.plan.lines.val.length := by
    rw [e1, e1] at hi; exact (List.mem_append.1 hi).elim (fun y => (mem_linesIn'.1 y).1) fun y => (mem_linesIn'.1 y).1
  have one : 1 < d.plan.terms.slots.val := by have := slotAt_lt h (lt _ m0); rw [← e2, k.terms] at this; omega
  have st {q} (hq : q < e.plan.steps.val.length) : q < P.steps.val.length ∧ ∃ u v, step P q = { step e.plan q with unseen := u, part := v } :=
    ⟨p.length ▸ hq, _, _, p.bare hq⟩
  have sa (a) (ha : a ∈ f.by_slot.val) : Check.Slots.slotAt P a = (step e.plan a.opens.val).slot.val := by
    obtain ⟨_, y, _⟩ := (ea a ha).2.1
    obtain ⟨-, u, v, z⟩ := st y.1
    rw [Check.Slots.slotAt, z]
  have sm : f.by_slot.val.map (Check.Slots.slotAt P) = claimed d.plan small f.ring := (List.map_congr_left sa).trans a6
  have cl : f.by_slot.val.length ≤ 16 := by
    have := Code.Rows.claimed_le d.plan small f.ring
    rw [← a6, List.length_map, ← k.terms] at this; omega
  have c0 : f.by_slot.val ≠ [] := fun o => by
    have := Code.Rows.claimed_ne (k.terms ▸ h.terms : Valid d.plan.terms) small f.ring
    rw [← a6, o] at this; cases this
  have cs (a) (ha : a ∈ f.by_slot.val) : (step e.plan a.opens.val).slot.val < d.plan.terms.slots.val :=
    Code.Rows.claimed_lt (a6 ▸ List.mem_map_of_mem ha)
  have eo : Check.order f = linesIn d.plan small ++ linesIn d.plan f.ring := by rw [Check.order, a1, a2]
  have so (a) (ha : a ∈ f.by_slot.val) : Check.order (ofSlot f a) = inSlot d.plan (Check.order f) (step e.plan a.opens.val).slot.val := by
    rw [eo, Check.order]; show nats a.small.val ++ nats a.whole.val = _
    rw [(a7 a ha).1, (a7 a ha).2]; exact (List.filter_append ..).symm
  have mb : ∀ x ∈ nats f.blocks.val, 2 ≤ x ∧ x ≤ 8 := a3 ▸ Code.spread_mem _ _ _ _ _
  have nb : blocks d.plan small f.ring pack lv ≠ [] := fun o => ne (by simpa [nats, o] using a3)
  have nd (i) (hi : i < e.plan.lines.val.length) := (h.lines _ (line_mem hi)).2
  have eight (a) (ha : a ∈ f.by_slot.val) (x : 0 < ((nats a.small.val).map fun i =>
      upto (line e.plan i).count.val pack * (line e.plan i).form.products.val.length).sum) (nl : small ≠ .Large) : Check.blocks f 0 = 8 := by
    rw [Check.blocks, a3]
    refine first_eight one (cs a ha) nb ?_
    rw [groupsOf, if_neg nl, productsOf, linesOf_slot, el]
    exact (a7 a ha).1 ▸ x
  have field {R : Type} [CommRing R] (C : Check.Checks R) (hw : C.small = .Bit ∧ C.whole = .K ∨ C.small = .Residue ∧ C.whole = .F)
      (q : small = C.small ∧ f.ring = C.whole ∧ pack = C.pack) (a) (ha : a ∈ f.by_slot.val) : Check.Slots.OverField e.plan f C a := by
    obtain ⟨rfl, q2, rfl⟩ := q
    have nb' : ¬ Binary C.small ∧ ¬ Binary C.whole ∧ C.small ≠ .Large := by rcases hw with y | y <;> simp [y.1, y.2, Binary]
    have m1 (i) (hi : i ∈ nats a.small.val) := (mem_linesIn nb'.1).1 (e1 _ ▸ (Code.inSlot_sub ..).subset ((a7 a ha).1 ▸ hi))
    refine ⟨fun i hi => (m1 i hi).2, fun i hi => ((mem_linesIn nb'.2.1).1 (q2 ▸ e1 _ ▸ (Code.inSlot_sub ..).subset ((a7 a ha).2 ▸ hi))).2,
      fun i hi => ?_, fun x => eight a ha ?_ nb'.2.2⟩
    · exact (foldsOk_of h r (fun L hL => (hz L hL).2.1) (hw.imp_right .inl) pr.check.2
        { f with blocks := vec ((blocksIn e.plan C.small C.whole C.pack 0).map word), split := decide (Build.Splits e.plan C.small C.whole C.pack) }
        (e1 _ ▸ a1) (q2 ▸ e1 _ ▸ a2) (nats_words (by have := blocksIn_le e.plan C.small C.whole C.pack 0; omega)
          fun y hy => by have := blocksIn_mem hy; omega) (by simp)).1 i ((Code.inSlot_sub ..).subset (so a ha ▸ hi))
    · rw [Check.groups, if_neg nb'.2.2, Check.smallProducts] at x
      refine x.trans_eq (congrArg _ (List.map_congr_left fun i hi => ?_))
      rw [Check.takes, (nd i (m1 i hi).1).1, Option.elim_none, if_pos (m1 i hi).2]; rfl
  have ab : small ≠ f.ring ∧ ¬ Binary f.ring := by rcases pr with y | y | ⟨_, y⟩ | y | y <;> simp [y.1, y.2.1, Binary]
  obtain ⟨V, rfl⟩ : ∃ V, P = { (settle e).plan with steps := V } := ⟨_, p.rest⟩
  have pa := g.parties
  have ta : allTargets d.plan = allTargets e.plan := by simp only [allTargets, preparers, k.parties]
  refine ⟨⟨⟨R.terms, fun w hw => (R.nodes w hw).2.2.1⟩, ⟨c0, by omega⟩, ⟨ne, mb, fun x => ?_⟩, ⟨pl.1, fun l hl => ?_⟩,
    fun a ha => ⟨⟨fun i m => ?_, ⟨?_, ?_, ?_⟩, (ea a ha).1, ?_⟩, ?_⟩⟩,
    ⟨⟨Nat.left_le_or.trans_lt pa.1, ?_⟩, ⟨c0, by omega, t1, t2⟩, fun a ha => ?_, fun a ha => ta ▸ (ea a ha).2.2, pl.1, fun l hl => ?_⟩,
    sm ▸ List.pairwise_lt_range.filter _, sm ▸ claimed_head (k.terms ▸ h.terms) .., fun i m => ?_, fun l hl => ?_, fun a ha => ?_⟩
  · have y := a4.1 x
    have z : nats f.blocks.val = _ := a3.trans ((if_pos (blocks_ne.1 nb)).trans (if_pos y))
    exact ⟨y.2.1, by rw [← nats_length, z]; simp, by rw [Check.blocks, z]; rfl⟩
  · obtain ⟨y1, y2, y3, y4, -⟩ := pl.2 l hl
    obtain ⟨q, u, v, z⟩ := st y1
    have x := R.steps _ q
    have x1 := x.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have x2 := x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    rw [z] at x1 x2 ⊢
    simp only [y2] at x2
    obtain ⟨⟨_, o, _, -, z2, -⟩, -⟩ := x2
    exact ⟨q, o, z2, y3 ▸ y4 ▸ x1 o z2⟩
  · rw [so a ha] at m
    have mi := lt i (eo ▸ (List.mem_filter.1 m).1)
    refine ⟨mi, ?_, (nd i mi).2.1⟩
    obtain ⟨s, es⟩ := Option.isSome_iff_exists.1 (hi _ (line_mem mi)).1
    have y : slotAt e.plan i = _ := e2 ▸ of_decide_eq_true (List.mem_filter.1 m).2
    rw [sa a ha, ← y, slotAt]
    show (line e.plan i).slot.map _ = _
    rw [es]; rfl
  · have y := rows_le h ab.1 ab.2
    rw [← e1, ← e1, ← eo] at y
    rw [so a ha, Proof.cap_eq]
    refine lt_of_le_of_lt (le_trans (le_of_eq (congrArg _ (List.map_congr_left fun i m => ?_)))
      ((((Code.inSlot_sub ..).map _).sum_le_sum fun _ _ => Nat.zero_le _).trans y)) (by omega)
    show _ + _ + (line e.plan i).dot.elim _ _ = _
    rw [(nd i (lt i (eo ▸ (List.mem_filter.1 m).1))).1]; rfl
  · have := (Code.inSlot_sub d.plan (linesIn d.plan small) (step e.plan a.opens.val).slot.val).length_le
    have := linesIn_le e.plan small
    rw [← nats_length, (a7 a ha).1, Proof.cap_eq]; rw [← e1] at this; omega
  · have := (Code.inSlot_sub d.plan (linesIn d.plan f.ring) (step e.plan a.opens.val).slot.val).length_le
    have := linesIn_le e.plan f.ring
    rw [← nats_length, (a7 a ha).2, Proof.cap_eq]; rw [← e1] at this; omega
  · obtain ⟨_, ⟨y1, y2, y3, y4, -⟩, -⟩ := (ea a ha).2.1
    obtain ⟨q, u, v, z⟩ := st y1
    have x := R.steps _ q
    have x1 := x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have x2 := x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    rw [z] at x1 x2 ⊢
    simp only [y2] at x2
    obtain ⟨o, z2⟩ := Option.isSome_iff_exists.1 x2.1.2.2
    exact ⟨q, o, z2, y3 ▸ y4 ▸ (x1 o z2).1⟩
  · rcases pr with y | y | ⟨j, y1, y2, y3, y4⟩ | y | y
    · rw [y.2.1]; exact field Check.checkK (.inl ⟨rfl, rfl⟩) y a ha
    · rw [y.2.1]; exact field Check.checkF (.inr ⟨rfl, rfl⟩) y a ha
    · obtain rfl := hb j y2
      subst y1 y3
      obtain ⟨w1, w2, -⟩ := wideOk_of h g r (fun L hL => (hi L hL).2.1) (fun L hL => (hi L hL).2.2)
        { f with blocks := vec ((blocksIn e.plan (.Z j) (.L j) 256 0).map word), further := vec (List.replicate (e.plan.terms.slots.val - 1) 0#usize) }
        (levels := 0) (e1 _ ▸ a1) (y2 ▸ e1 _ ▸ a2) (nats_words (by have := blocksIn_le e.plan (.Z j) (.L j) 256 0; omega)
          fun y hy => by have := blocksIn_mem hy; omega) (by
          have := h.slots_some
          show (Build.vec _).val.length + 1 = _
          rw [vec_val (by simp; omega)]; simp; omega)
      rw [y2]
      refine ⟨y4.1, y4.2, ?_, fun x => eight a ha x nofun, fun i m => ?_⟩
      · have z := (a7 a ha).2
        rw [← a2, show f.whole.val = [] from w1] at z
        simpa [nats, inSlot] using z
      · obtain ⟨-, z1, z2, -, z3⟩ := w2 i (a1 ▸ (Code.inSlot_sub ..).subset ((a7 a ha).1 ▸ m))
        exact ⟨z1, z2, z3⟩
    all_goals rcases kd with z | z | ⟨_, z⟩ <;> cases y.2.1.symm.trans z
  · exact lt_of_le_of_lt (pa.2.2.1 ▸ Nat.and_le_right) (Nat.left_le_or.trans_lt pa.1)
  · obtain ⟨_, ⟨y1, -, y3, y4, -, -, y7⟩, y8⟩ := (ea a ha).2.1
    obtain ⟨q, u, v, z⟩ := st y1
    rw [z]
    exact ⟨q, y3, y4, k.terms ▸ cs a ha, by show e.plan.weighed.val + _ < (step e.plan _).round.val; rw [k.weighed, y7]; exact y8⟩
  · obtain ⟨y1, -, y3, y4, -⟩ := pl.2 l hl
    obtain ⟨q, u, v, z⟩ := st y1
    have := mb (Check.blocks f l) (get_mem (by rw [nats_length]; exact hl))
    refine ⟨by omega, by rw [Proof.cap_eq]; omega, q, ?_⟩
    rw [z]; exact ⟨y3, y4⟩
  · have mi := lt i (eo ▸ m)
    have : slotAt d.plan i ∈ claimed d.plan small f.ring := List.mem_filter.2 ⟨List.mem_range.2 (by rw [e2, ← k.terms]; exact slotAt_lt h mi),
      decide_eq_true (.inr (List.ne_nil_of_mem (a := i) (List.mem_filter.2 ⟨eo ▸ m, by simp⟩)))⟩
    obtain ⟨a, ha, y⟩ := List.mem_map.1 (a6 ▸ this)
    exact ⟨a, ha, so a ha ▸ List.mem_filter.2 ⟨m, decide_eq_true y.symm⟩⟩
  · obtain ⟨y1, y2, -, -, -, -, y7⟩ := pl.2 l hl
    obtain ⟨-, u, v, z⟩ := st y1
    dsimp only
    rw [z]
    exact ⟨y2, by show (step e.plan _).round.val = e.plan.weighed.val + 1 + l; rw [y7, k.weighed]⟩
  · obtain ⟨_, ⟨y1, y2, -⟩, -⟩ := (ea a ha).2.1
    obtain ⟨-, u, v, z⟩ := st y1
    exact ⟨by rw [z]; exact y2, sb a ha, settle_from h g (ea a ha).2.2.1.1 (fw a ha).2.1, settle_from h g (ea a ha).2.2.2.1 (fw a ha).2.2⟩

theorem finish_rules (W : Words64) (h : Built c n) {P} (hP : P ∈ finish c) : Regular P ∧ DrawOk P ∧ P.run = false ∧ OnAll c P ∧ Cut c P ∧
    (∀ f ∈ P.folds.val, f.alone = false ∧ (f.by_slot.val ≠ [] → BySlot P f)) ∧ (c.plan.ties.val = [] → P.link = none ∧ P.ties.val = [] ∧
      ReadersOk P ∧ FlowOk P ∧ ∀ f ∈ P.folds.val, f.by_slot.val = [] → AsOne P f) := by
  unfold finish at hP
  split at hP
  swap
  · cases hP
  rename_i a
  obtain rfl := Option.some.inj hP
  obtain ⟨fs, -, ok, -⟩ := a
  obtain ⟨ok0, fs, -⟩ := (need_refused ..).1 fs
  have hn := h.lt
  have y := h.ready
  obtain ⟨i1, k1, -, -, f1, b1, -, -, o1, z1, -⟩ := linked_of y.inv hn y.unclosed fun ok => ⟨y.outward.2 ok, y.zoned ok⟩
  have ev := y.even.weighed
  have os := Code.outs_checked h
  have kd : kindOf _ = _ := (OfKind.refl c).weighed.checked'.2
  unfold closed at ok ⊢
  generalize linked (opening c) = d at *
  have w1 := weighedOf_le i1.1
  have wv : (weigh d).plan.weighed.val = weighedOf d := word_val (by omega)
  have i2 : Inv (weigh d) (n + 2 ^ 20 + 1) := (weigh_inv i1).mono (by omega) (by omega)
  obtain ⟨i4, g, k4, l4, p4, ⟨F, e4, r4, q4⟩, z4, v3⟩ := checked_spec W i2 (by omega) (by omega)
  obtain ⟨v4, v5⟩ := v3 _ _ ev
  clear v3
  have bo := bitsOf_ok i2.1
  have wl := fun ok L => @weigh_lines d _ i1 ok L
  generalize Build.bitsOf (weigh d) = b at *
  generalize checked (weigh d) = e at *
  obtain rfl : F = e.plan.folds.val := by rw [e4, show (weigh d).plan.folds.val = [] from f1]; rfl
  have fx : e.plan.terms = c.plan.terms ∧ e.plan.parties = c.plan.parties :=
    ⟨k4.terms.trans k1.ext.fixed.1, k4.parties.trans k1.ext.fixed.2⟩
  have w4 : e.plan.weighed.val ≤ n + 2 ^ 20 + 1 + 5 * 2 ^ 20 := by rw [k4.weighed]; omega
  have fl := Code.filed_settle i4.1 w4 os (by rw [fx.1, fx.2]; exact h.many ok0)
  obtain ⟨pt, ec⟩ := cutRounds_parted (c := settle e) fl
  obtain ⟨ok1, cv⟩ := (need_refused ..).1 ok
  obtain ⟨ok2, hf⟩ := settle_ok (d := e) (by rw [ec] at ok1; exact ok1)
  have ok3 : (weigh d).refused = false := g.ext.refused ok2
  obtain ⟨c4, r5⟩ := i4.2 ok2
  have z := z1 (weigh_ok ok3)
  have R0 := (settle_regular i4.1 c4 w4 hf ⟨b, bo.1, bo.2, r4⟩ (hk := (h.watched ok0).of kd fx.2) fun s hs j x => by
    rcases p4 s hs with o | ⟨o, f, m, q⟩
    · exact absurd (.inl ⟨j, x⟩) (z.1 s o)
    · exact ⟨(checkBits_eq i4.1.kind.1 r4 m (q.trans x)).2, fun u => v5.resolve_left fun t => u (congrArg (·.val) ((t.steps s hs).2.2 trivial o))⟩)
  have R := pt.regular R0
  have D := settle_draw i4.1 c4 (z4 ok2 ⟨z.2.1.of_eq rfl rfl, z.2.2⟩).1
  have z0 : ∀ s ∈ (settle e).plan.steps.val, s.unseen.val = 0 := fun s hs => congrArg (·.val) (v4.steps s hs).1
  have hid : c.hides = false → (cutRounds (settle e)).plan = (settle e).plan := fun x => by
    rw [cutRounds, if_neg (by rw [show (settle e).hides = c.hides from v4.hides, x]; simp)]
  rw [show (fitCovering (cutRounds (settle e))).plan = (cutRounds (settle e)).plan from rfl]
  generalize (cutRounds (settle e)).plan = P at *
  have rs := pt.rest
  refine ⟨R, by rw [rs]; exact ⟨D.units, D.regions, D.copies, D.apart, D.order, D.second⟩, by rw [rs]; exact i4.1.modes.2.2.1,
    ⟨by rw [rs]; exact v4.covered, cv⟩, ⟨pt.partsOk fl z0, fun p hp x => ?_⟩, fun f m => ?_, fun nt => ?_⟩
  · obtain ⟨s1, s2, s3, s4⟩ := pt.sets fl z0 hp x
    refine ⟨by_contra fun u => x ?_, (pt.hide (pt.length ▸ hp)).2 s1, by rw [rs]; rw [rs] at s2; exact s2, by rw [s3, rs], s4⟩
    rw [hid (by simpa using u)] at hp ⊢
    exact z0 _ (get_mem hp)
  · replace m : f ∈ e.plan.folds.val := by rw [rs] at m; exact m
    refine ⟨(v4.folds f m).1, fun x => ?_⟩
    have A := (q4 ok2 f m).1 x
    obtain ⟨s', p', l', -, -, -, a3, -, ⟨i, mi, ni⟩, -⟩ := A.lists
    have fo := (blocks_ne.1 fun o => A.kind.2.1 (by rw [o] at a3; simpa [nats] using a3)).1
    have one : 1 < c.plan.terms.slots.val := by
      have := slotAt_lt i2.1 ((List.mem_append.1 mi).elim (fun y => (mem_linesIn'.1 y).1) fun y => (mem_linesIn'.1 y).1)
      rw [← k4.terms, fx.1] at this; omega
    obtain rfl := o1 (fs ⟨one, by rw [← fx.2, k4.parties]; exact fo, h.sound.kind.1⟩).1
    refine ⟨by rw [rs]; exact k4.parties ▸ fo, by rw [rs]; exact l4.trans y.unclosed.1, bySlot_of i4.1 c4 r5 k4 (b := b)
      (fun L hL => ⟨y.outward.1 L (k4.lines ▸ hL :), wl ok3 L (k4.lines ▸ hL :)⟩) pt R (fun j q => (checkBits_eq i4.1.kind.1 r4 m q).1) A⟩
  · obtain rfl := o1 nt
    have nl : e.plan.link = none := l4.trans y.unclosed.1
    have nt' : e.plan.ties.val = [] := k4.ties ▸ nt
    have sw := stand_weighed i1 (by omega) b1 z.1 ok3 g k4.lines fun s hs => (p4 s hs).imp_right And.left
    have B : Based e := ⟨⟨i4.1.mono (by omega) (by omega), c4, r5⟩, (by
      rw [k4.weighed, wv]; exact ⟨le_max_of_le_left (le_max_left ..), by omega⟩), fun l hl => (nomatch nl.symm.trans hl), sw.1, sw.2, fun f m => by
      by_cases x : f.by_slot.val = []
      · have F := ((q4 ok2 f m).2 x).1
        exact ⟨F.flow.1, fun w hw => ⟨(F.blinds.2.2 w hw).1, F.flow.2 w hw⟩⟩
      · have A := (q4 ok2 f m).1 x
        obtain ⟨a, ha, u⟩ := List.mem_map.1 A.flow.2.1
        rw [A.flow.1, A.kind.2.2.2, ← u]
        exact ⟨nofun, fun w hw => List.mem_singleton.1 hw ▸ ⟨(A.each a ha).2.2.1.1, (A.flow.2.2 a ha).2.1⟩⟩⟩
    refine ⟨by rw [rs]; exact nl, by rw [rs]; exact nt', pt.readers B.readers, pt.flowOk (B.flowOk R0) nl, fun f m x => ?_⟩
    replace m : f ∈ e.plan.folds.val := by rw [rs] at m; exact m
    obtain ⟨F, u⟩ := (q4 ok2 f m).2 x
    exact pt.asOne <| AsOne.settle <| asOne_of i4.1 c4 r5 nt' (b := b) (fun L hL => wl ok3 L (k4.lines ▸ hL :)) (fun j q => (checkBits_eq i4.1.kind.1 r4 m q).1)
      ⟨x, (v4.folds f m).1⟩ F fun a => ⟨(u a).1 nt, fun i hi => by rw [slotAt, line_same k4.lines]; exact (u a).2 i hi⟩
/-- finish keeps the guards. -/
theorem finish_kind {P} (hP : P ∈ finish c) : kindOf P = kindOf c.plan := by
  unfold finish at hP
  split at hP
  swap
  · cases hP
  obtain rfl := Option.some.inj hP
  obtain ⟨V, e⟩ := Code.cutRounds_steps (settle (checked (weigh (linked (opening c)))))
  unfold closed
  rw [show cutRounds _ = _ from e _]
  exact (OfKind.refl c).weighed.checked'.2

end Refine.SeedEngine.Batch.Spread
