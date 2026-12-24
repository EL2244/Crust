import Refine.SeedEngine.Proof.Program.Spread.Built
import Refine.SeedEngine.Proof.Program.Finish
/-! # The counts by slot, and the steps of a check that folds on slots -/
noncomputable section
namespace Refine.SeedEngine.Batch.Spread
open Aeneas Aeneas.Std Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
open Build hiding Built May finish outside check checked closed levelsOf Splits
variable {c c' : Program} {n : ℕ} {small whole : Ring} {pack : ℕ}

theorem slotAt_lt (h : Sound c n) {i : ℕ} (hi : i < c.plan.lines.val.length) : slotAt c.plan i < c.plan.terms.slots.val := by
  unfold slotAt
  cases e : (line c.plan i).slot with
  | none => exact h.slots_some
  | some s => exact (h.lines _ (line_mem hi)).2.2.2.2.2 s e
theorem linesOf_slot (P : Plan) (l : List ℕ) (s : ℕ) (r : Ring) : linesOf P (inSlot P l s) r = inSlot P (linesOf P l r) s := List.filter_comm ..
theorem blocks_ne {P : Plan} {l : ℕ} : blocks P small whole pack l ≠ [] ↔
    P.parties.folds = true ∧ 0 < (counts P small whole pack).1 + (counts P small whole pack).2 := by
  unfold blocks; dsimp only; split_ifs <;> simp_all
/-- A check that does not fold on slots has the counts of all its lines. -/
theorem counts_near (h : Sound c n) (x : (counts c.plan small whole pack).1 + (counts c.plan small whole pack).2 = 0 ∨
    ∀ i ∈ linesIn c.plan small ++ linesIn c.plan whole, slotAt c.plan i = 0) :
    counts c.plan small whole pack = (Code.Rows.groupsIn c.plan small pack, Code.Rows.singlesIn c.plan small whole pack) := by
  by_cases one : 1 < c.plan.terms.slots.val
  swap
  · exact if_neg one
  have mem {s} (hs : s < c.plan.terms.slots.val) (g : ℕ → ℕ) : g s ≤ most ((List.range c.plan.terms.slots.val).map g) :=
    le_most (List.mem_map.2 ⟨s, List.mem_range.2 hs, rfl⟩)
  have e : counts c.plan small whole pack = (_, _) := if_pos one
  rw [e] at x ⊢
  rcases x with x | x
  · have zero (r) (g : ℕ → ℕ) (a : ∀ s < c.plan.terms.slots.val, ((linesOf c.plan (inSlot c.plan (List.range c.plan.lines.val.length) s) r).map g).sum = 0) :
        ((linesIn c.plan r).map g).sum = 0 := List.sum_eq_zero fun y hy => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
      refine List.sum_eq_zero_iff.1 (a _ (slotAt_lt h (mem_linesIn'.1 hi).1)) _ (List.mem_map_of_mem ?_)
      rw [linesOf_slot]; exact List.mem_filter.2 ⟨hi, by simp⟩
    have g1 := fun s hs => mem (s := s) hs fun s => groupsOf c.plan (inSlot c.plan (List.range c.plan.lines.val.length) s) small pack
    have g2 := fun s hs => mem (s := s) hs fun s => singlesOf c.plan (inSlot c.plan (List.range c.plan.lines.val.length) s) small whole pack
    dsimp only at x g1 g2
    have p1 : productsIn c.plan small pack = 0 := zero _ _ fun s hs => by
      have := g1 s hs; have := g2 s hs
      show productsOf _ _ _ _ = 0
      unfold groupsOf singlesOf at *; split_ifs at * <;> omega
    have p2 : productsIn c.plan whole 1 = 0 := zero _ _ fun s hs => by
      have := g2 s hs
      show productsOf _ _ _ _ = 0
      unfold singlesOf at *; omega
    have p3 : starsIn c.plan small = 0 := zero _ _ fun s hs => by
      have := g2 s hs
      show starsOf _ _ _ = 0
      unfold singlesOf at *; omega
    simp only [Code.Rows.groupsIn, Code.Rows.singlesIn, p1, p2, p3, ite_self]
    exact Prod.ext (by dsimp only; omega) (by dsimp only; omega)
  · have at' (r) (hr : ∀ i ∈ linesIn c.plan r, slotAt c.plan i = 0) (s : ℕ) :
        linesOf c.plan (inSlot c.plan (List.range c.plan.lines.val.length) s) r = if s = 0 then linesIn c.plan r else [] := by
      rw [linesOf_slot]
      split
      · exact List.filter_eq_self.2 fun i hi => by simp [hr i hi, *]
      · exact List.filter_eq_nil_iff.2 fun i hi => by simp [hr i hi]; omega
    have a1 := at' small fun i hi => x i (List.mem_append_left _ hi)
    have a2 := at' whole fun i hi => x i (List.mem_append_right _ hi)
    have top (g : ℕ → ℕ) (z : ∀ s, s ≠ 0 → g s = 0) : most ((List.range c.plan.terms.slots.val).map g) = g 0 :=
      le_antisymm (most_le fun y hy => by
        obtain ⟨s, -, rfl⟩ := List.mem_map.1 hy
        by_cases o : s = 0
        · exact o ▸ le_rfl
        · exact (z s o).le.trans (Nat.zero_le _)) (mem (by omega) g)
    rw [top _ fun s o => by simp [groupsOf, productsOf, a1, o], top _ fun s o => by simp [singlesOf, productsOf, starsOf, a1, a2, o]]
    simp only [groupsOf, singlesOf, productsOf, starsOf, a1, a2, if_true]
    rfl
theorem blocks_near (h : Sound c n) (hk : small = .Large → whole ≠ .K) {l : ℕ}
    (x : ¬ (blocks c.plan small whole pack l ≠ [] ∧ ∃ i ∈ linesIn c.plan small ++ linesIn c.plan whole, slotAt c.plan i ≠ 0)) (k : ℕ) :
    blocks c.plan small whole pack k = blocksIn c.plan small whole pack k ∧ (Splits c.plan small whole pack ↔ Build.Splits c.plan small whole pack) := by
  by_cases f : c.plan.parties.folds = true
  · have e := counts_near h (small := small) (whole := whole) (pack := pack) (by
      by_contra y
      push Not at y
      exact x ⟨blocks_ne.2 ⟨f, Nat.pos_of_ne_zero y.1⟩, y.2⟩)
    rw [(Code.Rows.blocksIn_at _ hk pack k).1, (Code.Rows.blocksIn_at _ hk pack k).2]
    show Code.Rows.blocksAt c.plan whole pack k (counts ..).1 (counts ..).2 = _ ∧ (Code.Rows.SplitsAt c.plan whole (counts ..).1 ↔ _)
    rw [e]; exact ⟨rfl, Iff.rfl⟩
  · exact Code.Rows.blocks_flat (.inr (by simpa using f)) hk pack k
theorem blocks_levels (h : Sound c n) (hb : (counts c.plan small whole pack).1 ≤ n ∧ (counts c.plan small whole pack).2 ≤ n) (hs : whole ≠ .K)
    (hp : pack ≤ 256) {levels : ℕ} (hl : (blocks c.plan small whole pack 0).length ≤ levels) :
    (blocks c.plan small whole pack levels).length ≤ levels := by
  have ns : ¬ Splits c.plan small whole pack := fun a => hs a.2.1
  simp only [blocks, if_neg ns] at hl ⊢
  generalize (counts c.plan small whole pack).1 = g at *
  generalize (counts c.plan small whole pack).2 = w at *
  split <;> rename_i x
  · rw [if_pos x] at hl
    simp only [List.length_cons] at hl ⊢
    have b : 0 < if g = 0 ∧ w < 8 then w + 1 else 8 := by split <;> omega
    have := cuts_levels (k := 64) ((le_pow_cuts (rest_le' h hp ((upto_le _ b).trans hb.1) ((upto_le _ b).trans (by omega)))).trans
      (Nat.pow_le_pow_right (by norm_num) (show _ ≤ levels - 1 from Nat.le_sub_one_of_lt hl)))
    omega
  · simp

/-- What the steps of a check keep, also if the ring is refused. -/
structure Hush (whole : Ring) (c c' : Program) (m top : ℕ) : Prop where
  atom : Grew c c' m
  lines : c'.plan.lines = c.plan.lines
  steps : ∀ s ∈ c'.plan.steps.val, s ∈ c.plan.steps.val ∨ s.form = none ∧ s.round.val ≤ top ∧ s.ring = whole
theorem Hush.trans {c'' : Program} {m top : ℕ} (h : Hush whole c c' n top) (h' : Hush whole c' c'' m top) : Hush whole c c'' m top :=
  ⟨h.atom.trans h'.atom, h'.lines.trans h.lines, fun s hs => (h'.steps s hs).elim (h.steps s) .inr⟩
theorem Hush.mono {m top : ℕ} (h : Hush whole c c' n top) (hm : n ≤ m) (hs : m < 2 ^ 32 - 2 ^ 20) : Hush whole c c' m top :=
  ⟨h.atom.mono hm hs, h.lines, h.steps⟩
def Kind' (whole : Ring) : Prop := whole = .K ∨ whole = .F ∨ ∃ n, whole = .L n

theorem opening_spec (hw : Build.CheckRing whole) (h : Inv c n) (hn : n ≤ 2 ^ 31 + 2 ^ 24) {r s : ℕ} (hs : s < c.plan.terms.slots.val) (hr : r ≤ n)
    (hk : c.refused = false → Kind' whole) : let x := opening' whole r s c
    Hush whole c x.2 (n + 400) r ∧ Calm c x.2 ∧ IsWire x.2.plan x.1.1.val whole 1 ∧ Hand x.2 x.1.2.val .Open whole 1 c.plan.parties.narrow r ∧
      (step x.2.plan x.1.2.val).slot.val = s ∧ (x.2.refused = false → Stays x.2 x.1.1.val 0) := by
  have s16 := h.1.slots_le
  have es : (word s).val = s := word_val (by omega)
  have er : (word r).val = r := word_val (by omega)
  have := room_le hw 1
  have e0 : (1#usize).val = 1 := rfl
  obtain ⟨a1, a2, a3, ⟨op, a4⟩, ⟨G, y, a5, -, a7, -⟩, -⟩ := apart_grew h (m := n + 300) (by omega) .Mask (count := 1#usize) (slot := word s) (copy := none) hw.ok
    (by rw [e0]; omega) (by omega) nofun
  have a0 : Calm c (apart .Mask whole 1#usize (word s) none c).2 := fun S z => ⟨z.1.apart h.1 _ _ _ _ _ (by rw [e0]; omega) nofun, fun G hG b => by
    rw [apart_regions, h.1.snoc_regions] at hG
    exact (List.mem_append.1 hG).elim (z.2 G · b) fun o => by rw [List.mem_singleton.1 o] at b; cases b⟩
  unfold opening'
  have ep : c.plan.parties = (apart .Mask whole 1#usize (word s) none c).2.plan.parties := rfl
  have et : c.plan.terms = (apart .Mask whole 1#usize (word s) none c).2.plan.terms := rfl
  generalize apart .Mask whole 1#usize (word s) none c = a at *
  generalize ht : ({ bare (word r) .Open whole 1#usize c.plan.parties.narrow with slot := word s } : Step) = t
  have t1 : t.ring = whole ∧ t.count = 1#usize ∧ t.round = word r ∧ t.kind = .Open ∧ t.form = none ∧ t.slot = word s ∧
    t.senders = c.plan.parties.narrow := ht ▸ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have t2 : t.dot = none ∧ t.inner = none ∧ t.parts.val = [] ∧ t.also.val = [] ∧ t.mask = none ∧ t.out = none ∧ t.packed = none ∧ t.voids = none :=
    ht ▸ ⟨rfl, rfl, vec_nil, vec_nil, rfl, rfl, rfl, rfl⟩
  have i := a1.inv.1
  have l := i.steps_room
  have sl : t.slot.val < a.2.plan.terms.slots.val := by rw [t1.2.2.2.2.2.1, es, ← et]; exact hs
  have pl : Build.RingOk t.ring := t1.1 ▸ hw.ok
  have e1 : (told t a.2).2.plan.steps.val = a.2.plan.steps.val ++ [{ t with «public» := some (told t a.2).1.2 }] := by
    rw [told_steps, snoc_val _ (by omega)]; rfl
  have pc : Build.Placed a.2 (told t a.2).2 (told t a.2).1.1.val { t with «public» := some (told t a.2).1.2 } :=
    ⟨word_val (n := a.2.plan.steps.val.length) (by omega), e1⟩
  have b1 : Grew a.2 (told t a.2).2 (n + 400) := grew_of a1.inv (i.told (by omega) _ pl (by rw [t1.2.1, e0]; omega)
      ⟨by rw [t1.2.2.1]; omega, t2.1, t2.2.2.1, t2.2.2.2.1, t2.2.2.2.2.1⟩) (Atoms.grown_told i ⟨t2.2.2.2.2.1, t2.2.2.2.2.2.1, t2.2.2.2.2.2.2.2⟩)
    ⟨rfl, rfl⟩ rfl (fun u hu => (pc.mem hu).imp id fun e => by rw [e]; exact t1.2.2.2.2.1)
    fun ok g => Atoms.core_told i (m := n + 400) (by omega) g pl ⟨by omega, by rw [t1.2.1, e0]; omega, by rw [t1.2.2.1]; omega⟩ t2.2.2.2.2.1
      (Atoms.fits_told i (.inr ⟨pl, ⟨t2.1, t2.2.1, t2.2.2.1, t2.2.2.2.1, t2.2.2.2.2.2.2.2⟩, sl, by simp [t1.2.2.2.2.1], by simp [t2.2.2.2.2.2.2.1], by
        rw [t1.1]
        rcases hk (a1.ok ((told_refused ..).1 ok).1) with e | e | ⟨k, e⟩
        exacts [.inl (.inr (.inr (.inl e))), .inl (.inr (.inr (.inr e))),
          .inr ⟨.inr t1.2.2.2.1, iff_of_true t1.2.2.2.2.1 (.inl ⟨k, e⟩), fun _ => .inr ⟨t1.2.2.2.1, k, e⟩⟩]⟩)
        (by rw [Proof.cap_eq, t1.2.1, e0]; norm_num) ok ⟨sl, t2⟩ (by simp [t1.2.2.2.2.1]) (.inr ⟨t1.2.2.2.1, t1.1 ▸ hw.ne_bit⟩))
  have hd := pc.hand t1.2.2.2.2.1
  dsimp only at hd
  rw [t1.1, t1.2.1, t1.2.2.1, t1.2.2.2.1, t1.2.2.2.2.2.2, er] at hd
  refine ⟨⟨a1.trans b1, a2, fun u hu => (pc.mem hu).imp (a3 ▸ id) ?_⟩, a0.trans (.of_eq rfl rfl), wire_mono b1.grown.ext a4.isWire, hd, ?_,
    fun ok => Stays.mono (a1.inv.2 (b1.ok ok)).1 b1.grown ⟨a4.has, (congrArg (·.ready.val) a4.node).le, fun G' x' o => .inr ?_⟩⟩
  · rintro rfl; exact ⟨t1.2.2.2.2.1, by show t.round.val ≤ r; rw [t1.2.2.1, er], t1.1⟩
  · rw [pc.at.2]; show t.slot.val = s; rw [t1.2.2.2.2.2.1, es]
  · rcases o with o | o <;> cases a5.symm.trans o
    exact a7

/-- Blinds in regions of their own, which may copy the first of them. -/
theorem blinds_spec (hw : Build.CheckRing whole) (h : Inv c n) (hn : n ≤ 2 ^ 31 + 2 ^ 24) {t : Usize} (ht : t.val ≤ 32) (top : ℕ) {L : List ℕ}
    (hL : L.length ≤ 16 ∧ ∀ s ∈ L, s < c.plan.terms.slots.val) (copy : ℕ → Option Usize) (hk : c.refused = false → Kind' whole)
    (hc : ∀ i (hi : i < L.length), (i = 0 → copy L[i] = none) ∧ ∀ j ∈ copy L[i], j = word c.plan.regions.val.length) :
    let r := L.mapM (m := Makes) (fun s => apart .Blind whole t (word s) (copy s)) c
    Hush whole c r.2 (n + 140000) top ∧ r.1.length = L.length ∧ (∀ w ∈ r.1, IsWire r.2.plan w.val whole t.val ∧
      (r.2.refused = false → From r.2.plan w.val .Blind)) ∧
      (r.2.refused = false → ∀ S, Zones S c → S (unitOf whole) → Zones S r.2) := by
  have := room_le hw t.val
  have s16 := h.1.slots_le
  have rl := h.1.regions_le
  have wv : (word c.plan.regions.val.length).val = c.plan.regions.val.length := word_val (by omega)
  obtain ⟨⟨b1, b2, b3, -⟩, b4⟩ := mapM_inv (fun s => apart .Blind whole t (word s) (copy s)) L (fun i l d => Hush whole c d (n + 8300 * i) top ∧
      (∀ w ∈ l, IsWire d.plan w.val whole t.val ∧ (d.refused = false → From d.plan w.val .Blind)) ∧
      (d.refused = false → ∀ S, Zones S c → S (unitOf whole) → Zones S d) ∧
      d.plan.regions.val.length = c.plan.regions.val.length + i ∧
      (0 < i → ∃ s, region d.plan c.plan.regions.val.length = apartRegion .Blind whole t s none)) c
    ⟨⟨.refl h, rfl, fun _ => .inl⟩, nofun, fun _ _ z _ => z, rfl, nofun⟩ fun i hi l d _ ⟨q1, q2, q3, q4, q5⟩ => by
      have lt := hL.2 _ (List.getElem_mem hi)
      have s := q1.atom.inv.1
      have cp : ∀ j ∈ copy L[i], 0 < i ∧ j.val = c.plan.regions.val.length := fun j hj =>
        ⟨Nat.pos_of_ne_zero fun o => (by rw [(hc i hi).1 o] at hj; cases hj), by rw [(hc i hi).2 j hj, wv]⟩
      obtain ⟨r1, r2, r3, ⟨op, r4⟩, ⟨G, y, r5, -, r7, -⟩, -⟩ := apart_grew q1.atom.inv (m := n + 8300 * (i + 1)) (by omega) .Blind (count := t) (slot := word L[i])
        (copy := copy L[i]) hw.ok (by omega) (by rw [word_val (by omega), q1.atom.grown.ext.fixed.1]; exact lt)
        fun j hj => by have := cp j hj; omega
      refine ⟨q1.trans ⟨r1, r2, fun u hu => .inl (r3 ▸ hu)⟩, fun w hw => ?_, fun ok S z hS => ?_, ?_, fun _ => ?_⟩
      · exact (List.mem_append.1 hw).elim (fun a => ⟨wire_mono r1.grown.ext (q2 w a).1, fun ok =>
          ((q2 w a).2 (r1.ok ok)).mono (q1.atom.inv.2 (r1.ok ok)).1 r1.grown (q2 w a).1.1⟩)
          fun a => List.mem_singleton.1 a ▸ ⟨r4.isWire, fun _ => ⟨G, y, r5, r7⟩⟩
      · have y := q3 (r1.ok ok) S z hS
        refine ⟨y.1.apart s _ _ _ _ _ (by omega) fun j hj => ?_, fun H hH b => ?_⟩
        · obtain ⟨p, e⟩ := cp j hj
          obtain ⟨u, hu⟩ := q5 p
          refine ⟨?_, by omega, u, true, .inl rfl, e ▸ hu⟩
          rcases hk (q1.atom.ok (r1.ok ok)) with rfl | rfl | ⟨_, rfl⟩ <;> simp [unitOf]
        · rw [apart_regions, s.snoc_regions] at hH
          exact (List.mem_append.1 hH).elim (y.2 H · b) fun o => by rw [List.mem_singleton.1 o]; exact hS
      · rw [apart_regions, s.snoc_regions]; simp; omega
      · rw [region, apart_regions, s.snoc_regions]
        rcases Nat.eq_zero_or_pos i with rfl | p
        · exact ⟨word L[0], by rw [← show d.plan.regions.val.length = c.plan.regions.val.length from q4, getElem!_snoc, (hc 0 hi).1 rfl]⟩
        · rw [getElem!_snoc_lt _ (by omega)]; exact q5 p
  exact ⟨b1.mono (by omega) (by omega), b4, b2, b3⟩

end Refine.SeedEngine.Batch.Spread
