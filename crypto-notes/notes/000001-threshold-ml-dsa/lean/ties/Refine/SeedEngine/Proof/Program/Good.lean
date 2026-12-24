import Refine.SeedEngine.Proof.Program.Forms
import Refine.SeedEngine.Proof.Program.Further
/-! # What a program keeps as long as it is not refused -/
noncomputable section
namespace Refine.SeedEngine.Batch.Build
open Aeneas Aeneas.Std Rust seed_engine Classical
open seed_engine.program hiding Ring Unit


section
variable {c : Program} {n : ℕ}
theorem same_core (h : Sound c n) (g : Core c) {c' : Program} (e1 : c'.plan.terms = c.plan.terms) (e2 : c'.plan.parties = c.plan.parties)
    (e3 : c'.plan.nodes = c.plan.nodes) (e4 : c'.plan.steps = c.plan.steps) (e5 : c'.plan.publics = c.plan.publics)
    (e6 : c'.plan.regions = c.plan.regions) (hk : c'.plan.firm = c.plan.firm := by rfl) : Core c' :=
  g.same h ⟨e1, e2, e3 ▸ le_rfl, fun w _ => by unfold node; rw [e3], e4 ▸ List.prefix_rfl, e5 ▸ List.prefix_rfl, e6 ▸ le_rfl,
    fun r _ => by unfold region; rw [e6]; exact ⟨rfl, le_rfl⟩⟩ (by rw [e3]) e4 (by rw [e6]) hk
theorem listed_core (h : Sound c n) (g : Core c) (j : Usize) {ring : Ring} {count round : Usize} (hr : PlainRing ring)
    (h1 : n + room ring count.val + count.val + 4 < 2 ^ 32 - 2 ^ 20) (h2 : round.val + 4 < 2 ^ 32 - 2 ^ 20)
    (ok : (listed' j ring count round c).2.refused = false) : Core (listed' j ring count round c).2 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, x⟩ := masked_facts h (bare round (.Input j) ring count (one j)) (.Known j 0#u32) (one j) (.inl hr) h1 h2
  exact g.masked' h _ _ _ (plainly_bare h _ _ _ _ hr) h1 h2 ok (.inl ⟨j, rfl, (x.1 ok).2.1.1.1, rfl, rfl, rfl⟩)
theorem loose_core (h : Sound c n) (g : Core c) {ring : Ring} {count v : Usize} {U : U32} {round : Usize} (hr : RingOk ring)
    (h1 : n + room ring count.val + count.val + 4 < 2 ^ 32 - 2 ^ 20) (ok : (loose ring count v U round c).2.refused = false) :
    Core (loose ring count v U round c).2 := by
  set d := need c ((ring = .K ∨ ring = .F) ∧ v.val ∈ allTargets c.plan ∧ Panel c U True ∧ c.slot.val = 0)
  have hd : Sound d n := h.need _
  obtain ⟨W, x1, x2, x3, -, -, x6, ⟨r, i, x7, -⟩, x8⟩ := drawn_facts hd .Mask .All ring count true (by omega)
  have s1 := hd.drawn (m := n + room ring count.val + count.val + 1) (count := count) (by omega) .Mask .All true hr (by omega) (by omega)
  have k := (addStep_refused ..).1 ok
  have y := (refused_need.1 (x8.1 k.1).1).2
  have g1 := (g.need _).drawn hd .Mask .All true hr (by omega) k.1
  show Core (addStep { bare round (.Loose v) ring count U with mask := some (drawn .Mask .All ring count true d).1 } (drawn .Mask .All ring count true d).2).2
  have tg : allTargets (drawn .Mask .All ring count true d).2.plan = allTargets c.plan := rfl
  clear ok x8
  generalize drawn .Mask .All ring count true d = a at *
  refine g1.addStep s1 _ (fun w u hw _ => ?_) ?_
  · rw [step_addStep s1] at hw
    refine Bare.ok ?_
    unfold Bare
    rw [show step { (addStep _ a.2).2.plan with rounds := w, folds := u } a.2.plan.steps.val.length = _ from step_addStep s1 _]
    refine ⟨.inl (.inr (.inr y.1)), k.2.2.1, by unfold cap; show count.val < _; omega, k.2.1, hw, k.2.2.2.1, k.2.2.2.2, lt_of_le_of_lt (Nat.zero_le _) s1.slot, rfl, rfl,
      vec_nil, vec_nil, ?_, nofun, nofun, nofun, nofun, nofun, tg ▸ y.2.1, y.1, rfl, rfl, rfl, rfl⟩
    rintro _ ⟨⟩
    have n1 : (node a.2.plan a.1.val).ring = ring := by rw [x7]
    have n2 : (node a.2.plan a.1.val).count.val = count.val := by rw [x7]
    have n3 : (node a.2.plan a.1.val).op = .Drawn r i := by rw [x7]
    exact ⟨⟨by show a.1.val < a.2.plan.nodes.val.length; omega, n1, n2⟩, .inl ⟨r, i, n3⟩⟩
  · rintro _ ⟨⟩
    refine ⟨.inl x6, fun t ht e => ?_⟩
    rw [x3] at ht
    have := (hd.steps t ht).2.2.2.2 _ e
    omega
theorem cut_core (h : Sound c n) (g : Core c) {U : U32} {count : Usize} {k : Cut} {round : Usize}
    (h1 : n + 32 * count.val + round.val + 3 < 2 ^ 32 - 2 ^ 20) (ok : (cut U count k round c).2.refused = false) : Core (cut U count k round c).2 := by
  set d := need c (0 < k.group.val ∧ k.group.val ∣ count.val ∧ 0 < k.kept.val ∧ k.kept.val ≤ k.bits.val ∧ k.bits.val ≤ 13 ∧ k.offset.val < 2 ^ 13)
  have hd : Sound d n := h.need _
  have le : count.val / max k.group.val 1 * card U ≤ 32 * count.val := by
    rw [Nat.mul_comm]; exact Nat.mul_le_mul (Proof.members_le _) (Nat.div_le_self ..)
  set G := word (count.val / max k.group.val 1 * card U)
  have gv : G.val = _ := word_val (by omega)
  have s1 := hd.addShown (m := n + count.val + round.val + 1) (by omega) false (by omega) ⟨ok_res, by omega, by omega⟩
    (ring := .Residue) (count := count) (ready := round)
  have s2 := s1.addShown (m := n + 32 * count.val + round.val + 2) (by omega) false (by omega) ⟨ok_bit, by omega, by omega⟩
    (ring := .Bit) (count := G) (ready := round)
  have y1 := shown_addShown hd .Residue count round false
  have y2 := shown_addShown s1 .Bit G round false
  have W := wider_addShown s1 .Bit G round false
  have g2 := ((g.need _).addShown hd .Residue count round false).addShown s1 .Bit G round false
  have ec : (cut U count k round c).2 = (addStep { bare round (.Cut k) .Residue count U with
      «public» := some (addShown .Residue count round false d).1, voids := some (addShown .Bit G round false (addShown .Residue count round false d).2).1 }
      (addShown .Bit G round false (addShown .Residue count round false d).2).2).2 := rfl
  rw [ec] at ok ⊢
  have z := (addStep_refused ..).1 ok
  have y : _ ∧ _ := (refused_need.1 (show d.refused = false from z.1)).2
  clear ok ec
  dsimp only at y1 y2
  generalize addShown .Residue count round false d = a at *
  generalize addShown .Bit G round false a.2 = b at *
  refine g2.addStep s2 _ (fun w u hw _ => ?_) nofun
  rw [step_addStep s2] at hw
  refine Bare.ok ?_
  unfold Bare
  rw [show step { (addStep _ b.2).2.plan with rounds := w, folds := u } b.2.plan.steps.val.length = _ from step_addStep s2 _]
  have lt : a.1.val < a.2.plan.publics.val.length := by omega
  have p1 : IsShown b.2.plan a.1.val .Residue count.val := W.isShown ⟨lt, by rw [y1.2.1], by rw [y1.2.1], not_given y1.2.1⟩
  have p2 : (shown b.2.plan a.1.val).ready = round := by rw [W.shown lt, y1.2.1]
  have p3 : IsShown b.2.plan b.1.val .Bit (count.val / k.group.val * card U) := ⟨by omega, by rw [y2.2.1], by rw [y2.2.1]; exact gv.trans (by rw [max_eq_left y.1]), not_given y2.2.1⟩
  refine ⟨.inl (.inr (.inl rfl)), z.2.2.1, by unfold cap; show count.val < _; omega, z.2.1, hw, z.2.2.2.1, z.2.2.2.2, lt_of_le_of_lt (Nat.zero_le _) s2.slot,
    rfl, rfl, vec_nil, vec_nil, nofun, nofun, ?_, nofun, nofun, fun _ _ => ⟨k, rfl⟩, rfl, rfl, ⟨rfl, rfl, rfl⟩, y.1, y.2.1, y.2.2.1, y.2.2.2.1,
    y.2.2.2.2.1, y.2.2.2.2.2, _, rfl, p3⟩
  rintro _ ⟨⟩
  exact ⟨p1, p2⟩
theorem concat_core (h : Sound c n) (g : Core c) {l : List (Wire × Usize × Usize)} (hx : ∀ x ∈ l, Has c x.1.val ∧ x.2.1.val < cap)
    (h1 : (l.map (·.2.2.val)).sum + l.length < 2 ^ 32) (ok : (concat l c).2.refused = false) : Core (concat l c).2 := by
  have hs := h.small
  have y := (refused_need.1 (refused_addNode.1 ok).1).2
  have y0 : 0 < (word (l.map (·.2.2.val)).sum).val := (refused_addNode.1 ok).2
  have t0 : most (l.map fun x => (wire c x.1).ready.val) ≤ n := most_le fun r hr => by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hr
    exact (h.wire (hx z hz).1.1).2.2.1
  have t : (word (most (l.map fun x => (wire c x.1).ready.val))).val = most (l.map fun x => (wire c x.1).ready.val) := word_val (by omega)
  have k : (word (l.map (·.2.2.val)).sum).val = (l.map (·.2.2.val)).sum := word_val (by omega)
  have lv : (vec l).val = l := vec_val (by omega)
  refine local_core h g _ _ nofun nofun fun P W e => ?_
  have f : ∀ z ∈ l, Feeds P c.plan.nodes.val.length z.1.val := fun z hz => feeds W e (hx z hz).1 (y z hz).1.1
    (t.symm ▸ le_most (List.mem_map.2 ⟨z, hz, rfl⟩)) fun j o => (fold_bits (fun x : Wire × Usize × Usize => (wire c x.1).known) l _ o).2 z hz
  unfold NodeOk; simp only [e, lv]
  exact ⟨ok_bit.up, y0, by unfold cap; omega, W.terms ▸ (h.need _).slotOf_lt _, trivial, k.symm,
    fun z hz => ⟨f z hz, by rw [(W.fields (hx z hz).1.1).2.1]; exact (y z hz).2⟩⟩
theorem sumOf_core (h : Sound c n) (g : Core c) {l : List Wire} {b : Bool} (hx : l ≠ [] ∧ ∀ x ∈ l, Has c x.val)
    (h1 : l.length < 2 ^ 32) (ok : (sumOf l b c).2.refused = false) : Core (sumOf l b c).2 := by
  have hs := h.small
  have y := (refused_need.1 (refused_addNode.1 ok).1).2
  have y0 : 0 < (wire c l[0]!).count.val := (refused_addNode.1 ok).2
  have t0 : most (l.map fun x => (wire c x).ready.val) ≤ n := most_le fun r hr => by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hr
    exact (h.wire (hx.2 z hz).1).2.2.1
  have t : (word (most (l.map fun x => (wire c x).ready.val))).val = most (l.map fun x => (wire c x).ready.val) := word_val (by omega)
  have k : (wire c l[0]!).count.val ≤ n := (h.wire (hx.2 _ (get_mem (List.length_pos_iff.2 hx.1))).1).2.1
  have lv : (vec l).val = l := vec_val h1
  refine local_core h g _ _ nofun nofun fun P W e => ?_
  have f : ∀ z ∈ l, Feeds P c.plan.nodes.val.length z.val := fun z hz => feeds W e (hx.2 z hz) (y z hz).1
    (t.symm ▸ le_most (List.mem_map.2 ⟨z, hz, rfl⟩)) fun j o => (fold_bits (fun x : Wire => (wire c x).known) l _ o).2 z hz
  unfold NodeOk; simp only [e, lv]
  exact ⟨ok_bit.up, y0, by unfold cap; omega, W.terms ▸ (h.need _).slotOf_lt _, trivial, hx.1,
    fun z hz => ⟨f z hz, (W.fields (hx.2 z hz).1).2.1.trans (y z hz).2.1⟩⟩
theorem mapM_keeps {α β : Type} (f : α → Makes β) (I : ℕ → Program → Prop) (l : List α) (k : ℕ) (c : Program) (h0 : I k c)
    (hs : ∀ i (hi : i < l.length) c, I (k + i) c → I (k + i + 1) (f l[i] c).2) : I (k + l.length) (l.mapM f c).2 := by
  induction l generalizing k c with
  | nil => exact h0
  | cons a l ih =>
    rw [List.mapM_cons, List.length_cons, show k + (l.length + 1) = k + 1 + l.length by omega]
    exact ih (k + 1) (f a c).2 (hs 0 (by simp) c h0) fun i hi d e => by
      have := hs (i + 1) (by simpa using hi) d (by rwa [show k + (i + 1) = k + 1 + i by omega])
      rwa [show k + (i + 1) + 1 = k + 1 + i + 1 by omega] at this
theorem inSlotsAs_core (h : Sound c n) (g : Core c) {ring : Ring} (hr : RingOk ring) (count : Usize) {unit : program.Unit} (hu : UnitOk unit)
    (hf : FitsUnit ring unit) (sealed : Bool) (hc : count.val ≤ room ring count.val) (k : ℕ) (hk : k ≤ c.plan.terms.slots.val)
    (h1 : n + 16 * (room ring count.val + 1) + count.val < 2 ^ 32 - 2 ^ 20) (ok : (inSlotsAs c ring count unit sealed k).2.refused = false) :
    Core (inSlotsAs c ring count unit sealed k).2 := by
  induction k with
  | zero => exact g
  | succ k ih =>
    have := h.slots_le
    have b : (k + 1) * (room ring count.val + 1) ≤ 16 * (room ring count.val + 1) := Nat.mul_le_mul_right _ (by omega)
    have e : (k + 1) * (room ring count.val + 1) = k * (room ring count.val + 1) + (room ring count.val + 1) := by ring
    obtain ⟨N, R, b, f⟩ := inSlotsAs_frame c ring count unit sealed k
    have t : (inSlotsAs c ring count unit sealed k).2.plan.terms = c.plan.terms := by rw [f]
    rw [inSlotsAs_succ] at ok ⊢
    exact (ih (by omega) ((apartAs_refused ..).1 ok).1).apartAs (h.inSlotsAs hr count hu sealed k hc (by omega) (by omega)).1 .Source _ sealed hr hf
      (by omega) (by rw [t, word_val (by omega)]; omega) ok
theorem inAll_good (h : Sound c n) (g : Core c) {count : Usize} (h1 : n + 16 * (4 * count.val + 1) < 2 ^ 31) : let d := (sourceInAll count c).2
    (d.refused = false → Core d) ∧ d.plan.lines = c.plan.lines ∧ d.plan.steps = c.plan.steps ∧ d.plan.ties = c.plan.ties ∧
      d.plan.numbers = c.plan.numbers := by
  refine ⟨inSlotsAs_core h g ok_k count (unitOf_ok .K) (fits_unitOf ok_k) false (by show _ ≤ 4 * _; omega) _ le_rfl
    (by show n + 16 * (4 * count.val + 1) + _ < _; omega), ?_⟩
  obtain ⟨N, R, b, f⟩ := inSlots_frame c count c.plan.terms.slots.val
  simp only [sourceInAll_eq, f, and_self]
theorem twofold_core (h : Sound c n) (g : Core c) {ring ring' : Ring} (hr : RingOk ring) (hr' : RingOk ring') (count : Usize)
    {unit : program.Unit} (hu : UnitOk unit) (hf : FitsUnit ring unit) (hf' : SecondUnit ring' unit) (he : slotOf c ring = c.slot ∨ ring = .P)
    (s s' : Bool) (hc : room ring count.val = count.val ∧ room ring' count.val = count.val) (h1 : n + 2 * count.val + 1 < 2 ^ 32 - 2 ^ 20) :
    let a := drawnAs .Source .All ring count unit c.slot s c
    (second a.1 ring' s' a.2).2.refused = false → Core (second a.1 ring' s' a.2).2 := by
  intro a ok
  obtain ⟨W, x1, x2, -, -, -, -, ⟨r, i, y1, y2, y3, y4, y5, y6⟩, x8⟩ := drawnAs_facts h .Source .All ring count unit c.slot s (by omega)
  have sa := h.drawnAs (m := n + 2 * count.val + 1) h1 .Source .All (count := count) c.slot s hr hu (by omega) (by omega)
  have ga := g.drawnAs h .Source .All s hr hf h.slot he (count := count) (by omega) ((extends_second sa ..).refused ok)
  refine ga.second' sa (by omega) (congrArg Node.op y1) hr' s' (by rw [y1, room_eq hr]; exact hc.2.trans hc.1.symm) y4 (y3.symm ▸ hf')
    fun _ v hv b o => ?_
  have lt : v < c.plan.nodes.val.length := by
    by_contra q
    obtain rfl : v = c.plan.nodes.val.length := by omega
    rw [← x1, y1] at o; cases o
  rw [W.pieces lt]
  rw [(W.fields lt).2.2.2.2.2.1] at o
  have := (g.nodes v lt).2.2.2.2
  simp only [o] at this
  rw [y6 this.1]; exact this.2.1
theorem small_core (h : Sound c n) (g : Core c) (count : Usize) (h1 : n + 18 * (count.val + 2) < 2 ^ 31)
    (ok : (sourceSmall count c).2.refused = false) : Core (sourceSmall count c).2 := by
  have m := Nat.mul_le_mul_right (count.val + 1) h.slots_le
  have p := h.slot
  obtain ⟨-, a2, a3, -⟩ := inSlotsAs_lists h ok_17 count unit_small true le_rfl _ le_rfl (by show n + _ * (count.val + 1) < _; omega)
  obtain ⟨sa, e, l⟩ := h.small_first count (by omega)
  have ga := inSlotsAs_core h g ok_17 count unit_small (.inr ⟨word_val (by norm_num), .inr rfl⟩) true le_rfl _ le_rfl
    (by show n + 16 * (count.val + 1) + _ < _; omega)
  simp only [sourceSmall_eq, e] at ok ⊢
  generalize inSlotsAs c (zRing 17) count .Small true c.plan.terms.slots.val = a at *
  have l' : (word c.plan.nodes.val.length).val < a.2.plan.nodes.val.length := by rw [h.word_nodes]; exact l
  have s1 := sa.second (m := n + 16 * (count.val + 1) + 1) (by omega) l' ok_p false le_rfl
  have w : node a.2.plan (word c.plan.nodes.val.length).val = slotNodeAs c (zRing 17) count true 0 := by
    simp [node, h.word_nodes, a2, show 0 < c.plan.terms.slots.val by omega]
  have G : region a.2.plan (word (c.plan.regions.val.length + 0)).val = slotRegionAs c (zRing 17) count .Small 0 := by
    simp [region, h.word_regions, a3, show 0 < c.plan.terms.slots.val by omega]
  have g1 := (ga ((extends_second sa ..).refused ((extends_second s1 ..).refused ok))).second' sa l' (congrArg Node.op w) ok_p false
    (by rw [w]; rfl) (by rw [G]; rfl) (by rw [G]; exact .inr (.inr ⟨rfl, .inl rfl⟩)) fun o => absurd (by rw [G]; rfl) o
  have E := (extends_second sa (word c.plan.nodes.val.length) .P false).node l'
  obtain ⟨N, b, f⟩ := second_frame a.2 (word c.plan.nodes.val.length) .P false
  have G' : region (second (word c.plan.nodes.val.length) .P false a.2).2.plan (word (c.plan.regions.val.length + 0)).val =
      slotRegionAs c (zRing 17) count .Small 0 := by rw [f]; exact G
  refine g1.second' s1 E.1 (E.2.2.2.2.2.2.2.1.trans (congrArg Node.op w)) ok_res false ?_ (by rw [G']; rfl)
    (by rw [G']; exact .inr (.inr ⟨rfl, .inr rfl⟩)) fun o => absurd (by rw [G']; rfl) o
  unfold pieces
  rw [E.2.1, E.2.2.1, w]; rfl
theorem low_core (h : Sound c n) (g : Core c) {a : Wire} (ha : a.val < c.plan.nodes.val.length) (ok : (low a c).2.refused = false) :
    Core (low a c).2 := by
  refine local_core h g _ _ nofun nofun fun P W e => ?_
  have y := (refused_need.1 (refused_addNode.1 ok).1).2
  have f := W.fields ha
  have := h.small
  unfold NodeOk; simp only [e]
  exact ⟨ok_bit.up, (refused_addNode.1 ok).2, by unfold cap; have : (wire c a).count.val ≤ n := (h.wire ha).2.1; omega,
    W.terms ▸ (h.need _).slotOf_lt _, trivial, ha, f.1 ▸ y.1, f.2.1, (congrArg (·.val) f.2.2.1).le, rfl⟩
theorem under_good (h : Sound c n) (g : Core c) (r : Rest c) {f : Form} (x : Named c f) (U : U32) (after : Usize) {w : Wire}
    (hw : w.val < c.plan.nodes.val.length) (h1 : n + after.val + f.products.val.length + 6 < 2 ^ 32 - 2 ^ 20)
    (ok : (keepUnder f U after w c).2.refused = false) : Core (keepUnder f U after w c).2 ∧ Rest (keepUnder f U after w c).2 := by
  obtain ⟨-, x2, x3, x4, x5, x6⟩ := keepUnder_facts h f U after w
  obtain ⟨-, -, f3, f4, f5, f6, f7, -⟩ := keepUnder_frame c f U after w
  obtain ⟨-, ⟨y, y1, y2, -, G, i, b, y4, -⟩, y5, y6, k⟩ := x6.1 ok
  have e := extends_keepUnder h f U after w
  have p := plainly_sends h x y (.inl rfl) (by unfold cap; omega) (by omega)
  have z := head_facts h x
  have hl := h.lengths.1
  have v : (word (c.plan.nodes.val.length + 1)).val = _ := word_val (by omega)
  have rw0 : (wire c w).ready.val = 0 := by have := (g.nodes _ hw).2.2.2.2; simp only [show (node c.plan w.val).op = _ from y4] at this; exact this.2.2.1
  have fm : (keepUnder f U after w c).2.plan.firm = c.plan.firm := by
    simp only [keepUnder, low, newNode_eq, addLine_firm, addStep_firm, addNode_firm, addShown_firm, need_plan]
  clear x6 ok
  generalize (keepUnder f U after w c).2 = d at *
  set s := sends c .Kept f U after
  have W : Wider c.plan d.plan := ⟨f4, f5, e.nodes.1, fun v hv => by unfold node; rw [x2, getElem!_prefix (List.prefix_append ..) hv],
    e.lists.1, e.lists.2.1, by rw [f3], fun r _ => by unfold region; rw [f3]; exact ⟨rfl, le_rfl⟩⟩
  have n1 : node d.plan c.plan.nodes.val.length = lowNode c w := by rw [node, x2]; simp
  have n2 : node d.plan (c.plan.nodes.val.length + 1) = ⟨s.ring, s.count, s.round, 0#u32, false, slotOf c s.ring, false, .Shown⟩ := by
    rw [node, x2]; simp
  have st : step d.plan c.plan.steps.val.length = underStep c f U after := by rw [step, x3, get_snoc]
  have sh : shown d.plan c.plan.publics.val.length = ⟨s.ring, s.count, s.round, false⟩ := by rw [shown, x4, get_snoc]
  have ln : d.plan.nodes.val.length = c.plan.nodes.val.length + 2 := by rw [x2]; simp
  have mem : underStep c f U after ∈ d.plan.steps.val := by rw [x3]; simp
  have out : IsWire d.plan (c.plan.nodes.val.length + 1) s.ring s.count.val := ⟨by omega, by rw [n2], by rw [n2]⟩
  have cnt : s.count.val < cap := by unfold cap; have : s.count.val ≤ n := z.2.1; omega
  refine ⟨g.grow h W (fun u a b => ?_) (fun q a b => ?_) (fun q a b => absurd b (by rw [f3]; omega)) fm,
    r.grow h e (fun L hL => ?_) (fun t ht => ?_) (fun _ a => .inl (f6 ▸ a)) fun _ a => .inl (f7 ▸ a)⟩
  · obtain rfl | rfl : u = c.plan.nodes.val.length ∨ u = c.plan.nodes.val.length + 1 := by omega
    · refine ⟨?_, fun _ _ o => (by rw [n1] at o; cases o), fun o => (by rw [n1] at o; cases o), fun _ _ o => by rw [n1] at o; cases o⟩
      have q := W.fields hw
      unfold NodeOk; simp only [n1, lowNode]
      exact ⟨ok_bit.up, y6, y2 ▸ cnt, f4 ▸ h.slot, trivial, hw, q.1 ▸ y5.1, q.2.1, (congrArg (·.val) q.2.2.1).le, rfl⟩
    · refine ⟨?_, fun _ _ o => (by rw [n2] at o; cases o), fun _ => ⟨_, mem, congrArg some v, fun j _ o => ?_⟩, fun _ _ o => by rw [n2] at o; cases o⟩
      · unfold NodeOk; simp only [n2]
        exact ⟨z.1.up, k.2.1, cnt, f4 ▸ h.slotOf_lt _, trivial⟩
      · unfold Knows at o; rw [n2] at o; simp at o
  · obtain rfl : q = c.plan.steps.val.length := by rw [x3] at b; simp at b; omega
    have pw : Plainly d s := p.wider W
    refine ⟨fun v' u hv _ => ?_, fun a ha => ?_⟩
    · rw [st] at hv
      refine Bare.ok ?_
      unfold Bare
      rw [show step { d.plan with rounds := v', folds := u } c.plan.steps.val.length = _ from st]
      refine ⟨.inl (.inl y1), k.2.1, cnt, k.1, hv, k.2.2.1, by show _ &&& d.plan.parties.preparers.val = _; rw [f5]; exact k.2.2.2, pw.slot,
        rfl, rfl, vec_nil, vec_nil, ?_, ?_, ?_, pw.form, pw.packed, nofun, ⟨_, _, _, rfl, rfl, rfl, ?_, ?_⟩, nofun⟩
      · rintro _ ⟨⟩
        rw [h.word_nodes]
        exact ⟨⟨by show _ < d.plan.nodes.val.length; omega, (congrArg Node.ring n1).trans y1.symm, (congrArg (·.count.val) n1).trans
          (congrArg (·.val) y2)⟩, .inr ⟨w, congrArg Node.op n1⟩⟩
      · rintro _ ⟨⟩; rw [v]; exact out
      · rintro _ ⟨⟩
        rw [h.word_publics]
        exact ⟨⟨by show _ < d.plan.publics.val.length; rw [x4]; simp, congrArg Shown.ring sh, congrArg (·.count.val) sh,
        not_given (u := d.plan.publics.val[c.plan.publics.val.length]!) sh⟩, congrArg Shown.ready sh⟩
      · rw [v]; exact congrArg Node.op n2
      · rw [v]; exact congrArg Node.ready n2
    · rw [st] at ha ⊢
      obtain rfl := Option.some.inj ha
      refine ⟨.inr (by rw [h.word_nodes, n1]; exact ⟨⟨w, rfl⟩, rw0.trans_lt k.1⟩), fun p' hp' o => ?_⟩
      by_contra q
      have o' : p' < c.plan.steps.val.length := by rw [x3] at hp'; simp at hp'; omega
      rw [W.step o'] at o
      have := (h.steps _ (get_mem o')).2.2.2.2 _ o
      rw [h.word_nodes] at this; omega
  · rw [x5] at hL
    refine (List.mem_append.1 hL).imp id fun o => ?_
    obtain rfl := List.mem_singleton.1 o
    refine ⟨fun u hu => ?_, whole_slot y, e.formOk (formOk (f := f) x y.1 y.2.2.2 (by unfold cap; show f.products.val.length < _; omega)), ?_, nofun⟩
    · rcases List.mem_append.1 hu with o | o
      · exact e.has u (x.2 u o)
      · obtain rfl : u = c.plan.nodes.val.length + 1 := by simpa [lineOf, v] using o
        refine ⟨by omega, fun t ht _ q => ?_⟩
        obtain ⟨a, e1, e2⟩ := Option.map_eq_some_iff.1 q
        rcases List.mem_append.1 (x3 ▸ ht) with o | o
        · have := (h.steps t o).2.2.2.2 a e1; omega
        · rw [List.mem_singleton.1 o] at e1
          rw [← Option.some.inj e1, h.word_nodes] at e2; omega
    · rintro _ ⟨⟩
      rw [v]
      exact ⟨out, by rw [n2]; exact (le_weighedOf mem nofun :)⟩
  · refine (List.mem_append.1 (x3 ▸ ht)).imp id fun o _ q => ?_
    obtain rfl := List.mem_singleton.1 o
    exact ⟨_, by rw [x5]; exact List.mem_append_right _ (List.mem_singleton_self _), Option.some.inj (show some f = some _ from q),
      rfl, rfl, rfl, .inl ⟨rfl, rfl, rfl⟩⟩
theorem costs (a b : ℕ) : a + b + 2 ≤ (a + 2) * (b + 1) := by nlinarith

theorem call_core (h : Sound c n) (g : Core c) (r : Rest c) (x : Call) (hx : x.Ok c) (h1 : n + x.cost c < 2 ^ 31) (ok : (x.next c).refused = false) :
    Core (x.next c) := by
  have hs := h.small
  cases x <;> simp only [Call.cost, Call.next, Call.Ok] at *
  case turnTo s => exact g.turnTo s
  case output w =>
    have e : (output w c).plan.nodes.val = c.plan.nodes.val.set w.val { wire c w with output := true } :=
      vec_val (by have := h.lengths.1; simp; omega)
    refine g.same h ⟨rfl, rfl, by rw [e]; simp, fun v hv => ?_, List.prefix_rfl, List.prefix_rfl, le_rfl, fun _ _ => ⟨rfl, le_rfl⟩⟩ (by rw [e]; simp) rfl rfl
    unfold node
    rw [e]
    by_cases o : w.val = v
    · subst o; rw [getElem!_pos _ _ (by simpa using hv), List.getElem_set_self]; rfl
    · rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne o, ← List.getElem!_eq_getElem?_getD]
  case source y ring count => exact (g.need _).drawn (h.need _) .Source y false hx (by omega) ok
  case paired count =>
    unfold paired at *
    have s1 := h.apart (m := n + count.val + 1) (count := count) (slot := 0#usize) (copy := none) (by omega) .Source ok_res le_rfl (by omega)
      (lt_of_le_of_lt (Nat.zero_le _) h.slot) nofun
    have b : n + room .Residue count.val + count.val < 2 ^ 32 - 2 ^ 20 := by show n + count.val + _ < _; omega
    dsimp only at *
    split at ok <;> rename_i o <;> simp only [o, if_true, if_false]
    · exact g.apart h .Source none ok_res b (lt_of_le_of_lt (Nat.zero_le _) h.slot) ok
    · exact (g.apart h .Source none ok_res b (lt_of_le_of_lt (Nat.zero_le _) h.slot) ((apart_refused ..).2
        ⟨((apart_refused ..).1 ((apart_refused ..).1 ok).1).1, ((apart_refused ..).1 ok).2⟩)).apart s1 .Source _ ok_res
        (by show n + count.val + 1 + count.val + _ < _; omega) h.slot ok
  case given ring count t known =>
    refine local_core h g _ _ nofun nofun fun P W e => ?_
    unfold NodeOk; simp only [e]
    exact ⟨RingOk.up hx, (refused_addNode.1 ok).2, by unfold cap; omega, W.terms ▸ (h.need _).slotOf_lt _, trivial⟩
  case ofSet U count t =>
    refine local_core h g _ _ nofun nofun fun P W e => ?_
    have := others_val h.terms (refused_need.1 (refused_addNode.1 ok).1).2.1
    unfold NodeOk; simp only [e, W.terms]
    exact ⟨ok_bit.up, (refused_addNode.1 ok).2, by unfold cap; omega, (h.need _).slotOf_lt _, trivial, this⟩
  case givenPublic count t => exact g.addShown h ..
  case xor a b =>
    refine local_core h g _ _ nofun nofun fun P W e => ?_
    have y := (refused_need.1 (refused_addNode.1 ok).1).2
    have v := h.wire hx.1.1; have v' := h.wire hx.2.1
    have t : (word (max (wire c a).ready.val (wire c b).ready.val)).val = _ :=
      word_val (by have : (wire c a).ready.val ≤ n := v.2.2.1; have : (wire c b).ready.val ≤ n := v'.2.2.1; omega)
    have f1 := feeds W e hx.1 y.1.1 (by rw [t]; omega) fun j o => by simp only [UScalar.val_and, Nat.testBit_and, Bool.and_eq_true] at o; exact o.1
    have f2 := feeds W e hx.2 y.2.1 (by rw [t]; omega) fun j o => by simp only [UScalar.val_and, Nat.testBit_and, Bool.and_eq_true] at o; exact o.2
    unfold NodeOk; simp only [e]
    exact ⟨ok_bit.up, (refused_addNode.1 ok).2, by unfold cap; have : (wire c a).count.val ≤ n := v.2.1; omega, W.terms ▸ (h.need _).slotOf_lt _, trivial,
      ⟨f1, (W.fields hx.1.1).2.1⟩, f2, (W.fields hx.2.1).2.1.trans y.2.2.1⟩
  case not a =>
    refine local_core h g _ _ nofun nofun fun P W e => ?_
    have y := (refused_need.1 (refused_addNode.1 ok).1).2
    have f1 := feeds W e hx y.1 le_rfl fun _ => id
    unfold NodeOk; simp only [e]
    exact ⟨ok_bit.up, (refused_addNode.1 ok).2, by unfold cap; have : (wire c a).count.val ≤ n := (h.wire hx.1).2.1; omega,
      W.terms ▸ (h.need _).slotOf_lt _, trivial, f1, (W.fields hx.1).2.1⟩
  case and a p => exact withPublic_core h g (.inl rfl) hx.1 hx.2 ok
  case flip a p => exact withPublic_core h g (.inr rfl) hx.1 hx.2 ok
  case concat l => exact concat_core h g hx (by omega) ok
  case input j ring count t => exact listed_core (h.need _) (g.need _) j ((refused_need.1 ((masked_refused ..).1 ok).1).2.imp id .inl) (by omega) (by omega) ok
  case keep f U t => exact (keep_good h g r hx U t (by have := costs f.products.val.length (head c f).count.val; omega) ok).1
  case «open» f U t => exact (opened_good h g r hx U t 1 (by have := costs f.products.val.length (head c f).count.val; omega) ok).1
  case loose ring count v U t => exact loose_core h g hx (by omega) ok
  case sum U count t =>
    exact g.told h _ (plainly_bare h _ _ _ _ (.inr (.inl rfl))) (by show n + count.val + 2 < _; omega) (by show t.val + 2 < _; omega) ok ⟨rfl, rfl⟩
      (.inr (.inr ⟨rfl, rfl, rfl⟩))
  case cut U count k t => exact cut_core h g (by omega) ok
  case claim f => exact (g.need _).addLine (h.need _) ..
  case sourceInAll count => exact (inAll_good h g h1).1 ok
  case sumOf l b => exact sumOf_core h g hx (by omega) ok
  case zeros count =>
    refine g.addNode h _ nofun nofun ?_
    unfold NodeOk; simp only [(node_addNode h _).2.1]
    exact ⟨ok_bit.up, (refused_addNode.1 ok).2, by unfold cap; omega, h.slotOf_lt _, trivial⟩
  case note j count t =>
    have := (refused_need.1 ((told_refused ..).1 ok).1).2
    exact (g.need _).told (h.need _) _ (plainly_bare (h.need _) _ _ _ _ (.inr (.inl rfl))) (by show n + count.val + 2 < _; omega)
      (by show t.val + 2 < _; omega) ok ⟨rfl, rfl⟩ (.inl ⟨j, rfl, this, rfl, rfl, rfl⟩)
  case sourceUp count =>
    exact twofold_core h g ok_17 ok_p count unit_up (.inr ⟨word_val (by norm_num), .inl rfl⟩) (.inl ⟨rfl, rfl⟩) (.inl (slotOf_z ..)) false true
      ⟨rfl, rfl⟩ (by omega) ok
  case sourceDown count =>
    exact twofold_core h g ok_p ok_41 count unit_down (.inr rfl) (.inr (.inl ⟨rfl, rfl⟩)) (.inr rfl) true false ⟨rfl, rfl⟩ (by omega) ok
  case sourceSmall count => exact small_core h g count h1 ok
  case low a => exact low_core h g hx.1 ok
  case keepUnder f U t w => exact (under_good h g r hx.1 U t hx.2.1 (by have := costs f.products.val.length (head c f).count.val; omega) ok).1
  all_goals exact same_core h g rfl rfl rfl rfl rfl rfl

theorem snoc_none (h : Sound c n) {v : alloc.vec.Vec Step} {s : Step} (e : v = snoc c.plan.steps s) (hs : s.form = none) :
    ∀ t ∈ v.val, t ∈ c.plan.steps.val ∨ t.form = none := fun t ht => by
  rw [e, snoc_val _ (by have := h.steps_le; have := h.small; omega)] at ht
  exact (List.mem_append.1 ht).imp id fun o => by rw [List.mem_singleton.1 o]; exact hs
theorem call_rest (h : Sound c n) (g : Core c) (r : Rest c) (x : Call) (hx : x.Ok c) (h1 : n + x.cost c < 2 ^ 31) (e : Extends c (x.next c))
    (ok : (x.next c).refused = false) : Rest (x.next c) := by
  have hs := h.small
  cases x <;> simp only [Call.cost, Call.next, Call.Ok] at *
  case keep f U t => exact (keep_good h g r hx U t (by have := costs f.products.val.length (head c f).count.val; omega) ok).2
  case «open» f U t => exact (opened_good h g r hx U t 1 (by have := costs f.products.val.length (head c f).count.val; omega) ok).2
  case paired count =>
    refine r.mono h e ?_ ?_ ?_ fun s a => .inl ?_
    all_goals unfold paired at *; dsimp only at *
    iterate 3 split <;> rfl
    split at a <;> exact a
  case input j ring count t => exact r.mono h e (masked_lines ..) (masked_ties ..) (masked_numbers ..) (snoc_none h (masked_steps ..) rfl)
  case loose ring count v U t => exact r.mono h e rfl rfl rfl (snoc_none h rfl rfl)
  case sum U count t => exact r.mono h e rfl rfl rfl (snoc_none h rfl rfl)
  case cut U count k t => exact r.mono h e rfl rfl rfl (snoc_none h rfl rfl)
  case note j count t => exact r.mono h e rfl rfl rfl (snoc_none h rfl rfl)
  case claim f =>
    have y := (refused_need.1 ok).2
    refine r.grow h e (fun L hL => ?_) (fun _ a => .inl a) (fun _ a => .inl a) fun _ a => .inl a
    rw [claim, lines_addLine (h.need _)] at hL
    refine (List.mem_append.1 hL).imp id fun o => ?_
    obtain rfl := List.mem_singleton.1 o
    exact ⟨fun w hw => e.has w (hx.2 w (by simpa using hw)), fun o => (by rw [y.2.1] at o; rcases o with o | o | o | o <;> cases o),
      e.formOk (formOk (f := f) hx y.1 y.2.2.2 (by
        have := Nat.le_mul_of_pos_right (f.products.val.length + 1) (show 0 < (head c f).count.val + 1 by omega)
        unfold cap; show f.products.val.length < _; omega)), nofun, nofun⟩
  case tie w =>
    refine r.grow h e (fun _ a => .inl a) (fun _ a => .inl a) (fun t ht => ?_) fun _ a => .inl a
    rw [show (tie w c).2.plan.ties.val = _ from snoc_val _ (by have := h.lengths.2.2.1; omega)] at ht
    refine (List.mem_append.1 ht).imp id fun o v hv => ?_
    rw [List.mem_singleton.1 o, vec_val (by simp), List.mem_singleton] at hv
    exact hv ▸ ⟨hx, (refused_need.1 ok).2.1⟩
  case numbers j bits y =>
    have z := (refused_need.1 ok).2
    refine r.grow h e (fun _ a => .inl a) (fun _ a => .inl a) (fun _ a => .inl a) fun t ht => ?_
    rw [show (numbers j bits y c).plan.numbers.val = _ from snoc_val _ (by have := h.numbers_le; omega)] at ht
    refine (List.mem_append.1 ht).imp id fun o => ?_
    obtain rfl := List.mem_singleton.1 o
    have lv : (vec bits).val = bits := vec_val (by omega)
    refine ⟨z.2.1, z.2.2.1, fun b hb => ?_, by simpa only [lv] using z.2.2.2.1, ?_⟩
    · rw [show _ = bits from lv] at hb
      exact ⟨hx.1 b hb, ⟨(hx.1 b hb).1, (z.2.2.2.2 b hb).1, congrArg (·.val) (z.2.2.2.2 b hb).2.1⟩, (z.2.2.2.2 b hb).2.2⟩
    · cases y with
      | Given s => exact ⟨hx.2, rfl⟩
      | Direct i a =>
        obtain ⟨w, hw, -, q⟩ := h.tied_eq hx.2
        have := (h.wire hw).2.1
        exact ⟨hx.2, z.1 i a rfl, word_val (by omega)⟩
  case sourceInAll count =>
    have := (inAll_good h g h1).2
    exact r.grow h e (fun _ a => .inl (this.1 ▸ a)) (fun _ a => .inl (this.2.1 ▸ a)) (fun _ a => .inl (this.2.2.1 ▸ a)) fun _ a => .inl (this.2.2.2 ▸ a)
  case keepUnder f U t w => exact (under_good h g r hx.1 U t hx.2.1 (by have := costs f.products.val.length (head c f).count.val; omega) ok).2
  case sourceUp k => obtain ⟨N, R, b, q⟩ := twofold_frame c k (.inl rfl); rw [q] at e ⊢; exact r.mono h e rfl rfl rfl fun _ a => .inl a
  case sourceDown k => obtain ⟨N, R, b, q⟩ := twofold_frame c k (.inr (.inl rfl)); rw [q] at e ⊢; exact r.mono h e rfl rfl rfl fun _ a => .inl a
  case sourceSmall k => obtain ⟨N, R, b, q⟩ := twofold_frame c k (.inr (.inr rfl)); rw [q] at e ⊢; exact r.mono h e rfl rfl rfl fun _ a => .inl a
  all_goals exact r.mono h e rfl rfl rfl fun _ a => .inl a
end

theorem Built.good {c n} (h : Built c n) (ok : c.refused = false) : Core c ∧ Rest c := by
  induction h with
  | new t p m _ _ _ =>
    have y : _ ∧ _ := of_decide_eq_true (by simpa only [Build.new, Bool.not_eq_false'] using ok)
    obtain ⟨y1, y2, y3, y4, y5, y6, -, y8⟩ := y
    refine ⟨⟨⟨y1, y2, y3, y4, y5, y6, y8⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> simp [Build.new]
  | pack _ _ ih =>
    obtain ⟨g, r⟩ := ih ok
    exact ⟨⟨g.parties, g.nodes, g.steps, g.regions, g.order, g.owned, g.shown, g.masks, g.second⟩, r.lines, r.forms, r.ties, r.numbers⟩
  | call x b hx h1 h2 ih =>
    have e := May.extends ⟨_, b, hx, h1.trans_lt h2⟩
    have := ih (e.refused ok)
    exact ⟨call_core b.sound this.1 this.2 x hx (h1.trans_lt h2) ok, call_rest b.sound this.1 this.2 x hx (h1.trans_lt h2) e ok⟩
theorem Built.core {c n} (h : Built c n) (ok : c.refused = false) : Core c := (h.good ok).1
theorem Built.rest {c n} (h : Built c n) (ok : c.refused = false) : Rest c := (h.good ok).2

end Refine.SeedEngine.Batch.Build
