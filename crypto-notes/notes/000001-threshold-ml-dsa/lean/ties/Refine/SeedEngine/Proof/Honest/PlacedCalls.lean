import Refine.SeedEngine.Proof.Honest.PlacedBase
/-! # The calls of the builder keep these rules -/
noncomputable section
namespace Refine.SeedEngine.Batch.Build
open Aeneas Aeneas.Std Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
variable {c : Program} {n k : ℕ}

/-- All lines have a slot. -/
def Flat (c : Program) : Prop := ∀ L ∈ c.plan.lines.val, L.slot ≠ none
theorem Flat.not (h : Flat c) (w : ℕ) : ¬ Spread c.plan w := fun ⟨L, a, b, _⟩ => h L a b
theorem Sound.room (h : Sound c n) : Room c (2 ^ 20) := by
  have := h.small; have := h.lengths; have := h.steps_le; have := h.lines_le
  unfold Room wires; omega
theorem vec_sub {α : Type} {l : List α} {x : α} (h : x ∈ (vec l).val) : x ∈ l := by
  unfold vec at h
  split at h
  · rwa [alloc.vec.Vec.from_val] at h
  · cases h
theorem bits_slot {w : Wire} {count} (h : IsBits c w count) : (node c.plan w.val).slot = slotOf c .Bit := by
  rcases h.2.2 with e | e
  · rw [h.1] at e; exact e
  · rw [slotOf_bit]; exact e
theorem after_loop {α β : Type} (f : α → Makes β) (j : ℕ) (I : Program → Prop) (hf : ∀ a c k, I c → Room c (k + j) → After c (f a c).2 k ∧ I (f a c).2)
    (l : List α) (hi : I c) (h : Room c (k + j * l.length)) : After c (l.mapM f c).2 k ∧ I (l.mapM f c).2 := by
  induction l generalizing c with
  | nil => exact ⟨.refl (h.mono (by omega)), hi⟩
  | cons a l ih =>
    obtain ⟨x, y⟩ := hf a c (k + j * l.length) hi (h.mono (by simp [Nat.mul_succ]; omega))
    obtain ⟨z, w⟩ := ih y x.room
    rw [List.mapM_cons]
    exact ⟨x.trans z, w⟩

theorem after_keep (h : Room c (k + 5)) (fl : Flat c) {f : Form} (hx : Named c f) (U t) : After c (keep f U t c).2 k := by
  have a := After.need h (Sendable c .Kept f U t ∧ slotOf c (sends c .Kept f U t).ring = (sends c .Kept f U t).slot)
  obtain ⟨b, b1, b2, b3⟩ := after_masked (k := k + 1) a.room (sends c .Kept f U t) .All 0#u32 rfl nofun
  have fl' : Flat (masked (sends c .Kept f U t) .All 0#u32 (need c (Sendable c .Kept f U t ∧
    slotOf c (sends c .Kept f U t).ring = (sends c .Kept f U t).slot))).2 := fl
  have sl : (sends c .Kept f U t).slot = (head c f).slot := rfl
  unfold keep
  dsimp only
  change wires _ = wires c + 2 at b1
  change _ = wires c + 1 at b2
  change (node _ (wires c + 1)).slot = slotOf c _ at b3
  have bo : ∀ w < wires c, _ = node c.plan w := b.old
  have bl : wires c ≤ _ := b.le
  have bk := fun o => (refused_need.1 (b.ok o)).2
  have ab := a.trans b
  clear a b
  generalize masked _ _ _ _ = x at *
  refine after_line ab _ _ _ _ _ _ _ fun o _ => ⟨?_, nofun⟩
  have o := bk o
  rintro _ ⟨⟩ y hy
  refine and_assoc.1 ⟨?_, fl'.not y⟩
  rcases List.mem_append.1 hy with e | e
  · have : y < wires c := (hx.2 y (mem_reads e)).1
    exact ⟨by omega, by rw [bo y this, sl]; exact (o.1.1 y e).2.2.2.1⟩
  · obtain rfl : y = x.1.val := by simpa using e
    rw [b2]
    exact ⟨by omega, b3.trans o.2⟩

theorem after_low (h : Room c (k + 1)) {a : Wire} (ha : a.val < wires c) : let x := low a c
    After c x.2 k ∧ wires x.2 = wires c + 1 ∧ (node x.2.plan (wires c)).slot = slotOf c .Bit ∧ (node x.2.plan (wires c)).op = .Low a ∧
      x.1.val = wires c := by
  refine after_new h _ _ _ _ _ _ fun z => ⟨fun w hw => ?_, nofun⟩
  obtain rfl := List.mem_singleton.1 hw
  obtain ⟨⟨b, e⟩, -, o⟩ := z
  rw [Here, e, slotOf_z, or_self] at o
  exact ⟨ha, o.trans (slotOf_bit c).symm⟩
theorem after_under (h : Room c (k + 5)) (fl : Flat c) {f : Form} (hx : Named c f) (U t) {w : Wire} (hw : w.val < wires c) :
    After c (keepUnder f U t w c).2 k := by
  simp only [keepUnder]
  have sl : (sends c .Kept f U t).slot = (head c f).slot := rfl
  have sf : (sends c .Kept f U t).form ≠ none ∧ (sends c .Kept f U t).voids = none := ⟨nofun, rfl⟩
  have y : ∀ p, (need c p).refused = false → p := fun p o => (refused_need.1 o).2
  generalize sends c .Kept f U t = s at *
  generalize hp : (Sendable c .Kept f U t ∧ _) = p
  have a := After.need h p
  obtain ⟨b, b1, b2, -, b4⟩ := after_low (k := k + 4) a.room (a := w) hw
  have bs : (low w (need c p)).2.plan.steps = c.plan.steps ∧ (low w (need c p)).2.plan.publics = c.plan.publics ∧
    (low w (need c p)).2.plan.lines = c.plan.lines := ⟨rfl, rfl, rfl⟩
  change wires _ = wires c + 1 at b1
  change _ = wires c at b4
  change (node _ (wires c)).slot = slotOf c _ at b2
  have bk := fun o => hp ▸ y p (b.ok o)
  have ab := a.trans b
  clear a b
  generalize low w (need c p) = x at *
  obtain ⟨d, d1, d2⟩ := after_shown (k := k + 3) ab.room s.ring s.count s.round false
  have ds : (addShown s.ring s.count s.round false x.2).2.plan.nodes = x.2.plan.nodes ∧
    (addShown s.ring s.count s.round false x.2).2.plan.steps = x.2.plan.steps ∧
    (addShown s.ring s.count s.round false x.2).2.plan.lines = x.2.plan.lines := ⟨rfl, rfl, rfl⟩
  generalize addShown s.ring s.count s.round false x.2 = u at *
  obtain ⟨e, e1, e2, e3⟩ := after_wire (c' := (newNode s.ring s.count s.round 0#u32 .Shown u.2).2) (k := k + 2) d.room _ rfl rfl rfl rfl rfl rfl
    rfl rfl fun o => ⟨(refused_addNode.1 o).1, nofun, nofun, fun z => absurd rfl z⟩
  have wu : wires u.2 = wires c + 1 := by unfold wires at *; rw [ds.1, b1]
  have e4 : (newNode s.ring s.count s.round 0#u32 .Shown u.2).1.val = wires c + 1 := e3.trans wu
  have es : (newNode s.ring s.count s.round 0#u32 .Shown u.2).2.plan.steps = u.2.plan.steps ∧
    (newNode s.ring s.count s.round 0#u32 .Shown u.2).2.plan.publics = u.2.plan.publics ∧
    (newNode s.ring s.count s.round 0#u32 .Shown u.2).2.plan.lines = u.2.plan.lines := ⟨rfl, rfl, rfl⟩
  generalize newNode s.ring s.count s.round 0#u32 .Shown u.2 = o at *
  have all := (ab.trans d).trans e
  have n1 : (node o.2.plan (wires c)).slot = c.slot := by rw [e.old _ (by omega), d.old _ (by omega), b2, slotOf_bit]
  have n2 : o.2.refused = false → (node o.2.plan (wires c + 1)).slot = c.slot := fun q => by
    rw [← wu, e2, (bk (d.ok (e.ok q))).2.1, slotOf_bit, d.slot, ab.slot]
  refine after_line (after_step (k := k + 1) all _ (by rw [es.1, ds.2.1, bs.1]) ?_ ?_ fun q => ?_) _ _ _ _ _ _ _ fun q _ => ⟨?_, nofun⟩
  · simp only [wiresOf, Option.toList, List.cons_append, List.nil_append, List.map, b4, e4]
    refine ⟨by simp, fun v hv => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    omega
  · simp only [toldOf, sf.2, Option.toList, List.append_nil, List.map, List.nodup_singleton, List.mem_singleton, forall_eq, true_and, es.2.1]
    rw [bs.2.1] at d1 d2
    omega
  · rintro _ ⟨⟩
    refine ⟨?_, fun g => absurd g sf.1⟩
    rintro _ ⟨⟩
    rw [b4, e4, n1, n2 q]
  · have q := ((addStep_refused ..).1 q).1
    have z := bk (d.ok (e.ok q))
    rintro _ ⟨⟩ v hv
    refine and_assoc.1 ⟨?_, fun ⟨L, hL, m, _⟩ => fl L (by rwa [addStep_lines, es.2.2, ds.2.2, bs.2.2] at hL) m⟩
    change v < wires o.2 ∧ (node o.2.plan v).slot = _
    rcases List.mem_append.1 hv with m | m
    · have : v < wires c := (hx.2 v (mem_reads m)).1
      exact ⟨by omega, by rw [all.old v this, sl]; exact (z.1.1 v m).2.2.2.1⟩
    · obtain rfl : v = o.1.val := by simpa using m
      rw [e4]
      exact ⟨by omega, (n2 q).trans z.2.2.2.1⟩

theorem call_put (h : Sound c n) (fl : Flat c) (x : Call) (hx : x.Ok c) (ok : (x.next c).refused = false) (p : Put c.plan) :
    Put (x.next c).plan := by
  have R : ∀ k, k ≤ 2 ^ 20 → Room c k := fun k hk => h.room.mono hk
  cases x <;> simp only [Call.next, Call.Ok] at *
  case turnTo s => exact p
  case output w =>
    have e : (output w c).plan.nodes.val = c.plan.nodes.val.set w.val { wire c w with output := true } :=
      vec_val (by have := h.lengths.1; have := h.small; simp; omega)
    refine p.nodes rfl rfl le_rfl rfl rfl rfl (by rw [e]; simp) (fun v hv => ?_) fun v a b => absurd b (by rw [e]; simpa using a)
    unfold node
    rw [e]
    by_cases o : w.val = v
    · subst o; rw [getElem!_pos _ _ (by simpa using hv), List.getElem_set_self]; rfl
    · rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne o, ← List.getElem!_eq_getElem?_getD]
  case source y ring count => exact (after_source (R 1 (by omega)) ..).1.put ok p
  case paired count =>
    have a := (after_apart (k := 1) (R 2 (by omega)) .Source .Residue count 0#usize none).1
    unfold paired at *
    dsimp only at *
    split at ok <;> rename_i o <;> simp only [o, if_true, if_false]
    · exact a.put ok p
    · exact (a.trans (after_apart (k := 0) a.room ..).1).put ok p
  case given ring count t known => exact (after_given (R 1 (by omega)) ..).1.put ok p
  case ofSet U count t =>
    refine (after_new (R 1 (by omega)) _ _ _ _ _ _ ?_).1.put ok p
    exact fun a => ⟨nofun, fun V e => by cases e; exact a.2.le⟩
  case givenPublic count t => exact (after_shown (R 1 (by omega)) ..).1.put ok p
  case xor a b =>
    refine (after_new (R 1 (by omega)) _ _ _ _ _ _ ?_).1.put ok p
    refine fun z => ⟨fun w hw => ?_, nofun⟩
    simp only [operands, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    exacts [⟨hx.1.1, bits_slot z.1⟩, ⟨hx.2.1, bits_slot z.2⟩]
  case not a =>
    refine (after_new (R 1 (by omega)) _ _ _ _ _ _ ?_).1.put ok p
    refine fun z => ⟨fun w hw => ?_, nofun⟩
    obtain rfl := List.mem_singleton.1 hw
    exact ⟨hx.1, bits_slot z⟩
  case and a u =>
    refine (after_new (R 1 (by omega)) _ _ _ _ _ _ ?_).1.put ok p
    refine fun z => ⟨fun w hw => ?_, nofun⟩
    obtain rfl := List.mem_singleton.1 hw
    exact ⟨hx.1.1, bits_slot z.1⟩
  case flip a u =>
    refine (after_new (R 1 (by omega)) _ _ _ _ _ _ ?_).1.put ok p
    refine fun z => ⟨fun w hw => ?_, nofun⟩
    obtain rfl := List.mem_singleton.1 hw
    exact ⟨hx.1.1, bits_slot z.1⟩
  case concat l =>
    refine (after_new (R 1 (by omega)) _ _ _ _ _ _ ?_).1.put ok p
    refine fun z => ⟨fun w hw => ?_, nofun⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hw
    have hy := vec_sub hy
    exact ⟨(hx y hy).1.1, bits_slot (z y hy).1⟩
  case sumOf l b =>
    refine (after_new (R 1 (by omega)) _ _ _ _ _ _ ?_).1.put ok p
    refine fun z => ⟨fun w hw => ?_, nofun⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hw
    have hy := vec_sub hy
    exact ⟨(hx.2 y hy).1, bits_slot (z y hy)⟩
  case zeros count =>
    exact (after_wire (c' := (zeros count c).2) (R 1 (by omega)) _ rfl rfl rfl rfl rfl rfl rfl rfl fun o =>
      ⟨(refused_addNode.1 o).1, nofun, nofun, fun _ => nofun⟩).1.put ok p
  case input j ring count t =>
    have a := After.need (R 4 (by omega)) (ring = .Bit ∨ ring = .Residue)
    exact (a.trans (after_masked (k := 0) a.room (bare t (.Input j) ring count (one j)) _ _ rfl nofun).1).put ok p
  case keep f U t => exact (after_keep (k := 0) (R 5 (by omega)) fl hx U t).put ok p
  case «open» f U t => exact (after_opened (k := 0) (.refl (R 3 (by omega))) f U t 1 fun _ _ w hw => ⟨(hx.2 w (mem_reads hw)).1, fl.not w⟩).put ok p
  case loose ring count v U t =>
    have a := After.need (R 2 (by omega)) ((ring = .K ∨ ring = .F) ∧ v.val ∈ allTargets c.plan ∧ Panel c U True ∧ c.slot.val = 0)
    obtain ⟨b, b1, b2, b3⟩ := after_drawn (k := 1) a.room .Mask .All ring count true
    refine (after_step (k := 0) (a.trans b) _ rfl ?_ (by simp [toldOf, bare]) fun _ => ?_).put ok p
    · simp only [wiresOf, bare, Option.toList, List.append_nil, List.map, List.nodup_singleton, List.mem_singleton, forall_eq, true_and, b3, b1]
      exact ⟨le_rfl, Nat.lt_succ_self _⟩
    · rintro _ ⟨⟩
      exact ⟨nofun, fun _ => nofun⟩
  case sum U count t => exact (after_told (k := 0) (R 2 (by omega)) _ ⟨rfl, rfl, rfl⟩).put ok p
  case note j count t =>
    have a := After.need (R 2 (by omega)) (j.val < 32)
    exact (a.trans (after_told (k := 0) a.room _ ⟨rfl, rfl, rfl⟩)).put ok p
  case cut U count y t =>
    have a := After.need (R 3 (by omega)) (0 < y.group.val ∧ y.group.val ∣ count.val ∧ 0 < y.kept.val ∧ y.kept.val ≤ y.bits.val ∧
      y.bits.val ≤ 13 ∧ y.offset.val < 2 ^ 13)
    obtain ⟨b, b1, b2⟩ := after_shown (k := 2) a.room .Residue count t false
    obtain ⟨d, d1, d2⟩ := after_shown (k := 1) b.room .Bit (word (count.val / max y.group.val 1 * card U)) t false
    refine (after_step (k := 0) ((a.trans b).trans d) _ rfl (by simp [wiresOf, bare]) ?_ ?_).put ok p
    swap
    · exact fun _ => nofun
    simp only [toldOf, Option.toList, List.cons_append, List.nil_append, List.map, b2, d2, d1, b1]
    refine ⟨by simp, fun w hw => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    change _ = c.plan.publics.val.length ∨ _ = c.plan.publics.val.length + 1 at hw
    change _ ∧ _ < c.plan.publics.val.length + 1 + 1
    omega
  case claim f =>
    have a := After.need (R 1 (by omega)) (Shaped c f ∧ (head c f).ring = .Bit ∧ (knownBy c f).val ≠ 0 ∧ Starred c f)
    refine (after_line (k := 0) a _ _ _ _ _ _ _ ?_).put ok p
    refine fun o _ => ⟨?_, nofun⟩
    have o := (refused_need.1 o).2
    rintro _ ⟨⟩ x hx'
    have e : x ∈ formWires f := by simpa using hx'
    have lt := (hx.2 x (mem_reads e)).1
    refine ⟨lt, ?_, fl.not x⟩
    obtain ⟨z1, -, z3, -⟩ := o.1 x e
    have wv : (word x).val = x := word_val (by have := h.lengths.1; have := h.small; omega)
    simp only [Here, wire, wv, z1, o.2.1, slotOf_bit, or_self] at z3
    exact z3
  case tie w =>
    refine ⟨p.wires, p.told, p.sums, p.masks, p.lines, p.spread, fun t ht v hv => ?_, p.blinds⟩
    rw [show (tie w c).2.plan.ties.val = _ from snoc_val _ (by have := (R 1 (by omega)).2.2.2.2.1; omega)] at ht
    rcases List.mem_append.1 ht with o | o
    · exact p.ties t o v hv
    · rw [List.mem_singleton.1 o, vec_val (by simp), List.mem_singleton] at hv
      subst hv
      exact ⟨hx.1, (refused_need.1 ok).2.2⟩
  case sourceInAll count =>
    have := h.slots_le
    exact (after_loop (k := 0) _ 1 (fun _ => True) (fun a c k _ r => ⟨(after_apart r ..).1, trivial⟩) _ trivial
      (R _ (by simp; omega))).1.put ok p
  case sourceUp count =>
    have a := after_drawnAs (k := 1) (R 2 (by omega)) .Source .All (zRing 17) count .Up c.slot false
    exact (a.trans (after_second (k := 0) a.room ..)).put ok p
  case sourceDown count =>
    have a := after_drawnAs (k := 1) (R 2 (by omega)) .Source .All .P count .Down c.slot true
    exact (a.trans (after_second (k := 0) a.room ..)).put ok p
  case sourceSmall count =>
    have := h.slots_le
    have a : After c (inSlotsAs c (zRing 17) count .Small true c.plan.terms.slots.val).2 2 :=
      (after_loop (k := 2) _ 1 (fun _ => True) (fun a c k _ r => ⟨after_apartAs r .., trivial⟩) _ trivial (R _ (by simp; omega))).1
    simp only [sourceSmall_eq] at ok ⊢
    have b := after_second (k := 1) a.room (inSlotsAs c (zRing 17) count .Small true c.plan.terms.slots.val).1[0]! .P false
    exact ((a.trans b).trans (after_second (k := 0) b.room ..)).put ok p
  case low a => exact (after_low (R 1 (by omega)) hx.1).1.put ok p
  case keepUnder f U t w => exact (after_under (k := 0) (R 5 (by omega)) fl hx.1 U t hx.2.1).put ok p
  all_goals exact ⟨p.1, p.2, p.3, p.4, p.5, p.6, p.7, p.8⟩

theorem call_flat (h : Sound c n) (fl : Flat c) (x : Call) : Flat (x.next c) := by
  have add : ∀ (d : Program) ring count f w u s rule, d.plan.lines = c.plan.lines → Flat (addLine ring count f w u (some s) rule d) := by
    intro d ring count f w u s rule e L hL
    rw [addLine_lines, e, snoc_val _ (by have := h.room.2.2.2.1; omega)] at hL
    exact (List.mem_append.1 hL).elim (fl L) fun o => by rw [List.mem_singleton.1 o]; nofun
  cases x <;> simp only [Call.next]
  case keep f U t => exact add _ _ _ _ _ _ _ _ rfl
  case «open» f U t => exact add _ _ _ _ _ _ _ _ rfl
  case claim f => exact add _ _ _ _ _ _ _ _ rfl
  case paired count => unfold paired; dsimp only; split <;> exact fl
  case sourceInAll count =>
    obtain ⟨N, R, b, e⟩ := inSlots_frame c count c.plan.terms.slots.val
    rw [sourceInAll_eq]; dsimp only; rw [e]; exact fl
  case keepUnder f U t w => simp only [keepUnder]; exact add _ _ _ _ _ _ _ _ rfl
  case sourceUp k => obtain ⟨N, R, b, e⟩ := twofold_frame c k (.inl rfl); rw [e]; exact fl
  case sourceDown k => obtain ⟨N, R, b, e⟩ := twofold_frame c k (.inr (.inl rfl)); rw [e]; exact fl
  case sourceSmall k => obtain ⟨N, R, b, e⟩ := twofold_frame c k (.inr (.inr rfl)); rw [e]; exact fl
  all_goals exact fl

theorem Built.put (h : Built c n) : Flat c ∧ (c.refused = false → Put c.plan ∧
    (c.plan.parties.folds = true ∨ 3 * c.plan.terms.f.val < card c.plan.parties.preparers)) := by
  induction h with
  | new t p m _ _ _ =>
    refine ⟨by simp [Flat, Build.new], fun ok => ?_⟩
    have y : _ ∧ _ := of_decide_eq_true (by simpa only [Build.new, Bool.not_eq_false'] using ok)
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, y.2.2.2.2.2.2.1⟩ <;> simp [Build.new, Spread]
  | pack _ _ ih => exact ih
  | call x b hx h1 h2 ih =>
    have e := May.extends ⟨_, b, hx, h1.trans_lt h2⟩
    refine ⟨call_flat b.sound ih.1 x, fun ok => ?_⟩
    obtain ⟨a, d⟩ := ih.2 (e.refused ok)
    exact ⟨call_put b.sound ih.1 x hx ok a, by rw [e.fixed.1, e.fixed.2]; exact d⟩

end Refine.SeedEngine.Batch.Build
