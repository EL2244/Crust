import CoordinatorProg.DisputeCoordEdit
/-! The steps of a dispute. -/
namespace Threshold.JPf
open E2E hiding Vec Head PartySlot
open E2E.RO Fields Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Moulin.Out Threshold.Num Threshold.JCode Threshold.Code Classical
variable (O : Oracle) {c : Case} {D : DisputeCoord} {pub : Vec}

theorem cn_count (a : Vec) (v : Nat) (hs : a.size ≤ 128) : h_count.Does O [v] [a] fun r _ =>
    r = ((List.range a.size).filter (rd a · = v)).length ∧ r ≤ 128 := by
  vc_start
  vc
  vc_for c = ((List.range l).filter (rd a · = v)).length ∧ c ≤ l
  · exact ⟨rfl, Nat.le_refl _⟩
  · obtain ⟨i1, i2⟩ := inv
    vc
    have := bit_le (p := rd a l = v)
    refine ⟨?_, by omega⟩
    rw [List.range_succ, List.filter_append, List.length_append, ← i1, hc]
    by_cases z : rd a l = v <;> simp [z, bit]
  · vc
    exact ⟨inv.1, by omega⟩
def CAsks (a u : Vec) (s x y z : Nat) : Prop := u.size = a.size ∧ Bnd u 256 ∧ rd u 1 = s ∧ rd u 514 = bit (s = 4) ∧
  (∀ l, l < 128 → rd u (256 + l) = bit ((x ≤ l ∧ l < y) ∧ l ≠ z) ∧ rd u (772 + l) = bit ((x ≤ l ∧ l < y) ∧ l ≠ z)) ∧
  ∀ n, n ≠ 1 → n ≠ 514 → n < 256 ∨ (384 ≤ n ∧ n < 772) ∨ 900 ≤ n → rd u n = rd a n
theorem cn_ask (pub : Vec) (s a b x : Nat) (hs : pub.size = 2 ^ 20) (bp : Bnd pub 256) (h4 : s ≤ 4) :
    h_ask.Does O [s, a, b, x] [pub] fun _ out => CAsks pub (out 0) s a b x := by
  vc_start
  vc
  vc_for Bnd pub 256 ∧ (∀ k, k < l → rd pub (256 + k) = bit ((a ≤ k ∧ k < b) ∧ k ≠ x) ∧ rd pub (772 + k) = bit ((a ≤ k ∧ k < b) ∧ k ≠ x)) ∧
    ∀ n, n < 256 ∨ (384 ≤ n ∧ n < 772) ∨ 900 ≤ n → rd pub n = rd pub₀ n
  · exact ⟨(bp.wr (by omega)).wr (Nat.lt_of_le_of_lt bit_le (by decide)), nofun, fun _ _ => rfl⟩
  · obtain ⟨i1, i2, i3⟩ := inv
    vc
    have q : bit ((a ≤ l ∧ l < b) ∧ l ≠ x) < 256 := Nat.lt_of_le_of_lt bit_le (by decide)
    refine ⟨(i1.wr q).wr q, fun k hk => ?_, fun n z => by rw [rd_wr_ne (by omega), rd_wr_ne (by omega), i3 n z]⟩
    by_cases e : k = l
    · rw [e, rd_wr_ne (by omega), rd_wr_same (by omega), rd_wr_same (by rw [size_wr]; omega)]; exact ⟨rfl, rfl⟩
    · rw [rd_wr_ne (by omega), rd_wr_ne (by omega), rd_wr_ne (by omega), rd_wr_ne (by omega)]; exact i2 k (by omega)
  · obtain ⟨i1, i2, i3⟩ := inv
    vc
    exact ⟨by omega, i1, by rw [i3 _ (by omega), rd_wr_ne (by omega), rd_wr_same (by omega)],
      by rw [i3 _ (by omega), rd_wr_same (by rw [size_wr]; omega)], i2, fun n z1 z2 z => by rw [i3 n z, rd_wr_ne z2, rd_wr_ne z1]⟩
theorem cn_bit {p q : Prop} {_ : Decidable p} {_ : Decidable q} (h : p ↔ q) : bit p = (decide q).toNat := by
  by_cases z : q <;> simp [bit, h, z]
theorem CRep.asked {a' u : Vec} {s x y z : Nat} (h : CRep c D pub) (A : CAsks a' u s x y z) (lt : Nat → Bool) (p : Nat → Prop)
    (hs : a'.size = pub.size) (e : ∀ n, n < 644 ∨ 772 ≤ n → rd a' n = rd pub n) (hl : ∀ l, l < 128 → rd a' (644 + l) = (lt l).toNat)
    (hp : ∀ l, l < 128 → ((x ≤ l ∧ l < y) ∧ l ≠ z ↔ p l)) (k1 : ∀ l, p l → (s = 1 ∧ l = c.i) ∨ (s = 2 ∧ l < c.N ∧ l ≠ c.i) ∨
      (s = 3 ∧ c.st ≠ none ∧ l = DisputeCoord.aim c c.i)) (k2 : s = 2 ∨ s = 3 → D.notes ≠ none) (k3 : s ≠ 4 → ∀ l, lt l = false) (k4 : s ≤ 4)
    (k5 : s ≤ 1 → D.step ≤ 1) : CRep c { D.ask s p with late := lt } u := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := A
  refine h.flags (a1.trans hs) a2 (fun n _ _ => (a6 n (by omega) (by omega) (by omega)).trans (e n (by omega))) ⟨rfl, rfl, rfl, rfl⟩
    ⟨fun l w => k1 l (w.elim of_decide_eq_true of_decide_eq_true), ⟨k2, h.ok.notes.2⟩, k3, k4, h.ok.lens.2⟩ k5 ⟨a3, a4.trans (cn_bit Iff.rfl)⟩ fun l w => ?_
  obtain ⟨-, m2, -, -, m5⟩ := h.marks l w
  exact ⟨(a5 l w).1.trans (cn_bit (hp l w)), (a6 _ (by omega) (by omega) (by omega)).trans ((e _ (by omega)).trans m2),
    (a6 _ (by omega) (by omega) (by omega)).trans (hl l w), (a5 l w).2.trans (cn_bit (hp l w)),
    (a6 _ (by omega) (by omega) (by omega)).trans ((e _ (by omega)).trans m5)⟩
theorem CRep.ask {u : Vec} {s x y z : Nat} (h : CRep c D pub) (h4 : D.step ≠ 4) (A : CAsks pub u s x y z) (p : Nat → Prop)
    (hp : ∀ l, l < 128 → ((x ≤ l ∧ l < y) ∧ l ≠ z ↔ p l)) (k1 : ∀ l, p l → (s = 1 ∧ l = c.i) ∨ (s = 2 ∧ l < c.N ∧ l ≠ c.i) ∨
      (s = 3 ∧ c.st ≠ none ∧ l = DisputeCoord.aim c c.i)) (k2 : s = 2 ∨ s = 3 → D.notes ≠ none) (k4 : s ≤ 4)
    (k5 : s ≤ 1 → D.step ≤ 1) : CRep c (D.ask s p) u :=
  h.asked A D.late p rfl (fun _ _ => rfl) (fun l w => (h.marks l w).2.2.1) hp k1 k2 (fun _ => h.ok.late h4) k4 k5
theorem cn_said (h : CRep c D pub) (v : Nat) :
    ((List.range (slice pub 900 c.N).size).filter (rd (slice pub 900 c.N) · = v)).length = DisputeCoord.count c D v := by
  have sz := h.fix.size
  have n := h.fix.ok.1
  rw [size_slice (by omega), DisputeCoord.count]
  refine congrArg _ (List.filter_congr fun l w => ?_)
  have w := List.mem_range.1 w
  rw [rd_slice_lt w, (h.marks l (by omega)).2.2.2.2]
theorem cn_zero {b : Bool} : b.toNat = 0 ↔ ¬ b = true := by cases b <;> simp
theorem cn_step (h : CRep c D pub) (h4 : D.step ≠ 4) : h_step.Does O [] [pub] fun _ out => CRep c (D.next c true) (out 0) := by
  have sz := h.fix.size
  have bp := h.fix.bnd
  obtain ⟨n1, n2, n3, n4⟩ := h.fix.ok
  obtain ⟨-, p2, p3, p4, p5, -⟩ := h.fix.par
  vc_start
  vc_step 4
  obtain rfl : s = D.step := hs.trans h.top.1
  obtain rfl : n = c.N := hn.trans p3
  obtain rfl : i = c.i := hi.trans p4
  obtain rfl : j = DisputeCoord.aim c c.i := hj.trans p5
  vc_call (cn_count O (slice pub 900 c.N) 1 (by rw [size_slice (by omega)]; omega))
  vc_call (cn_count O (slice pub 900 c.N) 2 (by rw [size_slice (by omega)]; omega))
  rw [cn_said h] at h_h_count h_h_count_0
  obtain ⟨rfl, b1⟩ := h_h_count_0
  obtain ⟨rfl, b2⟩ := h_h_count
  have kd := h.fix.kind
  have md : rd pub 512 = 1 ↔ D.notes ≠ none := by rw [h.top.2.1]; cases D.notes <;> simp
  obtain ⟨mj, nj, -, -, sj⟩ := h.marks (DisputeCoord.aim c c.i) (by omega)
  have ni := (h.marks c.i (by omega)).2.1
  have go : ¬ (D.step = 4 ∨ ¬ true = true ∧ ∃ l, l < c.N ∧ D.opn l = true) := fun z => z.elim h4 fun z => z.1 rfl
  have no : ∀ l, l < 128 → ((0 ≤ l ∧ l < 0) ∧ l ≠ 128 ↔ False) := fun l _ => ⟨fun z => by omega, False.elim⟩
  unfold DisputeCoord.next
  dsimp only
  vc_split
  · vc_call (cn_ask O pub 1 c.i (c.i + 1) 128 sz bp (by decide))
    vc
    rw [if_pos hc]
    exact h.ask h4 h_h_ask _ (fun l _ => by omega) (fun l w => .inl ⟨rfl, w⟩) (by omega) (by decide) (by omega)
  rw [if_neg hc, if_neg go]
  vc_split
  · vc_call (cn_ask O pub 2 0 c.N c.i sz bp (by decide))
    vc
    rw [if_pos hc.1, if_neg (md.1 hc.2)]
    exact h.ask h4 h_h_ask _ (fun l _ => by omega) (fun l w => .inr (.inl ⟨rfl, w⟩)) (fun _ => md.1 hc.2) (by decide) (by omega)
  have s1 := hc
  vc_split
  · vc_call (cn_ask O pub 3 (DisputeCoord.aim c c.i) (DisputeCoord.aim c c.i + 1) 128 sz bp (by decide))
    vc
    obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := hc
    have c3 : c.st ≠ none := fun z => c3 (kd.2 z)
    rw [if_neg (by omega), if_neg (by omega), if_pos ⟨c1, c3, cn_zero.1 (mj ▸ c4)⟩]
    exact h.ask h4 h_h_ask _ (fun l _ => by omega) (fun l w => .inr (.inr ⟨rfl, c3, w⟩)) (fun _ => h.ok.notes.1 (.inl c1)) (by decide) (by omega)
  have s2 := hc
  vc_split
  · vc_step 1
    vc_call (cn_ask O _ 4 0 0 128 (size_wr.trans sz) (bp.wr (by decide)) (by decide))
    vc
    rw [if_neg (by omega), if_pos (by omega)]
    exact (h.brand (by omega)).ask h4 h_h_ask _ no nofun (by omega) (by decide) (by omega)
  have s3 := hc
  have s4 : ¬ (D.step = 2 ∧ c.st ≠ none ∧ ¬ D.opn (DisputeCoord.aim c c.i) = true) := fun z =>
    s2 ⟨⟨⟨z.1, by omega⟩, fun y => z.2.1 (kd.1 y)⟩, mj.trans (cn_zero.2 z.2.2)⟩
  vc_split
  · vc_step 3
    obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := hc
    vc_call (cn_ask O _ 4 0 0 128 (size_wr.trans (size_wr.trans sz))
      ((bp.wr (Nat.lt_of_le_of_lt bit_le (by decide))).wr (by decide)) (by decide))
    vc
    rw [if_neg c1, if_neg (by omega), if_neg s4,
      if_neg fun z => z.elim (fun y => c2 (kd.2 y)) fun z => z.elim (cn_zero.1 (ni ▸ c3)) (cn_zero.1 (nj ▸ c4))]
    refine h.asked h_h_ask _ _ (size_wr.trans size_wr) (fun n _ => by rw [rd_wr_ne (by omega), rd_wr_ne (by omega)]) (fun l w => ?_) no nofun
      (by omega) (fun z => absurd rfl z) (by decide) (by omega)
    by_cases e : l = DisputeCoord.aim c c.i
    · rw [decide_eq_true (.inl e), e, rd_wr_same (by rw [size_wr]; omega)]; rfl
    rw [rd_wr_ne (by omega)]
    by_cases e' : l = c.i
    · rw [e', rd_wr_same (by omega), sj, hf, p2]
      exact cn_bit ⟨fun z => .inr ⟨rfl, z⟩, fun z => (z.resolve_left (e' ▸ e)).2⟩
    · rw [rd_wr_ne (by omega), (h.marks l w).2.2.1, h.ok.late h4, decide_eq_false fun z => z.elim e fun z => e' z.1]
  · vc_step 1
    vc_call (cn_ask O _ 4 0 0 128 sz bp (by decide))
    vc
    have r := h.ask h4 h_h_ask _ no nofun (by omega) (by decide) (by omega)
    by_cases e : D.step = 1
    · rw [if_pos e, if_pos (Classical.byContradiction fun z => s1 ⟨e, md.2 z⟩)]; exact r
    rw [if_neg e, if_neg (by omega), if_neg s4, if_pos]
    · exact r
    refine Classical.byContradiction fun z => hc ⟨⟨⟨e, fun y => z (.inl (kd.1 y))⟩, ni.trans (cn_zero.2 fun y => z (.inr (.inl y)))⟩,
      nj.trans (cn_zero.2 fun y => z (.inr (.inr y)))⟩
theorem cn_report (h : CRep c D pub) : (slice pub 512 516).toList = D.report := by
  have sz := h.fix.size
  obtain ⟨-, -, -, -, -, -, p1, p2⟩ := h.fix.par
  have t : ∀ o (g : Nat → Nat), o ≤ 900 → (∀ l, l < 128 → rd pub (o + l) = g l) → (slice pub o 128).toList = tab 128 g := fun o g _ e => by
    rw [toList_slice_map (by omega)]; exact List.map_congr_left fun l w => e l (List.mem_range.1 w)
  rw [show 516 = 4 + 128 + 128 + 128 + 128 from rfl, toList_slice_add, toList_slice_add, toList_slice_add, toList_slice_add,
    t _ _ (by omega) fun l w => (h.marks l w).2.1, t _ _ (by omega) fun l w => (h.marks l w).2.2.1, t _ _ (by omega) fun l w => (h.marks l w).2.2.2.1,
    t _ _ (by omega) fun l w => (h.marks l w).2.2.2.2, toList_slice_map (by omega), DisputeCoord.report, ← h.top.2.1, ← h.top.2.2]
  show [rd pub 512, rd pub 513, rd pub 514, rd pub 515] ++ _ ++ _ ++ _ ++ _ = _
  rw [p1, p2]
theorem cn_open (h : CRep c D pub) :
    ((List.range (slice pub 256 c.N).size).filter (rd (slice pub 256 c.N) · = 1)).length = 0 ↔ ¬ ∃ l, l < c.N ∧ D.opn l = true := by
  have sz := h.fix.size
  have n := h.fix.ok.1
  rw [size_slice (by omega), List.length_eq_zero_iff, List.filter_eq_nil_iff]
  refine ⟨fun z ⟨l, w, e⟩ => z l (List.mem_range.2 w) ?_, fun z l w e => z ⟨l, List.mem_range.1 w, ?_⟩⟩
  · rw [rd_slice_lt w, (h.marks l (by omega)).1, e]; rfl
  · have w := List.mem_range.1 w
    rw [rd_slice_lt w, (h.marks l (by omega)).1] at e
    revert e; cases D.opn l <;> simp
theorem cn_same {b : Bool} (h : COk c D) : (D.step ≠ 4 ∧ ((¬ ∃ l, l < c.N ∧ D.opn l = true) ∨ b = true) → D.next c b = D.next c true) ∧
    (¬ (D.step ≠ 4 ∧ ((¬ ∃ l, l < c.N ∧ D.opn l = true) ∨ b = true)) → D.next c b = D) := by
  unfold DisputeCoord.next
  dsimp only
  refine ⟨fun z => ?_, fun z => ?_⟩
  · rw [if_neg (c := D.step = 4 ∨ ¬ b = true ∧ _) fun y => y.elim z.1 fun y => z.2.elim (· y.2) y.1,
      if_neg (c := D.step = 4 ∨ ¬ true = true ∧ _) fun y => y.elim z.1 fun y => y.1 rfl]
  · rw [if_neg fun y => z ⟨by omega, .inl fun ⟨l, _, w⟩ => by have := h.calls l (.inl w); omega⟩, if_pos]
    exact Classical.byContradiction fun y => z ⟨fun w => y (.inl w), Classical.byContradiction fun w =>
      y (.inr ⟨fun v => w (.inr v), Classical.byContradiction fun v => w (.inl v)⟩)⟩
theorem cn_some {cs : Case} (s : Store) (sec inp e : Vec) (b : Nat) (h : CRep cs D pub) (hi : inp.size = 1 ∧ rd inp 0 = b) (bi : Bnd inp 256) :
    h_next.Gives O [pub, sec, inp, e, e, e] fun l => Out.Did s l (D.next cs (b = 1)).report (RepC (some (cs, D.next cs (b = 1)))) := by
  have sz := h.fix.size
  have bp := h.fix.bnd
  have n := h.fix.ok.1
  obtain ⟨p0, -, p3, -⟩ := h.fix.par
  obtain ⟨si, rfl⟩ := hi
  have sm := cn_same (b := decide (rd inp 0 = 1)) h.ok
  rw [decide_eq_true_iff, ← cn_open h, ← h.top.1, ← p3] at sm
  vc_start
  vc_step 1
  · omega
  vc_step 1
  vc_call (cn_count O (slice pub 256 (rd pub 3)) 1 (by rw [size_slice (by omega)]; omega))
  rw [← h_h_count.1] at sm
  vc_split
  · rw [sm.1 hc]
    vc_call (cn_step O h (h.top.1 ▸ hc.1))
    vc
    rw [cn_report h_h_step]
    exact ce_did h_h_step []
  · rw [sm.2 hc]
    vc
    rw [cn_report h]
    exact ce_did h []
theorem cn_none (s : Store) (pub sec inp e : Vec) (h : RepC none (pub.toList, sec.toList)) :
    h_next.Gives O [pub, sec, inp, e, e, e] fun l => Out.Did s l [0, 0, 1] (RepC none) := by
  obtain ⟨sz, bp, p0⟩ : pub.size = 2 ^ 20 ∧ Bnd pub 256 ∧ rd pub 0 = 0 := ce_none h
  vc_start
  vc_step 1
  · vc
    rw [show (wr (Lang.zeros 3) 2 1).toList = [0, 0, 1] by decide +kernel]
    exact did_of [] h
  · omega
theorem disputeCoord_next (O : Oracle) (x : Option (Case × DisputeCoord)) (z : Store) (b : Nat) (h : RepC x z) (hb : b < 256) :
    let y := x.map fun x => (x.1, x.2.next x.1 (b = 1))
    Out.Did z (marks O h_next [z.1, z.2, [b], [], [], []]) (y.elim [0, 0, 1] (·.2.report)) (RepC y) := by
  cases x with
  | none => exact Proc.Gives.marks (ins := [z.1, z.2, [b], [], [], []]) rfl (cn_none O z z.1.toArray z.2.toArray #[b] #[] h)
  | some x =>
    exact Proc.Gives.marks (ins := [z.1, z.2, [b], [], [], []]) rfl (cn_some O z z.2.toArray #[b] #[] b h ⟨rfl, rfl⟩
      (Bnd.toArray (l := [b]) (by decide) fun _ m => List.mem_singleton.1 m ▸ hb))
end Threshold.JPf
