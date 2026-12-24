import Refine.Frazil.Proof.Joined.Plan.Places
/-! # A program that breaks no rule -/
noncomputable section
namespace Refine.Frazil.Joined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Refine.SeedEngine Refine.SeedEngine.Batch Classical
open seed_engine.program (Plan Program Wire Public Form Node Shown Step Region Line)
open Refine.SeedEngine.Batch.Build (word vec snoc Built Extends Has May Call readyOf)
variable {c c' c'' : Program} {n m : ℕ}

/-- The wires that read w modulo 2. -/
def lows (P : Plan) (w : Wire) : ℕ := (P.nodes.val.filter (·.op = .Low w)).length
/-- No row reads w but its opened square. -/
def Square (L : Line) : Prop := L.public.isSome ∧ ∃ x, L.form.products.val = [(x, x)] ∧ L.form.linear = some x ∧ L.form.star = none
def Squared (P : Plan) (w : Wire) : Prop := ∀ L ∈ P.lines.val, w.val ∈ reads L.form → Square L
/-- A wire modulo 2^n that the caller does not give. -/
def Own (P : Plan) (w : ℕ) : Prop := w < P.nodes.val.length ∧ Build.Binary (node P w).ring ∧ (node P w).op ≠ .Given
def Fresh (P : Plan) (w : Wire) : Prop := Own P w.val ∧ lows P w = 0 ∧ Squared P w
/-- A drawn wire modulo 2^n reads numbers. -/
def Numbers (P : Plan) (x : Node) : Prop := ∀ r a m, x.op = .Drawn r a → x.ring = .Z m →
  r.val < P.regions.val.length ∧ ∃ b, (region P r.val).unit = .Number b
def Units (P P' : Plan) : Prop := ∀ r < P.regions.val.length, r < P'.regions.val.length ∧ (region P' r).unit = (region P r).unit
theorem Units.same {P P' : Plan} (e : P'.regions = P.regions) : Units P P' := fun _ h => ⟨e ▸ h, by simp only [region, e]⟩
theorem Units.numbers {P P' : Plan} (u : Units P P') {x} (h : Numbers P x) : Numbers P' x := fun r a m e e' =>
  let ⟨p, b, q⟩ := h r a m e e'; ⟨(u _ p).1, b, (u _ p).2.trans q⟩
/-- No rule is broken so far. All of n holders prepare, and the check ring has b bits. -/
structure Clean (b : ℕ) (c : Program) : Prop where
  ok : c.refused = false
  rounds : (∀ s ∈ c.plan.steps.val, s.round.val ≤ 180 ∧ ∀ v, s.kind ≠ .Loose v) ∧ ∀ x ∈ c.plan.nodes.val, x.ready.val ≤ 180 ∧ x.op ≠ .Zero
  once : ∀ s ∈ c.plan.steps.val, ∀ a ∈ s.mask, ∀ w, (node c.plan a.val).op = .Low w → Own c.plan w.val ∧ lows c.plan w = 1 ∧ Squared c.plan w
  widths : ∀ L ∈ c.plan.lines.val, ∀ n, L.ring = .Z n → n.val ≤ b
  known : (∀ L ∈ c.plan.lines.val, ∀ w ∈ reads L.form, w < c.plan.nodes.val.length) ∧
    ∀ x ∈ c.plan.nodes.val, ∀ w, x.op = .Low w → w.val < c.plan.nodes.val.length
  numbers : ∀ x ∈ c.plan.nodes.val, Numbers c.plan x
  sizes : c.plan.lines.val.length ≤ c.plan.steps.val.length ∧ c.plan.numbers.val = []
/-- c' goes on from c in its slot, and reads modulo 2 no wire of c but those in J. -/
structure Calm (J : Wire → Prop) (c c' : Program) : Prop where
  goes : Goes c c'
  slot : c'.slot = c.slot
  squared : ∀ w, Own c.plan w.val → Squared c.plan w → Squared c'.plan w
  lows : ∀ w, w.val < c.plan.nodes.val.length → ¬ J w → lows c'.plan w = lows c.plan w
  lines : c.plan.lines.val ≠ [] → c'.plan.lines.val ≠ []
abbrev Still := Calm fun _ => False
theorem Grows.own {P P' : Plan} (g : Grows P P') {w} (h : Own P w) : Own P' w := by
  obtain ⟨a, b, -⟩ := g.node w h.1
  exact ⟨a, by rw [b]; exact h.2.1, by rw [b]; exact h.2.2⟩
theorem Calm.refl (J) (c : Program) : Calm J c c := ⟨.refl c, rfl, fun _ _ h => h, fun _ _ _ => rfl, id⟩
theorem Calm.trans {J} (a : Calm J c c') (b : Calm J c' c'') : Calm J c c'' :=
  ⟨a.goes.trans b.goes, b.slot.trans a.slot, fun w o h => b.squared w (a.goes.grows.own o) (a.squared w o h),
    fun w o j => (b.lows w (o.trans_le a.goes.1.nodes.1) j).trans (a.lows w o j), fun h => b.lines (a.lines h)⟩
theorem Calm.weaken {J J'} (a : Calm J c c') (h : ∀ w : Wire, w.val < c.plan.nodes.val.length → J w → J' w) : Calm J' c c' :=
  ⟨a.goes, a.slot, a.squared, fun w o j => a.lows w o fun t => j (h w o t), a.lines⟩
theorem Calm.any {J} (a : Still c c') : Calm J c c' := a.weaken fun _ _ => False.elim
theorem Calm.fresh {J w} (a : Calm J c c') (h : Fresh c.plan w) (j : ¬ J w) : Fresh c'.plan w :=
  ⟨a.goes.grows.own h.1, (a.lows w h.1.1 j).trans h.2.1, a.squared w h.1 h.2.2⟩
/-- The wire lies in the present slot and may be read. -/
def Near (c : Program) (w : ℕ) : Prop := w < c.plan.nodes.val.length ∧ (node c.plan w).slot = Build.slotOf c (node c.plan w).ring ∧ (node c.plan w).sealed = false
theorem slotOf_eq (e : c'.slot = c.slot) (r) : Build.slotOf c' r = Build.slotOf c r := by unfold Build.slotOf; rw [e]
theorem Calm.near {J w} (a : Calm J c c') (h : Near c w) : Near c' w := by
  obtain ⟨x, y, -⟩ := a.goes.grows.node w h.1
  exact ⟨x, by rw [y, slotOf_eq a.slot]; exact h.2.1, by rw [y]; exact h.2.2⟩
theorem lows_add {ns} (e : c'.plan.nodes.val = c.plan.nodes.val ++ ns) (w : Wire) :
    lows c'.plan w = lows c.plan w + (ns.filter (·.op = .Low w)).length := by simp [lows, e]
theorem node_old {ns} (e : c'.plan.nodes.val = c.plan.nodes.val ++ ns) {w} (h : w < c.plan.nodes.val.length) : node c'.plan w = node c.plan w := by
  simp [node, e, List.getElem?_append_left h]

/-- One call that adds wires, places and rows. A new wire may read j modulo 2, and a new place may use it as its mask, if j is fresh. -/
theorem Clean.next {b ns us ss ls} {j : Option Wire} (h : Clean b c) (S : St c n) (g : Goes c c') (A : Adds c c' ns us ss)
    (hl : c'.plan.lines.val = c.plan.lines.val ++ ls) (slot : c'.slot = c.slot) (ok : c'.refused = false) (num : c'.plan.numbers = c.plan.numbers)
    (units : Units c.plan c'.plan ∧ ∀ x ∈ ns, Numbers c'.plan x) (len : ls.length ≤ ss.length)
    (hs : ∀ s ∈ ss, s.round.val ≤ 180 ∧ ∀ v, s.kind ≠ .Loose v) (hn : ∀ x ∈ ns, x.ready.val ≤ 180 ∧ x.op ≠ .Zero)
    (low : ∀ w, (ns.filter (·.op = .Low w)).length = if j = some w then 1 else 0)
    (fresh : ∀ w ∈ j, w.val < c.plan.nodes.val.length ∧ lows c.plan w = 0)
    (mask : ∀ s ∈ ss, ∀ a ∈ s.mask, ∀ w, (node c'.plan a.val).op = .Low w → j = some w ∧ Fresh c.plan w)
    (rows : ∀ L ∈ ls, (∀ n, L.ring = .Z n → n.val ≤ b) ∧ ∀ w ∈ reads L.form, w < c.plan.nodes.val.length ∧ (Own c.plan w → Square L)) :
    Clean b c' ∧ Calm (j = some ·) c c' := by
  have sq (w : Wire) (o : Own c.plan w.val) (t : Squared c.plan w) : Squared c'.plan w := fun L hL r => by
    rw [hl] at hL
    exact (List.mem_append.1 hL).elim (fun m => t L m r) fun m => ((rows L m).2 _ r).2 o
  have lw (w : Wire) : lows c'.plan w = lows c.plan w + if j = some w then 1 else 0 := by rw [lows_add A.nodes, low]
  have le : c.plan.nodes.val.length ≤ c'.plan.nodes.val.length := g.1.nodes.1
  refine ⟨⟨ok, ⟨fun s m => ?_, fun x m => ?_⟩, fun s m a ha w e => ?_, fun L m => ?_, ⟨fun L m w r => ?_, fun x m w e => ?_⟩, fun x m => ?_, ?_, num ▸ h.sizes.2⟩,
    g, slot, sq, fun w _ t => by rw [lw, if_neg t]; rfl, fun t => by simp [hl, t]⟩
  · rw [A.steps] at m; exact (List.mem_append.1 m).elim (h.rounds.1 s) (hs s)
  · rw [A.nodes] at m; exact (List.mem_append.1 m).elim (h.rounds.2 x) (hn x)
  · rw [A.steps] at m
    rcases List.mem_append.1 m with m | m
    · rw [node_old A.nodes (S.masks s m a ha)] at e
      obtain ⟨o, l, t⟩ := h.once s m a ha w e
      refine ⟨g.grows.own o, ?_, sq w o t⟩
      rw [lw, if_neg fun c => by have := (fresh w c).2; omega]; exact l
    · obtain ⟨e, f⟩ := mask s m a ha w e
      exact ⟨g.grows.own f.1, by rw [lw, if_pos e, f.2.1], sq w f.1 f.2.2⟩
  · rw [hl] at m; exact (List.mem_append.1 m).elim (h.widths L) fun m => (rows L m).1
  · rw [hl] at m; exact (List.mem_append.1 m).elim (fun m => (h.known.1 L m w r).trans_le le) fun m => ((rows L m).2 w r).1.trans_le le
  · rw [A.nodes] at m
    rcases List.mem_append.1 m with m | m
    · exact (h.known.2 x m w e).trans_le le
    · have : 0 < (ns.filter (·.op = .Low w)).length := List.length_pos_of_mem (List.mem_filter.2 ⟨m, by simpa using e⟩)
      rw [low] at this
      exact (fresh w (by by_contra c; rw [if_neg (show ¬ j = some w from c)] at this; omega)).1.trans_le le
  · rw [A.nodes] at m; exact (List.mem_append.1 m).elim (fun m => units.1.numbers (h.numbers x m)) (units.2 x)
  · have := h.sizes.1
    rw [hl, A.steps, List.length_append, List.length_append]; omega
/-- A new wire is fresh. -/
theorem Clean.fresh {b} (h : Clean b c') {w : Wire} (o : Own c'.plan w.val) (k : Clean b c) (new : c.plan.nodes.val.length ≤ w.val)
    (hl : c'.plan.lines.val = c.plan.lines.val) {ns} (e : c'.plan.nodes.val = c.plan.nodes.val ++ ns) (low : ∀ x ∈ ns, x.op ≠ .Low w) :
    Fresh c'.plan w := by
  refine ⟨o, List.length_eq_zero_iff.2 (List.filter_eq_nil_iff.2 fun x m t => ?_), fun L m r => ?_⟩
  · rw [e] at m
    rcases List.mem_append.1 m with m | m
    · have := k.known.2 x m w (by simpa using t); omega
    · exact low x m (by simpa using t)
  · have := k.known.1 L (hl ▸ m) _ r; omega

/-- The units after a draw. -/
theorem drawn_units (h : St c n) (hn : n + 4 < 2 ^ 31) (u ring count sealed) (p : Prop) (y := seed_engine.program.Family.All) :
    let a := Build.drawn u y ring count sealed (Build.need c p)
    Units c.plan a.2.plan ∧ ∀ x, a.2.plan.nodes.val = c.plan.nodes.val ++ [x] → Numbers a.2.plan x := by
  have := h.lengths
  intro a
  let G : Region := ⟨u, y, Build.unitOf ring, Build.slotOf c ring, 0#u32, (0#usize, 0#usize), none, false, 0#usize, 0#usize⟩
  let all := c.plan.regions.val
  let r := (((List.range all.length).filter fun i => { all[i]! with len := 0#usize, start := 0#usize } = G).getLast?).getD all.length
  have hr : r < all.length ∧ all[r]!.unit = Build.unitOf ring ∨ r = all.length := by
    cases e : ((List.range all.length).filter fun i => { all[i]! with len := 0#usize, start := 0#usize } = G).getLast? with
    | none => exact .inr (by simp only [r, e]; rfl)
    | some i =>
      have m := List.mem_filter.1 (List.mem_of_getLast? e)
      have q := of_decide_eq_true m.2
      exact .inl (by simp only [r, e, Option.getD_some]; exact ⟨List.mem_range.1 m.1, congrArg (·.unit) q⟩)
  have al : all.length ≤ n := this.2.2.2
  have ev : a.2.plan.regions.val = (all ++ if r < all.length then [] else [G]).set r
      { all.getD r G with len := word ((all.getD r G).len.val + Build.room ring count.val) } :=
    vec_val (l := (all ++ if r < all.length then [] else [G]).set r _) (by simp only [List.length_set, List.length_append]; split <;> simp <;> omega)
  have nd : a.2.plan.nodes.val = c.plan.nodes.val ++ [⟨ring, count, 0#usize, Build.knows c y, false, Build.slotOf c ring, sealed, .Drawn (word r) (all.getD r G).len⟩] :=
    snoc_val (v := c.plan.nodes) (by omega)
  refine ⟨fun i hi => ⟨by rw [ev]; simp only [List.length_set, List.length_append]; exact hi.trans_le (Nat.le_add_right ..), ?_⟩, fun x e i j m e1 e2 => ?_⟩
  · have hi : i < all.length := hi
    rw [region, ev]
    by_cases q : i = r
    · subst q; simp [hi, region, all]
    · simp [hi, region, all, List.getElem?_set_ne (Ne.symm q), List.getElem?_append_left (show i < c.plan.regions.val.length from hi)]
  · obtain rfl : x = _ := by simpa [nd] using e.symm
    cases e1; cases e2
    have lt : r < (all ++ if r < all.length then [] else [G]).length := by rcases hr with hr | hr <;> simp [hr]
    have v : (word r).val = r := wval (by rcases hr with hr | hr <;> omega)
    rw [v, region, ev]
    refine ⟨by simpa using lt, word (if m.val ≤ 16 then 2 else if m.val ≤ 32 then 4 else 8), ?_⟩
    · rw [getElem!_pos _ _ (by simpa using lt), List.getElem_set_self]
      rcases hr with hr | hr
      · simpa [hr.1, Build.unitOf] using hr.2
      · simp [hr, G, Build.unitOf]

end Refine.Frazil.Joined
