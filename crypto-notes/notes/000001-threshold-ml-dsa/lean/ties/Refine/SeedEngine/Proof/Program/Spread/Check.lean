import Refine.SeedEngine.Proof.Program.Spread.Steps
/-! # The checks, with or without claims by slot -/
noncomputable section
namespace Refine.SeedEngine.Batch.Spread
open Aeneas Aeneas.Std Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
open Build hiding Built May finish outside check checked closed levelsOf Splits
open Code (Evenly)
open Code.Rows (claimed_lt claimed_le claimed_pos claimed_ne)
variable {c c' d e : Program} {n : ℕ} {small whole : Ring} {pack : ℕ}

/-- The fields of a check with claims by slot. B is the plan before all checks. -/
structure Apiece (B : Plan) (c : Program) (f : Folds) : Prop where
  lists : ∃ small pack levels, Pair small f.ring pack ∧ nats f.small.val = linesIn B small ∧ nats f.whole.val = linesIn B f.ring ∧
    nats f.blocks.val = blocks B small f.ring pack levels ∧ (f.split = true ↔ Splits B small f.ring pack) ∧
    (∃ i ∈ linesIn B small ++ linesIn B f.ring, slotAt B i ≠ 0) ∧
    f.by_slot.val.map (fun a => (step c.plan a.opens.val).slot.val) = claimed B small f.ring ∧ ∀ a ∈ f.by_slot.val,
      nats a.small.val = inSlot B (linesIn B small) (step c.plan a.opens.val).slot.val ∧
      nats a.whole.val = inSlot B (linesIn B f.ring) (step c.plan a.opens.val).slot.val
  kind : Kind' f.ring ∧ f.blocks.val ≠ [] ∧ f.tested.val = 1 ∧ f.further.val = []
  places : f.levels.val.length = f.blocks.val.length ∧ ∀ l < f.blocks.val.length,
    Hand c (nats f.levels.val)[l]! .Kept f.ring (2 * Check.blocks f l - 2) B.parties.wide (B.weighed.val + 1 + l)
  each : ∀ a ∈ f.by_slot.val, IsWire c.plan a.mask.val f.ring 1 ∧
    (∃ r, Hand c a.opens.val .Open f.ring 1 B.parties.narrow r ∧ B.weighed.val + f.blocks.val.length < r) ∧
    IsWire c.plan a.blinds.val f.ring (allTargets B).length ∧ IsWire c.plan a.common.val f.ring (allTargets B).length
  flow : f.last = none ∧ f.blinds ∈ f.by_slot.val.map (·.blinds) ∧ ∀ a ∈ f.by_slot.val,
    Stays c a.mask.val 0 ∧ From c.plan a.blinds.val .Blind ∧ From c.plan a.common.val .Blind
theorem Apiece.mono {B f} (x : Apiece B c f) (k : Core c) (G : Grown c c') : Apiece B c' f := by
  have g := G.ext
  have st (a) (ha : a ∈ f.by_slot.val) : step c'.plan a.opens.val = step c.plan a.opens.val :=
    let ⟨_, y, _⟩ := (x.each a ha).2.1; (g.step y.1).2
  obtain ⟨s, p, l, a1, a2, a3, a4, a5, a6, a7, a8⟩ := x.lists
  exact ⟨⟨s, p, l, a1, a2, a3, a4, a5, a6, (List.map_congr_left fun a ha => by rw [st a ha]).trans a7, fun a ha => st a ha ▸ a8 a ha⟩, x.kind,
    ⟨x.places.1, fun l hl => (x.places.2 l hl).mono g⟩, fun a ha => let ⟨y1, ⟨r, y2, y3⟩, y4, y5⟩ := x.each a ha
      ⟨wire_mono g y1, ⟨r, y2.mono g, y3⟩, wire_mono g y4, wire_mono g y5⟩, x.flow.1, x.flow.2.1, fun a ha => let y := x.flow.2.2 a ha
      ⟨y.1.mono k G, y.2.1.mono k G (x.each a ha).2.2.1.1, y.2.2.mono k G (x.each a ha).2.2.2.1⟩⟩

theorem spread_spec (hw : Pair small whole pack) (h : Inv c n) (hn : n ≤ 2 ^ 31 + 2 ^ 23) (h1 : c.plan.weighed.val ≤ n) {k levels : ℕ}
    (h2 : (blocks c.plan small whole pack k).length ≤ levels) (h3 : levels ≤ 66)
    (far : blocks c.plan small whole pack k ≠ [] ∧ ∃ i ∈ linesIn c.plan small ++ linesIn c.plan whole, slotAt c.plan i ≠ 0) :
    let c' := spread small whole (blocks c.plan small whole pack k) (decide (Splits c.plan small whole pack)) levels c
    Inv c' (n + 2 ^ 20) ∧ Grown c c' ∧ c'.plan.link = c.plan.link ∧ c'.plan.lines = c.plan.lines ∧
      (∀ s ∈ c'.plan.steps.val, s ∈ c.plan.steps.val ∨ s.form = none ∧ s.round.val ≤ c.plan.weighed.val + levels + 1 ∧ s.ring = whole) ∧
      (∃ f, c'.plan.folds.val = c.plan.folds.val ++ [f] ∧ f.ring = whole ∧ f.by_slot.val ≠ [] ∧ (c'.refused = false → Apiece c.plan c' f)) ∧
      (c'.refused = false → ∀ S, Zones S c → Zones (fun u => S u ∨ u = unitOf whole) c') := by
  have hw' := hw.check.1
  have hb := Code.spread_mem c.plan small whole pack k
  simp only [spread]
  generalize hB : blocks c.plan small whole pack k = B at h2 hb far ⊢
  obtain ⟨⟨a1, a0⟩, a2, a3⟩ := levels_spec hw' h hn (top := c.plan.weighed.val + levels + 1) hb (by omega) h1 (by omega)
  generalize B.zipIdx.mapM (fun b => level whole b.1 b.2) c = places at a0 a1 a2 a3 ⊢
  obtain ⟨n1, n2, n3⟩ := need_atom a1.atom.inv (whole = .K ∨ whole = .F ∨ ∃ n, whole = .L n)
  generalize Build.need places.2 (whole = .K ∨ whole = .F ∨ ∃ n, whole = .L n) = d0 at *
  have q0 : Hush whole c d0 (n + 264000) (c.plan.weighed.val + levels + 1) :=
    ⟨a1.atom.trans n1.toGrew, n2 ▸ a1.lines, n2 ▸ a1.steps⟩
  have s16 := h.1.slots_le
  have cl := claimed_le c.plan small whole
  have c0 := claimed_ne h.1.terms small whole
  have cp := fun i hi => claimed_pos h.1.terms small whole (i := i) hi
  have ct := fun s hs => claimed_lt (P := c.plan) (a := small) (b := whole) (s := s) hs
  generalize hL : claimed c.plan small whole = L at *
  generalize eR : c.plan.weighed.val + levels + 1 = R at *
  obtain ⟨⟨b1, b0, b2⟩, b3⟩ := mapM_inv (opening' whole R) L (fun i l x => Hush whole d0 x (n + 264000 + 400 * i) R ∧ Calm d0 x ∧ ∀ j < i,
      IsWire x.plan l[j]!.1.val whole 1 ∧ Hand x l[j]!.2.val .Open whole 1 c.plan.parties.narrow R ∧ (step x.plan l[j]!.2.val).slot.val = L[j]! ∧
      (x.refused = false → Stays x l[j]!.1.val 0)) d0
    ⟨⟨.refl q0.atom.inv, rfl, fun _ => .inl⟩, fun _ => id, nofun⟩ fun i hi l x hl ⟨p1, p0, p2⟩ => by
      have g := (q0.trans p1).atom.grown.ext
      obtain ⟨r1, r0, r2, r3, r4, r5⟩ := opening_spec hw' p1.atom.inv (by omega) (r := R) (s := L[i]) (g.fixed.1 ▸ ct _ (List.getElem_mem hi)) (by omega)
        fun ok => (n3.1 (p1.atom.ok ok)).2
      refine ⟨p1.trans (r1.mono (by omega) (by omega)), p0.trans r0, fun j hj => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · rw [show (l ++ [_])[j]! = l[j]! by simp [List.getElem?_append_left (hl ▸ hj)]]
        obtain ⟨y1, y2, y3, y4⟩ := p2 j hj
        exact ⟨wire_mono r1.atom.grown.ext y1, y2.mono r1.atom.grown.ext, by rw [(r1.atom.grown.ext.step y2.1).2]; exact y3,
          fun ok => (y4 (r1.atom.ok ok)).mono (p1.atom.inv.2 (r1.atom.ok ok)).1 r1.atom.grown⟩
      · rw [show (l ++ [(opening' whole R L[j] x).1])[j]! = (opening' whole R L[j] x).1 by simp [← hl], getElem!_pos L j hi]
        exact ⟨r2, g.fixed.2 ▸ r3, r4, r5⟩
  generalize L.mapM (opening' whole R) d0 = A at *
  have tl : (allTargets c.plan).length ≤ 32 := Proof.listed_le _
  have et : (word (allTargets c.plan).length).val = (allTargets c.plan).length := word_val (by omega)
  have q1 := q0.trans (b1.mono (m := n + 271000) (by omega) (by omega))
  have k1 (ok : A.2.refused = false) : Kind' whole := (n3.1 (b1.atom.ok ok)).2
  obtain ⟨d1, d2, d3, d4⟩ := blinds_spec hw' q1.atom.inv (by omega) (t := word (allTargets c.plan).length) (by omega) R (L := L)
    ⟨by omega, q1.atom.grown.ext.fixed.1 ▸ ct⟩ (fun _ => none) k1 fun _ _ => ⟨fun _ => rfl, nofun⟩
  generalize L.mapM (fun s => apart .Blind whole (word (allTargets c.plan).length) (word s) none) A.2 = D at *
  have q2 := q1.trans d1
  obtain ⟨g1, g2, g3, g4⟩ := blinds_spec hw' q2.atom.inv (by omega) (t := word (allTargets c.plan).length) (by omega) R (L := L)
    ⟨by omega, q2.atom.grown.ext.fixed.1 ▸ ct⟩ (fun s => if 0 < s then some (word D.2.plan.regions.val.length) else none)
    (fun ok => k1 (d1.atom.ok ok)) fun i hi => ⟨fun o => if_neg (by rw [cp i hi]; omega), fun j hj => by
      split at hj
      exacts [(Option.some.inj hj).symm, nomatch hj]⟩
  generalize L.mapM (fun s => apart .Blind whole (word (allTargets c.plan).length) (word s)
    (if 0 < s then some (word D.2.plan.regions.val.length) else none)) D.2 = G at *
  have q3 := q2.trans g1
  generalize hV : (L.mapIdx fun i s => (⟨vec ((inSlot c.plan (linesIn c.plan small) s).map word),
    vec ((inSlot c.plan (linesIn c.plan whole) s).map word), A.1[i]!.1, A.1[i]!.2, D.1[i]!, G.1[i]!⟩ : Alone)) = V
  have lV : V.length = L.length := by rw [← hV]; simp
  generalize hf : (⟨whole, vec ((linesIn c.plan small).map word), vec ((linesIn c.plan whole).map word), c.plan.weighed, vec (B.map word),
    vec places.1, decide (Splits c.plan small whole pack), none, 1#usize, D.1[0]!, vec [], vec V, false⟩ : Folds) = f
  obtain ⟨f1, f2, f3⟩ := folds_atom q3.atom.inv (by omega) f
  have vV : f.by_slot.val = V := by rw [← hf]; exact vec_val (by omega)
  have er : f.ring = whole := by rw [← hf]
  refine ⟨f1.mono (by omega) (by omega), q3.atom.grown.trans f2, q3.atom.still.1, q3.lines, q3.steps,
    ⟨f, by rw [f3, q3.atom.still.2], er, by rw [vV]; exact List.ne_nil_of_length_pos (by omega), fun ok => Apiece.mono (c := G.2) ?_ (q3.atom.inv.2 ok).1 f2⟩,
    fun ok S z => ?_⟩
  · have hs := h.1.small
    have ll := h.1.lines_le
    have nl {l : List ℕ} {r} (x : l.Sublist (linesIn c.plan r)) : nats (vec (l.map word)).val = l :=
      nats_words (by have := x.length_le; have := linesIn_le c.plan r; omega) fun y hy => by have := (mem_linesIn'.1 (x.subset hy)).1; omega
    have nb : nats f.blocks.val = B := by rw [← hf]; exact nats_words (by omega) fun x hx => by have := hb x hx; omega
    have lb : f.blocks.val.length = B.length := by rw [← nb, nats_length]
    have vp : f.levels.val = places.1 := by rw [← hf]; exact vec_val (by omega)
    have x3 := (d1.trans g1).atom.grown.ext
    have one (a) (ha : a ∈ V) : ∃ j, ∃ hj : j < L.length, a = ⟨vec ((inSlot c.plan (linesIn c.plan small) L[j]).map word),
        vec ((inSlot c.plan (linesIn c.plan whole) L[j]).map word), A.1[j]!.1, A.1[j]!.2, D.1[j]!, G.1[j]!⟩ := by
      rw [← hV] at ha
      obtain ⟨j, hj, e⟩ := List.mem_mapIdx.1 ha
      exact ⟨j, hj, e.symm⟩
    have sl (j) (hj : j < L.length) : (step G.2.plan A.1[j]!.2.val).slot.val = L[j] := by
      rw [(x3.step (b2 j hj).2.1.1).2, (b2 j hj).2.2.1, getElem!_pos L j hj]
    refine ⟨⟨small, pack, k, er ▸ hw, by rw [← hf]; exact nl (.refl _), by rw [er, ← hf]; exact nl (.refl _), by rw [er, nb, hB],
      by rw [er, ← hf]; simp, er ▸ far.2, ?_, fun a ha => ?_⟩, ⟨er ▸ k1 ((d1.trans g1).atom.ok ok),
      fun o => far.1 (List.length_eq_zero_iff.1 (by rw [← lb, o]; rfl)), by rw [← hf]; rfl, by rw [← hf]; exact vec_nil⟩,
      ⟨by rw [vp, lb, a2], fun l hl => ?_⟩, fun a ha => ?_, by rw [← hf], ?_, fun a ha => ?_⟩
    · rw [er, hL, vV, ← hV]
      exact List.ext_getElem (by simp) fun j j1 j2 => by simpa using sl j j2
    · obtain ⟨j, hj, rfl⟩ := one a (vV ▸ ha)
      rw [er, sl j hj]
      exact ⟨nl (Code.inSlot_sub ..), nl (Code.inSlot_sub ..)⟩
    · rw [lb] at hl
      have y : (nats f.levels.val)[l]! = (places.1[l]!).val := by
        rw [vp]; simp [nats, List.getElem?_eq_getElem (a2 ▸ hl)]
      rw [y, Check.blocks, nb, er]
      exact (a3 l hl).mono (n1.grown.ext.trans (b1.atom.grown.ext.trans x3))
    · obtain ⟨j, hj, rfl⟩ := one a (vV ▸ ha)
      rw [er, lb]
      exact ⟨wire_mono x3 (b2 j hj).1, ⟨R, (b2 j hj).2.1.mono x3, by omega⟩,
        et ▸ wire_mono g1.atom.grown.ext (d3 _ (get_mem (by omega))).1, et ▸ (g3 _ (get_mem (by omega))).1⟩
    · rw [vV, ← hV, show f.blinds = D.1[0]! by rw [← hf]]
      exact List.mem_map.2 ⟨_, List.mem_mapIdx.2 ⟨0, c0, rfl⟩, rfl⟩
    · obtain ⟨j, hj, rfl⟩ := one a (vV ▸ ha)
      have o2 := g1.atom.ok ok
      have o1 := d1.atom.ok o2
      have y := d3 _ (get_mem (show j < D.1.length by omega))
      exact ⟨((b2 j hj).2.2.2 o1).mono (q1.atom.inv.2 o1).1 (d1.trans g1).atom.grown,
        (y.2 o2).mono (q2.atom.inv.2 o2).1 g1.atom.grown y.1.1, (g3 _ (get_mem (by omega))).2 ok⟩
  · have ok : G.2.refused = false := ok
    have t := g4 ok _ (d4 (g1.atom.ok ok) (fun u => S u ∨ u = unitOf whole) ((b0 S (n1.calm S (a0 S z))).mono fun _ => .inl) (.inr rfl)) (.inr rfl)
    exact ⟨t.1.of_eq rfl rfl, t.2⟩

/-- A check has claims by slot, or it is one of Build, whose lines lie in slot 0 if it has levels. -/
def Either (B : Plan) (c : Program) (f : Folds) : Prop := (f.by_slot.val ≠ [] → Apiece B c f) ∧ (f.by_slot.val = [] → Folded c f ∧
  (f.blocks.val ≠ [] → (B.ties.val = [] → f.further.val = []) ∧ ∀ i ∈ Check.order f, slotAt B i = 0))
theorem Either.mono {B f} (x : Either B c f) (h : Inv c n) (ok : c.refused = false) (G : Grown c c') (hl : c'.plan.lines = c.plan.lines) :
    Either B c' f := ⟨fun a => (x.1 a).mono (h.2 ok).1 G, fun a => ⟨(x.2 a).1.mono h.1 (h.2 ok).1 G hl, (x.2 a).2⟩⟩
/-- The program e after the checks on d in the rings of D. -/
structure Sofar (d e : Program) (m top : ℕ) (D : List (Ring × Ring)) : Prop where
  inv : Inv e m
  grown : Grown d e
  kept : Code.Rows.Kept d e
  link : e.plan.link = d.plan.link
  steps : ∀ s ∈ e.plan.steps.val, s ∈ d.plan.steps.val ∨ s.form = none ∧ ∃ f ∈ e.plan.folds.val, f.ring = s.ring
  folds : ∃ F, e.plan.folds.val = d.plan.folds.val ++ F ∧ (F.map (·.ring)).Sublist (D.map (·.2)) ∧
    (e.refused = false → ∀ f ∈ F, Either d.plan e f)
  zones : e.refused = false → Zones (fun _ => False) d → Zones (· ∈ D.map fun p => unitOf p.2) e
  even : ∀ a b, Evenly a b True False d → Evenly a b False False e ∧ (Evenly a b True False e ∨ ∃ F ∈ e.plan.folds.val, F.by_slot.val ≠ [])
theorem Sofar.check (W : Words64) {m k levels : ℕ} {D} (s : Sound d k) (x : Sofar d e m (d.plan.weighed.val + levels + 1) D)
    (hw : Pair small whole pack) (hm : m ≤ 2 ^ 31 + 2 ^ 23) (h1 : d.plan.weighed.val ≤ m)
    (h2 : (blocks d.plan small whole pack 0).length ≤ levels) (h3 : levels ≤ 66) (hu : unitOf whole ∉ D.map fun p => unitOf p.2) :
    Sofar d (check small whole pack levels e) (m + 2 ^ 20) (d.plan.weighed.val + levels + 1) (D ++ [(small, whole)]) := by
  have w := x.kept.weighed
  have hk : small = .Large → whole ≠ .K := by rcases hw with y | y | ⟨_, y⟩ | y | y <;> simp [y.1, y.2.1]
  have kp := (Code.addCheck_eq W small pack hw.check.1 s x.inv.1 x.kept hm h1 h3).2.2
  have e1 (r) : linesIn e.plan r = linesIn d.plan r := linesIn_same x.kept.lines r
  have e2 := Code.counts_kept s x.kept small whole pack
  have e3 : Splits e.plan small whole pack = Splits d.plan small whole pack := by unfold Splits; rw [e2, x.kept.parties]
  have e4 (l) : blocks e.plan small whole pack l = blocks d.plan small whole pack l := by unfold blocks; simp only [e2, e3, x.kept.parties]
  have e5 : slotAt e.plan = slotAt d.plan := by funext i; unfold slotAt; rw [line_same x.kept.lines]
  obtain ⟨F, f1, f2, f3⟩ := x.folds
  by_cases far : blocks e.plan small whole pack (if Binary small then levels else 0) ≠ [] ∧
    ∃ i ∈ linesIn e.plan small ++ linesIn e.plan whole, slotAt e.plan i ≠ 0
  · have hl : (blocks e.plan small whole pack (if Binary small then levels else 0)).length ≤ levels := by
      split
      · rename_i a
        obtain ⟨b, rfl, rfl, rfl, -⟩ : ∃ b : Usize, small = .Z b ∧ whole = .L b ∧ pack = 256 ∧ 1 ≤ b.val ∧ b.val ≤ 41 := by
          rcases hw with y | y | y | y | y <;> first | exact y | simp [y.1, Binary] at a
        exact blocks_levels (small := .Z b) (whole := .L b) (pack := 256) x.inv.1 (Code.Rows.counts_le x.inv.1 (small := .Z b) (whole := .L b)
          (pack := 256#usize) ⟨⟨by simp [Binary], nofun⟩, fun _ _ _ => ⟨nofun, by simp⟩⟩)
          nofun le_rfl (e4 0 ▸ h2)
      · exact e4 0 ▸ h2
    obtain ⟨a1, a2, a3, a4, a5, ⟨f, q, r, b, v⟩, a8⟩ := spread_spec hw x.inv hm (w ▸ h1) hl h3 far
    have ev := fun a b (y : Evenly a b False False e) => y.spread small whole (blocks e.plan small whole pack (if Binary small then levels else 0))
      (decide (Splits e.plan small whole pack)) levels
    rw [show Spread.check small whole pack levels e = _ from if_pos far] at kp ⊢
    generalize spread small whole _ _ levels e = y at *
    have mf : f ∈ y.plan.folds.val := by simp [q]
    refine ⟨a1, x.grown.trans a2, kp, a3.trans x.link, fun t ht => ?_, ⟨F ++ [f], by rw [q, f1, List.append_assoc],
      by simpa [r] using f2.append_right [whole], fun ok g hg => ?_⟩, fun ok z => (a8 ok _ (x.zones (a2.ext.refused ok) z)).mono fun u q => by simpa using q,
      fun a b z => ⟨ev a b (x.even a b z).1, .inr ⟨f, mf, ‹_›⟩⟩⟩
    · rcases a5 t ht with o | o
      · exact (x.steps t o).imp_right fun ⟨p, g, r, v⟩ => ⟨p, g, by simp [q, r], v⟩
      · exact .inr ⟨o.1, f, mf, r.trans o.2.2.symm⟩
    · rcases List.mem_append.1 hg with u | u
      · exact (f3 (a2.ext.refused ok) g u).mono x.inv (a2.ext.refused ok) a2 a4
      · obtain rfl := List.mem_singleton.1 u
        refine ⟨fun _ => ?_, (absurd · b)⟩
        obtain ⟨⟨s', p', l', y1, y2, y3, y4, y5, y6, y7, y8⟩, z2, z3, z4, z5⟩ := v ok
        have e6 (u) : linesIn e.plan u = linesIn d.plan u := e1 u
        have e7 : inSlot e.plan = inSlot d.plan := by funext l s; unfold inSlot; rw [e5]
        have e8 := Code.counts_kept s x.kept s' g.ring p'
        have e9 : Splits e.plan s' g.ring p' = Splits d.plan s' g.ring p' := by unfold Splits; rw [e8, x.kept.parties]
        have e10 : allTargets e.plan = allTargets d.plan := targets_same x.grown.ext
        refine ⟨⟨s', p', l', y1, e6 _ ▸ y2, e6 _ ▸ y3, y4.trans ?_, e9 ▸ y5, by simpa only [e6, e5] using y6, y7.trans ?_,
          by simpa only [e6, e7] using y8⟩, z2, by simpa only [w, x.kept.parties] using z3, by simpa only [w, x.kept.parties, e10] using z4, z5⟩
        · unfold blocks; simp only [e8, e9, x.kept.parties]
        · unfold claimed; simp only [e6, e7, x.kept.terms]
  · have nr := blocks_near x.inv.1 hk far
    have ec : Spread.check small whole pack levels e = Build.check small whole pack levels e := by
      rw [show Spread.check small whole pack levels e = _ from if_neg far, Build.check, (nr _).1]
      simp only [(nr 0).2]
    obtain ⟨a1, a2, a3, a4, a5, a6, -, a8, nb⟩ := check_spec hw x.inv hm (w ▸ h1) (by rw [← (nr 0).1, e4]; exact h2) h3
    have ev (a b z) (y : Evenly a b z False e) : Evenly a b z False (Build.check small whole pack levels e) := y.checkWith ..
    rw [ec] at kp ⊢
    generalize Build.check small whole pack levels e = y at *
    have sub : e.plan.folds.val ⊆ y.plan.folds.val := by rcases a6 with ⟨rfl, -⟩ | ⟨f, q, -⟩ <;> simp [*]
    refine ⟨a1, x.grown.trans a2, kp, a3.trans x.link, fun t ht => ?_, ?_,
      fun ok z => (a8 _ (x.zones (a2.ext.refused ok) z) hu).mono fun u q => by simpa using q,
      fun a b z => ⟨ev _ _ _ (x.even a b z).1, (x.even a b z).2.imp (ev _ _ _) fun ⟨g, u, v⟩ => ⟨g, sub u, v⟩⟩⟩
    · rcases a5 t ht with o | o
      · exact (x.steps t o).imp_right fun ⟨p, f, r, v⟩ => ⟨p, f, sub r, v⟩
      · rcases a6 with ⟨rfl, -⟩ | ⟨f, q, r, -⟩
        · exact x.steps t ht
        · exact .inr ⟨o.1, f, by simp [q], r.trans o.2.2.symm⟩
    · rcases a6 with ⟨rfl, -⟩ | ⟨f, q, r, v⟩
      · exact ⟨F, f1, f2.trans (by simp), f3⟩
      · refine ⟨F ++ [f], by rw [q, f1, List.append_assoc], by simpa [r] using f2.append_right [whole], fun ok g hg => ?_⟩
        rcases List.mem_append.1 hg with u | u
        · exact (f3 (a2.ext.refused ok) g u).mono x.inv (a2.ext.refused ok) a2 a4
        · obtain ⟨y1, y2, y3⟩ := nb g (by simpa [q] using u)
          refine ⟨(absurd y1 ·), fun _ => ⟨List.mem_singleton.1 u ▸ v ok, fun o => ⟨x.kept.ties ▸ (y3 o).2, fun i m => ?_⟩⟩⟩
          exact by_contra fun z => far ⟨(nr _).1 ▸ (y3 o).1, i, y2 ▸ m, e5 ▸ z⟩
theorem checked_spec (W : Words64) (h : Inv c n) (hn : n ≤ 2 ^ 31 + 2 ^ 21) (hw : c.plan.weighed.val ≤ n) :
    Sofar c (checked c) (n + 5 * 2 ^ 20) (c.plan.weighed.val + levelsOf c + 1)
      [(.Bit, .K), (.Residue, .F), (.Z (Build.bitsOf c), .L (Build.bitsOf c)), (.P, .Six), (.Large, .Large6)] := by
  have l : levelsOf c ≤ 66 := max_le (max_le (max_le (Code.spread_length ..) (Code.spread_length ..))
    (max_le (Code.spread_length ..) (Code.spread_length ..))) (Code.spread_length ..)
  have z : Sofar c c n (c.plan.weighed.val + levelsOf c + 1) [] :=
    ⟨h, .refl c, .refl c, rfl, fun _ => .inl, ⟨[], by simp, by simp, nofun⟩, fun _ z => z.mono nofun, fun _ _ z => ⟨z.weaken, .inl z⟩⟩
  have a := z.check W h.1 (.inl ⟨rfl, rfl, rfl⟩) (by omega) hw (((le_max_left ..).trans (le_max_left ..)).trans (le_max_left ..)) l nofun
  have b := a.check W h.1 (.inr (.inl ⟨rfl, rfl, rfl⟩)) (by omega) (by omega)
    (((le_max_right ..).trans (le_max_left ..)).trans (le_max_left ..)) l (by simp [unitOf])
  have d := b.check W h.1 (.inr (.inr (.inl ⟨_, rfl, rfl, rfl, bitsOf_ok h.1⟩))) (by omega) (by omega)
    (((le_max_left ..).trans (le_max_right ..)).trans (le_max_left ..)) l (by simp [unitOf])
  have e := d.check W h.1 (.inr (.inr (.inr (.inl ⟨rfl, rfl, rfl⟩)))) (by omega) (by omega)
    (((le_max_right ..).trans (le_max_right ..)).trans (le_max_left ..)) l (by simp [unitOf])
  have g := e.check W h.1 (.inr (.inr (.inr (.inr ⟨rfl, rfl, rfl⟩)))) (by omega) (by omega) (le_max_right ..) l (by simp [unitOf])
  exact (show n + 2 ^ 20 + 2 ^ 20 + 2 ^ 20 + 2 ^ 20 + 2 ^ 20 = n + 5 * 2 ^ 20 by omega) ▸ g

end Refine.SeedEngine.Batch.Spread
