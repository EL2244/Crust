import Refine.SeedEngineFirm.Proof.Builder.Sound
/-! # A tally keeps a program sound -/
noncomputable section
namespace Refine.SeedEngineFirm.Builder
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open Refine.SeedEngine Refine.SeedEngine.Batch
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Tallied)
open Build (word vec snoc need Makes word_val vec_val snoc_val need_refused)
open Full (Firm Own Core Rest Unclosed Ruled Turning Turns Marks Adds Even Wider fixedOf mem_get settle)
variable {c d : Program} {n m : ℕ} {K}

theorem even_blinds (h : Even K d) (ring Part) : Even K (blinds ring Part d).2 :=
  h.mapM _ (fun _ _ e => by split; exacts [e.apart .., e]) _
theorem even_last (h : Even K d) (ring round s) : Even K (last ring round s d).2 := ((h.apart ..).told rfl).apart ..
theorem even_test (h : Even K d) (P lines after all R) : Even K (test P lines after all R d).2 := by
  unfold test
  exact even_blinds (even_blinds ((h.levels ..).mapM (last _ _) (fun _ _ e => even_last e ..) _) ..) ..
theorem adds_blinds (a : Adds c d m) (hs : c.plan.terms.slots.val ≤ 16) (hm : m + 1280 < 2 ^ 32) (ring Part) :
    Adds c (blinds ring Part d).2 (m + 1280) := by
  have l : (List.range (if ∃ s, Part s then d.plan.terms.slots.val else 0)).length ≤ 16 := by
    rw [a.fixed.1, List.length_range]; split <;> omega
  refine (Adds.mapM (c := c) _ 80 (fun s d m a h => ?_) _ d m a (by omega)).mono (by omega)
  split
  exacts [a.apart _ _ _ _ _ h, a.mono (by omega)]
theorem adds_test (a : Adds c d m) {P lines after all R} (hs : c.plan.terms.slots.val ≤ 16 ∧ P.terms.slots.val ≤ 16)
    (hl : (counts P lines after all R).length ≤ 33) (hm : m + 20000 < 2 ^ 32) : Adds c (test P lines after all R d).2 (m + 20000) := by
  have l (p : ℕ → Bool) : ((List.range P.terms.slots.val).filter p).length ≤ 16 := (List.length_filter_le ..).trans (by simpa using hs.2)
  have b (p x y w) := ((Adds.mapM (c := c) (last R.2.1 x) 240 (fun _ _ _ a _ => ((a.apart _ _ _ _ _ (by omega)).told _ (by omega)).apart _ _ _ _ _
    (by omega)) ((List.range P.terms.slots.val).filter p) _ _ ((a.levels R.2.1 y (counts P lines after all R) w (by omega)).mono
      (show _ ≤ m + 6600 by omega)) (by have := l p; omega)).mono (show _ ≤ m + 10440 by have := l p; omega))
  exact (adds_blinds (adds_blinds (b ..) hs.1 (by omega) ..) hs.1 (by omega) ..).mono (by omega)
/-- The check leaves closed regions, and adds no part, cover or seal. -/
theorem tallied_keeps (h : Firm c n) {lines} (hl : lines.Nodup ∧ ∀ i ∈ lines, i < c.plan.lines.val.length) (after : ℕ) :
    let d := (tallied lines after c).2
    (Even K c → Even K d) ∧ (∀ l, l <+: c.plan.regions.val → (∀ G ∈ l, G.apart = true) → l <+: d.plan.regions.val) ∧
      c.plan.nodes.val <+: d.plan.nodes.val := by
  have s := Sized.slots_le h
  have := h.small
  have l := taking_length (P := c.plan) (lines := lines) (c := c)
  have a := Full.mapM_sub (c := c) (test c.plan lines after (rings c)) 20000 (taking c.plan lines (rings c)) (fun R hR d m a hm => adds_test a ⟨by omega, by omega⟩
    (Sized.counts_small h hl (taking_sub.subset hR) ..).1 hm) (before c lines after) n (((Adds.refl h.under).atSlot _).need _) (by omega)
  rw [tallied_eq]
  exact ⟨fun v => (Even.mapM (c := before c lines after) v.same _ (fun _ _ e => even_test e ..) _).same, a.regions.2, a.lists.1⟩
theorem taking_marks (h : Firm c n) (upto : Usize) : Marks (settle c) (taking' c upto) n := by
  have e : (taking' c upto).growth.covered.val.length = (settle c).growth.covered.val.length := by
    show (vec _).val.length = _
    rw [vec_val (by have := h.settle.grown.1; have := h.settle.lines_le; have := h.small; simp; omega)]; simp
  exact { Marks.refl h.settle.under with
    under := (firm_taking h upto).under, fixed := ⟨rfl, rfl, rfl, e.ge⟩, placed := fun _ y i hi => y i (e ▸ hi)
    refused := fun x => ((need_refused ..).1 x).1 }
theorem taking_covered (h : Firm c n) (upto : Usize) (i : ℕ) : (taking' c upto).growth.covered.val[i]! = true ↔
    (settle c).growth.covered.val[i]! = true ∨ i ∈ uncovered (settle c) upto.val := by
  have l := h.settle_lengths
  have := h.lines_le; have := h.small
  show (vec _).val[i]! = true ↔ _
  rw [vec_val (by simp; omega)]
  by_cases o : i < (settle c).growth.covered.val.length
  · simp [Full.get_mapIdx _ o]
  · rw [getElem!_neg _ i (by simpa using o), getElem!_neg _ i o]
    exact ⟨.inl, fun x => x.resolve_right fun y => o (by have := (uncovered_fits _ _).2 i y; omega)⟩
/-- What the program keeps once the new check k is noted. -/
theorem ruled_noted {x : Program} {A a top} {k : Tallied} (h : Firm c n) (r : Ruled c) (M : Moves A a top c x m) (run : x.refused = false → c.plan.run = true)
    (hk : k.wires.1.val = c.plan.nodes.val.length ∧ k.wires.2.val = x.plan.nodes.val.length) {s : Usize} (hs : x.refused = false → s.val < c.plan.terms.slots.val)
    (e : d = { x with slot := s, plan.firm := d.plan.firm }) (e1 : fixedOf d.plan = fixedOf x.plan) (e2 : tallies d.plan = tallies c.plan ++ [k]) :
    Ruled d := fun ok => by
  have ok : x.refused = false := by rwa [e] at ok
  obtain ⟨g, r, u⟩ := r (M.marks.refused ok)
  obtain ⟨N, U, T, b, b2, b3, b4⟩ := M.app
  obtain ⟨a4, a5, a6, -, -, -, a7, a8, a9, -⟩ := b.same
  have mem {j} : j ∈ Batch.tallies d.plan ↔ j ∈ Batch.tallies c.plan ∨ j = k := by simp [tallies_same, e2]
  obtain ⟨W0, g'⟩ := (M.core g ok).same (d := d) (by rw [e]) (by rw [e]) (by rw [e]) (by rw [e]) (by rw [e]) (by rw [e]) (by rw [e])
    (by rw [e, b.wider.terms]; exact hs ok) (by rw [e]; exact (M.core g ok).checks)
    (fun z => by rw [b.wider.run, run ok] at z; cases z) e1
    fun _ j hj => (mem.1 hj).elim (fun z => (g.tallied j z).trans b.wider.nodes) fun z => z ▸ hk.2.le
  have W := b.wider.trans W0
  have en : d.plan.nodes = x.plan.nodes := by rw [e]
  have new {w} (h1 : ¬ w < c.plan.nodes.val.length) (h2 : w < d.plan.nodes.val.length) :
    ∃ j ∈ Batch.tallies d.plan, j.wires.1.val ≤ w ∧ w < j.wires.2.val := ⟨k, mem.2 (.inr rfl), by omega, by rw [hk.2, ← en]; exact h2⟩
  refine ⟨g', r.keep h W (fun w hw => ⟨?_, fun j hj => (mem.1 hj).elim (hw.2 j) fun z => .inl (z ▸ hk.1 ▸ hw.lt)⟩) (by rw [e]; exact M.marks.lines)
    (by rw [e]; simpa using b.lengths.2.2.2) (fun t ht => ?_) (by rw [e]; exact a4) (by rw [e]; exact a5) (by rw [e]; exact a6)
    (by rw [e]; exact congrArg (·.ahead) b.modes.2.2.2.2), by rw [e]; exact ⟨a8 ▸ u.none.1, a7 ▸ u.none.2⟩,
    fun z => (by rw [W.run, run ok] at z; cases z), fun w hw G i o => ?_, by rw [W.run, W.parties]; exact u.panel, fun w hw j o => ?_⟩
  · rw [e]; exact (hw.append b b2).1
  · rw [e] at ht
    exact (List.mem_append.1 (b.steps ▸ ht)).imp id fun z => (b3 t z).1.1
  · by_cases z : w < c.plan.nodes.val.length
    · rcases u.uses w z G i ((W.op z).symm.trans o) with q | ⟨t, ht, q⟩ | ⟨j, hj, q⟩ | ⟨j, hj, q⟩
      · exact .inl (W.from z (g.nodes w z) q)
      · exact .inr (.inl ⟨t, W.steps.subset ht, q⟩)
      · exact .inr (.inr (.inl ⟨j, by rw [e]; exact a9 ▸ hj, q⟩))
      · exact .inr (.inr (.inr ⟨j, mem.2 (.inl hj), q⟩))
    · exact .inr (.inr (.inr (new z hw)))
  · by_cases z : w < c.plan.nodes.val.length
    · obtain ⟨i, hi, q⟩ := u.inner w z j ((W.fields z).1.symm.trans o)
      exact ⟨i, mem.2 (.inl hi), q⟩
    · exact new z hw
/-- What a tally leaves of a program. -/
structure Noted (c d : Program) : Prop where
  wider : Wider c.plan d.plan
  back : d.refused = false → c.refused = false
  fresh : Spares c.plan d.plan
  nodes : c.plan.nodes.val <+: d.plan.nodes.val
  lines : (bareLines c.plan).take c.growth.covered.val.length <+: bareLines d.plan ∧ c.growth.covered.val.length ≤ d.growth.covered.val.length
  shut : ∀ l, l <+: c.plan.regions.val → (∀ G ∈ l, G.apart = true) → l <+: d.plan.regions.val
  same : d.wide = c.wide ∧ d.growth.regions = c.growth.regions ∧ d.plan.rounds = c.plan.rounds ∧ firmBits d.plan = firmBits c.plan ∧
    d.plan.firm.map (fun F => (F.bare, F.summed, F.appended)) = c.plan.firm.map fun F => (F.bare, F.summed, F.appended)
  tallies : ∃ k, tallies d.plan = tallies c.plan ++ [k] ∧ k.wires.1.val = c.plan.nodes.val.length
/-- The program d after the check k of these lines of s. -/
structure Checked (s d : Program) (m : ℕ) (k : Tallied) (lines : List ℕ) : Prop where
  firm : Firm d m ∧ Ruled d ∧ Even none d
  marks : ∃ j, Marks s d j
  lists : (∀ l, l <+: s.plan.regions.val → (∀ G ∈ l, G.apart = true) → l <+: d.plan.regions.val) ∧ s.plan.nodes.val <+: d.plan.nodes.val
  same : d.plan.lines = s.plan.lines ∧ (d.plan.ties = s.plan.ties ∧ d.plan.numbers = s.plan.numbers) ∧ d.plan.rounds = s.plan.rounds ∧
    d.wide = s.wide ∧ d.growth.nodes = s.growth.nodes
  noted : (∃ F, s.plan.firm = some F ∧ d.plan.firm = some { F with tallies := snoc F.tallies k }) ∧ tallies d.plan = tallies s.plan ++ [k] ∧
    k.wires.1.val = s.plan.nodes.val.length
  taken : lines.Nodup ∧ (∀ i ∈ lines, s.growth.covered.val[i]! = false) ∧
    ∀ i : ℕ, d.growth.covered.val[i]! = true ↔ s.growth.covered.val[i]! = true ∨ i ∈ lines
  rules : d.refused = false → s.plan.run = true ∧ (IsAudit s.plan → tallies s.plan = []) ∧
    (∀ j ∈ tallies s.plan, j.commit.val + 1 < k.commit.val ∨ k.commit.val + 1 < j.commit.val) ∧ Pre d.plan k ∧
    (k.tests.val.flatMap Slots.order).Perm lines
theorem noted_marks {x : Program} {j s} (h : Firm x j) (e : d = { x with slot := s, plan.firm := d.plan.firm }) (fx : fixedOf d.plan = fixedOf x.plan) :
    Marks x d j := (Marks.refl h.under).same (by rw [e]) (by rw [e]) (by rw [e]) (by rw [e])
  ⟨by rw [e], by rw [e], by rw [e], by rw [e], by rw [e], by rw [e], by rw [e], by rw [e], fx⟩ (by rw [e]; exact id)
theorem checked_of {s t : Program} {lines : List ℕ} {after : Usize} (S : Sound s n) (hc : n + (after.val + 2 ^ 19) ≤ m) (hm : m < 2 ^ 31)
    (ht : Firm t n) (mt : Marks s t n) (cv : ∀ i : ℕ, t.growth.covered.val[i]! = true ↔ s.growth.covered.val[i]! = true ∨ i ∈ lines)
    (hl : lines.Nodup ∧ ∀ i ∈ lines, i < t.plan.lines.val.length)
    (un : ∀ i ∈ lines, s.growth.covered.val[i]! = false ∧ (line s.plan i).«name» = s.«name».1) (rt : Ruled t)
    (asks : t.refused = false → s.plan.run = true ∧ (IsAudit s.plan → tallies s.plan = []))
    (et : t.plan = s.plan ∧ t.«name» = s.«name» ∧ t.wide = s.wide ∧ t.growth.nodes = s.growth.nodes) (ev : Even none t) :
    ∃ k, Checked s (tallied lines after.val t).2 m k lines := by
  have b1 : n + after.val + 2 ^ 19 < 2 ^ 32 - 2 ^ 22 := by omega
  have b2 : n + after.val + 2 ^ 19 ≤ m ∧ m < 2 ^ 32 - 2 ^ 22 ∧ n + 1 < 2 ^ 32 := by omega
  have f := (ht.tallied hl b1).mono b2.1 b2.2.1
  obtain ⟨v1, v2, v3⟩ := tallied_keeps (K := none) ht hl after.val
  obtain ⟨x, k', k, -, -, M, e, k1, -, k3, k4⟩ := tallied_stage ht hl b1 fun ok => ⟨(rt ok).1, (rt ok).2.1⟩
  have hb : Firm (before t lines after.val) n := (ht.atSlot (s := 0#usize) (by simp)).need _
  have mb : Marks t (before t lines after.val) n :=
    ((Marks.refl ht.under).same (e := { t with slot := 0#usize }) rfl rfl rfl rfl Full.same8 id).need _
  have rb : Ruled (before t lines after.val) := fun ok => let ⟨g, r, u⟩ := rt (mb.refused ok)
    ⟨{ g with slot := ht.terms.2.2.2.2.1 }, { r with }, { u with }⟩
  have A := M.aside
  obtain ⟨F, eF⟩ := firm_some ht
  have eF' : x.plan.firm = some F := A.firm.1.trans eF
  generalize (tallied lines after.val t).2 = d at *
  have dF : d.plan.firm = some { F with tallies := snoc F.tallies k } := by rw [e]; exact congrArg (Option.map _) eF'
  have e' : d = { x with slot := t.slot, plan.firm := d.plan.firm } := by rw [dF, e, onFirm, eF']; rfl
  have tl : tallies d.plan = tallies t.plan ++ [k] := by
    simp [tallies, dF, eF, snoc_val (v := F.tallies) k ((Nat.succ_le_succ (ht.extra F eF).lengths.1).trans_lt b2.2.2)]
  have fx : fixedOf d.plan = fixedOf x.plan := by simp [fixedOf, dF, eF']
  have md := noted_marks M.firm e' fx
  have gd : d.growth = t.growth := by rw [e']; exact A.modes.2.1
  obtain ⟨_, _, _, b, -⟩ := M.app
  refine ⟨k, ⟨f, ruled_noted hb rb M (fun ok => et.1 ▸ (asks (mb.refused (M.marks.refused ok))).1) k1
      (fun ok => (rt (mb.refused (M.marks.refused ok))).1.slot) e' fx tl, v1 ev⟩, ⟨_, ((mt.trans mb).trans M.marks).trans md⟩, et.1 ▸ ⟨v2, v3⟩,
    ⟨?_, ?_, ?_, ?_, gd ▸ et.2.2.2⟩, ⟨⟨F, et.1 ▸ eF, dF⟩, et.1 ▸ tl, et.1 ▸ k1.1⟩, ⟨hl.1, fun i hi => (un i hi).1, gd ▸ cv⟩, fun ok => ?_⟩
  · rw [e', ← et.1]; exact A.same.2.2.1
  · rw [e', ← et.1]; exact ⟨A.firm.2.2.1, A.firm.2.2.2.1⟩
  · rw [e', ← et.1]; exact b.same.2.2.2.2.2.2.2.2.2
  · rw [e', ← et.2.2.1]; exact A.modes.1
  · have ox := md.refused ok
    have ot := asks (mb.refused (M.marks.refused ox))
    obtain ⟨⟨-, far⟩, pre⟩ := k4 ox
    obtain ⟨pre, perm, -⟩ := pre (.inl ⟨et.1 ▸ ot.1, S.small, fun i hi => by rw [et.1, et.2.1]; exact (un i hi).2⟩)
    exact ⟨ot.1, ot.2, et.1 ▸ far, pre.mono md.wider md.lines md.fresh (by rw [e']; exact ⟨rfl, rfl⟩) (fun _ _ _ => by rw [e']; rfl)
      fun _ => by rw [e'], perm⟩
theorem covering {s : Program} (v p) (r : Ruled s) (e : Even none s) :
    Ruled (need { s with growth.covered := v } p) ∧ Even none (need { s with growth.covered := v } p) :=
  ⟨fun ok => let ⟨g, r, u⟩ := r ((need_refused ..).1 ok).1; ⟨{ g with }, { r with }, { u with }⟩, e.same⟩
theorem tally_checked (S : Sound c n) (upto after : Usize) (hc : n + (after.val + 2 ^ 19) ≤ m) (hm : m < 2 ^ 31) :
    ∃ k lines, Checked (settle c) (tally upto after c).2 m k lines :=
  let y := covering _ _ S.settle.ruled S.settle.even
  let ⟨k, x⟩ := checked_of (t := taking' c upto) S.settle hc hm (firm_taking S.firm upto) (taking_marks S.firm upto) (taking_covered S.firm upto)
    (uncovered_fits ..) (fun _ hi => by simpa using (List.mem_filter.1 (List.mem_filter.1 hi).1).2) y.1 (fun ok => ((need_refused ..).1 ok).2)
    ⟨rfl, rfl, rfl, rfl⟩ y.2
  ⟨k, _, x⟩
theorem Checked.sound {s : Program} {k lines} (x : Checked s d m k lines) (S : Sound s n) (hm : m < 2 ^ 31) : Sound d m := by
  obtain ⟨_, md⟩ := x.marks
  obtain ⟨⟨F, eF, dF⟩, tl, -⟩ := x.noted
  obtain ⟨ln, ti, -, -, gd⟩ := x.same
  have W := md.wider
  obtain ⟨e1, e2, -⟩ := fixed_parts W.firm
  have tk := take_shut S.firm md.fixed.2.1 (x.lists.1 _ (List.take_prefix ..) S.shut)
  refine ⟨x.firm.1, hm, x.firm.2.1, S.turning.marks S.firm md, x.firm.2.2, by rw [e1, e2, W.run]; exact S.modes, tk ▸ S.shut,
    fun y => Eq.trans (by simp [firmBits, dF, eF]) (S.unwide (unwide_wider W y)), fun ok => ?_⟩
  have u := S.rest (md.refused ok)
  have g := (S.ruled (md.refused ok)).1
  obtain ⟨run, one, far, pre, perm⟩ := x.rules ok
  have no : ¬ d.plan.run = false := by simp [W.run, run]
  have bt : bareTallies d.plan = bareTallies s.plan ++ [{ k with rule := 0#u64 }] := (congrArg (List.map _) tl).trans (List.map_append ..)
  have au : allUnder d.plan = allUnder s.plan ++ k.tests.val.flatMap Slots.order := by simp [allUnder, bt]
  refine ⟨u.kind.wider W, tk ▸ u.settled, fun w hw => ?_, fun p hp => (u.bare p (by simpa [IsBare, dF, eF] using hp)).wider W,
    fun a ha => (u.summed a (by simpa [summed, dF, eF] using ha)).wider W (ti.1 ▸ List.prefix_rfl) g.nodes,
    (absurd · no), (absurd · no), fun a => ?_, ?_, fun a b j hj => ?_, ?_, fun i => by rw [x.taken.2.2, au, List.mem_append, u.tallies.covered,
      perm.mem_iff]⟩
  · rw [gd] at hw
    have lt := hw.trans_le S.firm.grown.2.2.1
    rw [W.op lt, (W.fields lt).2.2.2.1]; exact u.taken w hw
  · rw [bt, bareTallies, tallies_same, one (e2.1 a)]; exact le_rfl
  · rw [bt]
    refine List.pairwise_append.2 ⟨u.tallies.far, List.pairwise_singleton .., fun a ha b hb => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ha
    exact List.mem_singleton.1 hb ▸ far j hj
  · rcases List.mem_append.1 (bt ▸ hj) with o | o
    · exact (u.tallies.pre (ti.1 ▸ a) (ti.2 ▸ b) j o).mono W md.lines md.fresh ti (fun _ i _ => by rw [line, ln]; rfl)
        fun r => by cases r.symm.trans run
    · exact List.mem_singleton.1 o ▸ pre.mark _
  · rw [au]
    refine List.nodup_append.2 ⟨u.tallies.once, perm.nodup_iff.2 x.taken.1, fun a ha b hb o => ?_⟩
    have := (u.tallies.covered a).2 ha
    rw [o, x.taken.2.1 b (perm.subset hb)] at this
    cases this
theorem Sound.tally (S : Sound c n) (upto after : Usize) (hc : n + (after.val + 2 ^ 19) ≤ m) (hm : m < 2 ^ 31) :
    Sound (Builder.tally upto after c).2 m ∧ Noted c (Builder.tally upto after c).2 := by
  obtain ⟨k, lines, x⟩ := tally_checked S upto after hc hm
  have T := turn_settle (z := 0) S.firm
  obtain ⟨_, a⟩ := T.marks
  obtain ⟨_, b⟩ := x.marks
  obtain ⟨⟨F, eF, dF⟩, tl, k1⟩ := x.noted
  replace eF : c.plan.firm = some F := eF
  have y := a.trans b
  exact ⟨x.sound S.settle hm, y.wider, y.refused, y.fresh, x.lists.2, ⟨by unfold bareLines; rw [x.same.1]; exact T.lines, y.fixed.2.2.2⟩,
    x.lists.1, ⟨x.same.2.2.2.1, y.fixed.2.1, x.same.2.2.1, by simp [firmBits, dF, eF], by simp [dF, eF]⟩, k, tl, k1⟩

end Refine.SeedEngineFirm.Builder
