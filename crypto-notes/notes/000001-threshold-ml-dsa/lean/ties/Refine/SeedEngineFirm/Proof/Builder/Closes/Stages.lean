import Refine.SeedEngineFirm.Proof.Builder.Sound
import Refine.SeedEngine.Proof.Full.Closed.Stages
/-! # The stages of finish on a firm batch -/
noncomputable section
namespace Refine.SeedEngineFirm.Builder.Closing
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open Refine.SeedEngine Refine.SeedEngine.Batch
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Build (word vec snoc most need head told bare opening afterOf word_val vec_val snoc_val need_refused le_most most_le)
open Full (Firm Core Rest Even Own Wider fixedOf mem_get mem_vec of_snoc everyLine filed plainUse spent lineWires)
open Full.Closed (Good NoBlind Tied)
variable {c d e x : Program} {n m : ℕ}

/-- e differs from d in the firm part and the mark alone. -/
structure Edit (d e : Program) : Prop where
  same : ∃ o b, e = { d with plan.firm := o, refused := b }
  fixed : fixedOf e.plan = fixedOf d.plan ∧ tallies e.plan = tallies d.plan
  back : e.refused = false → d.refused = false
theorem Edit.own (a : Edit d e) {w : ℕ} (h : Own d w) : Own e w := by
  obtain ⟨⟨o, b, rfl⟩, f, -⟩ := a
  exact ⟨h.1, by rw [tallies_same, f.2]; exact h.2⟩
theorem Edit.good (a : Edit d e) (h : Good d n) (f : Firm e n) : Good e n := ⟨f, fun ok => by
  obtain ⟨g, r, k⟩ := h.2 (a.back ok)
  have own := fun w => a.own (w := w)
  obtain ⟨⟨o, b, rfl⟩, y, -⟩ := a
  obtain ⟨W, g'⟩ := g.same (d := { d with plan.firm := o, refused := b }) rfl rfl rfl rfl rfl rfl rfl g.slot g.checks
    (fun z => ⟨(g.batch z).1, (g.batch z).2.1, (g.batch z).2.2.1⟩) y.1 (by rw [tallies_same, y.2]; exact id)
  exact ⟨g', r.keep h.1 W own ⟨le_rfl, fun _ _ => .refl _⟩ rfl (fun _ => .inl) rfl rfl rfl rfl, k⟩⟩
theorem Edit.grown (a : Edit d e) (G : Full.Closed.Grown e x) : Full.Closed.Grown d { x with plan.firm := d.plan.firm } := by
  have own := fun w => a.own (w := w)
  obtain ⟨⟨o, b, rfl⟩, -, y⟩ := a
  exact ⟨⟨{ G.wider with firm := rfl }, fun w h => ⟨(G.holds.has w (own w h)).1, h.2⟩, G.holds.reach, G.holds.ties, G.holds.factors⟩, G.nodes,
    G.lines, G.same, G.streams, G.later, fun ok => y (G.refused ok), rfl, G.firm.2⟩
theorem edit_onFirm (d : Program) (p : Prop) (f : firm.Firm → firm.Firm)
    (hf : ∀ F, (f F).span = F.span ∧ (f F).audit = F.audit ∧ (f F).locks = F.locks) (ht : ∀ F, (f F).tallies = F.tallies) :
    Edit d (onFirm f (need d p)) := ⟨⟨_, _, rfl⟩, ⟨fixed_onFirm (c := d) hf, tallies_onFirm (c := d) ht⟩, fun y => ((need_refused ..).1 y).1⟩

/-! ## Rings -/
/-- The ring fits a check ring of b bits. -/
def Fit (b : ℕ) (r : Ring) : Prop := ∀ k, (r = .Z k → k.val ≤ b) ∧ (r = .L k → k.val = b)
def Opened (s : Step) : Prop := ∀ k, s.ring = .Z k → s.kind = .Open ∧ s.parts.val = []
structure Ringed (b : ℕ) (c : Program) : Prop where
  nodes : ∀ y ∈ c.plan.nodes.val, Fit b y.ring
  steps : ∀ s ∈ c.plan.steps.val, Opened s
theorem fit_of {b : ℕ} {r : Ring} (h : Full.Served r) : Fit b r := by
  rcases h with (rfl | rfl | rfl | rfl) | rfl | rfl <;> exact fun _ => ⟨nofun, nofun⟩
theorem opened_of {s : Step} (h : Full.Served s.ring) : Opened s := by
  rcases h with (h | h | h | h) | h | h <;> simp [Opened, h]
namespace Ringed
variable {b : ℕ} (h : Ringed b c) {ring : Ring}
include h
theorem same (e1 : d.plan.nodes = c.plan.nodes := by rfl) (e2 : d.plan.steps = c.plan.steps := by rfl) : Ringed b d := ⟨e1 ▸ h.nodes, e2 ▸ h.steps⟩
theorem need (p : Prop) : Ringed b (need c p) := h.same
theorem addLine (r k f w u s i) : Ringed b (Build.addLine r k f w u s i c) := h.same
theorem addShown (r k t z) : Ringed b (Build.addShown r k t z c).2 := h.same
theorem addNodes {l : List Node} (hl : ∀ y ∈ l, Fit b y.ring) : Ringed b (Full.addNodes l c).2 :=
  ⟨fun y hy => (List.mem_append.1 (mem_vec hy)).elim (h.nodes y) (hl y), h.steps⟩
theorem addStep {s : Step} (hs : Opened s) : Ringed b (Build.addStep s c).2 :=
  ⟨h.nodes, fun t ht => (of_snoc ht).elim (h.steps t) fun y => y ▸ hs⟩
theorem told {s : Step} (hs : Opened s) : Ringed b (told s c).2 := (h.addShown ..).addStep hs
theorem drawnIn (hr : Full.Served ring) (u y k a z) : Ringed b (Full.drawnIn u y ring k a z c).2 :=
  addNodes (c := Build.need _ _) h.same fun y hy => by obtain ⟨_, _, rfl⟩ := List.mem_mapIdx.1 hy; exact fit_of hr
theorem entered (hr : Full.Served ring) (j k r) : Ringed b (Full.entered j ring k r c).2 :=
  (((h.drawnIn hr ..).addShown ..).addNodes fun y hy => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 hy; exact fit_of hr).addStep (opened_of hr)
theorem input (j k r) : Ringed b (Full.input j .Bit k r c).2 := (h.need _).entered (.inl (.inl rfl)) ..
theorem given (k t U) : Ringed b (Full.given .K k t U c).2 :=
  ⟨fun y hy => (of_snoc hy).elim (h.nodes y) fun z => z ▸ fit_of (.inl (.inr (.inr (.inl rfl)))), h.steps⟩
theorem coin (a : ℕ) : Ringed b (Full.coin a c).2 :=
  (((h.drawnIn (ring := .K) (.inl (.inr (.inr (.inl rfl)))) .Source .All 1#usize 0#u32 false).need _).told
    (by exact fun _ _ => ⟨rfl, Build.vec_nil⟩)).addLine ..
theorem mapM {α β : Type} (f : α → Build.Makes β) (hf : ∀ a d, Ringed b d → Ringed b (f a d).2) (l : List α) :
    Ringed b (l.mapM (m := Build.Makes) f c).2 := Full.mapM_keeps f (fun _ d => Ringed b d) l c h fun _ _ d y => hf _ d y
theorem link : Ringed b (Full.link c) := by
  have small (k : ℕ) : Full.Served (if k = 0 then .Residue else .Short) := by split <;> simp [Full.Served, PlainRing]
  unfold Full.link
  dsimp only
  have a (l) := h.mapM (fun y : ℕ × ℕ => Full.firstSums y.1 y.2) (fun _ _ y => (y.drawnIn (small _) ..).input ..) l
  have a' (y : Program) (hy : Ringed b y) (t l) := hy.mapM (Full.secondSums t) (fun _ _ y => (y.told (opened_of (small _))).input ..) l
  have a'' (y : Program) (hy : Ringed b y) (t s l) := hy.mapM (Full.dealer t s) (fun _ _ y =>
    (((((((y.need _).entered (.inl (.inr (.inr (.inl rfl)))) ..).given ..).given ..).given ..).given ..).addLine ..).addLine ..) l
  have z (y : Program) (hy : Ringed b y) (k) : Ringed b { y with plan.link := k } := hy.same
  exact z _ (a'' _ ((a' _ ((a _).coin _) _ _).coin _) ..) _
end Ringed
/-- A place on values modulo 2^n reads a wire of its ring. -/
theorem step_wire (h : Firm c n) (g : Core c) {s : Step} (hs : s ∈ c.plan.steps.val) {k} (e : s.ring = .Z k) : ∃ y ∈ c.plan.nodes.val, y.ring = .Z k := by
  have hr := (h.steps _ hs).1
  have := h.small
  obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hs
  rw [Batch.Proof.step_eq hp] at e hr
  obtain ⟨v, b, y1, -, -, -, -, -, -, -, y2, -, -, -, -, -, -, y3, -⟩ := (g.steps p hp).get (by omega)
  change PlainRing (step c.plan p).ring ∨ WideStep _ (step c.plan p) ∨ ShortRing (step c.plan p).ring ∧ _ at y1
  obtain ⟨f, hf⟩ : ∃ f, (step c.plan p).form = some f := Option.ne_none_iff_exists'.1 fun z => by
    rcases y1 with y | y | y
    · simp [e, PlainRing] at y
    · simpa [e] using y.2.2.1.1 z
    · simp [e, ShortRing] at y
  cases o : (step c.plan p).dot with
  | none =>
    obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ ((y3 f hf).2.1 o)
    have := (y3 f hf).1.2.2 w hw
    exact ⟨_, mem_get this.1, this.2.1.trans e⟩
  | some t =>
    have := (y2 t o).1.2.2.2.2
    exact ⟨_, mem_get this.1, this.2.1.trans e⟩
theorem widened_edit (h : Firm c n) : Edit c (widened c) ∧ Firm (widened c) n := by
  unfold widened
  dsimp only
  split
  · exact ⟨⟨⟨_, _, rfl⟩, ⟨rfl, rfl⟩, id⟩, h⟩
  · exact ⟨edit_onFirm c _ _ (fun _ => ⟨rfl, rfl, rfl⟩) fun _ => rfl,
      (firm_onSame h ({ · with wide := c.wide.getD 0#usize }) (fun _ => rfl) fun F y => { h.extra F y with }).need _⟩
theorem widened_cases (S : Sound c n) (ok : (widened c).refused = false) (hr : c.plan.run = false) : ∃ G b, c.plan.firm = some G ∧
    (widened c).plan.firm = some { G with wide := b } ∧ Ringed b.val (widened c) ∧ b.val ≤ 22 ∧
    (1 ≤ b.val → c.wide.getD 1#usize = b) ∧ (b.val = 0 ∨ ∃ w < c.plan.nodes.val.length, ∃ j, (node c.plan w).ring = .Z j) := by
  obtain ⟨G, eG⟩ := firm_some S.firm
  unfold widened at *
  dsimp only at *
  split at ok <;> rename_i o
  · have z : G.wide.val = 0 := by simpa [firmBits, eG] using S.unwide o
    rw [if_pos o]
    refine ⟨G, G.wide, eG, eG, ⟨fun y hy k => ⟨fun a => absurd a (o y hy k).1, fun a => absurd a (o y hy k).2⟩, fun s hs k a => ?_⟩,
      by omega, by omega, .inl z⟩
    obtain ⟨y, hy, a⟩ := step_wire S.firm (S.ruled ok).1 hs a
    exact absurd a (o y hy k).1
  · obtain ⟨ok, p1, p2, p3⟩ := (need_refused ..).1 ok
    rw [if_neg o]
    refine ⟨G, c.wide.getD 0#usize, eG, congrArg (Option.map _) eG, ⟨fun y hy k => ⟨(p2 y hy k).1, fun a => congrArg _ ((p2 y hy k).2 a)⟩,
      fun s hs k a => ⟨(p3 s hs k a).1, (p3 s hs k a).2.1⟩⟩, p1, by cases c.wide <;> simp, .inr ?_⟩
    simp only [not_forall, not_and_or, not_not] at o
    obtain ⟨y, hy, j, a⟩ := o
    obtain ⟨w, hw, rfl⟩ := List.getElem_of_mem hy
    rw [Batch.Proof.node_eq hw] at a
    refine ⟨w, hw, j, a.resolve_right fun a => ?_⟩
    obtain ⟨t, ht, -⟩ := (S.ruled ok).2.2.inner w hw j a
    have z : Batch.tallies c.plan = [] := List.map_eq_nil_iff.1 ((S.rest ok).tallies.batch hr)
    simp [z] at ht

/-! ## The stages -/
/-- The program that the check starts from. -/
def searched (d : Program) : Program := onFirm ({ · with owners := vec (owners d.plan) }) (need d (Searched d.plan))
/-- d is the batch c after the link and the round of the weights, x has the places of the check as well, and k is its tally. -/
structure Staged (c d x : Program) (G : firm.Firm) (b : Usize) (k : Tallied) (m : ℕ) : Prop where
  firm : c.plan.firm = some G ∧ G.tallies.val = [] ∧ d.plan.firm = some { G with wide := b } ∧
    x.plan.firm = some { G with wide := b, owners := vec (owners d.plan) }
  first : Good d m ∧ NoBlind d ∧ Ringed b.val d ∧ Searched d.plan ∧ Full.Closed.Grown { c with plan.firm := d.plan.firm } d
  link : d.plan.own_wires.val = c.plan.nodes.val.length ∧ d.plan.folds.val = [] ∧
    d.plan.link.map (·.after.val) = (if c.plan.ties.val = [] then none else some (afterOf c.plan)) ∧
    (c.plan.ties.val ≠ [] → c.plan.numbers.val ≠ [] → Tied d ∧ afterOf c.plan + 4 ≤ d.plan.weighed.val)
  weighed : 1 ≤ d.plan.weighed.val ∧ Full.reach d ≤ d.plan.weighed.val ∧ d.plan.weighed.val < k.commit.val ∧
    ∀ s ∈ d.plan.steps.val, s.round.val ≤ d.plan.weighed.val
  good : Good x m ∧ m < 2 ^ 31 ∧ x.refused = false ∧ Even none x
  grown : Full.Closed.Grown d { x with plan.firm := d.plan.firm }
  still : x.plan.lines = d.plan.lines ∧ x.plan.own_wires = d.plan.own_wires ∧ x.plan.weighed = d.plan.weighed ∧ x.plan.link = d.plan.link ∧
    x.plan.folds = d.plan.folds
  inner : (∃ T, x.plan.steps.val = d.plan.steps.val ++ T ∧ ∀ s ∈ T, Inner d.plan.parties (Takes' d (everyLine d.plan)) (k.commit.val - 1) s) ∧
    ∀ y ∈ x.plan.nodes.val, y ∈ d.plan.nodes.val ∨ Takes' d (everyLine d.plan) y.ring
  tally : Pre x.plan k ∧ (k.tests.val.flatMap Slots.order).Perm (everyLine d.plan) ∧ k.«name».val = 0 ∧ k.wires.1.val = d.plan.nodes.val.length
  wide : b.val ≤ 22 ∧ (1 ≤ b.val → d.wide.getD 1#usize = b) ∧ (b.val = 0 ∨ ∃ w < c.plan.nodes.val.length, ∃ j, (node c.plan w).ring = .Z j)
  few : (dealers d.plan).length ≤ 32
theorem even_tallied {K} (h : Even K c) (lines after) : Even K (tallied lines after c).2 := by
  have b {d} (h : Even K d) (ring Part) : Even K (blinds ring Part d).2 := h.mapM _ (fun _ _ e => by split; exacts [e.apart .., e]) _
  rw [tallied_eq]
  refine (Even.mapM (c := before c lines after) h.same _ (fun _ _ e => ?_) _).same
  unfold test
  exact b (b ((e.levels ..).mapM (last _ _) (fun _ _ e => ((e.apart ..).told rfl).apart ..) _) ..) ..
/-- The round of the weights. -/
def weighedOf (d : Program) : ℕ := max (max 1 (most ((d.plan.steps.val.filter fun s => ∀ v, s.kind ≠ .Loose v).map (·.round.val))))
  (most ((Full.formed d).map fun L => Build.readyOf d L.form))
theorem weighed_facts (h : Firm d n) : Full.reach d ≤ weighedOf d ∧ weighedOf d ≤ n + 1 := by
  refine ⟨max_le_max le_rfl (most_le fun y hy => ?_), max_le (max_le (by omega) (most_le fun y hy => ?_)) (most_le fun y hy => ?_)⟩
  · obtain ⟨L, hL, rfl⟩ := List.mem_map.1 hy
    refine le_trans (most_le fun z hz => ?_) (le_most (List.mem_map_of_mem hL))
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz
    exact le_most (List.mem_map_of_mem (Build.mem_reads hw))
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hy
    exact (h.steps s (List.mem_of_mem_filter hs)).1.trans (Nat.le_succ _)
  · obtain ⟨L, hL, rfl⟩ := List.mem_map.1 hy
    refine most_le fun z hz => ?_
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz
    have y := (h.lines L (List.mem_of_mem_filter hL)).2
    exact (h.wire ((List.mem_append.1 hw).elim (fun a => y.2.2.1 w (by simp [lineWires, a])) fun a => (y.1 w a).2)).2.2.1.trans (Nat.le_succ _)
theorem staged (S : Sound c n) (hn : n + 2 ^ 24 < 2 ^ 31) (ok0 : c.refused = false) (hr : c.plan.run = false) (ok : (closed c).refused = false) :
    ∃ d x G b k m, Staged c d x G b k m ∧
      closed c = ending (onFirm (fun F => { F with tallies := snoc F.tallies k }) { x with slot := d.slot }) := by
  obtain ⟨g, r, u⟩ := S.ruled ok0
  have nb := u.streams hr
  obtain ⟨E0, f0⟩ := widened_edit S.firm
  have G1 := E0.good ⟨S.firm, fun _ => ⟨g, r, hr, fun G hG => by rcases nb G hG with y | y <;> rw [y] <;> rfl⟩⟩ f0
  have cs := fun y => widened_cases S y hr
  have cl : closed c = let d := weigh (if c.plan.ties.val ≠ [] then Full.link (opening (widened c)) else opening (widened c))
      ending (tallied (everyLine d.plan) d.plan.weighed.val (searched d)).2 := by
    obtain ⟨o, b, y⟩ := E0.same
    unfold closed; rw [y]; rfl
  obtain ⟨o, b', e0⟩ := E0.same
  rw [e0] at G1 cs cl
  obtain ⟨i1, k1, o1, f1, b1, l1, t1⟩ := Full.Closed.linked_spec G1 S.small (fun _ => nb) u.none
  have ev : Even none _ := (S.even.same (d := { c with plan.firm := o, refused := b' })).linked
  have rg (b) (y : Ringed b { c with plan.firm := o, refused := b' }) : Ringed b (if c.plan.ties.val ≠ [] then
      Full.link (opening { c with plan.firm := o, refused := b' }) else opening { c with plan.firm := o, refused := b' }) := by
    split
    exacts [(y.same (d := opening _)).link, y.same]
  have dl : (dealers (if c.plan.ties.val ≠ [] then Full.link (opening { c with plan.firm := o, refused := b' }) else
      opening { c with plan.firm := o, refused := b' }).plan).length ≤ 32 := by
    split
    · have l {α} (v : List α) (hv : v.length ≤ 32) : (vec v).val.length ≤ 32 := by rwa [vec_val (by omega)]
      exact l _ ((Full.mapM_length ..).trans_le ((List.length_filter_le ..).trans (by simp)))
    · simp [dealers, opening, u.none.2]
  dsimp only at cl
  generalize (if c.plan.ties.val ≠ [] then Full.link (opening { c with plan.firm := o, refused := b' }) else
    opening { c with plan.firm := o, refused := b' }) = d0 at *
  obtain ⟨w1, w2⟩ := weighed_facts i1.1
  have wv : (weigh d0).plan.weighed.val = weighedOf d0 := word_val (n := weighedOf d0) (by omega)
  obtain ⟨i2, k2⟩ : Good (weigh d0) (n + 2 ^ 20) ∧ Full.Closed.Grown d0 (weigh d0) := Full.Closed.retag_spec i1 d0.plan.own_wires (word (weighedOf d0))
    d0.plan.link (.inl rfl) i1.1.lengths.2.2.2.2.1 fun y => ((need_refused ..).1 y).1
  have E1 : Edit (weigh d0) (searched (weigh d0)) := edit_onFirm _ _ _ (fun _ => ⟨rfl, rfl, rfl⟩) fun _ => rfl
  have f2 : Firm (searched (weigh d0)) (n + 2 ^ 20) := firm_onSame (i2.1.need _)
    ({ · with owners := vec (owners (weigh d0).plan) }) (fun _ => rfl) fun F y => { i2.1.extra F y with }
  have G2 := E1.good i2 f2
  have hl : (everyLine (weigh d0).plan).Nodup ∧ ∀ i ∈ everyLine (weigh d0).plan, i < (searched (weigh d0)).plan.lines.val.length :=
    ⟨List.nodup_range, fun _ => List.mem_range.1⟩
  obtain ⟨x, m, k, hm, -, M, eT, kw, -, kn, rest⟩ := tallied_stage (after := (weigh d0).plan.weighed.val) f2 hl (by omega)
    fun y => ⟨(G2.2 y).1, (G2.2 y).2.1⟩
  have ev' : Even none (tallied (everyLine (weigh d0).plan) (weigh d0).plan.weighed.val (searched (weigh d0))).2 :=
    even_tallied (c := searched (weigh d0)) ev.same ..
  rw [cl, eT] at ok ⊢
  rw [eT] at ev'
  obtain ⟨okx, -, few, -⟩ := (need_refused ..).1 ok
  obtain ⟨i3, k3⟩ : Good (before (searched (weigh d0)) (everyLine (weigh d0).plan) (weigh d0).plan.weighed.val) (n + 2 ^ 20) ∧
      Full.Closed.Grown (searched (weigh d0)) (before (searched (weigh d0)) (everyLine (weigh d0).plan) (weigh d0).plan.weighed.val) :=
    Full.Closed.retag_spec G2 (s := 0#usize) d0.plan.own_wires (weigh d0).plan.weighed d0.plan.link (.inr rfl) i1.1.lengths.2.2.2.2.1
      fun y => ((need_refused ..).1 y).1
  obtain ⟨N, U, T, a1, a2, a3, a4⟩ := M.app
  have A := Full.Closed.atom_of i3 M.firm a1 a2 fun y z => ⟨M.core z y, Full.Closed.no_lines, fun s hs f hf => (by rw [(a3 s hs).1.1] at hf; cases hf),
    fun j j1 j2 => by
      have := M.marks.regions j j2
      rw [if_neg (not_lt.2 j1)] at this
      rcases this.1 with z | z | z <;> rw [z] <;> rfl⟩
  have G3 := E1.grown (k3.trans A.grown)
  have oks := (need_refused ..).1 ((k3.trans A.grown).refused okx)
  have G0 := k1.trans k2
  obtain ⟨G, b, e1, e2, e3, e4⟩ := cs (G0.refused oks.1)
  have e5 : (weigh d0).plan.firm = some { G with wide := b } := G0.firm.1.trans e2
  have e6 : x.plan.firm = some { G with wide := b, owners := vec (owners (weigh d0).plan) } := A.grown.firm.1.trans (congrArg (Option.map _) e5)
  have t0 : G.tallies.val = [] := by simpa [bareTallies, Batch.tallies, e1] using (S.rest ok0).tallies.batch hr
  obtain ⟨⟨lt, -⟩, pre⟩ := rest okx
  obtain ⟨p1, p2, -⟩ := pre (.inr ⟨(G2.2 ((k3.trans A.grown).refused okx)).2.2.1, rfl, wv ▸ w1, oks.2.2.2.2.1⟩)
  have rv : k.commit.val + 1 < 256 := by
    simpa [lastReveal, tallies, onFirm, e6, snoc_val (v := G.tallies) k (by simp [t0]), t0, most] using few
  refine ⟨weigh d0, x, G, b, k, n + 2 ^ 20 + (weigh d0).plan.weighed.val + 2 ^ 19, ⟨⟨e1, t0, e5, e6⟩,
    ⟨i2.mono (by omega) (by omega), fun y => b1 (k2.refused y), (rg _ e3).same, oks.2, ?_⟩, ⟨o1, f1, l1, fun y z => ?_⟩,
    ⟨wv ▸ le_max_of_le_left (le_max_left ..), wv ▸ w1, lt, fun s hs => wv ▸ le_max_of_le_left (le_max_of_le_right (le_most
      (List.mem_map_of_mem (List.mem_filter.2 ⟨hs, by simpa using (oks.2.1 s hs).1⟩))))⟩,
    ⟨A.good.mono hm (by omega), by omega, okx, ev'.same⟩, G3, ⟨alloc.vec.Vec.ext _ _ (a1.lines.trans (List.append_nil _)), A.still.2⟩,
    ⟨⟨T, a1.steps, a3⟩, fun y hy => (List.mem_append.1 (a1.nodes ▸ hy)).imp_right fun z => (a4 y z).1⟩,
    ⟨p1, p2, by rw [kn.2, show (searched (weigh d0)).«name» = _ from ((i2.2 oks.1).1.batch (i2.2 oks.1).2.2.1).1]; rfl, kw.1⟩,
    ⟨e4.1, fun y => G0.firm.2 ▸ e4.2.1 y, e4.2.2⟩, dl⟩, rfl⟩
  · rw [G0.firm.1]
    exact { G0 with holds := { G0.holds with }, refused := fun _ => ok0 }
  · obtain ⟨a, z⟩ := t1 (k2.refused oks.1) y z
    exact ⟨a.mono i1.1 (i1.2 (k2.refused oks.1)).1 k2 rfl, wv ▸ z.trans w1⟩

end Refine.SeedEngineFirm.Builder.Closing
