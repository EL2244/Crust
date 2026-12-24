import Refine.Yedoma.Proof.Code.BuildsSends
import Refine.Yedoma.Checked
import Refine.Yedoma.Proof.Net
/-! # Outputs, ties and the calls of runs -/
noncomputable section
namespace Refine.Yedoma.Joined
open Aeneas Aeneas.Std Result Rust yedoma Classical Function Refine.SeedEngine Refine.SeedEngine.Batch
open _root_.seed_engine.program (Program Plan Wire Public Line)
open Full (Firm Marks Adds lineWires has_iff prefix_get get_left mem_get spent)
open Full (Call May of_snoc maskedIn runCalls_holds)
open Full.Code (firstCalls_holds laterCalls_holds)
variable {aes : Cipher} {c d : Program} {n : Net} {z k m : ℕ}

theorem Shows.output (h : Shows c n z) {w : Wire} {x} (hx : n.node w = some x) (b : Full.Built (Batch.Build.output w c) (2 ^ 28 + 2 ^ 26 + m) ∧ m ≤ room)
    (hm : z ≤ m) : Shows (Batch.Build.output w c) { n.tick with node := update n.node w (some { x with output := true }) } m := by
  have f := h.firm.1
  have W := (Marks.output f.under (by have := f.small; omega) w).wider
  have e := Full.output_nodes f w
  have len : (Batch.Build.output w c).plan.nodes.val.length = c.plan.nodes.val.length := by rw [e]; simp
  have lt := (h.plan.1.nodes w x hx).1.1
  have out (v) (hv : v < c.plan.nodes.val.length) : (node (Batch.Build.output w c).plan v).output = ((node c.plan v).output || decide (v = w.val)) := by
    unfold node; rw [e]
    by_cases o : w.val = v
    · subst o; rw [getElem!_pos _ _ (by simpa using hv), List.getElem_set_self]; simp
    · rw [List.getElem!_eq_getElem?_getD (l := List.set ..), List.getElem?_set_ne o, ← List.getElem!_eq_getElem?_getD]; simp [Ne.symm o]
  have back {v y} (hy : update n.node w (some { x with output := true }) v = some y) :
      ∃ y', n.node v = some y' ∧ y = { y' with output := y.output } ∧ (y.output → y'.output ∨ v = w) := by
    by_cases o : v = w
    · subst o; obtain rfl : { x with output := true } = y := by simpa using hy
      exact ⟨x, hx, rfl, fun _ => .inr rfl⟩
    · exact ⟨y, by simpa [o] using hy, rfl, .inl⟩
  have has {v} : Net.Has { n.tick with node := update n.node w (some { x with output := true }) } v ↔ n.Has v := by
    by_cases o : v = w <;> simp [Net.Has, o, hx]
  have same (v) : Net.ring { n.tick with node := update n.node w (some { x with output := true }) } v = n.ring v ∧
      Net.ready { n.tick with node := update n.node w (some { x with output := true }) } [v] = n.ready [v] := by
    by_cases o : v = w <;> simp [Net.ring, Net.ready, o, hx]
  have p := h.plan.1
  refine ⟨b, ⟨⟨p.1, fun v y hy => ?_, p.3, p.4, p.5⟩, fun v y => ?_⟩, ⟨h.ties.1, le_trans (le_of_eq ?_) (h.ties.2.trans hm)⟩, fun e y hy => ?_, h.checks,
    ⟨h.last.1, fun L hL => ⟨fun v hv => ?_, (h.last.2 L hL).2⟩⟩, fun ok v y hy => ?_, len ▸ h.spent, h.sealing⟩
  · obtain ⟨y', e1, e2, e3⟩ := back hy
    obtain ⟨⟨a1, a2⟩, a3, a4, a5, a6, a7⟩ := p.nodes v y' e1
    have o := out _ a1
    rw [e2, IsWire, Comes, W.node _ a1]
    refine ⟨⟨len ▸ a1, a2⟩, a3, a4, a5, fun t => ?_, a7⟩
    rcases e3 t with t | rfl <;> simp [o, *]
  · obtain ⟨a, b⟩ := has_iff.1 (h.plan.2 v (has.1 y))
    exact has_iff.2 ⟨len ▸ a, b⟩
  · refine congrArg _ (List.map_congr_left fun t ht => congrArg _ (List.map_congr_left fun v hv => ?_))
    rw [W.node _ ((f.ties t (List.mem_range.1 ht)).2 v hv)]
  · obtain ⟨a1, a2, ⟨b1, b2, b3, b4⟩, a4, a5, a6, a7, a8⟩ := h.early e y hy
    exact ⟨a1, a2, ⟨has.2 b1, has.2 b2, b3, (same _).1 ▸ b4⟩, a4, a5, a6, fun v m => ⟨has.2 (a7 v m).1, (same v).2 ▸ (a7 v m).2⟩, a8⟩
  · rw [W.node _ ((f.lines L hL).2.2.2.1 v hv)]; exact (h.last.2 L hL).1 v hv
  · obtain ⟨y', e1, e2, -⟩ := back hy
    rw [e2, W.node _ (p.nodes v y' e1).1.1]
    exact h.sources ok v y' e1
theorem Shows.ahead (h : Shows d n z) (e : Usize) (y) (he : let a := d.growth.ahead.val[e.val]!
    e.val < d.growth.ahead.val.length ∧ a.inner = dotOf y.1 y.2.1 y.2.2.1 ∧ n.Dots y.1 y.2.1 y.2.2.1 ∧
      (Batch.step d.plan a.place.val).round.val = y.2.2.2 ∧ y.2.2.2 ≤ n.last ∧ a.dot = Full.outerDot a.dot.left a.inner a.linear ∧
      (∀ w ∈ [a.dot.left.wire, a.linear], n.Has w ∧ n.ready [w] ≤ n.last) ∧
      ∀ u ∈ (Batch.step d.plan a.place.val).public, (Batch.shown d.plan u.val).ready.val ≤ n.last) :
    Shows d { n with early := update n.early e (some y) } z := by
  refine ⟨h.built, ⟨⟨h.plan.1.1, h.plan.1.2, h.plan.1.3, h.plan.1.4, h.plan.1.5⟩, h.plan.2⟩, h.ties, fun i x hx => ?_, h.checks, h.last, h.sources, h.spent, h.sealing⟩
  by_cases o : i = e
  · subst o
    obtain rfl : y = x := by simpa using hx
    exact he
  · exact h.early i x (by simpa [o] using hx)
theorem Shows.check (h : Shows d n z) (i : Usize) (hi : i.val < d.plan.checks.val.length) {p : Prop} (hp : p → d.refused) :
    Shows d { n with check := update n.check i (some d.plan.checks.val[i.val]!.verdict.val), refused := n.refused ∨ p } z := by
  refine ⟨h.built, ⟨⟨h.plan.1.1, h.plan.1.2, h.plan.1.3, h.plan.1.4, h.plan.1.5⟩, h.plan.2⟩, h.ties, h.early, ⟨fun j u hu => ?_, fun o => o.elim h.checks.2 hp⟩,
    h.last, h.sources, h.spent, h.sealing⟩
  by_cases o : j = i
  · subst o; exact ⟨hi, by simpa using hu⟩
  · exact h.checks.1 j u (by simpa [o] using hu)
/-- A step that changes only names and rules of lines. -/
theorem Shows.renamed (h : Shows c n z) (s : Step c d) (b : Full.Built d (2 ^ 28 + 2 ^ 26 + m) ∧ m ≤ room) (hm : z ≤ m) (e : d.plan.ties = c.plan.ties)
    (l : Full.Lined c.plan d.plan ∧ d.plan.lines.val.length = c.plan.lines.val.length) (j)
    (hs : Still c d ∨ (d.refused = false → ∀ w, ∀ y ∈ n.node w, y.made ≠ .ofSet ∧ ∀ G a, (node d.plan w.val).op ≠ .Drawn G a)) :
    Shows d { n with calls := j } m := by
  have := h.step s b (by rw [s.tiedAll h.firm.1 e]; exact h.ties.2.trans hm) 0 j (.inl (Nat.zero_le _)) (fun L y => .inl ((l.1.both l.2).2 L y)) hs
  rwa [sends_zero] at this
theorem Shows.tied (h : Shows c n z) (hz : z + (64 + k) ≤ room) (x : Call) (ok : x.Ok c) (h1 : x.cost c ≤ 64 + k) (h2 : x.adds c = x.cost c) (u : Usual x)
    {l : List Wire} (hl : l.length < lanes) (has : ∀ w ∈ l, n.Has w) (hk : (l.map n.count).sum ≤ k) {p}
    (e : x.next c = Build.need { c with plan.ties := Build.snoc c.plan.ties (Build.vec l) } p) :
    May c x ∧ n.tie (word c.plan.ties.val.length) = none ∧ Shows (x.next c) (n.links (word c.plan.ties.val.length) (l, [])) (z + (64 + k)) := by
  obtain ⟨may, bt, hc⟩ := h.may hz x ok (by omega) (by omega)
  have := h.firm.1.lengths; have := h.firm.2
  have w : (word c.plan.ties.val.length).val = c.plan.ties.val.length := small (by omega)
  have e1 : (x.next c).plan.ties.val = c.plan.ties.val ++ [Build.vec l] := by rw [e]; exact Build.snoc_val _ (by omega)
  obtain ⟨s, t⟩ := h.usual ok hc u (e1 ▸ List.prefix_append ..) (same_ahead (by rw [e]; rfl)) (fun _ y => .inl (by rwa [e] at y)) (by rw [e]; rfl)
  have := h.step s bt ?_ 0 (n.calls + 1) (.inl (Nat.zero_le _)) (fun L y => .inl ⟨L, by rwa [e] at y, .refl _⟩) (.inl t)
  · rw [sends_zero] at this
    exact ⟨may, by_contra fun o => by have := h.ties.1 _ o; omega, this.tie _ _ (by rw [w, e1]; simp)⟩
  · unfold tiedAll
    rw [e1, List.length_append, List.length_singleton, List.range_succ, List.map_append, List.sum_append,
      List.map_congr_left fun t ht => s.tied h.firm.1 (List.mem_range.1 ht)]
    have : Batch.tied (x.next c).plan c.plan.ties.val.length = (l.map n.count).sum := by
      rw [Batch.tied, sides, e1, Build.getElem!_snoc, Build.vec_val (by unfold lanes at hl; omega), nats, List.map_map]
      exact congrArg _ (List.map_congr_left fun v hv => by simp only [Function.comp, s.node (h.lt (has v hv)), (h.wire (has v hv)).2.1])
    exact (Nat.add_le_add h.ties.2 (show _ ≤ k by simpa [this] using hk)).trans (by omega)
theorem outer_cost (h : Shows c n z) {L ψ μ} (x : n.Has L.wire) :
    Full.dotCost c (Full.outerDot L ψ μ) ≤ 2 * (ψ.rows.val * ψ.cols.val) + 3 * ψ.cols.val + 12 := by
  obtain ⟨r, -, -, -, rs⟩ := h.wire x
  have sp : Full.room (n.ring L.wire) (ψ.cols.val + 1) ≤ ψ.cols.val + 1 := by rcases rs with o | o | o <;> simp [o, Full.room, Build.room]; omega
  simp [Full.dotCost, Full.outerDot, Build.wire, r]; omega

/-! ## What the places of a check leave -/
def Quiet (c d : Program) : Prop := d.plan.ties = c.plan.ties ∧ d.plan.lines = c.plan.lines ∧ d.growth.ahead = c.growth.ahead ∧
  d.growth.nodes = c.growth.nodes ∧ ∀ s ∈ d.plan.steps.val, s ∈ c.plan.steps.val ∨ s.also.val = []
theorem Quiet.mapM {α β : Type} (f : α → Batch.Build.Makes β) (hf : ∀ x d, Quiet c d → Quiet c (f x d).2) :
    ∀ (l : List α) d, Quiet c d → Quiet c (l.mapM (m := Batch.Build.Makes) f d).2
  | [], _, h => h
  | x :: l, d, h => by rw [List.mapM_cons]; exact Quiet.mapM f hf l _ (hf x d h)
theorem Quiet.masked (h : Quiet c d) (s y k) : Quiet c (Full.masked s y k d).2 := by
  obtain ⟨m1, m2, -, m4⟩ := masked_same d s y k 0#u32
  refine ⟨m1.trans h.1, m4.trans h.2.1, (congrArg (·.ahead) m2).trans h.2.2.1, (congrArg (·.nodes) m2).trans h.2.2.2.1,
    fun t ht => (of_snoc ht).elim (h.2.2.2.2 t) fun e => .inr (List.eq_nil_iff_forall_not_mem.2 fun a ha => ?_)⟩
  rw [e] at ha
  have := Full.mem_vec ha
  rw [Full.drawnIn_fst, Full.listed_none] at this
  generalize (Full.addNodes _ _).1 = o at this
  cases o <;> simp at this
theorem Quiet.folds (h : Quiet c d) (P among after R) : Quiet c (Full.folds P among after R d).2 := by
  have a : ∀ r U l w d, Quiet c d → Quiet c (Full.levels r U l w d).2 := fun r U l w d h =>
    Quiet.mapM (fun b : ℕ × ℕ => Full.level r U b.1 (w + 1 + b.2)) (fun _ _ e => e.masked ..) _ _ h
  have b : ∀ r U l w d, Quiet c d → Quiet c (Full.lastMask r U l w d).2 := fun r U l w d h => by
    unfold Full.lastMask
    split
    · exact h
    · exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun t ht => (of_snoc ht).elim (h.2.2.2.2 t) fun e => .inr (e ▸ Build.vec_nil)⟩
  have e : ∀ u r k s o d, Quiet c d → Quiet c (Full.apart u r k s o d).2 := fun _ _ _ _ _ _ h => h
  refine Quiet.mapM _ (fun s d x => ?_) _ _ (e _ _ _ _ _ _ (b _ _ _ _ _ (a _ _ _ _ _ h)))
  split
  · exact e _ _ _ _ _ _ x
  · exact x

variable [X : seed_engine.Ext] (W : Words64)
include W
theorem output_law (w x) (hx : n.node w = some x) : (sight aes).Makes n 0 (Build.output w) fun _ n' =>
    n' = { n.tick with node := update n.node w (some { x with output := true }) } := fun c z h hz => by
  obtain ⟨m, b, -⟩ := Shows.may h hz (.first (.output w)) (h.plan.2 w (Net.has_of hx)) (by show 1 + 0 ≤ _; omega) (by show 1 + 0 ≤ _; omega)
  exact ⟨_, _, _, changed trivial ((firstCalls_holds W c).2.1 _ m), Shows.output h hx b (by omega), rfl⟩
theorem tag_law (r) : (sight aes).Makes n 0 (Build.tag r) fun _ n' => n' = n.tick := fun c z h hz => by
  obtain ⟨m, b, hc⟩ := Shows.may h hz (.tag r) trivial (by show 1 ≤ _; omega) (by show 1 ≤ _; omega)
  have f := h.firm.1
  have := f.lengths; have := f.small; have := f.lines_le
  obtain ⟨s, t⟩ := Shows.usual h (x := .tag r) trivial hc ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩ List.prefix_rfl
    ⟨(Full.later_length _ _ _ (by omega)).ge, fun e he => by
      simp only [Call.next, Full.tag]
      rw [Full.later_val _ _ _ (by omega), Full.get_mapIdx _ he]
      split <;> exact ⟨rfl, rfl, rfl, rfl⟩⟩ (fun _ => .inl) rfl
  exact ⟨_, _, _, changed trivial (((runCalls_holds W).2 c).2.1 r m), Shows.renamed h s b (by omega) rfl
    ⟨((Marks.refl f.under).tag r (by omega)).lines, Full.later_length _ _ _ (by omega)⟩ _ (.inl t), rfl⟩
theorem named_law (a i) (ha : a < lanes) (hi : i < 2 ^ 16) : (sight aes).Makes n i (Build.named a i) fun _ n' => n' = n.tick := fun c z h hz => by
  have e : Call.cost c (.named (word a) (word i)) = i + 1 := by simp only [Call.cost, small (show i < 2 ^ 32 by omega)]
  obtain ⟨m, b, -⟩ := Shows.may h hz (.named (word a) (word i)) trivial (by omega) (e.le.trans (by omega))
  have f := h.firm.1
  have := f.small
  have x := ((Marks.refl f.under).need (c.plan.run ∧ (word i).val < 2 ^ 16)).settle (by omega)
  obtain ⟨s, t⟩ := step_of x (((Adds.refl f.under).need _).settle (by omega)).1 List.prefix_rfl (same_ahead' c) (fun _ => .inl) rfl h.spent.1
    f.forced rfl
  exact ⟨_, _, _, changed ⟨ha, hi⟩ (((runCalls_holds W).2 c).1 _ _ m), Shows.renamed h (d := Full.named (word a) (word i) c) ⟨s.1, s.2, s.3, s.4, s.5, s.6, s.7⟩ b (by omega) rfl
    ⟨x.lines, (f.need _).settle_lengths.1⟩ _ (.inl t), rfl⟩
theorem ties_law (l) (hl : l.length < lanes) (has : ∀ w ∈ l, n.Has w) (x) (hx : x = Build.tieParts l ∨ ∃ w, l = [w] ∧ x = Build.tie w) :
    (sight aes).Makes n (l.length + (l.map n.count).sum) x fun t n' => n.tie t = none ∧ n' = n.links t (l, []) := fun c z h hz => by
  obtain rfl | ⟨w, rfl, rfl⟩ := hx
  · have v : (slice l).val = l := slice_val (hl.le.trans lanes_le)
    obtain ⟨m, t0, t⟩ := Shows.tied h hz (.tieParts l) (fun w m => h.plan.2 w (has w m)) (by
      simp only [Call.cost, List.map_congr_left (f := fun w => (Build.wire c w).count.val) fun w m => (Shows.wire h (has w m)).2.1]; omega) rfl
      ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩ hl has (by omega) rfl
    rw [← v] at m
    exact ⟨_, _, _, made hl ((laterCalls_holds W c).2.2.2.2.2.2.1 _ m), by rw [v]; exact t, t0, rfl⟩
  · obtain ⟨m, t0, t⟩ := Shows.tied h hz (.first (.tie w)) (h.plan.2 w (has w (by simp))) (by show 1 + 0 ≤ _; omega) rfl
      ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩ hl has (by omega) rfl
    exact ⟨_, _, _, made trivial ((firstCalls_holds W c).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ m), t, t0, rfl⟩
theorem numbers_law (j l t x) (hj : j < 32) (hl : l.length ≤ 32) (has : ∀ w ∈ l, n.Has w) (ht : n.tie t = some x) :
    (sight aes).Makes n (16 * l.length) (Build.numbers j l t) fun _ n' => n' = n.links t (x.1, x.2 ++ [(j, l)]) := fun c z h hz => by
  have v : (slice (l.zipIdx.map fun x => (x.1, word32 (2 ^ x.2)))).val = _ := slice_val (by have := lanes_le; unfold lanes at this; simp; omega)
  have lt := h.ties.1 t (by simp [ht])
  have e : Call.cost c (.first (.numbers (word j) (l.zipIdx.map fun x => (x.1, word32 (2 ^ x.2))) (.Direct t 1#u32))) = 16 * l.length + 1 := by
    simp [Call.cost, Build.Call.cost]
  obtain ⟨m, s, y⟩ := Shows.quiet h hz (.first (.numbers (word j) (l.zipIdx.map fun x => (x.1, word32 (2 ^ x.2))) (.Direct t 1#u32)))
    ⟨fun b m => by obtain ⟨a, m', rfl⟩ := List.mem_map.1 m; exact h.plan.2 _ (has _ (List.fst_mem_of_mem_zipIdx m')), nofun, lt⟩ (by omega)
    (e.le.trans (by omega))
  rw [← v] at m y
  exact ⟨_, _, _, changed ⟨hj, hl⟩ ((firstCalls_holds W c).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ _ m), y.tie t _ lt, rfl⟩
theorem early_law (left a b s e r) (hd : n.Dots a b s) (hb : Bounded left left s) (hl : n.Has left.wire) (he : n.Has e)
    (h0 : n.ready [left.wire, a.wire, b.wire, e] < r) (hr : r < late) :
    (sight aes).Makes n (3 * s.price + r) (Build.early left a b s e r) fun y n' => n.early y.1 = none ∧ Net.Shows
      { n.sends r with early := update n.early y.1 (some (a, b, s, r)) } y.2 ⟨.Short, s.cols, r, true, .early left a b s e⟩ n' := fun c z h hz => by
  obtain ⟨-, -, d3, d4, d5, d6⟩ := Shows.dot h hd rfl
  have o := outer_cost h (L := view left) (ψ := dotOf a b s) (μ := e) hl
  have cost : Call.cost c (.early (view left) (dotOf a b s) e (word r)) ≤ 64 + (3 * s.price + r) := by simp only [Call.cost, round hr]; omega
  have := h.firm.1.lengths; have := h.firm.2
  have w : (word c.growth.ahead.val.length).val = c.growth.ahead.val.length := small (by omega)
  have e1 : (Call.next c (.early (view left) (dotOf a b s) e (word r))).growth.ahead.val = c.growth.ahead.val ++
      [⟨word c.plan.steps.val.length, Full.outerDot (view left) (dotOf a b s) e, dotOf a b s, e, c.«name».1, false, 0#u64⟩] := Build.snoc_val _ (by omega)
  obtain ⟨m, t0, -, t1, -, -, t2, t⟩ := Shows.told h hz (.early (view left) (dotOf a b s) e (word r))
    ⟨h.plan.2 _ hl, ⟨h.plan.2 _ hd.1, h.plan.2 _ hd.2.1⟩, h.plan.2 _ he⟩ (by omega) cost ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩ _ ⟨rfl, rfl, rfl, rfl, rfl⟩
    ⟨by simp [e1], fun i hi => by rw [e1, get_left _ hi]; exact ⟨rfl, rfl, rfl, rfl⟩⟩ (y := ⟨.Short, s.cols, r, true, .early left a b s e⟩)
    ⟨rfl, d4, round hr, by have := hd.2.2.1.1 s.cols (by simp); unfold lanes; simp only; omega, rfl, rfl, rfl, .inl rfl⟩ fun _ => .inl
  refine ⟨_, _, _, made ⟨hd.2.2.1, hb, hr⟩ (((runCalls_holds W).2 c).2.2.1 _ _ _ _ m), ?_, by_contra fun o => ?_, t0, rfl⟩
  · refine t.ahead (word c.growth.ahead.val.length) (a, b, s, r) ?_
    rw [w, e1, Build.getElem!_snoc]
    dsimp only
    rw [t1]
    refine ⟨by simp, rfl, hd, round hr, le_max_right .., rfl, fun v hv => ?_, fun u hu => Option.some.inj hu ▸ t2.le.trans (le_max_right ..)⟩
    have : v ∈ [left.wire, a.wire, b.wire, e] ∧ n.Has v := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      exacts [⟨List.mem_cons_self, hl⟩, ⟨by simp, he⟩]
    exact ⟨this.2, ((one_le this.1).trans h0.le).trans (le_max_right ..)⟩
  · obtain ⟨y, e⟩ := Option.ne_none_iff_exists'.1 o
    exact absurd (h.early _ y e).1 (not_lt.2 w.ge)
theorem lateKeep_law (e a b s r' r) (he : n.early e = some (a, b, s, r')) (hr : r < late) : let k := max (n.ready [a.wire, b.wire]) (max r r') + 1
    (sight aes).Makes n (3 * s.price + r) (Build.lateKeep e r) fun w =>
      (n.sends k).Adds w ⟨n.ring a.wire, s.rows * s.cols * s.outer, k, .kept, .dot a b s none, 0#u32, false⟩ := fun c z h hz => by
  obtain ⟨a1, a2, hd, a4, a5, a6, a7, a8⟩ := h.early e _ he
  have f := h.firm.1
  have pl := (f.ahead _ (mem_get a1)).1
  have st := f.steps _ (mem_get pl)
  have := h.firm.2; have := f.lengths
  have fB := (f.kept a1).atSlot st.2.1
  generalize eA : c.growth.ahead.val[e.val]! = A at *
  dsimp only at a2 hd a4 a5 a6 a7 a8
  have o := outer_cost h (L := A.dot.left) (ψ := A.inner) (μ := A.linear) (a7 _ (by simp)).1
  obtain ⟨-, -, d3, -, d5, d6⟩ := Shows.dot h hd rfl
  rw [← a6, a2] at o
  have cost : Call.cost c (.late e (word r)) ≤ 64 + (3 * s.price + r) := by simp only [Call.cost, eA, a2, round hr]; omega
  let B : Program := { c with slot := (step c.plan A.place.val).slot, growth.ahead := Build.vec (c.growth.ahead.val.set e.val { A with kept := true }) }
  let B1 := Build.need B (A.kept = false ∧ A.«name» = c.«name».1)
  let t := word (max (word r).val (step c.plan A.place.val).round.val)
  let P := Full.dotPlace B1 .Kept A.inner none c.plan.parties.preparers t
  replace fB : Firm B (2 ^ 28 + 2 ^ 26 + z) := fB
  have has : ∀ w ∈ [a.wire, b.wire], n.Has w := by simp [hd.1, hd.2.1]
  have := Shows.ready_le h has
  obtain ⟨d1, d2, -⟩ := Shows.dot (d := B1) h hd rfl
  have tv : t.val = max r r' := by simp only [t, round hr, a4]; exact small (by have := st.1; unfold late at hr; unfold step at a4; omega)
  have f2 := (fB.need (A.kept = false ∧ A.«name» = c.«name».1)).need (Full.Dotted B1 A.inner none ∧ Build.Panel B1 c.plan.parties.preparers True ∧ Full.Lies B1 P)
  let Y := word (c.plan.nodes.val.length + 1)
  let L1 : Line := ⟨P.ring, P.count, Full.lone none, some Y, none, some P.slot, Build.ruled 0, some A.inner, Build.vec [], c.«name».1⟩
  let L2 : Line := ⟨.Short, A.dot.outer, Full.lone (some A.linear), none, (step c.plan A.place.val).public, some (step c.plan A.place.val).slot,
    Build.ruled 39 ||| A.rule, some { A.dot with right.wire := Y }, Build.vec [], 0#usize⟩
  have yv : Y.val = c.plan.nodes.val.length + (Batch.listed (0#u32 : U32).val).length + 1 := by rw [Full.listed_none]; exact small (by simp; omega)
  obtain ⟨m, n', y, x⟩ := Shows.maskedOne rfl f2 (Shows.masked h hz (.late e (word r)) a1 (by omega) cost ⟨nofun, nofun, nofun, nofun, nofun, nofun⟩ f2 ⟨rfl, rfl⟩
    P .All 0#u32 0#u32 (fun p => Full.addRow L2 { Full.addRow L1 p with slot := c.slot }) [L1, L2]
    (by simp only [Call.next, Full.late, Full.keepDot, Full.masked, eA]; rfl)
    (fun p => ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun x m => (of_snoc m).elim (fun m => (of_snoc m).imp id fun o => by simp [o]) fun o => .inr (by simp [o])⟩)
    ⟨by show _ ≤ (Build.vec _).val.length; rw [Build.vec_val (by simp; omega)]; simp, fun i hi => by
      simp only [B1, B, Build.need]
      rw [Build.vec_val (by simp; omega)]
      by_cases o : e.val = i
      · subst o; rw [eA, getElem!_pos _ _ (by simpa using hi), List.getElem_set_self]; exact ⟨rfl, rfl, rfl, rfl⟩
      · rw [List.getElem!_eq_getElem?_getD (l := List.set ..), List.getElem?_set_ne o, ← List.getElem!_eq_getElem?_getD]; exact ⟨rfl, rfl, rfl, rfl⟩⟩
    (y := ⟨n.ring a.wire, s.rows * s.cols * s.outer, max (n.ready [a.wire, b.wire]) (max r r') + 1, .kept, .dot a b s none, 0#u32, false⟩)
    ⟨by simp only [P, a2]; exact (Shows.wire h hd.1).1, by simp only [P, a2]; exact d2, by
      show (word (max (Full.dotReady B1 A.inner none) t.val + 1)).val = _
      rw [a2, Full.dotReady, if_pos d1, tv]
      exact (congrArg (fun x => (word (max x (max r r') + 1)).val) (Shows.most h has)).trans (small (by
        have := st.1; unfold late at hr; unfold step at a4; omega)), (Shows.wire h hd.1).2.2.2.2, hd.2.2.1.2.1, rfl⟩
    (.inl rfl) fun L hL => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hL
      rcases hL with rfl | rfl
      · refine ⟨fun w hw => ?_, fun _ o => by cases o⟩
        simp only [L1, a2, lineWires, Full.lone, formWires, nats, Build.vec_nil] at hw
        simp at hw
        rcases hw with rfl | rfl | rfl
        · exact .inl yv
        · exact .inr ⟨a.wire, rfl, hd.1, (one_le (l := [a.wire, b.wire]) (by simp)).trans (by simp only; omega)⟩
        · exact .inr ⟨b.wire, rfl, hd.2.1, (one_le (l := [a.wire, b.wire]) (by simp)).trans (by simp only; omega)⟩
      · refine ⟨fun w hw => ?_, fun u o => ⟨st.2.2.2.2.2 u o, (a8 u o).trans (le_max_left ..)⟩⟩
        simp only [L2, lineWires, Full.lone, formWires, nats, Build.vec_nil] at hw
        simp at hw
        rcases hw with rfl | rfl | rfl
        · exact .inr ⟨_, rfl, (a7 _ (by simp)).1, (a7 _ (by simp)).2.trans (le_max_left ..)⟩
        · exact .inr ⟨_, rfl, (a7 _ (by simp)).1, (a7 _ (by simp)).2.trans (le_max_left ..)⟩
        · exact .inl yv)
  exact ⟨_, _, n', made hr (((runCalls_holds W).2 c).2.2.2.1 _ _ m), y, x⟩
theorem check_law (r) (hr : r < late) : (sight aes).Makes n (2 ^ 18 + r) (Build.check r) fun c n' => ∃ v, n.check c = none ∧ v ≤ max n.last r + 64 ∧
    n' = { n with calls := n.calls + 17, check := update n.check c (some v), refused := n.refused ∨ v ≤ r } := fun c z h hz => by
  have e : Call.cost c (.check (word r)) = r + 2 ^ 18 := by simp only [Call.cost, round hr]
  obtain ⟨m, b, hc⟩ := Shows.may h hz (.check (word r)) trivial (by omega) (e.le.trans (by omega))
  have f := h.firm.1
  have := f.small
  obtain ⟨i, d, v, run, hi, hv, v1, v2⟩ := (Checked.checked W).1 c _ m
  have ed : (Full.runCheck (word r) c).2 = d := (Prod.mk.inj (ok_inj ((((runCalls_holds W).2 c).2.2.2.2.1 _ m).symm.trans run))).2
  obtain ⟨-, -, e1, e2, ⟨e3, e4⟩, -⟩ := Full.check_stage f h.built.1.ruled (word r) hc rfl rfl rfl
  obtain ⟨_, x⟩ := Full.check_marks f h.built.1.ruled (word r) hc
  have q : Quiet (Full.settle c) (Full.allFolds (Full.settle c) (word r)).2 := by
    unfold Full.allFolds
    exact Quiet.mapM _ (fun _ _ y => y.folds ..) _ _ ⟨rfl, rfl, rfl, rfl, fun _ => .inl⟩
  have ad := f.check_adds h.firm.2 (word r)
  have wd := ((Says.mk (c := c) rfl).runCheck (word r)).word
  simp only [Call.next] at b
  rw [ed] at e1 b wd
  generalize Full.newCheck c (word r) = K at e1 e2 e3 e4
  generalize (Full.allFolds (Full.settle c) (word r)).2 = y at e1 e4 x q ad
  subst e1
  obtain ⟨s, t⟩ := step_of x ad (q.1 ▸ List.prefix_rfl) (same_ahead q.2.2.1)
    (fun y hy => (q.2.2.2.2 y hy).imp id fun o => by simp [o]) q.2.2.2.1 h.spent.1 f.forced wd
  have l : y.plan.lines.val.length = _ := q.2.1 ▸ f.settle_lengths.1
  obtain rfl := ok_inj (hv.symm.trans (((runCalls_holds W).2 _).2.2.2.2.2.1 i (by rw [hi]; simp [e2])))
  have t := Shows.renamed h (d := { y with slot := c.slot, plan.checks := Build.snoc c.plan.checks K }) ⟨s.1, s.2, s.3, ⟨by simp [e2],
    fun j hj => by simp only [e2, get_left _ hj], fun j hj => (of_snoc hj).imp (fun o => ⟨j, o, rfl⟩) fun o => by rw [o]; exact ⟨e3.ge, e4.le⟩⟩, s.5, s.6, s.7⟩ b (by omega)
    q.1 ⟨x.lines, l⟩ (n.calls + 17) (.inl t)
  refine ⟨_, _, _, made hr run, t.check i (by simp [e2, hi]) fun o => v1 (by rwa [round hr]), _, by_contra fun o => ?_, v2.trans (Nat.add_le_add_right (max_le ((round hr).le.trans (le_max_right ..))
      (le_max_of_le_left (Build.most_le fun a ha => ?_))) _), rfl⟩
  · obtain ⟨y, e⟩ := Option.ne_none_iff_exists'.1 o
    have := (h.checks.1 _ y e).1; omega
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ha
    have hj := ((Full.uncovered_fits _).2 j hj).trans_eq f.settle_lengths.1
    obtain ⟨_, _, o⟩ := ((Marks.refl f.under).settle (by omega)).lines.2 j hj
    obtain ⟨y1, y2⟩ := h.last.2 _ (mem_get hj)
    rw [o]
    refine Build.most_le fun a ha => (List.mem_append.1 ha).elim (fun ha => ?_) fun ha => ?_ <;> obtain ⟨w, hw, rfl⟩ := List.mem_map.1 ha
    exacts [y1 w hw, y2 w (Option.mem_toList.1 hw)]

end Refine.Yedoma.Joined
