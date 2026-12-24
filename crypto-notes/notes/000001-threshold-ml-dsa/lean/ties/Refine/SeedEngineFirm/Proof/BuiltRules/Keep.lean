import Refine.SeedEngineFirm.Proof.BuiltRules.Tests
/-! # What built programs keep -/
noncomputable section
namespace Refine.SeedEngineFirm.Builder.Tidy
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open Refine.SeedEngine Refine.SeedEngine.Batch
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Tallied)
open Build (word vec snoc need told bare addNode addShown addStep Makes word_val vec_val snoc_val vec_nil need_refused)
open Full (Firm Unturned plainUse gives mem_get get_left get_right prefix_get addRow addNodes drawnIn apart maskedIn maskedStep toldStep
  mem_vec lone slotOf)
open Honest (checkPlaces)
open Full (settle)
variable {c d : Program} {m n : ℕ} {L : List Line}

/-- No two checks share a place, and each test keeps its rules. -/
def Tests (c : Program) : Prop := c.refused = false → (bareTallies c.plan).Pairwise (fun a b => (checkPlaces a).Disjoint (checkPlaces b)) ∧
  ∀ k ∈ bareTallies c.plan, ∀ t ∈ k.tests.val, TestAt 0 c.plan t
structure Tidied (c : Program) : Prop where
  gives : Gives c
  slots : Slots c
  rows : Rows c
  tests : Tests c
theorem Tests.up (x : Tests c) (a : Up c d) (e : bareTallies d.plan = bareTallies c.plan) : Tests d := fun ok =>
  e ▸ ⟨(x (a.refused ok)).1, fun k hk t ht => ((x (a.refused ok)).2 k hk t ht).up a ok⟩
theorem inside_of (h : Firm d m) {l : Line} (hl : l ∈ d.plan.lines.val) : Inside d.plan l :=
  let ⟨_, a, _, b, e, _⟩ := h.lines l hl
  ⟨fun w hw => (List.mem_append.1 (mem_rowWires hw)).elim (b w) fun y => (a w y).2, e⟩
theorem Tidied.called (x : Tidied c) (a : Called c d) (h : Firm d m) (e : bareTallies d.plan = bareTallies c.plan) : Tidied d :=
  let ⟨_, _, b, f⟩ := a
  ⟨b.gives x.gives, b.slots x.slots, b.rows f (fun _ _ hl => inside_of h (b.lines ▸ List.mem_append_right _ hl)) x.rows, x.tests.up b.up e⟩
theorem Tidied.neat (x : Tidied c) (a : Neat c d m []) (e : bareTallies d.plan = bareTallies c.plan := by rfl) : Tidied d :=
  ⟨a.gives x.gives, a.slots x.slots, a.rows fresh_nil (by simp) x.rows, x.tests.up a.up e⟩
theorem Tidied.output (x : Tidied c) (h : Firm c n) {w : Wire} (hw : w.val < c.plan.nodes.val.length) : Tidied (Build.output w c) := by
  have e := Full.output_nodes h w
  have W := (Full.Marks.output h.under (by have := h.small; omega) w).wider
  have l : (Build.output w c).plan.nodes.val.length = c.plan.nodes.val.length := by simp [e]
  have a : Up c (Build.output w c) := { Up.refl c with nodes := ⟨l.ge, fun v hv => ⟨W.op hv, (W.fields hv).2.2.2.2.1⟩⟩ }
  refine x.neat (m := n) ⟨⟨l ▸ h.lengths.1, (few_of h).2⟩, a, fun g => ⟨g.1, l ▸ g.2⟩, fun g ok => ⟨fun y hy => ?_, fun s hs => ((g ok).2 s hs).up a⟩,
    (List.append_nil _).symm⟩
  rcases List.mem_or_eq_of_mem_set (e ▸ hy) with o | rfl
  exacts [((g ok).1 y o).up a, ((g ok).1 _ (mem_get hw)).up a]
/-- A line without its name and rule. -/
def strip (L : Line) : Line := { L with «name» := 0#usize, rule := 0#u64 }
theorem Tidied.relines (x : Tidied c) (v : alloc.vec.Vec Line) (e : v.val.map strip = c.plan.lines.val.map strip) :
    Tidied { c with plan.lines := v } := by
  refine ⟨x.gives, x.slots, fun ok => ⟨fun l hl => ?_, fun z => ?_⟩, x.tests⟩
  · obtain ⟨k, hk, y⟩ := List.mem_map.1 (e ▸ List.mem_map_of_mem hl)
    have : Inside c.plan (strip k) ∧ Kinded c.plan (strip k) := (x.rows ok).1 k hk
    rw [y] at this
    exact this
  · have f {α} (g : Line → Option α) (hg : ∀ l, g (strip l) = g l) : v.val.filterMap g = c.plan.lines.val.filterMap g := by
      simpa [List.filterMap_map, Function.comp_def, hg] using congrArg (List.filterMap g) e
    exact ⟨f (·.wire) (fun _ => rfl) ▸ ((x.rows ok).2 z).1, f (·.public) (fun _ => rfl) ▸ ((x.rows ok).2 z).2⟩
theorem Tidied.same (x : Tidied c) (e : d.plan = c.plan) (ok : d.refused = false → c.refused = false) : Tidied d := by
  obtain ⟨a, b, r, t⟩ := x
  refine ⟨?_, fun y => ?_, fun y => ?_, fun y => ?_⟩
  exacts [by unfold Gives; rwa [e], e ▸ b (ok y), e ▸ r (ok y), e ▸ t (ok y)]
theorem Tidied.settle (x : Tidied c) (h : Firm c n) : Tidied (settle c) :=
  have := h.lines_le; have := h.small
  (x.relines (Full.settle c).plan.lines (Full.later_bare _ _ strip _ (by omega) fun _ => rfl)).same rfl fun y => ((need_refused ..).1 y).1
theorem Tidied.tag (x : Tidied c) (S : Sound c n) (u : U64) : Tidied (tag u c) := by
  have h := S.firm
  have := h.lines_le; have := h.small
  have y := x.relines (Full.tag u c).plan.lines (Full.later_bare _ _ strip _ (by omega) fun _ => by split <;> rfl)
  have f := few_of (h.tag u)
  exact y.neat ((Neat.refl (c := { c with plan.lines := (Full.tag u c).plan.lines }) f).same id (audit_onFirm (c := Full.tag u c) fun _ => rfl))
    (made_tag (z := 0) h u).2.1.calm.firm.1
theorem Tidied.tallied (x : Tidied c) (h : Firm c n) {lines : List ℕ} (hl : lines.Nodup ∧ ∀ i ∈ lines, i < c.plan.lines.val.length) {after : ℕ}
    (hs : n + after + 2 ^ 19 < 2 ^ 32 - 2 ^ 22) : Tidied (tallied lines after c).2 := by
  obtain ⟨a, k, e, -, y⟩ := neat_tallied h hl hs
  generalize (Builder.tallied lines after c).2 = d at *
  have bt : bareTallies d.plan = bareTallies c.plan ++ [{ k with rule := 0#u64 }] := (congrArg (List.map _) e).trans (List.map_append ..)
  refine ⟨a.gives x.gives, a.slots x.slots, a.rows fresh_nil (by simp) x.rows, fun ok => ?_⟩
  obtain ⟨t1, t2⟩ := x.tests (a.up.refused ok)
  rw [bt]
  refine ⟨List.pairwise_append.2 ⟨t1, List.pairwise_singleton .., fun i hi j hj p h1 h2 => ?_⟩, fun j hj t ht => ?_⟩
  · have := (TestAt.places (t2 i hi) p h1).2
    have := (TestAt.places (y ok) p (by rwa [List.mem_singleton.1 hj] at h2)).1
    omega
  · rcases List.mem_append.1 hj with o | o
    · exact (t2 j o t ht).up a.up ok
    · obtain ⟨y1, y2, y3⟩ := y ok t (by rwa [List.mem_singleton.1 o] at ht)
      exact ⟨fun p hp => ⟨⟨Nat.zero_le _, (y1 p hp).1.2⟩, (y1 p hp).2⟩, fun p hp => ⟨Nat.zero_le _, (y2 p hp).2⟩, y3⟩
/-- Blinds keep their pieces if each region changes in its start, or in its stream as well, as its copies do. -/
theorem Pieces.moved {P Q : Plan} {l} (x : Pieces P l) (e1 : Q.nodes = P.nodes) (e2 : Q.regions.val.length = P.regions.val.length)
    (h : ∀ r < P.regions.val.length, Blind (region P r) → Blind (region Q r) ∧ (region Q r).copy = (region P r).copy ∧ ∀ i ∈ (region P r).copy,
      i.val ≤ r → region P r = { region P i.val with slot := (region P r).slot, copy := (region P r).copy } →
      region Q r = { region Q i.val with slot := (region Q r).slot, copy := (region Q r).copy }) : Pieces Q l := by
  obtain ⟨f, x⟩ := x
  refine ⟨f, fun w hw => ?_⟩
  obtain ⟨x1, G, x2, x3, x4, x5, x6, x7⟩ := x w hw
  obtain ⟨y1, y2, y3⟩ := h _ x4 x5
  refine ⟨e1 ▸ x1, G, by unfold node; rw [e1]; exact x2, x3, e2 ▸ x4, y1, y2 ▸ x6, ?_⟩
  rcases x6 with rfl | ⟨i, hi, rfl⟩
  exacts [rfl, y3 i hi x3 x7]
theorem TestAt.moved {P Q : Plan} {a t} (x : TestAt a P t) (e1 : Q.nodes = P.nodes) (e2 : Q.steps = P.steps)
    (h : ∀ l, Pieces P l → Pieces Q l) : TestAt a Q t := by
  refine ⟨?_, e2 ▸ x.2.1, h _ x.2.2.1, h _ x.2.2.2⟩
  unfold Level At step node
  rw [e1, e2]; exact x.1
theorem Tidied.grew {s : Program} (x : Tidied s) (S : Sound s n) (y : Grew s d) : Tidied d := by
  obtain ⟨p1, p2, -⟩ := y.parts
  have l := (turned_all S.firm S.firm.laid).2
  have a : Neat s { d with plan.regions := s.plan.regions } n [] := (Neat.refl (few_of S.firm)).same y.back (fixed_parts p1).2.1.2
    (by rw [y.same]) (by rw [y.same]) (by rw [y.same]) (by rw [y.same]) rfl (by rw [y.same]) (by rw [y.same])
  have z := x.neat a (congrArg (List.map _) p2)
  refine ⟨z.gives, z.slots, z.rows, fun ok => ⟨(z.tests ok).1, fun k hk t ht => ((z.tests ok).2 k hk t ht).moved rfl rfl fun _ o => o.moved rfl
    (by rw [y.same]; exact l) fun r hr b => ?_⟩⟩
  have er : region d.plan = region (Full.place s).plan := by funext r; rw [y.same]; rfl
  have st := (S.turning (y.back ok)).streams
  change Blind (region s.plan r) at b
  change Blind (region d.plan r) ∧ (region d.plan r).copy = (region s.plan r).copy ∧ ∀ i ∈ (region s.plan r).copy, _ → region s.plan r =
    { region s.plan i.val with slot := (region s.plan r).slot, copy := (region s.plan r).copy } → region d.plan r =
    { region d.plan i.val with slot := (region d.plan r).slot, copy := (region d.plan r).copy }
  have p := (place_region S.firm).2 r hr
  have s1 := st r hr
  have nm : (region s.plan r).stream ≠ .Mask := fun e => by simp [Blind, e, plainUse] at b
  rw [er]
  dsimp only at p
  refine ⟨by split at p; exacts [p ▸ b, by rw [p.1]; simp [Blind, plainUse]], by split at p; exacts [by rw [p], by rw [p.1]], fun i hi le o => ?_⟩
  have q := (place_region S.firm).2 i.val (le.trans_lt hr)
  have s2 := st i.val (le.trans_lt hr)
  have es : (region s.plan i.val).stream = (region s.plan r).stream := by rw [o]
  dsimp only at q
  split at p <;> split at q <;> rename_i o1 o2
  · rw [p, q]; exact o
  · omega
  · rw [if_neg o1] at s1; rw [if_pos o2, es] at s2
    rcases s1 with e | e | e <;> simp [e] at s2
  · rw [p.1, q.1, p.2 i hi, if_neg (es ▸ nm), o]
theorem tidied_empty (h : c.plan.nodes.val = [] ∧ c.plan.steps.val = [] ∧ c.plan.lines.val = [] ∧ bareTallies c.plan = []) : Tidied c := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Gives, Slots, Rows, Tests, h]
theorem tidied_among (t U r) : Tidied (among t U r) := tidied_empty (by simp [among, Build.new, bareTallies, Batch.tallies])
theorem Tidied.next (x : Tidied c) (S : Sound c n) (y : Call) (hy : y.Ok c) (hc : n + y.cost c < 2 ^ 31) : Tidied (y.next c) := by
  have h := S.firm
  have le := adds_le c y
  rcases call_cases y with rfl | ⟨i, π, rfl⟩ | ⟨u, r, rfl⟩ | no
  · exact (x.settle h).grew S.settle (Builder.grew h)
  · exact ((x.same (d := need c (c.plan.run ∧ π.val < 2 ^ 16)) rfl fun y => ((need_refused ..).1 y).1).settle (h.need _)).same
      (d := Full.named i π c) rfl id
  · replace hc : n + r.val + 2 ^ 19 < 2 ^ 32 - 2 ^ 22 := by
      rw [Nat.add_assoc]; exact lt_trans hc (by norm_num)
    have y : Tidied (taking' c u) := (x.settle h).same rfl fun y => ((need_refused ..).1 y).1
    simp only [Call.next, tally_eq]
    exact y.tallied (firm_taking h u) (uncovered_fits (Full.settle c) u.val) hc
  by_cases o : ∃ u, y = .old (.tag u)
  · obtain ⟨u, rfl⟩ := o; exact x.tag S u
  by_cases o' : ∃ w, y = .old (.first (.output w))
  · obtain ⟨w, rfl⟩ := o'; exact x.output h (has_lt hy)
  obtain ⟨a, b, -⟩ := made_next (z := 0) h hc S.modes.2 y hy hc (Nat.le_add_left ..) (by omega) no fun _ _ => Nat.zero_le _
  exact x.called (called_next S y hy hc ⟨no, fun u e => o ⟨u, e⟩, fun w e => o' ⟨w, e⟩⟩) a b.calm.firm.1
theorem tidied (h : Built c n) : Tidied c := by
  induction h with
  | batch t U m a b d =>
    have l := Batch.Proof.listed_le U.val
    have f := few_of (firm_among a U false (m := 0) (by norm_num))
    obtain ⟨y, q, -⟩ := neat_mapM (c := among t U false) lock 80 (Quiet (among t U false)) (fun _ _ => True) (fun _ _ _ _ _ => id) (listed U.val) _ 0
      (.refl _) f (.refl _) (by omega) fun _ _ e _ _ v j hk =>
        ⟨((Neat.refl v).told _ ⟨rfl, rfl, vec_nil⟩ (fun _ => formAt_none rfl) hk).1, j.told _, fun _ => trivial⟩
    exact ((tidied_among t U false).neat y q.calm.firm.1).neat ((Neat.refl y.few).onFirm _) (congrArg (List.map _) (tallies_onFirm fun _ => rfl))
  | run t U m a b => exact tidied_among t U true
  | audit t U m a b => exact tidied_empty (by simp [audit, onFirm, among, Build.new, bareTallies, Batch.tallies])
  | call x b a d e ih => exact ih.next b.sound x a (by omega)
  | within x b a d _ _ _ ih => exact ih.next b.sound x a d

end Refine.SeedEngineFirm.Builder.Tidy
