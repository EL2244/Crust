import Refine.Yedoma.Proof.Code.BuildsRuns
import Refine.SeedEngine.Proof.Full.Finish
import Refine.SeedEngine.Proof.Full.Closed
import Refine.SeedEngine.Proof.Full.Running
/-! # The builder's code meets its laws -/
noncomputable section
namespace Refine.Yedoma.Joined
open Aeneas Aeneas.Std Result Rust yedoma Classical Function Refine.SeedEngine Refine.SeedEngine.Batch
open _root_.seed_engine.program (Program Plan Wire Public Line)
open Full (Firm Marks Adds lineWires has_iff prefix_get get_left mem_get spent)
open Full (Call May runCalls_holds)
variable {aes : Cipher} {c d : Program} {n : Net} {z k m : ℕ} {P : Plan}

theorem empty {t p r} (b : Full.Built c (2 ^ 28 + 2 ^ 26 + 0)) (e : c.plan.terms = t ∧ c.plan.parties = p ∧ c.plan.run = r)
    (l : c.plan.ties.val = [] ∧ c.plan.lines.val = [] ∧ c.plan.steps.val = [] ∧ c.plan.checks.val = []) (s : c.plan.seals = none := by rfl) :
    Shows c (.empty t p r) 0 :=
  ⟨⟨b, Nat.zero_le _⟩, ⟨⟨e, fun _ _ h => (by cases h), fun _ _ h => (by cases h), fun _ _ h => (by cases h), by rw [s]; rfl⟩, fun _ h => (h rfl).elim⟩,
    ⟨fun _ h => (h rfl).elim, by simp [l.1]⟩, fun _ _ h => (by cases h), ⟨fun _ _ h => (by cases h), False.elim⟩, ⟨.inl rfl, by simp [l.2.1]⟩,
    fun _ _ _ h => (by cases h), by simp [l.2.2], fun _ => ⟨by rw [s]; rfl, fun _ e => absurd e List.not_mem_nil⟩⟩
theorem last_le (h : Shows c n z) (p : Plain P) (s : c.plan.steps.val <+: P.steps.val) : n.last ≤ rounds P := by
  rcases h.last.1 with e | ⟨x, hx, e⟩
  · omega
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (s.subset hx)
    have := (p.steps i hi).2.2.2.2.1
    rwa [step, getElem!_pos P.steps.val i hi, e] at this
theorem finished (h : Shows c n z) (e : Full.finish c = some P) : Planned P n (rounds P) := by
  obtain ⟨r, fl, -⟩ := Full.closes_holds c _ h.built.1 P e
  unfold Full.finish at e
  split at e
  swap
  · cases e
  rename_i a
  obtain ⟨ok0, hr, -, -, ok, -⟩ := a
  obtain rfl := Option.some.inj e
  have s := Full.Closed.staged h.built.1 ok0 hr
  obtain ⟨g, -, -⟩ := h.built.1.ruled ok0
  have ev := h.built.1.even.linked.weigh.checked
  unfold Full.closed at *
  generalize Full.checked _ = d at *
  have k := s.grown
  have W := k.wider
  have ok' := (Full.Closed.ending_ok ok).1
  have none := ((s.good.2 ok').1.batch (W.run.trans hr)).2
  have st : Step c (Full.ending d) := ⟨⟨W.terms, W.parties, W.run⟩, ⟨k.nodes, W.steps, W.publics, k.same.1 ▸ List.prefix_rfl⟩, fun t ht => by
      obtain ⟨l, e⟩ := W.steps
      refine (List.mem_append.1 (show t ∈ _ ++ l from e ▸ ht)).imp id fun o => ⟨fun a ha => ?_, fun a ha => ?_⟩
      · exact (k.later t (by rw [← e]; simpa using o)).1 a (List.mem_append_left _ ha)
      · exact ((s.good.2 ok').1.masks.2 t ht _ (List.mem_append_right _ (List.mem_map_of_mem ha))).1,
    ⟨by simp [(g.batch hr).2.1], by simp [(g.batch hr).2.1], fun j hj => by rw [show (Full.ending d).plan.checks.val = [] from none.1] at hj; cases hj⟩,
    ⟨by simp [(g.batch hr).2.2.1], by simp [(g.batch hr).2.2.1]⟩, fun _ => ok0, ev.ending.kind, by simp [hr]⟩
  have run : n.run = false := h.plan.1.fixed.2.2 ▸ hr
  refine ⟨⟨st.pictures h.plan.1, rfl, last_le h r.plain st.lists.2.1⟩, fun _ => ⟨r, fl, ((st.tiedAll h.firm.1 k.same.1).le.trans h.ties.2).trans h.built.2,
    fun w y hy => ?_⟩, fun o => by simp [run] at o, fun o => by simp [run] at o⟩
  obtain ⟨⟨a1, -⟩, -, -, a4, -, a6⟩ := h.plan.1.nodes w y hy
  have src : ∀ G a, (node c.plan w.val).op = .Drawn G a → Full.From c.plan w.val .Source := fun G a e =>
    ⟨G, a, e, by rw [((h.sources ok0 w y hy).2 G a e).2]; rfl⟩
  refine ⟨s.own ▸ a1, Full.Closed.ending_stays s.good ok' (Full.Closed.Stays.mono g k ⟨(h.firm.1.held (h.plan.2 w (Net.has_of hy))).1, a4.le, fun G a e => .inl (src G a e)⟩),
    fun o => ?_⟩
  simp only [Comes, o] at a6
  obtain ⟨⟨G, a, e⟩, -⟩ := a6
  exact Full.Closed.ending_from s.good ok' (a1.trans_le k.nodes.length_le) (Full.Closed.From.mono g k a1 (src G a e))
theorem grown (h : Shows c n z) (hz : z + (64 + 0) ≤ room) : May c .grow ∧ Shows (Full.grow c).2 n.tick (z + (64 + 0)) ∧
    ∀ P ∈ (Full.grow c).1, ¬ n.refused ∧ Planned P n.tick (rounds P) := by
  obtain ⟨m, b, hc⟩ := h.may hz .grow trivial (by show 1 ≤ _; omega) (by show 1 ≤ _; omega)
  have f := h.firm.1
  have := f.small
  obtain ⟨g1, g2, g3, -, g5, g6, g7, g8, g9, -, -, g12⟩ := Full.grow_same c
  have x := (Marks.refl f.under).settle (by omega)
  have e : (Full.grow c).2.plan.ties = c.plan.ties ∧ (Full.grow c).2.growth.ahead = c.growth.ahead := by
    rcases Full.grow_cases c with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] <;> exact ⟨rfl, rfl⟩
  have st : Step c (Full.grow c).2 := ⟨⟨g1, g2, g3⟩, ⟨g5 ▸ List.prefix_rfl, g6 ▸ List.prefix_rfl, g7 ▸ List.prefix_rfl, e.1 ▸ List.prefix_rfl⟩,
    fun _ y => .inl (g6 ▸ y), ⟨g8 ▸ le_rfl, fun _ _ => by rw [g8]; rfl, fun j y => .inl ⟨j, g8 ▸ y, rfl⟩⟩, same_ahead e.2, fun o => x.refused (g12 o),
    by simp [Full.guarding, Full.grow_seals], fun _ => ⟨by simp [wordOf, Full.grow_seals], fun S e => ⟨S, (Full.grow_seals c).trans e, List.prefix_rfl⟩⟩⟩
  have key (ok : (Full.grow c).2.refused = false) : (∀ s ∈ (Full.grow c).2.plan.steps.val, s.kind = .Kept ∨ s.kind = .Open) ∧
      (Full.grow c).2.plan.run = true ∧ Batch.rounds (Full.grow c).2.plan < 256 ∧
      ∀ w, ∀ y ∈ n.node w, Stays (Full.grow c).2.plan w.val ∧ y.made ≠ .ofSet := by
    have y := Full.ripe_of f h.built.1.both.2 h.built.1.ordered ok
    obtain ⟨g, -, u⟩ := b.1.ruled ok
    have adm := fun s hs => y.admitted s (y.settles.same.2.1 ▸ hs)
    refine ⟨fun s hs => (adm s hs).1, g3.trans y.run, ?_, fun w a ha => ⟨Full.stays_of b.1.firm.1 g u (fun i hi => (y.closed.2 i (y.settles.same.2.2.2.2 ▸ hi)).2.1)
      (fun s hs => ⟨(adm s hs).1, (adm s hs).2.1⟩) (b.1.firm.1.held (st.has (h.plan.2 w (Net.has_of ha)))).1, fun o => ?_⟩⟩
    · have := y.rounds.2
      rw [Batch.rounds, y.rounds.1, Full.filed, Build.vec_val (by simp; omega)]; simpa
    · obtain ⟨⟨a1, -⟩, -, -, -, -, a6⟩ := h.plan.1.nodes w a ha
      simp only [Comes, o] at a6
      obtain ⟨⟨U, e⟩, -⟩ := a6
      have r : (Full.ripe c).refused = false := by
        rcases Full.grow_cases c with ⟨r, e⟩ | ⟨r, -⟩
        · rw [e, r] at ok; cases ok
        · exact r
      refine (((Build.need_refused ..).1 r).2.2.2.2.1 (node c.plan w.val) (List.mem_iff_getElem?.2 ⟨w.val - c.growth.nodes.val, ?_⟩)).1 U e
      have := (h.sources (st.refused ok) w a ha).1 o
      show (c.plan.nodes.val.drop c.growth.nodes.val)[_]? = _
      rw [List.getElem?_drop, Nat.add_sub_cancel' this, node, getElem!_pos c.plan.nodes.val _ a1, List.getElem?_eq_getElem]
  have t := h.renamed st b (by omega) e.1 ⟨by unfold Full.Lined line; rw [g9]; exact x.lines, g9 ▸ f.settle_lengths.1⟩ (n.calls + 1) (.inr fun ok w y hy =>
    ⟨((key ok).2.2.2 w y hy).2, fun G a o => by have := ((key ok).2.2.2 w y hy).1.2.1; simp [o, Local] at this⟩)
  refine ⟨m, t, fun P hP => ?_⟩
  obtain ⟨rfl, ok, -⟩ := Full.grow_plan hP
  obtain ⟨r, fl⟩ := Full.grown_holds.1 c m _ hP
  obtain ⟨k1, k2, k3, k4⟩ := key ok
  refine ⟨fun o => by simpa [ok] using t.checks.2 o, ⟨t.plan.1, rfl, last_le t r.plain.1 List.prefix_rfl⟩,
    fun o => absurd ((t.plan.1.fixed.2.2.symm.trans k2).symm.trans o) nofun, fun _ => ⟨r, fl, k3, fun p => by_contra fun o => ?_, fun w y hy => ⟨(k4 w y hy).1, ?_⟩⟩,
    fun o => (t.sealing o).2⟩
  · obtain ⟨y, e⟩ := Option.ne_none_iff_exists'.1 o
    obtain ⟨⟨a1, a2, -⟩, -⟩ := t.plan.1.sums p y e
    rcases k1 _ (mem_get a1) with o | o <;> cases o.symm.trans a2
  · have a := (t.plan.1.nodes w y hy).2.2.2.2.2
    have s := (k4 w y hy).1.2.1
    cases o : y.made <;> simp only [Comes, o] at a
    · obtain ⟨⟨G, i, a⟩, -⟩ := a; simp [a, Local] at s
    · simp
    · exact ((k4 w y hy).2 o).elim
    · obtain ⟨-, -, x, hx, -, j, a⟩ := a
      rcases k1 x hx with o | o <;> cases o.symm.trans a
    all_goals simp

variable [X : seed_engine.Ext] (W : Words64)
include W
theorem builds : Begins (sight aes) where
  new t p v f := ⟨_, returns_eq_some.2 (Build.Code.new_eq' W t p v), empty (.new t p _ v f (by decide)) ⟨rfl, rfl, rfl⟩
    ⟨Build.vec_nil, Build.vec_nil, Build.vec_nil, Build.vec_nil⟩⟩
  run t U a b v := ⟨_, returns_eq_some.2 ((runCalls_holds W).1 t U a b v), empty (.run t U a b _ v (by decide)) ⟨rfl, rfl, rfl⟩
    ⟨Build.vec_nil, Build.vec_nil, Build.vec_nil, Build.vec_nil⟩⟩
  turnTo _ := turnTo_law W
  plain _ b r := ⟨follow_law W, pack_law W b, tag_law W r⟩
  guard _ := guard_law
  «seal» _ := seal_law
  named _ := named_law W
  output _ := output_law W
  node c n z w x h e := by
    obtain ⟨⟨a1, -, a2⟩, -, -, a3, -⟩ := h.plan.1.nodes w x e
    exact ⟨fun l => reads_of (spec_of_eq (p := (·.val = x.count)) (Build.Code.count_at c w a1) a2) fun b o => ⟨_, if_pos (o ▸ l), o⟩,
      fun l => reads_of (spec_of_eq (p := (·.val = x.ready)) (Build.Code.ready_at c w a1) a3) fun b o => ⟨_, if_pos (o ▸ l), o⟩⟩
  shown c n z u x h e l := by
    obtain ⟨a1, -, -, -, a2, -⟩ := h.plan.1.shown u x e
    exact reads_of (spec_of_eq (p := (·.val = x.ready)) (Build.Code.readyPublic_at c u a1) a2) fun b o => ⟨_, if_pos (o ▸ l), o⟩
  source _ := source_law W
  given _ := given_law W
  ofSet _ := ofSet_law W
  givenPublic _ := givenPublic_law W
  xor _ := xor_law W
  not _ := not_law W
  and _ := and_law W
  concat _ := concat_law W
  zeros _ := zeros_law W
  picks _ := picks_law W
  pick _ := pick_law W
  input _ := input_law W
  keep _ := keep_law W
  keepIn _ := keepIn_law W
  «open» _ := open_law W
  openParts _ := openParts_law W
  keepDot _ := keepDot_law W
  openDot _ := openDot_law W
  sum _ := sum_law W
  ties _ := ties_law W
  numbers _ j l t x hj _ := numbers_law W j l t x hj
  finish c n z h := ⟨_, congrArg (Option.map _) (returns_eq_some.2 (Full.finishes_holds W c _ h.built.1)), fun P e => by
    cases o : Full.finish c <;> rw [o] at e <;> cases e
    exact ⟨_, finished h o⟩⟩
  early _ := early_law W
  lateKeep _ := lateKeep_law W
  check _ r _ := check_law W r
  verdict c n z k v h e l := by
    obtain ⟨a1, a2⟩ := h.checks.1 k v e
    exact reads_of (spec_of_eq (p := (·.val = v)) (((runCalls_holds W).2 c).2.2.2.2.2.1 k a1) a2) fun b o => ⟨_, if_pos (o ▸ l), o⟩
  grow n c z h hz := by
    obtain ⟨m, t, p⟩ := grown h hz
    refine ⟨_, _, _, run_map.2 ⟨_, _, made trivial (((runCalls_holds W).2 c).2.2.2.2.2.2 m), rfl⟩, t, rfl, fun P e => ?_⟩
    cases o : (Full.grow c).1 <;> rw [o] at e <;> cases e
    exact ⟨(p _ o).1, _, (p _ o).2⟩

end Refine.Yedoma.Joined
