import Refine.SeedEngine.Proof.Full.Rings
import Refine.SeedEngine.Proof.Full.Firm
import Refine.SeedEngine.Statement.Grown
/-! # The plans that grow gives -/
noncomputable section
namespace Refine.SeedEngine.Batch.Full
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open seed_engine.program hiding Ring Unit
open Build (word ruled vec snoc Makes most need wire addNode addShown bare addStep addLine told head vec_val snoc_val word_val)
open Code
variable {c d : Program} {m n : ℕ} {P : Plan}

/-! ## The stages of grow -/
theorem fold_prefix (new done : List Region) : done <+: new.foldl (fun done G => done ++ [turned done G]) done ∧
    ((∀ G ∈ done, G.apart = true) → ∀ G ∈ new.foldl (fun done G => done ++ [turned done G]) done, G.apart = true) := by
  induction new generalizing done with
  | nil => exact ⟨List.prefix_rfl, id⟩
  | cons x new ih =>
    refine ⟨(List.prefix_append ..).trans (ih _).1, fun h => (ih _).2 fun G hG => ?_⟩
    rcases List.mem_append.1 hG with e | e
    · exact h G e
    · rw [List.mem_singleton.1 e]; rfl
theorem Firm.placed (h : Firm c n) : (Full.place c).plan.regions.val.length = c.plan.regions.val.length ∧
    c.plan.regions.val.take c.growth.regions.val <+: (Full.place c).plan.regions.val ∧
    ((∀ G ∈ c.plan.regions.val.take c.growth.regions.val, G.apart = true) → ∀ G ∈ (Full.place c).plan.regions.val, G.apart = true) := by
  have b := h.turnedAll.2
  have := h.regions_le; have := h.small
  have e : (Full.place c).plan.regions.val = _ := vec_val (by rw [b]; omega)
  rw [e]
  exact ⟨b, fold_prefix ..⟩
/-- The program that grow tests. -/
def ripe (c : Program) : Program := tested (Full.place (Full.settle c))
theorem grow_cases (c : Program) : ((Full.ripe c).refused = true ∧ Full.grow c = (none, Full.ripe c)) ∨ ((Full.ripe c).refused = false ∧
    Full.grow c = (let P := { (Full.ripe c).plan with rounds := filed (Full.ripe c).plan (lastRound (Full.ripe c).plan) }
      (some P, { Full.ripe c with
        plan := P, growth.steps := word P.steps.val.length, growth.nodes := word P.nodes.val.length
        growth.regions := word P.regions.val.length }))) := by
  unfold grow ripe
  cases h : (tested (Full.place (Full.settle c))).refused <;> simp [h]
theorem Firm.ripe (h : Firm c n) : Firm (Full.ripe c) n := h.settle.place.need _
theorem grow_plan {P : Plan} (h : (Full.grow c).1 = some P) : (Full.grow c).2.plan = P ∧ (Full.grow c).2.refused = false ∧ (Full.ripe c).refused = false := by
  rcases grow_cases c with ⟨-, e⟩ | ⟨a, e⟩ <;> rw [e] at h ⊢
  · cases h
  · exact ⟨Option.some.inj h, a, a⟩
/-- What grow leaves as it was after the new lines have their names. -/
theorem grow_same (c : Program) : let d := (Full.grow c).2; let s := Full.settle c
    d.plan.terms = s.plan.terms ∧ d.plan.parties = s.plan.parties ∧ d.plan.run = s.plan.run ∧ d.plan.folds = s.plan.folds ∧
    d.plan.nodes = s.plan.nodes ∧ d.plan.steps = s.plan.steps ∧ d.plan.publics = s.plan.publics ∧ d.plan.checks = s.plan.checks ∧
    d.plan.lines = s.plan.lines ∧ d.growth.covered = s.growth.covered ∧ d.plan.regions = (Full.place s).plan.regions ∧
    (d.refused = false → s.refused = false) := by
  have r : (Full.ripe c).refused = false → (Full.settle c).refused = false := fun h =>
    ((Build.need_refused ..).1 ((Build.need_refused ..).1 h).1).1
  rcases grow_cases c with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, r⟩
theorem grow_seals (c : Program) : (Full.grow c).2.plan.seals = c.plan.seals := by
  rcases grow_cases c with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [e] <;> rfl
theorem Firm.grow_marks (h : Firm c n) : let d := (Full.grow c).2
    Batch.rounds c.plan ≤ Batch.rounds d.plan ∧ (d.growth.regions = c.growth.regions ∨ d.growth.regions.val = c.plan.regions.val.length) ∧
    ((Full.grow c).1.isSome → d.growth.regions.val = c.plan.regions.val.length) := by
  have r := h.ripe
  have := h.small; have := h.regions_le
  have e1 : (Full.ripe c).plan.regions.val.length = c.plan.regions.val.length := h.settle.placed.1
  rcases grow_cases c with ⟨-, e⟩ | ⟨a, e⟩ <;> rw [e]
  · exact ⟨le_rfl, .inl rfl, nofun⟩
  · have lt : lastRound (Full.ripe c).plan < 256 := ((Build.need_refused ..).1 a).2.2.2.2.2.2
    have w : (word (Full.ripe c).plan.regions.val.length).val = c.plan.regions.val.length := by rw [word_val (by omega), e1]
    refine ⟨?_, .inr w, fun _ => w⟩
    show _ ≤ (vec _).val.length
    rw [vec_val (by simp; omega)]
    rw [List.length_map, List.length_range']
    exact r.latest

/-! ## What built programs keep -/
def CheckOk (P : Plan) (k : runs.Checked) : Prop := k.folds.val.length ≤ 3 ∧ k.regions.1.val ≤ k.regions.2.val ∧
  k.regions.2.val ≤ P.regions.val.length ∧ k.wires.2.val ≤ P.nodes.val.length ∧ ∀ f ∈ k.folds.val, DueOk P f
structure Ordered (c : Program) : Prop where
  shut : ∀ G ∈ c.plan.regions.val.take c.growth.regions.val, G.apart = true
  folds : c.plan.folds.val = [] ∧ (c.plan.run = true → c.plan.parties.outsiders.val = 0)
  parties : c.refused = false → preparers c.plan < 2 ^ c.plan.terms.n.val ∧ (c.plan.parties.folds = true → c.plan.terms.slots.val = 1)
  checks : c.refused = false → ∀ k ∈ bareChecks c.plan, CheckOk c.plan k
  guarded : c.refused = false → guards c.plan &&& preparers c.plan = guards c.plan
theorem guards_eq {P Q : Plan} (h : ExtendsSeals Q P) : guards Q = guards P := by
  unfold ExtendsSeals guards at *
  cases x : P.seals <;> cases y : Q.seals <;> simp_all
theorem Holds.check {P Q : Plan} (h : Holds P Q) {k} (x : CheckOk P k) : CheckOk Q k :=
  ⟨x.1, x.2.1, x.2.2.1.trans h.lengths.2.1, x.2.2.2.1.trans h.lengths.2.2, fun f hf => h.ring (x.2.2.2.2 f hf)⟩
theorem Ordered.adds (o : Ordered c) (hg : c.growth.regions.val ≤ c.plan.regions.val.length) (f : Forced c.plan) (a : Adds c d m) :
    Ordered d := by
  obtain ⟨a1, a2, a3, a4, -, a6⟩ := a.fixed
  refine ⟨?_, by rw [a2, a3, a4]; exact o.folds, fun h => by unfold preparers; rw [a1, a2]; exact o.parties (a.refused h),
    fun h k hk => a.holds.check (o.checks (a.refused h) k (a.lists.2.2.2 ▸ hk)),
    fun h => by unfold preparers; rw [a2, guards_eq (a.seals f).1]; exact o.guarded (a.refused h)⟩
  have p := a.regions.2 _ (List.take_prefix ..) o.shut
  have e := List.prefix_iff_eq_take.1 p
  rw [List.length_take, min_eq_left hg] at e
  rw [a6, ← e]
  exact o.shut
theorem output_nodes [Mode] (h : Firm c n) (w : Wire) :
    (Build.output w c).plan.nodes.val = c.plan.nodes.val.set w.val { wire c w with output := true } :=
  vec_val (by have := h.lengths.1; have := h.small; simp; omega)
theorem output_holds (h : Firm c n) (w : Wire) : Holds c.plan (Build.output w c).plan := by
  refine ⟨rfl, ⟨le_rfl, le_rfl, by rw [output_nodes h]; simp⟩, fun _ _ _ => id, fun v r k x => ?_⟩
  unfold IsWire node at *
  rw [output_nodes h]
  refine ⟨by simpa using x.1, ?_⟩
  by_cases o : w.val = v
  · subst o; rw [getElem!_pos _ _ (by simpa using x.1), List.getElem_set_self]; exact x.2
  · rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne o, ← List.getElem!_eq_getElem?_getD]; exact x.2
theorem Firm.check_adds (h : Firm c n) (hn : n < 2 ^ 31) (r : Usize) : Adds c (Full.allFolds (Full.settle c) r).2 (n + 45000) :=
  ((Adds.refl h.under).settle (by omega)).1.trans (h.settle.allFolds hn r)
theorem Firm.check_list (h : Firm c n) (r : Usize) : ∃ k, bareChecks (Full.runCheck r c).2.plan = bareChecks c.plan ++ [k] ∧
    k.folds = vec (Full.allFolds (Full.settle c) r).1 ∧
    k.regions = (word c.plan.regions.val.length, word (Full.allFolds (Full.settle c) r).2.plan.regions.val.length) ∧
    k.wires.2 = word (Full.allFolds (Full.settle c) r).2.plan.nodes.val.length := by
  have := h.lengths; have := h.small
  rw [runCheck_eq]
  dsimp only
  generalize Full.allFolds (Full.settle c) r = a
  refine ⟨⟨c.«name».1, vec a.1, word (verdictRound (Full.settle c).plan (uncovered (Full.settle c)) r.val),
    (word c.plan.regions.val.length, word a.2.plan.regions.val.length), (word c.plan.nodes.val.length, word a.2.plan.nodes.val.length),
    0#u64⟩, ?_, rfl, rfl, rfl⟩
  show List.map _ (snoc _ _).val = _
  rw [snoc_val _ (by show c.plan.checks.val.length + 1 < _; omega), List.map_append]; rfl
theorem check_form (c : Program) (r : Usize) :
    ∃ s v, (runCheck r c).2 = { (allFolds (settle c) r).2 with slot := s, plan.checks := v } := ⟨_, _, runCheck_eq c r⟩
theorem Ordered.check (o : Ordered c) (h : Firm c n) (hn : n < 2 ^ 31) (r : Usize) : Ordered (runCheck r c).2 := by
  have a := h.check_adds hn r
  have b := o.adds h.grown.2.2.2.1 h.forced a
  obtain ⟨k, e, k1, k2, k3⟩ := h.check_list r
  suffices y : (Full.allFolds (Full.settle c) r).2.refused = false → CheckOk (Full.allFolds (Full.settle c) r).2.plan k by
    obtain ⟨s, v, z⟩ := check_form c r
    rw [z] at e ⊢
    generalize (Full.allFolds (Full.settle c) r).2 = d at *
    refine ⟨b.shut, b.folds, b.parties, fun ok x hx => ?_, b.guarded⟩
    rw [e] at hx
    rcases List.mem_append.1 hx with hx | hx
    · exact b.checks ok x (a.lists.2.2.2 ▸ hx)
    · exact List.mem_singleton.1 hx ▸ y ok
  intro ok
  have s := h.settle
  have f := few (linesOf (Full.settle c).plan (uncovered (Full.settle c)) · ≠ [])
  have fits := uncovered_fits (Full.settle c)
  have q := (mapM_each (Full.folds (Full.settle c).plan (uncovered (Full.settle c)) r.val) 15000 (fun Q => Holds (Full.settle c).plan Q) (fun _ f Q => DueOk Q f)
    (fun _ _ x j => ⟨x.terms.trans j.terms, by have := x.lengths; have := j.lengths; omega, fun _ _ _ y => x.rooms _ _ _ (j.rooms _ _ _ y),
      fun _ _ _ y => x.wires _ _ _ (j.wires _ _ _ y)⟩) (fun _ _ _ _ x y => x.ring y)
    (rings.filter (linesOf (Full.settle c).plan (uncovered (Full.settle c)) · ≠ [])) (fun R hR d m u hm j => by
      have z := sizes_le s fits (List.mem_filter.1 hR).1
      have l : (uncovered (Full.settle c)).length ≤ (Full.settle c).plan.lines.val.length := (List.length_filter_le ..).trans (by simp [everyLine])
      exact ⟨(Adds.refl u).folds (by omega) s.slots_le.1 _ hm, folds_ok (List.mem_filter.1 hR).1 u hm (by omega) j.terms s.terms
        ⟨l.trans (j.lengths.1.trans u.2.2.2.1), fun i hi => (fits.2 i hi).trans_le j.lengths.1⟩ (by simpa using (List.mem_filter.1 hR).2)
        (o.parties (a.refused ok)).2 _⟩) _ n ((Adds.refl s.under).opened' r (by omega)).under (by omega)
    ((Adds.refl s.under).opened' r (by omega)).holds).2
  change List.Forall₂ (fun _ f => DueOk (Full.allFolds (Full.settle c) r).2.plan f) _ (Full.allFolds (Full.settle c) r).1 at q
  have l := q.length_eq
  have u := a.under
  have g := a.regions.1
  have v : (vec (Full.allFolds (Full.settle c) r).1).val = _ := vec_val (by omega)
  refine ⟨by rw [k1, v]; omega, ?_, ?_, ?_, fun y hy => ?_⟩
  · rw [k2, word_val (by have := u.2.2.2.2.1; omega), word_val (by have := u.2.2.2.2.1; omega)]; exact g
  · rw [k2]; exact word_le _
  · rw [k3]; exact word_le _
  · rw [k1, v] at hy
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
    exact q.get (i := i) (l ▸ hi) hi
theorem Ordered.grow (o : Ordered c) (h : Firm c n) : Ordered (Full.grow c).2 := by
  have a := ((Adds.refl h.under).settle (by have := h.small; omega)).1
  have b := o.adds h.grown.2.2.2.1 h.forced a
  obtain ⟨g1, g2, g3, g4, g5, g6, -, g8, g9, -, g11, g12⟩ := grow_same c
  obtain ⟨p1, p2, p3⟩ := h.settle.placed
  have H : Holds (Full.settle c).plan (Full.grow c).2.plan := ⟨g1, ⟨by rw [g9], by rw [g11, p1], by rw [g5]⟩,
    fun _ _ _ x => by unfold HasRoom step at *; rwa [g6], fun _ _ _ x => by unfold IsWire node at *; rwa [g5]⟩
  refine ⟨fun G hG => p3 b.shut G (g11 ▸ List.mem_of_mem_take hG), by rw [g2, g3, g4]; exact b.folds,
    fun x => by unfold preparers; rw [g1, g2]; exact b.parties (g12 x), fun x k hk => H.check (b.checks (g12 x) k ?_),
    fun x => by unfold preparers guards; rw [g2, grow_seals]; exact b.guarded (g12 x)⟩
  unfold bareChecks at *; rwa [g8] at hk
theorem Ordered.call (o : Ordered c) (h : Firm c n) (hn : n < 2 ^ 31) (x : Call) (ok : x.Ok c) : Ordered (x.next c) := by
  by_cases h1 : x = .grow
  · subst h1; exact o.grow h
  by_cases h2 : ∃ w, x = .first (.output w)
  · obtain ⟨w, rfl⟩ := h2
    exact ⟨o.shut, o.folds, o.parties, fun y k hk => (output_holds h w).check (o.checks y k hk), o.guarded⟩
  by_cases h3 : ∃ r, x = .check r
  · obtain ⟨r, rfl⟩ := h3; exact o.check h hn r
  by_cases h4 : ∃ U lean, x = .first (.guard U lean)
  · obtain ⟨U, lean, rfl⟩ := h4
    exact ⟨o.shut, o.folds, fun y => o.parties ((Build.need_refused ..).1 y).1, fun y => o.checks ((Build.need_refused ..).1 y).1,
      fun y => ((Build.need_refused ..).1 y).2.2.2.1⟩
  exact o.adds h.grown.2.2.2.1 h.forced (h.adds hn x (h.fine ok) h1 (not_exists.1 h2) (not_exists.1 h3) fun U lean e => h4 ⟨U, lean, e⟩)
theorem new_parties (t : keys.Terms) (p : Parties) (hf : t.slots.val = 1 ∨ p.folds = false) (h : (Build.new t p).refused = false) :
    p.preparers.val < 2 ^ t.n.val ∧ (p.folds = true → t.slots.val = 1) := by
  simp only [Build.new, Bool.not_eq_false', decide_eq_true_eq] at h
  exact ⟨Nat.left_le_or.trans_lt h.1, fun e => hf.resolve_right fun x => by simp [e] at x⟩
theorem Built.ordered (h : Built c n) : Ordered c := by
  induction h with
  | new t p _ _ hf => exact ⟨by simp [Build.new], ⟨Build.vec_nil, nofun⟩, new_parties t p hf, fun _ => by simp [bareChecks, Build.new],
      fun _ => Nat.zero_and _⟩
  | run t U =>
    exact ⟨by simp [Full.run, Build.need, Build.new], ⟨Build.vec_nil, fun _ => rfl⟩,
      fun ok => let y := (Build.need_refused ..).1 ok; new_parties t _ y.2 y.1, fun _ => by simp [bareChecks, Full.run, Build.need, Build.new],
      fun _ => Nat.zero_and _⟩
  | call x b a _ _ ih | within x b a _ _ _ _ ih => exact ih.call b.firm.1 b.firm.2 x a

/-- The rules of Running that read neither wires nor places. -/
theorem running_parts (h : May c .grow) (hP : (Full.grow c).1 = some P) : P.run = true ∧
    (preparers P < 2 ^ P.terms.n.val ∧ P.parties.outsiders.val = 0) ∧ (P.folds.val = [] ∧ P.nodes.val.length < cap ∧ Batch.rounds P < cap ∧
      P.checks.val.length < cap ∧ ∀ n ∈ P.nodes.val, n.ready.val < cap) ∧
    ∀ k ∈ P.checks.val, k.folds.val.length ≤ 3 ∧ k.regions.1.val ≤ k.regions.2.val ∧ k.regions.2.val ≤ P.regions.val.length ∧
      k.wires.2.val ≤ P.nodes.val.length ∧ ∀ f ∈ k.folds.val, DueOk P f := by
  obtain ⟨n, b, -, hn⟩ := h
  have b' := b.call .grow trivial le_rfl hn
  have f := b'.firm.1
  have o := b'.ordered
  obtain ⟨e, ok, ok'⟩ := grow_plan hP
  change Firm (Full.grow c).2 _ at f
  change Ordered (Full.grow c).2 at o
  have run : (Full.grow c).2.plan.run = true := (grow_same c).2.2.1.trans ((Build.need_refused ..).1 ok').2.1
  have s := f.small
  have l := f.lengths
  have lr : lastRound (Full.grow c).2.plan ≤ n + Call.grow.cost c := Build.most_le fun r hr => by
    rcases List.mem_append.1 hr with hr | hr <;> obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hr
    exacts [(f.steps y hy).1, f.checks y hy]
  rw [← e]
  refine ⟨run, ⟨(o.parties ok).1, o.folds.2 run⟩, ⟨o.folds.1, ?_, ?_, ?_, fun x hx => ?_⟩, fun k hk =>
    o.checks ok { k with rule := 0#u64 } (List.mem_map_of_mem hk)⟩
  · unfold cap; omega
  · have := f.latest; unfold cap Batch.rounds; omega
  · unfold cap; omega
  · have := (f.nodes x hx).2.2.1; unfold cap; omega

/-! ## What later programs keep of a plan -/
structure Past (P : Plan) (c : Program) : Prop where
  runs : c.plan.run = true ∧ P.run = true ∧ c.plan.terms = P.terms ∧ c.plan.parties = P.parties ∧ Batch.rounds P ≤ Batch.rounds c.plan
  earlier : P.nodes.val <+: c.plan.nodes.val ∧ P.steps.val <+: c.plan.steps.val ∧ P.publics.val <+: c.plan.publics.val ∧
    P.regions.val <+: c.plan.regions.val ∧ bareLines P <+: bareLines c.plan ∧ bareChecks P <+: bareChecks c.plan
  shut : (∀ G ∈ P.regions.val, G.apart = true) ∧ P.regions.val.length ≤ c.growth.regions.val ∧ P.lines.val.length ≤ c.growth.covered.val.length
  seals : P.firm = none ∧ ExtendsSeals c.plan P
theorem Past.adds (p : Past P c) (f : Forced c.plan) (a : Adds c d m) : Past P d := by
  obtain ⟨a1, a2, a3, -, a5, a6⟩ := a.fixed
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := p.earlier
  refine ⟨by unfold Batch.rounds; rw [a1, a2, a3, a5]; exact p.runs, ⟨e1.trans a.lists.1, e2.trans a.lists.2.1, e3.trans a.lists.2.2.1,
    a.regions.2 _ e4 p.shut.1, ?_, a.lists.2.2.2 ▸ e6⟩, ⟨p.shut.1, a6 ▸ p.shut.2.1, p.shut.2.2.trans a.lines.1⟩,
    p.seals.1, seals_trans p.seals.2 (a.seals f).1 e2.length_le⟩
  exact (List.prefix_take_iff.2 ⟨e5, by simpa [bareLines] using p.shut.2.2⟩).trans a.lines.2.2
theorem Past.grow (p : Past P c) (h : Firm c n) : Past P (Full.grow c).2 := by
  have b := p.adds h.forced ((Adds.refl h.under).settle (by have := h.small; omega)).1
  obtain ⟨g1, g2, g3, -, g5, g6, g7, g8, g9, g10, g11, -⟩ := grow_same c
  obtain ⟨m1, m2, -⟩ := h.grow_marks
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := b.earlier
  refine ⟨⟨g3 ▸ b.runs.1, b.runs.2.1, g1 ▸ b.runs.2.2.1, g2 ▸ b.runs.2.2.2.1, p.runs.2.2.2.2.trans m1⟩,
    ⟨g5 ▸ e1, g6 ▸ e2, g7 ▸ e3, g11 ▸ (List.prefix_take_iff.2 ⟨e4, b.shut.2.1⟩).trans h.settle.placed.2.1, ?_, ?_⟩,
    ⟨p.shut.1, ?_, g10 ▸ b.shut.2.2⟩, p.seals.1, by unfold ExtendsSeals; rw [grow_seals]; exact p.seals.2⟩
  · unfold bareLines at *; rwa [g9]
  · unfold bareChecks at *; rwa [g8]
  · rcases m2 with m2 | m2 <;> rw [m2]
    exacts [p.shut.2.1, p.earlier.2.2.2.1.length_le]
theorem Past.call (p : Past P c) (h : Firm c n) (hn : n < 2 ^ 31) (x : Call) (ok : x.Ok c) (hx : ∀ w, x = .first (.output w) → P.nodes.val.length ≤ w.val)
    (hg : ∀ U lean, x ≠ .first (.guard U lean)) : Past P (x.next c) := by
  by_cases h1 : x = .grow
  · subst h1; exact p.grow h
  by_cases h2 : ∃ w, x = .first (.output w)
  · obtain ⟨w, rfl⟩ := h2
    refine ⟨p.runs, ⟨?_, p.earlier.2⟩, p.shut, p.seals⟩
    obtain ⟨t, e⟩ := p.earlier.1
    show _ <+: (Build.output w c).plan.nodes.val
    rw [output_nodes h, ← e, List.set_append_right _ _ (hx w rfl)]
    exact List.prefix_append ..
  by_cases h3 : ∃ r, x = .check r
  · obtain ⟨r, rfl⟩ := h3
    have b := p.adds h.forced (h.check_adds hn r)
    obtain ⟨k, e, -⟩ := h.check_list r
    show Past P (runCheck r c).2
    have z : bareChecks P <+: bareChecks (runCheck r c).2.plan := e ▸ p.earlier.2.2.2.2.2.trans (List.prefix_append ..)
    obtain ⟨s, v, y⟩ := check_form c r
    rw [y] at z ⊢
    generalize (Full.allFolds (Full.settle c) r).2 = d at *
    exact ⟨b.runs, ⟨b.earlier.1, b.earlier.2.1, b.earlier.2.2.1, b.earlier.2.2.2.1, b.earlier.2.2.2.2.1, z⟩, b.shut, b.seals⟩
  exact p.adds h.forced (h.adds hn x (h.fine ok) h1 (not_exists.1 h2) (not_exists.1 h3) hg)
theorem Since.past (h : Since P c n) : Built c n ∧ Past P c := by
  induction h with
  | @start c n b hn hP =>
    refine ⟨b.call .grow trivial le_rfl hn, ?_⟩
    have f := b.firm.1
    obtain ⟨e, -, ok⟩ := grow_plan hP
    obtain ⟨-, -, g3, -, -, -, -, -, g9, g10, g11, -⟩ := grow_same c
    have run : (Full.grow c).2.plan.run = true := g3.trans ((Build.need_refused ..).1 ok).2.1
    have o := b.ordered.adds f.grown.2.2.2.1 f.forced ((Adds.refl f.under).settle (by have := f.small; omega)).1
    rw [← e]
    refine ⟨⟨run, run, rfl, rfl, le_rfl⟩, ⟨List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, List.prefix_rfl⟩,
      ⟨g11 ▸ f.settle.placed.2.2 o.shut, ?_, ?_⟩, (b.call .grow trivial le_rfl hn).firm.1.plain, seals_refl _⟩
    · rw [f.grow_marks.2.2 (by rw [hP]; rfl), g11, f.settle.placed.1]; rfl
    · rw [g9, g10, f.settle_lengths.1, f.settle_lengths.2]
  | call x _ a b g d e ih => exact ⟨ih.1.call x a d e, ih.2.call ih.1.firm.1 ih.1.firm.2 x a b g⟩
  | within x _ a b g d e f k ih => exact ⟨ih.1.within x a d e f k, ih.2.call ih.1.firm.1 ih.1.firm.2 x a b g⟩

/-- The second half of Grown. -/
theorem grown_later (P c n) (h : Since P c n) (hn : n + 1 < 2 ^ 31) : ∀ P' ∈ (Full.grow c).1, Extends P' P 0 := by
  intro P' hP
  obtain ⟨b, p⟩ := h.past
  have q := p.grow b.firm.1
  have f : Firm (Full.grow c).2 _ := (b.call .grow trivial le_rfl hn).firm.1
  obtain ⟨e, ok, -⟩ := grow_plan hP
  rw [← e]
  exact ⟨q.runs, q.earlier, fun s hs => (f.steps s (List.mem_of_mem_drop hs)).2.2.2.1 ok, fun _ _ _ => Nat.zero_le _, fun _ _ => Nat.zero_le _,
    fun _ _ _ _ => Nat.zero_le _, ⟨by rw [f.plain, q.seals.1], by simp [bareTallies, tallies, f.plain, q.seals.1],
      by simp [IsBare, f.plain, q.seals.1], by simp [f.plain]⟩, q.seals.2⟩

end Refine.SeedEngine.Batch.Full
