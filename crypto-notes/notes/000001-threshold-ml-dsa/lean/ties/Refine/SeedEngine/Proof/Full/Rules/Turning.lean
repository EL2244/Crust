import Refine.SeedEngine.Proof.Full.Rules.Checks
import Refine.SeedEngine.Proof.Full.Rules.Plain
/-! # grow turns the new regions to the streams of runs -/
noncomputable section
namespace Refine.SeedEngine.Batch.Full
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open seed_engine.program hiding Ring Unit
open Build (word vec snoc Makes most vec_val snoc_val word_val need_refused)
open Code
variable {c d : Program} {m n : ℕ}

section
variable [M : Mode]
/-- The streams, names and starts of regions, and the wires and places of lines. -/
structure Turns (c : Program) : Prop where
  streams : ∀ r < c.plan.regions.val.length, if r < c.growth.regions.val then
    (region c.plan r).stream = .RunMask ∨ (region c.plan r).stream = .RunBlind else Unturned (region c.plan r).stream
  near : scale * c.«name».2.val ≤ far ∧ ∀ r < c.plan.regions.val.length, scale * (region c.plan r).«name».2.val ≤ far ∧
    Starts (region c.plan r).start.val far ((c.plan.regions.val.take r).map fun H => H.len.val + 1).sum
  wired : Wired c
  placed : Placed c
def Turning (c : Program) : Prop := c.refused = false → Turns c
theorem Turning.marks (t : Turning c) (h : Firm c n) (a : Marks c d m) : Turning d := fun ok => by
  have t := t (a.refused ok)
  have g := h.grown.2.2.2.1
  have l := a.wider.regions
  refine ⟨fun r hr => ?_, ⟨a.fixed.1 ▸ t.near.1, fun r hr => ?_⟩, a.wired t.wired, a.placed ok t.placed⟩
  all_goals have x := a.regions r hr
  · rw [a.fixed.2.1]
    split at x <;> rename_i o
    · rw [x.1]; exact t.streams r o
    · rw [if_neg (by omega)]; exact x.1
  · split at x <;> rename_i o
    · rw [x.2, (a.wider.parts o).2.2.2.2.2.2.1]
      refine ⟨(t.near.2 r o).1, (t.near.2 r o).2.mono le_rfl ?_⟩
      rw [sum_take _ _ _ o.le, sum_take _ _ _ hr.le]
      exact Finset.sum_le_sum fun i hi => Nat.succ_le_succ (a.wider.parts ((Finset.mem_range.1 hi).trans o)).2.2.2.2.1
    · rw [x.2.1, x.2.2]; exact ⟨t.near.1, .low (Nat.zero_le _)⟩
theorem Turning.named (t : Turning c) (h : Firm c n) (i π : Usize) : Turning (named i π c) := fun ok => by
  have a := ((Marks.refl h.under).need (c.plan.run ∧ π.val < 2 ^ 16)).settle (by have := h.small; omega)
  have y := t.marks h a ok
  have p : π.val < 2 ^ 16 := ((need_refused ..).1 ((need_refused ..).1 ok).1).2.2
  exact { y with near := ⟨far_of p, y.near.2⟩ }
end
theorem check_marks (h : Firm c n) (r : Ruled c) (after : Usize) (hc : n + (after.val + 2 ^ 18) < 2 ^ 31) :
    ∃ m, Marks c (allFolds (settle c) after).2 m :=
  let ⟨⟨m, s⟩, _⟩ := check_stage h r after hc rfl rfl rfl
  ⟨m, (before_marks h after).trans s.marks⟩
theorem Turning.check (t : Turning c) (h : Firm c n) (r : Ruled c) (after : Usize) (hc : n + (after.val + 2 ^ 18) < 2 ^ 31) :
    Turning (runCheck after c).2 := by
  obtain ⟨m, a⟩ := check_marks h r after hc
  have y := t.marks h a
  rw [runCheck_new]
  generalize (allFolds (Full.settle c) after).2 = x at *
  exact fun ok => { y ok with }

/-! ## The stages of grow -/
def runUse (u : Use) : Use := if u = .Mask then .RunMask else .RunBlind
theorem turned_fold (new done : List Region) : let out := new.foldl (fun done G => done ++ [turned done G]) done
    ∀ j < new.length, ∃ s, out[done.length + j]! = { new[j]! with stream := runUse new[j]!.stream, apart := true, start := s } := by
  induction new generalizing done with
  | nil => exact fun _ h => absurd h (Nat.not_lt_zero _)
  | cons G new ih =>
    intro out j hj
    cases j with
    | zero =>
      have := prefix_get (fold_prefix new (done ++ [turned done G])).1 (i := done.length) (by simp)
      rw [Build.getElem!_snoc] at this
      exact ⟨_, this⟩
    | succ j =>
      have := ih (done ++ [turned done G]) j (by simpa using hj)
      rwa [List.length_append, List.length_singleton, Nat.add_assoc, Nat.add_comm 1 j] at this
theorem place_region (h : Firm c n) {r : ℕ} (hr : r < c.plan.regions.val.length) : if r < c.growth.regions.val then
    region (place c).plan r = region c.plan r
    else ∃ s, region (place c).plan r = { region c.plan r with stream := runUse (region c.plan r).stream, apart := true, start := s } := by
  have g := h.grown.2.2.2.1
  obtain ⟨p1, p2, -⟩ := h.placed
  have l : (c.plan.regions.val.take c.growth.regions.val).length = c.growth.regions.val := by simpa using g
  split <;> rename_i o
  · exact (prefix_get p2 (o.trans_eq l.symm)).trans (prefix_get (List.take_prefix ..) (o.trans_eq l.symm)).symm
  · have b := h.turnedAll.2
    have := h.regions_le; have := h.small
    have e : (place c).plan.regions.val = _ := vec_val (by rw [b]; omega)
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 o)
    obtain ⟨s, y⟩ := turned_fold (c.plan.regions.val.drop c.growth.regions.val) (c.plan.regions.val.take c.growth.regions.val) j (by simp; omega)
    have z : (c.plan.regions.val.drop c.growth.regions.val)[j]! = region c.plan (c.growth.regions.val + j) := by simp [region]
    rw [l, z] at y
    exact ⟨s, by rw [region, e]; exact y⟩
/-- What grow gives if it does not refuse. -/
structure Ripe (s d : Program) : Prop where
  settles : Settles s d.plan
  same : d.plan.lines = s.plan.lines ∧ d.plan.checks = s.plan.checks ∧ d.plan.ties = s.plan.ties ∧ d.plan.numbers = s.plan.numbers ∧
    d.plan.factors = s.plan.factors ∧ d.plan.folds = s.plan.folds ∧ d.plan.link = s.plan.link ∧ d.slot = s.slot ∧ d.«name» = s.«name» ∧
    d.growth.ahead = s.growth.ahead ∧ d.growth.covered = s.growth.covered
  run : s.plan.run = true
  closed : d.growth.regions.val = s.plan.regions.val.length ∧ ∀ r < s.plan.regions.val.length, (region d.plan r).apart = true ∧
    ((region d.plan r).stream = .RunMask ∨ (region d.plan r).stream = .RunBlind) ∧
    Starts (region d.plan r).start.val far ((s.plan.regions.val.take r).map fun H => H.len.val + 1).sum
  rounds : d.plan.rounds = filed s.plan (lastRound s.plan) ∧ lastRound s.plan < 256
  admitted : ∀ t ∈ s.plan.steps.val, Admitted s t
  refused : s.refused = false
theorem ripe_of (h : Firm c n) (t : Turning c) (o : Ordered c) (ok : (grow c).2.refused = false) : Ripe (settle c) (grow c).2 := by
  have a := (Marks.refl h.under).settle (by have := h.small; omega)
  have t := t.marks h a
  have o := o.adds h.grown.2.2.2.1 h.forced ((Adds.refl h.under).settle (by have := h.small; omega)).1
  have hs := h.settle
  have gm := h.grow_marks.2.2
  rcases grow_cases c with ⟨x, e⟩ | ⟨x, e⟩ <;> rw [e] at ok gm ⊢
  · rw [x] at ok; cases ok
  replace gm := gm rfl
  have el : c.plan.regions = (settle c).plan.regions := rfl
  rw [el] at gm
  unfold ripe at *
  generalize settle c = s at *
  obtain ⟨x0, x1, -, -, -, x2, x3⟩ := (need_refused ..).1 x
  obtain ⟨ok', src⟩ := (need_refused ..).1 x0
  have t := t ok'
  obtain ⟨p1, -, p3⟩ := hs.placed
  have lay : Laid s.plan.regions.val far := fun r hr => let y := hs.laid r hr
    ⟨y.1, (t.near.2 r hr).1, y.2.2.1, (t.near.2 r hr).2, y.2.2.2.2⟩
  have g := hs.grown.2.2.2.1
  have l : (s.plan.regions.val.take s.growth.regions.val).length = s.growth.regions.val := by simpa using g
  have tn := Turned.fold lay hs.lens_lt (s.plan.regions.val.length - s.growth.regions.val) _ (by omega) (.take lay g)
  rw [l] at tn
  have e : (place s).plan.regions.val = _ := vec_val (by have := hs.regions_le; have := hs.small; rw [tn.2]; omega)
  have reg (r) (hr : r < s.plan.regions.val.length) : let a := region s.plan r; let b := region (place s).plan r
      b = { a with len := b.len, start := b.start, stream := b.stream, apart := b.apart } ∧ b.len = a.len ∧ plainUse b.stream = plainUse a.stream ∧
        (b.stream = .RunMask ∨ b.stream = .RunBlind) := by
    have y := place_region hs hr
    have z := t.streams r hr
    dsimp only
    split at y <;> rename_i q
    · rw [if_pos q] at z; rw [y]; exact ⟨rfl, rfl, rfl, z⟩
    · rw [if_neg q] at z
      obtain ⟨_, y⟩ := y
      have ns := src (region s.plan r) (List.mem_iff_getElem?.2 ⟨r - s.growth.regions.val, by
        rw [List.getElem?_drop, show s.growth.regions.val + (r - s.growth.regions.val) = r by omega, region, getElem!_pos _ r hr,
          List.getElem?_eq_getElem]⟩)
      rw [y]
      refine ⟨rfl, rfl, ?_⟩
      rcases z with z | z | z
      · exact absurd z ns.1
      all_goals simp [z, runUse, plainUse]
  refine ⟨⟨⟨rfl, rfl, rfl, le_rfl, fun _ _ => rfl, List.prefix_rfl, List.prefix_rfl, p1.ge, fun r hr => let y := reg r hr
    ⟨y.1, (congrArg (·.val) y.2.1).ge, y.2.2.1⟩, rfl⟩, ⟨rfl, rfl, rfl, rfl, p1⟩, fun r hr => (reg r hr).2.1⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, x1, ⟨gm, fun r hr => ⟨p3 o.shut _ (mem_get (p1 ▸ hr)), (reg r hr).2.2.2, ?_⟩⟩,
    ⟨rfl, x3⟩, x2, ok'⟩
  show Starts ((place s).plan.regions.val[r]!).start.val _ _
  rw [e]
  exact (tn.1.2 r (tn.2 ▸ hr)).2.2.2.2.2.2.2
theorem Ripe.lined (x : Ripe c d) : Lined c.plan d.plan := ⟨x.same.1 ▸ le_rfl, fun i _ => by unfold line; rw [x.same.1]; exact .refl _⟩
theorem Turning.grow (t : Turning c) (h : Firm c n) (o : Ordered c) : Turning (grow c).2 := fun ok => by
  have x := ripe_of h t o ok
  have t := t.marks h ((Marks.refl h.under).settle (by have := h.small; omega)) x.refused
  generalize settle c = s at *
  generalize (Full.grow c).2 = d at *
  obtain ⟨e1, -, -, -, -, -, -, -, e2, -, e3⟩ := x.same
  have l := x.settles.same.2.2.2.2
  refine ⟨fun r hr => by rw [if_pos (by rw [x.closed.1]; omega)]; exact (x.closed.2 r (l ▸ hr)).2.1, ⟨e2 ▸ t.near.1, fun r hr => ?_⟩,
    fun L hL a ha => let y := t.wired L (e1 ▸ hL) a ha; ⟨x.settles.same.1 ▸ y.1, y.2.wider x.settles.wider y.1⟩, by unfold Placed line; rw [e1, e3]; exact t.placed⟩
  rw [l] at hr
  refine ⟨(x.settles.wider.parts hr).2.2.2.2.2.2.1 ▸ (t.near.2 r hr).1, (x.closed.2 r hr).2.2.mono le_rfl (le_of_eq ?_)⟩
  rw [sum_take _ _ _ hr.le, sum_take _ _ _ (l ▸ hr.le)]
  exact Finset.sum_congr rfl fun i hi => congrArg (·.val + 1) (x.settles.lens i ((Finset.mem_range.1 hi).trans hr)).symm
theorem Ruled.grow (h : Firm c n) (t : Turning c) (o : Ordered c) (r : Ruled c) : Ruled (grow c).2 := fun ok => by
  have x := ripe_of h t o ok
  obtain ⟨g, r, u⟩ := r.settle h x.refused
  have hs := h.settle
  generalize Full.settle c = s at *
  generalize (Full.grow c).2 = d at *
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, -⟩ := x.same
  obtain ⟨f1, f2, f3, f4, f5⟩ := x.settles.same
  have W := x.settles.wider
  have no : ¬ s.plan.run = false := by simp [x.run]
  have tl : tallies d.plan = [] := by simp [tallies, settled_plain hs x.settles]
  refine ⟨g.wider (T := []) W (by simp [f2]) (e8 ▸ g.slot) (fun _ _ _ => by rw [f1] at *; omega) (f3 ▸ g.publics)
    (fun _ _ _ => by rw [f2] at *; omega) (by simp) ⟨fun i hi => ?_, fun i hi _ y => ?_, fun i hi => ?_, fun i hi y => ?_, fun i hi => ?_⟩
    (by rw [e2, f1]; exact g.checks) (fun y => absurd y no) (by simp [tl]),
    r.keep hs W (fun _ => has_same (by rw [f1]) f2 e2 (by rw [tl, tallies, hs.plain]; rfl)) x.lined f4 (fun _ y => .inl (f2 ▸ y)) e3 e4 e5 e10,
    by rw [e6, e7]; exact u.none, fun y => absurd (W.run ▸ y) no, fun w hw G a y => ?_, by rw [W.run, W.parties]; exact u.panel,
    fun w hw k y => absurd ((W.fields (f1 ▸ hw)).1.symm.trans y) ((hs.wire (f1 ▸ hw)).1.served.form.small k)⟩
  · rw [f5] at hi
    obtain ⟨y1, y2, y3, -⟩ := g.regions.regions i hi
    obtain ⟨-, z1, z2, z3, -, z4, -⟩ := W.parts hi
    simp only [z1, z2, z3, z4, W.terms]
    exact ⟨y1, y2, fun j hj => (W.parts (((hs.regions i hi).2.2.1 j hj).trans hi)).2.2.1.trans (y3 j hj), fun y => absurd (W.run ▸ y) no⟩
  · rw [(x.closed.2 i (f5 ▸ hi)).1] at y; cases y
  · obtain ⟨w, hw, G, a, y1, y2, y3⟩ := g.regions.filled i (f5 ▸ hi)
    exact ⟨w, f1 ▸ hw, G, a, (W.op hw).trans y1, y2, by rw [W.pieces hw, y3, x.settles.lens i (f5 ▸ hi)]⟩
  · obtain ⟨k, b, e, -⟩ := y
    have := settled_units hs x.settles i hi
    simp [show (region d.plan i).unit = _ from e] at this
  · obtain ⟨z0, -, -, -, -, z4, -, z5⟩ := W.parts (f5 ▸ hi)
    simp only [z0, z4, z5]
    exact g.regions.lone i (f5 ▸ hi)
  · rw [f1] at hw
    rw [f2, e2]
    exact (u.uses w hw G a ((W.op hw).symm.trans y)).imp (W.from hw (g.nodes w hw))
      (.imp id (.imp id fun z => by simp [tallies, hs.plain] at z))
theorem Turning.call (b : Built c n) (x : Call) (hx : x.Ok c) (hc : n + x.cost c < 2 ^ 31) (r : Ruled c) (t : Turning c) : Turning (x.next c) := by
  by_cases h1 : x = .grow
  · subst h1; exact t.grow b.firm.1 b.ordered
  by_cases h2 : ∃ i π, x = .named i π
  · obtain ⟨i, π, rfl⟩ := h2; exact t.named b.firm.1 i π
  by_cases h3 : ∃ r, x = .check r
  · obtain ⟨a, rfl⟩ := h3; exact t.check b.firm.1 r a hc
  exact t.marks b.firm.1 (b.firm.1.marks x (b.firm.1.fine hx) hc h1 (fun i π e => h2 ⟨i, π, e⟩) (not_exists.1 h3))
theorem turning_new (t : keys.Terms) (p : Parties) : Turns (Build.new t p) := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩ <;> simp [Build.new, Wired, Placed]

end Refine.SeedEngine.Batch.Full
