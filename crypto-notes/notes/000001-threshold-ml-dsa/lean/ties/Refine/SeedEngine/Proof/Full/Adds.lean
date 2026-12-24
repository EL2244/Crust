import Refine.SeedEngine.Proof.Full.DrawnLoops
import Refine.SeedEngine.Proof.Full.Keeps
import Refine.SeedEngine.Statement.Growth
/-! # What the calls leave unchanged -/
noncomputable section
namespace Refine.SeedEngine.Batch.Full
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open seed_engine.program hiding Ring Unit
open Build (word ruled vec snoc Makes most need wire addNode addShown bare addStep addLine told head vec_val snoc_val)
open Code

/-- All lists have at most m items. -/
def Under (c : Program) (m : ℕ) : Prop := c.plan.nodes.val.length ≤ m ∧ c.plan.steps.val.length ≤ m ∧ c.plan.publics.val.length ≤ m ∧
  c.plan.lines.val.length ≤ m ∧ c.plan.regions.val.length ≤ m ∧ c.plan.checks.val.length ≤ m ∧
  c.growth.covered.val.length ≤ c.plan.lines.val.length
def Forced (P : Plan) : Prop := ∀ S ∈ P.seals, S.forced.val.length ≤ P.steps.val.length
/-- d keeps all that c holds, but for names of new lines, marks and the lengths of open regions. -/
structure Adds (c d : Program) (m : ℕ) : Prop where
  under : Under d m
  fixed : d.plan.terms = c.plan.terms ∧ d.plan.parties = c.plan.parties ∧ d.plan.run = c.plan.run ∧ d.plan.folds = c.plan.folds ∧
    d.plan.rounds = c.plan.rounds ∧ d.growth.regions = c.growth.regions
  lists : c.plan.nodes.val <+: d.plan.nodes.val ∧ c.plan.steps.val <+: d.plan.steps.val ∧ c.plan.publics.val <+: d.plan.publics.val ∧
    bareChecks d.plan = bareChecks c.plan
  lines : c.growth.covered.val.length ≤ d.growth.covered.val.length ∧ c.plan.lines.val.length ≤ d.plan.lines.val.length ∧
    (bareLines c.plan).take c.growth.covered.val.length <+: bareLines d.plan
  regions : c.plan.regions.val.length ≤ d.plan.regions.val.length ∧
    ∀ l, l <+: c.plan.regions.val → (∀ G ∈ l, G.apart = true) → l <+: d.plan.regions.val
  refused : d.refused = false → c.refused = false
  seals : Forced c.plan → ExtendsSeals d.plan c.plan ∧ Forced d.plan

variable {c d e : Program} {m k : ℕ}
theorem seals_refl (P : Plan) : ExtendsSeals P P := by
  unfold ExtendsSeals; cases P.seals <;> simp
theorem seals_trans {P Q R : Plan} (a : ExtendsSeals Q P) (b : ExtendsSeals R Q) (h : P.steps.val.length ≤ Q.steps.val.length) :
    ExtendsSeals R P := by
  unfold ExtendsSeals at *
  cases x : P.seals <;> cases y : Q.seals <;> cases z : R.seals <;> simp only [x, y, z] at a b ⊢
  obtain ⟨a1, a2, ⟨s, a3⟩, a4⟩ := a
  obtain ⟨b1, b2, ⟨t, b3⟩, b4⟩ := b
  refine ⟨b1.trans a1, b2.trans a2, ⟨s ++ t, by rw [← b3, ← a3, List.append_assoc]⟩, fun p hp => ?_⟩
  rw [← b3, List.drop_left] at b4
  rw [← a3, List.drop_left] at a4
  rw [← b3, ← a3, List.append_assoc, List.drop_left] at hp
  exact (List.mem_append.1 hp).elim (a4 p) fun y => h.trans (b4 p y)
theorem Adds.refl (h : Under c m) : Adds c c m :=
  ⟨h, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, rfl⟩, ⟨le_rfl, le_rfl, List.take_prefix ..⟩,
    ⟨le_rfl, fun _ h _ => h⟩, id, fun f => ⟨seals_refl _, f⟩⟩
theorem Adds.trans (a : Adds c d m) (b : Adds d e k) : Adds c e k := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := a.fixed
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := b.fixed
  refine ⟨b.under, ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6⟩,
    ⟨a.lists.1.trans b.lists.1, a.lists.2.1.trans b.lists.2.1, a.lists.2.2.1.trans b.lists.2.2.1, b.lists.2.2.2.trans a.lists.2.2.2⟩,
    ⟨a.lines.1.trans b.lines.1, a.lines.2.1.trans b.lines.2.1, ?_⟩, ⟨a.regions.1.trans b.regions.1,
      fun l h1 h2 => b.regions.2 l (a.regions.2 l h1 h2) h2⟩, fun h => a.refused (b.refused h),
      fun f => ⟨seals_trans (a.seals f).1 (b.seals (a.seals f).2).1 a.lists.2.1.length_le, (b.seals (a.seals f).2).2⟩⟩
  refine List.IsPrefix.trans ?_ b.lines.2.2
  exact List.prefix_take_iff.2 ⟨a.lines.2.2, by have := a.lines.1; simp; omega⟩
theorem Under.mono (h : Under c m) (hk : m ≤ k) : Under c k := by unfold Under at *; omega
theorem Adds.mono (a : Adds c d m) (hk : m ≤ k) : Adds c d k := { a with under := a.under.mono hk }
/-- A change of fields that Adds does not read. -/
theorem Adds.same (a : Adds c d m) (h1 : e.plan.terms = d.plan.terms) (h2 : e.plan.parties = d.plan.parties) (h3 : e.plan.run = d.plan.run)
    (h4 : e.plan.folds = d.plan.folds) (h5 : e.plan.rounds = d.plan.rounds) (h6 : e.growth.regions = d.growth.regions)
    (h7 : e.plan.nodes = d.plan.nodes) (h8 : e.plan.steps = d.plan.steps) (h9 : e.plan.publics = d.plan.publics)
    (h10 : e.plan.checks = d.plan.checks) (h11 : e.plan.lines = d.plan.lines) (h12 : e.plan.regions = d.plan.regions)
    (h13 : e.growth.covered = d.growth.covered) (h14 : e.refused = false → d.refused = false)
    (h15 : e.plan.seals = d.plan.seals := by rfl) : Adds c e m := by
  refine ⟨?_, ?_, ?_, ?_, ?_, fun h => a.refused (h14 h), by unfold Forced ExtendsSeals; rw [h8, h15]; exact a.seals⟩
  · unfold Under; rw [h7, h8, h9, h10, h11, h12, h13]; exact a.under
  · rw [h1, h2, h3, h4, h5, h6]; exact a.fixed
  · unfold bareChecks; rw [h7, h8, h9, h10]; exact a.lists
  · unfold bareLines; rw [h11, h13]; exact a.lines
  · rw [h12]; exact a.regions
theorem Adds.need (a : Adds c d m) (p : Prop) : Adds c (need d p) m :=
  a.same rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun h => ((Build.need_refused ..).1 h).1)
theorem Adds.addNodes (a : Adds c d m) (l : List Node) (hl : l.length ≤ 33) (hm : m + 40 < 2 ^ 32) : Adds c (addNodes l d).2 (m + 40) := by
  have u := a.under
  have e : (Full.addNodes l d).2.plan.nodes.val = d.plan.nodes.val ++ l := vec_val (by have := u.1; simp; omega)
  refine a.trans { Adds.refl (u.mono (Nat.le_add_right m 40)) with under := ?_, lists := ⟨e ▸ List.prefix_append .., ?_⟩ }
  · refine ⟨by rw [e]; have := u.1; simp; omega, ?_⟩
    exact (u.mono (Nat.le_add_right m 40)).2
  · exact ⟨List.prefix_rfl, List.prefix_rfl, rfl⟩
theorem Adds.addNode (a : Adds c d m) (x : Node) (hm : m + 40 < 2 ^ 32) : Adds c (addNode x d).2 (m + 40) :=
  (a.addNodes [x] (by simp) hm).need _
theorem Adds.addShown (a : Adds c d m) (ring count ready b) (hm : m + 40 < 2 ^ 32) : Adds c (addShown ring count ready b d).2 (m + 40) := by
  have u := a.under
  have v := u.mono (Nat.le_add_right m 40)
  have e : (Build.addShown ring count ready b d).2.plan.publics.val = _ := snoc_val _ (by have := u.2.2.1; omega)
  exact a.trans { Adds.refl v with
    under := ⟨v.1, v.2.1, by rw [e]; have := u.2.2.1; simp; omega, v.2.2.2⟩
    lists := ⟨List.prefix_rfl, List.prefix_rfl, e ▸ List.prefix_append .., rfl⟩ }
theorem Adds.addStep (a : Adds c d m) (s : Step) (hm : m + 40 < 2 ^ 32) : Adds c (addStep s d).2 (m + 40) := by
  have u := a.under
  have v := u.mono (Nat.le_add_right m 40)
  have e : (snoc d.plan.steps s).val = _ := snoc_val _ (by have := u.2.1; omega)
  refine Adds.need (d := { d with plan.steps := snoc d.plan.steps s, plan.seals := Build.enrolled d.plan }) (a.trans { Adds.refl v with
    under := ⟨v.1, by show (snoc _ _).val.length ≤ _; rw [e]; have := u.2.1; simp; omega, v.2.2⟩
    lists := ⟨List.prefix_rfl, e ▸ List.prefix_append .., List.prefix_rfl, rfl⟩
    seals := fun f => ?_ }) _
  unfold ExtendsSeals Forced Build.enrolled at *
  have := u.2.1
  cases x : d.plan.seals with
  | none => simp
  | some S =>
    have y := f S x
    have z (a) : (snoc S.forced a).val = _ := snoc_val a (by omega)
    cases o : S.on <;> simp [o, e, z, Build.word_val (show d.plan.steps.val.length < 2 ^ 32 by omega)] <;> omega
theorem Adds.addRow (a : Adds c d m) (L : Line) (hm : m + 40 < 2 ^ 32) : Adds c (addRow L d) (m + 40) := by
  have u := a.under
  have v := u.mono (Nat.le_add_right m 40)
  have e : (Full.addRow L d).plan.lines.val = _ := snoc_val _ (by have := u.2.2.2.1; omega)
  obtain ⟨u1, u2, u3, u4, u5, u6, u7⟩ := u
  refine a.trans { Adds.refl v with
    under := ⟨v.1, v.2.1, v.2.2.1, by rw [e]; simp; omega, v.2.2.2.2.1, v.2.2.2.2.2.1, by rw [e]; simp; exact Nat.le_succ_of_le u7⟩
    lines := ⟨le_rfl, by rw [e]; simp, (List.take_prefix ..).trans ?_⟩ }
  unfold bareLines; rw [e, List.map_append]; exact List.prefix_append ..
theorem Adds.addLine (a : Adds c d m) (ring count f w u slot rule) (hm : m + 40 < 2 ^ 32) :
    Adds c (addLine ring count f w u slot rule d) (m + 40) := a.addRow _ hm
theorem Adds.told (a : Adds c d m) (s : Step) (hm : m + 80 < 2 ^ 32) : Adds c (told s d).2 (m + 80) :=
  (a.addShown s.ring s.count s.round false (by omega)).addStep _ (by omega)
theorem Adds.setRegions (a : Adds c d m) (l : List Region) (h1 : d.plan.regions.val.length ≤ l.length) (h2 : l.length ≤ m + 40)
    (h3 : ∀ x, x <+: d.plan.regions.val → (∀ G ∈ x, G.apart = true) → x <+: l) (hm : m + 40 < 2 ^ 32) :
    Adds c { d with plan.regions := vec l } (m + 40) := by
  have v := a.under.mono (Nat.le_add_right m 40)
  have e : (vec l).val = l := vec_val (by omega)
  exact a.trans { Adds.refl v with
    under := ⟨v.1, v.2.1, v.2.2.1, v.2.2.2.1, by show (vec l).val.length ≤ _; rw [e]; exact h2, v.2.2.2.2.2⟩
    regions := by show _ ≤ (vec l).val.length ∧ ∀ x, _ → _ → x <+: (vec l).val; rw [e]; exact ⟨h1, h3⟩ }
theorem Adds.apart (a : Adds c d m) (u ring count slot copy) (hm : m + 80 < 2 ^ 32) : Adds c (apart u ring count slot copy d).2 (m + 80) :=
  (a.setRegions (d.plan.regions.val ++ [_]) (by simp) (by have := a.under.2.2.2.2.1; simp; omega)
    (fun _ h _ => h.trans (List.prefix_append ..)) (by omega)).addNode _ (by omega)
theorem Adds.drawnIn (a : Adds c d m) (u family ring count also sealed) (hm : m + 80 < 2 ^ 32) :
    Adds c (drawnIn u family ring count also sealed d).2 (m + 80) := by
  have h1 := a.under.2.2.2.2.1
  have h2 := listed_le also.val
  have pre : d.plan.regions.val <+: Code.laid d u family ring also := by unfold Code.laid; split; exacts [List.prefix_rfl, List.prefix_append ..]
  rw [drawnIn_def]
  refine ((a.setRegions _ (by rw [longer_length]; exact pre.length_le) ?_ (fun x hx ha => ?_) (by omega)).need _).addNodes _
    (by simp [slots_length]; omega) (by omega)
  · rw [longer_length]; unfold Code.laid; split
    · omega
    · simp; omega
  · have le : x.length ≤ Code.spot d u family ring also := by
      by_contra lt
      have lt : Code.spot d u family ring also < x.length := by omega
      have y := congrArg Region.apart (spot_spec d u family ring also (lt.trans_le hx.length_le))
      have z := ha _ (mem_at lt)
      rw [← Build.getElem!_prefix hx lt] at z
      exact absurd (z.symm.trans y) (by simp [Code.opens])
    refine List.prefix_iff_getElem.2 ⟨by rw [longer_length]; exact (hx.trans pre).length_le, fun i hi => ?_⟩
    simp only [longer, List.getElem_mapIdx]
    rw [if_neg (by omega)]
    exact (hx.trans pre).getElem hi
theorem Adds.maskedIn (a : Adds c d m) (s family known also) (hm : m + 200 < 2 ^ 32) : Adds c (maskedIn s family known also d).2 (m + 200) :=
  (((a.drawnIn .Mask family s.ring s.count also false (by omega)).addShown s.ring s.count s.round false (by omega)).addNodes _
    (by have := listed_le also.val; simp [slots_length]; omega) (by omega)).addStep _ (by omega)
theorem Adds.opened (a : Adds c d m) (f U after rule) (hm : m + 120 < 2 ^ 32) : Adds c (opened f U after rule d).2 (m + 120) :=
  ((a.need _).told _ (by omega)).addLine _ _ _ _ _ _ _ (by omega)
theorem Adds.keepDot (a : Adds c d m) (x U after) (hm : m + 240 < 2 ^ 32) : Adds c (keepDot x U after d).2 (m + 240) :=
  ((a.need _).maskedIn _ _ _ _ (by omega)).addRow _ (by omega)
/-- A list of steps, each of which adds at most k. -/
theorem Adds.mapM {α β : Type} (f : α → Makes β) (k : ℕ) (hf : ∀ x d m, Adds c d m → m + k < 2 ^ 32 → Adds c (f x d).2 (m + k)) :
    ∀ (l : List α) d m, Adds c d m → m + l.length * k < 2 ^ 32 → Adds c (l.mapM f d).2 (m + l.length * k)
  | [], d, m, a, _ => a.mono (by omega)
  | x :: l, d, m, a, h => by
    rw [List.length_cons, Nat.succ_mul] at h ⊢
    have := Adds.mapM f k hf l _ _ (hf x d m a (by omega)) (by omega)
    rw [List.mapM_cons]
    exact this.mono (by omega)
theorem later_bare {α : Type} (k : ℕ) (f g : α → α) (v : alloc.vec.Vec α) (h : v.val.length < 2 ^ 32) (hf : ∀ x, g (f x) = g x) :
    (later k f v).val.map g = v.val.map g := by
  rw [later, vec_val (by simpa using h)]
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [List.getElem_map, List.getElem_mapIdx]
  split <;> simp [hf]
theorem Adds.settle (a : Adds c d m) (hm : m < 2 ^ 32) : Adds c (settle d) m ∧
    (settle d).growth.covered.val.length = (settle d).plan.lines.val.length := by
  have u := a.under
  obtain ⟨u1, u2, u3, u4, u5, u6, u7⟩ := a.under
  have e1 : (Full.settle d).plan.lines.val.length = d.plan.lines.val.length := later_length _ _ _ (by omega)
  have e2 : (Full.settle d).growth.covered.val.length = d.plan.lines.val.length := by
    show (vec _).val.length = _
    rw [vec_val (by simp; omega)]; simp; omega
  refine ⟨a.trans ⟨⟨u1, u2, u3, by omega, u5, u6, by omega⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, (Adds.refl u).lists, ⟨by omega, by omega, ?_⟩,
    (Adds.refl u).regions, fun h => ((Build.need_refused ..).1 h).1, (Adds.refl u).seals⟩, by omega⟩
  refine List.prefix_iff_getElem.2 ⟨by simp [bareLines]; omega, fun i hi => ?_⟩
  have hi' : i < d.growth.covered.val.length := by simp at hi; omega
  have e3 : (Full.settle d).plan.lines.val = d.plan.lines.val.mapIdx fun i x =>
    if d.growth.covered.val.length ≤ i then { x with «name» := d.«name».1 } else x := vec_val (by simp; omega)
  simp only [bareLines, e3, List.getElem_take, List.getElem_map, List.getElem_mapIdx, if_neg (Nat.not_le_of_lt hi')]
theorem Adds.tag (a : Adds c d m) (r : U64) (hm : m < 2 ^ 32) : Adds c (tag r d) m := by
  have u := a.under
  obtain ⟨u1, u2, u3, u4, u5, u6, u7⟩ := a.under
  have e1 : (Full.tag r d).plan.lines.val.length = d.plan.lines.val.length := later_length _ _ _ (by omega)
  have e2 : (Full.tag r d).plan.checks.val.length = d.plan.checks.val.length := later_length _ _ _ (by omega)
  have e3 : bareLines (Full.tag r d).plan = bareLines d.plan := later_bare _ _ _ _ (by omega) fun x => by split <;> rfl
  have e4 : bareChecks (Full.tag r d).plan = bareChecks d.plan := later_bare _ _ _ _ (by omega) fun x => rfl
  exact a.trans ⟨⟨u1, u2, u3, by omega, u5, by omega, e1 ▸ u7⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨List.prefix_rfl, List.prefix_rfl, List.prefix_rfl, e4⟩, ⟨le_rfl, by omega, e3 ▸ List.take_prefix ..⟩,
    (Adds.refl u).regions, id, (Adds.refl u).seals⟩

end Refine.SeedEngine.Batch.Full
