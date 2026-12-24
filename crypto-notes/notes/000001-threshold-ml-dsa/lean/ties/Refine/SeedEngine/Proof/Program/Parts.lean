import Refine.SeedEngine.Statement.Build
import Refine.SeedEngine.Proof.Plan.Facts
/-! # Words, vectors, and the fields of a program after each part of a call -/
noncomputable section
namespace Refine.SeedEngine.Batch.Build
open Aeneas Aeneas.Std Rust seed_engine Classical
open seed_engine.program hiding Ring Unit

/-- The five check rings of these programs. -/
def CheckRing (r : Ring) : Prop := r = .K ∨ r = .F ∨ (∃ n, r = .L n ∧ 1 ≤ n.val ∧ n.val ≤ 41) ∨ r = .Six ∨ r = .Large6
theorem word_val {n : ℕ} (h : n < 2 ^ 32) : (word n).val = n := by
  show (BitVec.ofNat _ n).toNat = n
  rw [BitVec.toNat_ofNat]
  refine Nat.mod_eq_of_lt (h.trans_le (Nat.pow_le_pow_right (by norm_num) ?_))
  rcases System.Platform.numBits_eq with e | e <;> simp [UScalarTy.numBits, e]
@[simp] theorem word_of_val (x : Usize) : word x.val = x := by
  apply UScalar.eq_of_val_eq
  show (BitVec.ofNat _ x.bv.toNat).toNat = x.bv.toNat
  simp
theorem word_eq {x : Usize} {n : ℕ} (h : x.val = n) : x = word n := by rw [← h, word_of_val]
theorem set_val {n : ℕ} (h : n < 2 ^ 32) : (set n).val = n := by
  show (BitVec.ofNat _ n).toNat = n
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h
theorem set_eq {x : U32} {n : ℕ} (h : x.val = n) : x = set n := by
  apply UScalar.eq_of_val_eq
  rw [set_val (h ▸ x.bv.isLt), h]
theorem le_max {n : ℕ} (h : n < 2 ^ 32) : n ≤ Usize.max := by scalar_tac
theorem vec_val {α : Type} {l : List α} (h : l.length < 2 ^ 32) : (vec l).val = l := by
  rw [vec, dif_pos (le_max h), alloc.vec.Vec.from_val]
@[simp] theorem vec_nil {α : Type} : (vec ([] : List α)).val = [] := vec_val (by simp)
@[simp] theorem vec_of_val {α : Type} (v : alloc.vec.Vec α) : vec v.val = v := by
  apply alloc.vec.Vec.ext
  rw [vec, dif_pos v.property, alloc.vec.Vec.from_val]
theorem vec_eq {α : Type} {v : alloc.vec.Vec α} {l : List α} (h : v.val = l) : v = vec l := by rw [← h, vec_of_val]
theorem snoc_val {α : Type} {v : alloc.vec.Vec α} (x : α) (h : v.val.length + 1 < 2 ^ 32) : (snoc v x).val = v.val ++ [x] :=
  vec_val (by simpa using h)
theorem le_most {l : List ℕ} {x : ℕ} (h : x ∈ l) : x ≤ most l := by
  induction l with
  | nil => simp at h
  | cons y l ih => rcases List.mem_cons.1 h with rfl | h
                   · exact Nat.le_max_left ..
                   · exact (ih h).trans (Nat.le_max_right ..)
theorem most_le {l : List ℕ} {n : ℕ} (h : ∀ x ∈ l, x ≤ n) : most l ≤ n := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons y l ih => exact max_le (h _ (by simp)) (ih fun x hx => h x (by simp [hx]))
theorem most_append (a b : List ℕ) : most (a ++ b) = max (most a) (most b) := by
  induction a with
  | nil => simp [most]
  | cons y a ih => simp only [most, List.cons_append, List.foldr_cons] at ih ⊢; rw [ih, max_assoc]

theorem most_cons (x : ℕ) (l : List ℕ) : most (x :: l) = max x (most l) := rfl
@[simp] theorem most_nil : most [] = 0 := rfl
theorem one_val (j : Usize) : (one j).val = 2 ^ (j.val % 32) := set_val (Nat.pow_lt_pow_right (by norm_num) (Nat.mod_lt _ (by norm_num)))
theorem getElem!_snoc_lt {α : Type} [Inhabited α] {l : List α} (x : α) {i : ℕ} (h : i < l.length) : (l ++ [x])[i]! = l[i]! := by
  simp [List.getElem?_append_left h]
theorem getElem!_snoc {α : Type} [Inhabited α] (l : List α) (x : α) : (l ++ [x])[l.length]! = x := by simp
theorem getElem!_prefix {α : Type} [Inhabited α] {l l' : List α} (h : l <+: l') {i : ℕ} (hi : i < l.length) : l'[i]! = l[i]! := by
  obtain ⟨t, rfl⟩ := h
  simp [List.getElem?_append_left hi]

/-- The region that a drawn wire would open, the number of the region that it reads, that region before the wire, and all regions
after it. -/
def opensAs (u : Use) (family : Family) (unit : program.Unit) (slot : Usize) : Region :=
  ⟨u, family, unit, slot, 0#u32, (0#usize, 0#usize), none, false, 0#usize, 0#usize⟩
def spotAs (c : Program) (u : Use) (family : Family) (unit : program.Unit) (slot : Usize) : ℕ :=
  (((List.range c.plan.regions.val.length).filter fun i =>
    { c.plan.regions.val[i]! with len := 0#usize, start := 0#usize } = opensAs u family unit slot).getLast?).getD c.plan.regions.val.length
def beforeAs (c : Program) (u : Use) (family : Family) (unit : program.Unit) (slot : Usize) : Region :=
  c.plan.regions.val.getD (spotAs c u family unit slot) (opensAs u family unit slot)
def grownAs (c : Program) (u : Use) (family : Family) (unit : program.Unit) (slot : Usize) (k : ℕ) : List Region :=
  (c.plan.regions.val ++ if spotAs c u family unit slot < c.plan.regions.val.length then [] else [opensAs u family unit slot]).set
    (spotAs c u family unit slot) { beforeAs c u family unit slot with len := word ((beforeAs c u family unit slot).len.val + k) }
abbrev opens (c : Program) (u : Use) (family : Family) (ring : Ring) : Region := opensAs u family (unitOf ring) (slotOf c ring)
abbrev spot (c : Program) (u : Use) (family : Family) (ring : Ring) : ℕ := spotAs c u family (unitOf ring) (slotOf c ring)
abbrev before (c : Program) (u : Use) (family : Family) (ring : Ring) : Region := beforeAs c u family (unitOf ring) (slotOf c ring)
abbrev grown (c : Program) (u : Use) (family : Family) (ring : Ring) (count : Usize) : List Region :=
  grownAs c u family (unitOf ring) (slotOf c ring) (room ring count.val)
/-- The wires that drawn and apart add. -/
def drawnNodeAs (c : Program) (u : Use) (family : Family) (ring : Ring) (count : Usize) (unit : program.Unit) (slot : Usize) (sealed : Bool) : Node :=
  ⟨ring, count, 0#usize, knows c family, false, slotOf c ring, sealed,
    .Drawn (word (spotAs c u family unit slot)) (beforeAs c u family unit slot).len⟩
abbrev drawnNode (c : Program) (u : Use) (family : Family) (ring : Ring) (count : Usize) (sealed : Bool) : Node :=
  drawnNodeAs c u family ring count (unitOf ring) (slotOf c ring) sealed
def apartNodeAs (c : Program) (ring : Ring) (count slot : Usize) (sealed : Bool) : Node :=
  ⟨ring, count, 0#usize, 0#u32, false, slot, sealed, .Drawn (word c.plan.regions.val.length) 0#usize⟩
def apartRegionAs (u : Use) (ring : Ring) (count slot : Usize) (copy : Option Usize) (unit : program.Unit) : Region :=
  ⟨u, .All, unit, slot, 0#u32, (0#usize, 0#usize), copy, true, word (room ring count.val), 0#usize⟩
abbrev apartNode (c : Program) (ring : Ring) (count slot : Usize) : Node := apartNodeAs c ring count slot false
abbrev apartRegion (u : Use) (ring : Ring) (count slot : Usize) (copy : Option Usize) : Region := apartRegionAs u ring count slot copy (unitOf ring)
def lineOf (ring : Ring) (count : Usize) (f : Form) (w : Option Wire) (u : Option Public) (slot : Option Usize) (rule : ℕ) : Line :=
  ⟨ring, count, f, w, u, slot, ruled rule, none, vec [], 0#usize⟩

variable (c : Program)
@[simp] theorem need_plan (p : Prop) : (need c p).plan = c.plan := rfl
@[simp] theorem need_slot (p : Prop) : (need c p).slot = c.slot := rfl
@[simp] theorem need_follows (p : Prop) : (need c p).follows = c.follows := rfl
@[simp] theorem need_packs (p : Prop) : (need c p).packs = c.packs := rfl
@[simp] theorem need_name (p : Prop) : (need c p).«name» = c.«name» := rfl
@[simp] theorem need_wide (p : Prop) : (need c p).wide = c.wide := rfl
@[simp] theorem need_growth (p : Prop) : (need c p).growth = c.growth := rfl
@[simp] theorem need_refused (p : Prop) : (need c p).refused = false ↔ c.refused = false ∧ p := by simp [need]
@[simp] theorem slotOf_need (p : Prop) (ring : Ring) : slotOf (need c p) ring = slotOf c ring := rfl
@[simp] theorem knows_need (p : Prop) (y : Family) : knows (need c p) y = knows c y := by cases y <;> rfl
@[simp] theorem admits_need (p : Prop) (y : Family) : Admits (need c p) y ↔ Admits c y := by cases y <;> rfl
theorem newNode_eq (ring : Ring) (count ready : Usize) (known : U32) (op : Op) :
    newNode ring count ready known op c = addNode ⟨ring, count, ready, known, false, slotOf c ring, false, op⟩ c := rfl
@[simp] theorem slotOf_bit : slotOf c .Bit = c.slot := by simp [slotOf]
@[simp] theorem slotOf_k : slotOf c .K = c.slot := by simp [slotOf]
@[simp] theorem slotOf_residue : slotOf c .Residue = 0#usize := by simp [slotOf]
@[simp] theorem slotOf_f : slotOf c .F = 0#usize := by simp [slotOf]
@[simp] theorem slotOf_z (n : Usize) : slotOf c (.Z n) = c.slot := by simp [slotOf]
@[simp] theorem slotOf_l (n : Usize) : slotOf c (.L n) = c.slot := by simp [slotOf]
@[simp] theorem slotOf_p : slotOf c .P = 0#usize := by simp [slotOf]
@[simp] theorem slotOf_six : slotOf c .Six = 0#usize := by simp [slotOf]
@[simp] theorem slotOf_large : slotOf c .Large = 0#usize := by simp [slotOf]
@[simp] theorem slotOf_large6 : slotOf c .Large6 = 0#usize := by simp [slotOf]
theorem not_binary {r : Ring} (h : PlainRing r) : ¬ Binary r := by rintro ⟨n, rfl⟩; simp [PlainRing] at h
theorem not_wide {r : Ring} (h : PlainRing r) : ¬ Binary r ∧ unitOf r ≠ .Large :=
  ⟨not_binary h, by rcases h with rfl | rfl | rfl | rfl <;> simp [unitOf]⟩
theorem not_inner {r : Ring} (h : PlainRing r) : ¬ Inner r := by rintro (⟨n, rfl⟩ | rfl | rfl) <;> simp [PlainRing] at h
theorem slotOf_congr {c c' : Program} (h : c'.slot = c.slot) (ring : Ring) : slotOf c' ring = slotOf c ring := by simp [slotOf, h]

@[simp] theorem addNode_fst (x : Node) : (addNode x c).1 = word c.plan.nodes.val.length := rfl
@[simp] theorem addNode_terms (x : Node) : (addNode x c).2.plan.terms = c.plan.terms := rfl
@[simp] theorem addNode_parties (x : Node) : (addNode x c).2.plan.parties = c.plan.parties := rfl
@[simp] theorem addNode_nodes (x : Node) : (addNode x c).2.plan.nodes = snoc c.plan.nodes x := rfl
@[simp] theorem addNode_steps (x : Node) : (addNode x c).2.plan.steps = c.plan.steps := rfl
@[simp] theorem addNode_publics (x : Node) : (addNode x c).2.plan.publics = c.plan.publics := rfl
@[simp] theorem addNode_lines (x : Node) : (addNode x c).2.plan.lines = c.plan.lines := rfl
@[simp] theorem addNode_regions (x : Node) : (addNode x c).2.plan.regions = c.plan.regions := rfl
@[simp] theorem addNode_ties (x : Node) : (addNode x c).2.plan.ties = c.plan.ties := rfl
@[simp] theorem addNode_numbers (x : Node) : (addNode x c).2.plan.numbers = c.plan.numbers := rfl
@[simp] theorem addNode_factors (x : Node) : (addNode x c).2.plan.factors = c.plan.factors := rfl
@[simp] theorem addNode_factors_ready (x : Node) : (addNode x c).2.plan.factors_ready = c.plan.factors_ready := rfl
@[simp] theorem addNode_own_wires (x : Node) : (addNode x c).2.plan.own_wires = c.plan.own_wires := rfl
@[simp] theorem addNode_link (x : Node) : (addNode x c).2.plan.link = c.plan.link := rfl
@[simp] theorem addNode_weighed (x : Node) : (addNode x c).2.plan.weighed = c.plan.weighed := rfl
@[simp] theorem addNode_folds (x : Node) : (addNode x c).2.plan.folds = c.plan.folds := rfl
@[simp] theorem addNode_run (x : Node) : (addNode x c).2.plan.run = c.plan.run := rfl
@[simp] theorem addNode_checks (x : Node) : (addNode x c).2.plan.checks = c.plan.checks := rfl
@[simp] theorem addNode_rounds (x : Node) : (addNode x c).2.plan.rounds = c.plan.rounds := rfl
@[simp] theorem addNode_slot (x : Node) : (addNode x c).2.slot = c.slot := rfl
@[simp] theorem addNode_follows (x : Node) : (addNode x c).2.follows = c.follows := rfl
@[simp] theorem addNode_packs (x : Node) : (addNode x c).2.packs = c.packs := rfl
@[simp] theorem addNode_name (x : Node) : (addNode x c).2.«name» = c.«name» := rfl
@[simp] theorem addNode_wide (x : Node) : (addNode x c).2.wide = c.wide := rfl
@[simp] theorem addNode_growth (x : Node) : (addNode x c).2.growth = c.growth := rfl
@[simp] theorem addNode_refused (x : Node) : (addNode x c).2.refused = false ↔ c.refused = false ∧ 0 < x.count.val := need_refused ..

@[simp] theorem addShown_fst (ring : Ring) (count ready : Usize) (b : Bool) : (addShown ring count ready b c).1 = word c.plan.publics.val.length := rfl
@[simp] theorem addShown_terms (ring : Ring) (count ready : Usize) (b : Bool) : (addShown ring count ready b c).2.plan.terms = c.plan.terms := rfl
@[simp] theorem addShown_parties (ring : Ring) (count ready : Usize) (b : Bool) : (addShown ring count ready b c).2.plan.parties = c.plan.parties := rfl
@[simp] theorem addShown_nodes (ring : Ring) (count ready : Usize) (b : Bool) : (addShown ring count ready b c).2.plan.nodes = c.plan.nodes := rfl
@[simp] theorem addShown_steps (ring : Ring) (count ready : Usize) (b : Bool) : (addShown ring count ready b c).2.plan.steps = c.plan.steps := rfl
@[simp] theorem addShown_publics (ring : Ring) (count ready : Usize) (b : Bool) : (addShown ring count ready b c).2.plan.publics = snoc c.plan.publics ⟨ring, count, ready, b⟩ := rfl
@[simp] theorem addShown_lines (ring : Ring) (count ready : Usize) (b : Bool) : (addShown ring count ready b c).2.plan.lines = c.plan.lines := rfl
@[simp] theorem addShown_regions (ring : Ring) (count ready : Usize) (b : Bool) : (addShown ring count ready b c).2.plan.regions = c.plan.regions := rfl
@[simp] theorem addShown_ties (ring : Ring) (count ready : Usize) (b : Bool) : (addShown ring count ready b c).2.plan.ties = c.plan.ties := rfl
@[simp] theorem addShown_numbers (ring : Ring) (count ready : Usize) (b : Bool) : (addShown ring count ready b c).2.plan.numbers = c.plan.numbers := rfl
@[simp] theorem addShown_factors (ring : Ring) (count ready : Usize) (b : Bool) : (addShown ring count ready b c).2.plan.factors = c.plan.factors := rfl
@[simp] theorem addShown_factors_ready (ring : Ring) (count ready : Usize) (b : Bool) : (addShown ring count ready b c).2.plan.factors_ready = c.plan.factors_ready := rfl
@[simp] theorem addShown_own_wires (ring : Ring) (count ready : Usize) (b : Bool) : (addShown ring count ready b c).2.plan.own_wires = c.plan.own_wires := rfl
@[simp] theorem addShown_link (ring : Ring) (count ready : Usize) (b : Bool) : (addShown ring count ready b c).2.plan.link = c.plan.link := rfl
@[simp] theorem addShown_weighed (ring : Ring) (count ready : Usize) (b : Bool) : (addShown ring count ready b c).2.plan.weighed = c.plan.weighed := rfl
@[simp] theorem addShown_folds (ring : Ring) (count ready : Usize) (b : Bool) : (addShown ring count ready b c).2.plan.folds = c.plan.folds := rfl
@[simp] theorem addShown_run (ring : Ring) (count ready : Usize) (b : Bool) : (addShown ring count ready b c).2.plan.run = c.plan.run := rfl
@[simp] theorem addShown_checks (ring : Ring) (count ready : Usize) (b : Bool) : (addShown ring count ready b c).2.plan.checks = c.plan.checks := rfl
@[simp] theorem addShown_rounds (ring : Ring) (count ready : Usize) (b : Bool) : (addShown ring count ready b c).2.plan.rounds = c.plan.rounds := rfl
@[simp] theorem addShown_slot (ring : Ring) (count ready : Usize) (b : Bool) : (addShown ring count ready b c).2.slot = c.slot := rfl
@[simp] theorem addShown_follows (ring : Ring) (count ready : Usize) (b : Bool) : (addShown ring count ready b c).2.follows = c.follows := rfl
@[simp] theorem addShown_packs (ring : Ring) (count ready : Usize) (b : Bool) : (addShown ring count ready b c).2.packs = c.packs := rfl
@[simp] theorem addShown_name (ring : Ring) (count ready : Usize) (b : Bool) : (addShown ring count ready b c).2.«name» = c.«name» := rfl
@[simp] theorem addShown_wide (ring : Ring) (count ready : Usize) (b : Bool) : (addShown ring count ready b c).2.wide = c.wide := rfl
@[simp] theorem addShown_growth (ring : Ring) (count ready : Usize) (b : Bool) : (addShown ring count ready b c).2.growth = c.growth := rfl
@[simp] theorem addShown_refused (ring : Ring) (count ready : Usize) (b : Bool) : (addShown ring count ready b c).2.refused = c.refused := rfl

@[simp] theorem addStep_fst (s : Step) : (addStep s c).1 = word c.plan.steps.val.length := rfl
@[simp] theorem addStep_terms (s : Step) : (addStep s c).2.plan.terms = c.plan.terms := rfl
@[simp] theorem addStep_parties (s : Step) : (addStep s c).2.plan.parties = c.plan.parties := rfl
@[simp] theorem addStep_nodes (s : Step) : (addStep s c).2.plan.nodes = c.plan.nodes := rfl
@[simp] theorem addStep_steps (s : Step) : (addStep s c).2.plan.steps = snoc c.plan.steps s := rfl
@[simp] theorem addStep_publics (s : Step) : (addStep s c).2.plan.publics = c.plan.publics := rfl
@[simp] theorem addStep_lines (s : Step) : (addStep s c).2.plan.lines = c.plan.lines := rfl
@[simp] theorem addStep_regions (s : Step) : (addStep s c).2.plan.regions = c.plan.regions := rfl
@[simp] theorem addStep_ties (s : Step) : (addStep s c).2.plan.ties = c.plan.ties := rfl
@[simp] theorem addStep_numbers (s : Step) : (addStep s c).2.plan.numbers = c.plan.numbers := rfl
@[simp] theorem addStep_factors (s : Step) : (addStep s c).2.plan.factors = c.plan.factors := rfl
@[simp] theorem addStep_factors_ready (s : Step) : (addStep s c).2.plan.factors_ready = c.plan.factors_ready := rfl
@[simp] theorem addStep_own_wires (s : Step) : (addStep s c).2.plan.own_wires = c.plan.own_wires := rfl
@[simp] theorem addStep_link (s : Step) : (addStep s c).2.plan.link = c.plan.link := rfl
@[simp] theorem addStep_weighed (s : Step) : (addStep s c).2.plan.weighed = c.plan.weighed := rfl
@[simp] theorem addStep_folds (s : Step) : (addStep s c).2.plan.folds = c.plan.folds := rfl
@[simp] theorem addStep_run (s : Step) : (addStep s c).2.plan.run = c.plan.run := rfl
@[simp] theorem addStep_checks (s : Step) : (addStep s c).2.plan.checks = c.plan.checks := rfl
@[simp] theorem addStep_rounds (s : Step) : (addStep s c).2.plan.rounds = c.plan.rounds := rfl
@[simp] theorem addStep_slot (s : Step) : (addStep s c).2.slot = c.slot := rfl
@[simp] theorem addStep_follows (s : Step) : (addStep s c).2.follows = c.follows := rfl
@[simp] theorem addStep_packs (s : Step) : (addStep s c).2.packs = c.packs := rfl
@[simp] theorem addStep_name (s : Step) : (addStep s c).2.«name» = c.«name» := rfl
@[simp] theorem addStep_wide (s : Step) : (addStep s c).2.wide = c.wide := rfl
@[simp] theorem addStep_growth (s : Step) : (addStep s c).2.growth = c.growth := rfl
@[simp] theorem addStep_refused (s : Step) : (addStep s c).2.refused = false ↔ c.refused = false ∧
    0 < s.round.val ∧ 0 < s.count.val ∧ s.senders.val ≠ 0 ∧ Within s.senders c.plan.parties.preparers := need_refused ..

@[simp] theorem addLine_terms (ring : Ring) (count : Usize) (f : Form) (w : Option Wire) (u : Option Public) (slot : Option Usize) (rule : ℕ) : (addLine ring count f w u slot rule c).plan.terms = c.plan.terms := rfl
@[simp] theorem addLine_parties (ring : Ring) (count : Usize) (f : Form) (w : Option Wire) (u : Option Public) (slot : Option Usize) (rule : ℕ) : (addLine ring count f w u slot rule c).plan.parties = c.plan.parties := rfl
@[simp] theorem addLine_nodes (ring : Ring) (count : Usize) (f : Form) (w : Option Wire) (u : Option Public) (slot : Option Usize) (rule : ℕ) : (addLine ring count f w u slot rule c).plan.nodes = c.plan.nodes := rfl
@[simp] theorem addLine_steps (ring : Ring) (count : Usize) (f : Form) (w : Option Wire) (u : Option Public) (slot : Option Usize) (rule : ℕ) : (addLine ring count f w u slot rule c).plan.steps = c.plan.steps := rfl
@[simp] theorem addLine_publics (ring : Ring) (count : Usize) (f : Form) (w : Option Wire) (u : Option Public) (slot : Option Usize) (rule : ℕ) : (addLine ring count f w u slot rule c).plan.publics = c.plan.publics := rfl
@[simp] theorem addLine_lines (ring : Ring) (count : Usize) (f : Form) (w : Option Wire) (u : Option Public) (slot : Option Usize) (rule : ℕ) : (addLine ring count f w u slot rule c).plan.lines = snoc c.plan.lines (lineOf ring count f w u slot rule) := rfl
@[simp] theorem addLine_regions (ring : Ring) (count : Usize) (f : Form) (w : Option Wire) (u : Option Public) (slot : Option Usize) (rule : ℕ) : (addLine ring count f w u slot rule c).plan.regions = c.plan.regions := rfl
@[simp] theorem addLine_ties (ring : Ring) (count : Usize) (f : Form) (w : Option Wire) (u : Option Public) (slot : Option Usize) (rule : ℕ) : (addLine ring count f w u slot rule c).plan.ties = c.plan.ties := rfl
@[simp] theorem addLine_numbers (ring : Ring) (count : Usize) (f : Form) (w : Option Wire) (u : Option Public) (slot : Option Usize) (rule : ℕ) : (addLine ring count f w u slot rule c).plan.numbers = c.plan.numbers := rfl
@[simp] theorem addLine_factors (ring : Ring) (count : Usize) (f : Form) (w : Option Wire) (u : Option Public) (slot : Option Usize) (rule : ℕ) : (addLine ring count f w u slot rule c).plan.factors = c.plan.factors := rfl
@[simp] theorem addLine_factors_ready (ring : Ring) (count : Usize) (f : Form) (w : Option Wire) (u : Option Public) (slot : Option Usize) (rule : ℕ) : (addLine ring count f w u slot rule c).plan.factors_ready = c.plan.factors_ready := rfl
@[simp] theorem addLine_own_wires (ring : Ring) (count : Usize) (f : Form) (w : Option Wire) (u : Option Public) (slot : Option Usize) (rule : ℕ) : (addLine ring count f w u slot rule c).plan.own_wires = c.plan.own_wires := rfl
@[simp] theorem addLine_link (ring : Ring) (count : Usize) (f : Form) (w : Option Wire) (u : Option Public) (slot : Option Usize) (rule : ℕ) : (addLine ring count f w u slot rule c).plan.link = c.plan.link := rfl
@[simp] theorem addLine_weighed (ring : Ring) (count : Usize) (f : Form) (w : Option Wire) (u : Option Public) (slot : Option Usize) (rule : ℕ) : (addLine ring count f w u slot rule c).plan.weighed = c.plan.weighed := rfl
@[simp] theorem addLine_folds (ring : Ring) (count : Usize) (f : Form) (w : Option Wire) (u : Option Public) (slot : Option Usize) (rule : ℕ) : (addLine ring count f w u slot rule c).plan.folds = c.plan.folds := rfl
@[simp] theorem addLine_run (ring : Ring) (count : Usize) (f : Form) (w : Option Wire) (u : Option Public) (slot : Option Usize) (rule : ℕ) : (addLine ring count f w u slot rule c).plan.run = c.plan.run := rfl
@[simp] theorem addLine_checks (ring : Ring) (count : Usize) (f : Form) (w : Option Wire) (u : Option Public) (slot : Option Usize) (rule : ℕ) : (addLine ring count f w u slot rule c).plan.checks = c.plan.checks := rfl
@[simp] theorem addLine_rounds (ring : Ring) (count : Usize) (f : Form) (w : Option Wire) (u : Option Public) (slot : Option Usize) (rule : ℕ) : (addLine ring count f w u slot rule c).plan.rounds = c.plan.rounds := rfl
@[simp] theorem addLine_slot (ring : Ring) (count : Usize) (f : Form) (w : Option Wire) (u : Option Public) (slot : Option Usize) (rule : ℕ) : (addLine ring count f w u slot rule c).slot = c.slot := rfl
@[simp] theorem addLine_follows (ring : Ring) (count : Usize) (f : Form) (w : Option Wire) (u : Option Public) (slot : Option Usize) (rule : ℕ) : (addLine ring count f w u slot rule c).follows = c.follows := rfl
@[simp] theorem addLine_packs (ring : Ring) (count : Usize) (f : Form) (w : Option Wire) (u : Option Public) (slot : Option Usize) (rule : ℕ) : (addLine ring count f w u slot rule c).packs = c.packs := rfl
@[simp] theorem addLine_name (ring : Ring) (count : Usize) (f : Form) (w : Option Wire) (u : Option Public) (slot : Option Usize) (rule : ℕ) : (addLine ring count f w u slot rule c).«name» = c.«name» := rfl
@[simp] theorem addLine_wide (ring : Ring) (count : Usize) (f : Form) (w : Option Wire) (u : Option Public) (slot : Option Usize) (rule : ℕ) : (addLine ring count f w u slot rule c).wide = c.wide := rfl
@[simp] theorem addLine_growth (ring : Ring) (count : Usize) (f : Form) (w : Option Wire) (u : Option Public) (slot : Option Usize) (rule : ℕ) : (addLine ring count f w u slot rule c).growth = c.growth := rfl
@[simp] theorem addLine_refused (ring : Ring) (count : Usize) (f : Form) (w : Option Wire) (u : Option Public) (slot : Option Usize) (rule : ℕ) : (addLine ring count f w u slot rule c).refused = c.refused := rfl

@[simp] theorem drawn_fst (u : Use) (family : Family) (ring : Ring) (count : Usize) (sealed : Bool) : (drawn u family ring count sealed c).1 = word c.plan.nodes.val.length := rfl
@[simp] theorem drawn_terms (u : Use) (family : Family) (ring : Ring) (count : Usize) (sealed : Bool) : (drawn u family ring count sealed c).2.plan.terms = c.plan.terms := rfl
@[simp] theorem drawn_parties (u : Use) (family : Family) (ring : Ring) (count : Usize) (sealed : Bool) : (drawn u family ring count sealed c).2.plan.parties = c.plan.parties := rfl
@[simp] theorem drawn_nodes (u : Use) (family : Family) (ring : Ring) (count : Usize) (sealed : Bool) : (drawn u family ring count sealed c).2.plan.nodes = snoc c.plan.nodes (drawnNode c u family ring count sealed) := rfl
@[simp] theorem drawn_steps (u : Use) (family : Family) (ring : Ring) (count : Usize) (sealed : Bool) : (drawn u family ring count sealed c).2.plan.steps = c.plan.steps := rfl
@[simp] theorem drawn_publics (u : Use) (family : Family) (ring : Ring) (count : Usize) (sealed : Bool) : (drawn u family ring count sealed c).2.plan.publics = c.plan.publics := rfl
@[simp] theorem drawn_lines (u : Use) (family : Family) (ring : Ring) (count : Usize) (sealed : Bool) : (drawn u family ring count sealed c).2.plan.lines = c.plan.lines := rfl
@[simp] theorem drawn_regions (u : Use) (family : Family) (ring : Ring) (count : Usize) (sealed : Bool) : (drawn u family ring count sealed c).2.plan.regions = vec (grown c u family ring count) := rfl
@[simp] theorem drawn_ties (u : Use) (family : Family) (ring : Ring) (count : Usize) (sealed : Bool) : (drawn u family ring count sealed c).2.plan.ties = c.plan.ties := rfl
@[simp] theorem drawn_numbers (u : Use) (family : Family) (ring : Ring) (count : Usize) (sealed : Bool) : (drawn u family ring count sealed c).2.plan.numbers = c.plan.numbers := rfl
@[simp] theorem drawn_factors (u : Use) (family : Family) (ring : Ring) (count : Usize) (sealed : Bool) : (drawn u family ring count sealed c).2.plan.factors = c.plan.factors := rfl
@[simp] theorem drawn_factors_ready (u : Use) (family : Family) (ring : Ring) (count : Usize) (sealed : Bool) : (drawn u family ring count sealed c).2.plan.factors_ready = c.plan.factors_ready := rfl
@[simp] theorem drawn_own_wires (u : Use) (family : Family) (ring : Ring) (count : Usize) (sealed : Bool) : (drawn u family ring count sealed c).2.plan.own_wires = c.plan.own_wires := rfl
@[simp] theorem drawn_link (u : Use) (family : Family) (ring : Ring) (count : Usize) (sealed : Bool) : (drawn u family ring count sealed c).2.plan.link = c.plan.link := rfl
@[simp] theorem drawn_weighed (u : Use) (family : Family) (ring : Ring) (count : Usize) (sealed : Bool) : (drawn u family ring count sealed c).2.plan.weighed = c.plan.weighed := rfl
@[simp] theorem drawn_folds (u : Use) (family : Family) (ring : Ring) (count : Usize) (sealed : Bool) : (drawn u family ring count sealed c).2.plan.folds = c.plan.folds := rfl
@[simp] theorem drawn_run (u : Use) (family : Family) (ring : Ring) (count : Usize) (sealed : Bool) : (drawn u family ring count sealed c).2.plan.run = c.plan.run := rfl
@[simp] theorem drawn_checks (u : Use) (family : Family) (ring : Ring) (count : Usize) (sealed : Bool) : (drawn u family ring count sealed c).2.plan.checks = c.plan.checks := rfl
@[simp] theorem drawn_rounds (u : Use) (family : Family) (ring : Ring) (count : Usize) (sealed : Bool) : (drawn u family ring count sealed c).2.plan.rounds = c.plan.rounds := rfl
@[simp] theorem drawn_slot (u : Use) (family : Family) (ring : Ring) (count : Usize) (sealed : Bool) : (drawn u family ring count sealed c).2.slot = c.slot := rfl
@[simp] theorem drawn_follows (u : Use) (family : Family) (ring : Ring) (count : Usize) (sealed : Bool) : (drawn u family ring count sealed c).2.follows = c.follows := rfl
@[simp] theorem drawn_packs (u : Use) (family : Family) (ring : Ring) (count : Usize) (sealed : Bool) : (drawn u family ring count sealed c).2.packs = c.packs := rfl
@[simp] theorem drawn_name (u : Use) (family : Family) (ring : Ring) (count : Usize) (sealed : Bool) : (drawn u family ring count sealed c).2.«name» = c.«name» := rfl
@[simp] theorem drawn_wide (u : Use) (family : Family) (ring : Ring) (count : Usize) (sealed : Bool) : (drawn u family ring count sealed c).2.wide = c.wide := rfl
@[simp] theorem drawn_growth (u : Use) (family : Family) (ring : Ring) (count : Usize) (sealed : Bool) : (drawn u family ring count sealed c).2.growth = c.growth := rfl
@[simp] theorem drawn_refused (u : Use) (family : Family) (ring : Ring) (count : Usize) (sealed : Bool) : (drawn u family ring count sealed c).2.refused = false ↔
    c.refused = false ∧ (Admits c family ∧ (family = .All ∨ ¬ Binary ring ∧ unitOf ring ≠ .Large)) ∧ 0 < count.val := by
  unfold drawn drawnAs; rw [addNode_refused, need_refused, and_assoc]

@[simp] theorem drawnAs_fst (u : Use) (family : Family) (ring : Ring) (count : Usize) (unit : program.Unit) (slot : Usize) (sealed : Bool) : (drawnAs u family ring count unit slot sealed c).1 = word c.plan.nodes.val.length := rfl
@[simp] theorem drawnAs_terms (u : Use) (family : Family) (ring : Ring) (count : Usize) (unit : program.Unit) (slot : Usize) (sealed : Bool) : (drawnAs u family ring count unit slot sealed c).2.plan.terms = c.plan.terms := rfl
@[simp] theorem drawnAs_parties (u : Use) (family : Family) (ring : Ring) (count : Usize) (unit : program.Unit) (slot : Usize) (sealed : Bool) : (drawnAs u family ring count unit slot sealed c).2.plan.parties = c.plan.parties := rfl
@[simp] theorem drawnAs_steps (u : Use) (family : Family) (ring : Ring) (count : Usize) (unit : program.Unit) (slot : Usize) (sealed : Bool) : (drawnAs u family ring count unit slot sealed c).2.plan.steps = c.plan.steps := rfl
@[simp] theorem drawnAs_publics (u : Use) (family : Family) (ring : Ring) (count : Usize) (unit : program.Unit) (slot : Usize) (sealed : Bool) : (drawnAs u family ring count unit slot sealed c).2.plan.publics = c.plan.publics := rfl
@[simp] theorem drawnAs_lines (u : Use) (family : Family) (ring : Ring) (count : Usize) (unit : program.Unit) (slot : Usize) (sealed : Bool) : (drawnAs u family ring count unit slot sealed c).2.plan.lines = c.plan.lines := rfl
@[simp] theorem drawnAs_ties (u : Use) (family : Family) (ring : Ring) (count : Usize) (unit : program.Unit) (slot : Usize) (sealed : Bool) : (drawnAs u family ring count unit slot sealed c).2.plan.ties = c.plan.ties := rfl
@[simp] theorem drawnAs_numbers (u : Use) (family : Family) (ring : Ring) (count : Usize) (unit : program.Unit) (slot : Usize) (sealed : Bool) : (drawnAs u family ring count unit slot sealed c).2.plan.numbers = c.plan.numbers := rfl
@[simp] theorem drawnAs_factors (u : Use) (family : Family) (ring : Ring) (count : Usize) (unit : program.Unit) (slot : Usize) (sealed : Bool) : (drawnAs u family ring count unit slot sealed c).2.plan.factors = c.plan.factors := rfl
@[simp] theorem drawnAs_factors_ready (u : Use) (family : Family) (ring : Ring) (count : Usize) (unit : program.Unit) (slot : Usize) (sealed : Bool) : (drawnAs u family ring count unit slot sealed c).2.plan.factors_ready = c.plan.factors_ready := rfl
@[simp] theorem drawnAs_own_wires (u : Use) (family : Family) (ring : Ring) (count : Usize) (unit : program.Unit) (slot : Usize) (sealed : Bool) : (drawnAs u family ring count unit slot sealed c).2.plan.own_wires = c.plan.own_wires := rfl
@[simp] theorem drawnAs_link (u : Use) (family : Family) (ring : Ring) (count : Usize) (unit : program.Unit) (slot : Usize) (sealed : Bool) : (drawnAs u family ring count unit slot sealed c).2.plan.link = c.plan.link := rfl
@[simp] theorem drawnAs_weighed (u : Use) (family : Family) (ring : Ring) (count : Usize) (unit : program.Unit) (slot : Usize) (sealed : Bool) : (drawnAs u family ring count unit slot sealed c).2.plan.weighed = c.plan.weighed := rfl
@[simp] theorem drawnAs_folds (u : Use) (family : Family) (ring : Ring) (count : Usize) (unit : program.Unit) (slot : Usize) (sealed : Bool) : (drawnAs u family ring count unit slot sealed c).2.plan.folds = c.plan.folds := rfl
@[simp] theorem drawnAs_run (u : Use) (family : Family) (ring : Ring) (count : Usize) (unit : program.Unit) (slot : Usize) (sealed : Bool) : (drawnAs u family ring count unit slot sealed c).2.plan.run = c.plan.run := rfl
@[simp] theorem drawnAs_checks (u : Use) (family : Family) (ring : Ring) (count : Usize) (unit : program.Unit) (slot : Usize) (sealed : Bool) : (drawnAs u family ring count unit slot sealed c).2.plan.checks = c.plan.checks := rfl
@[simp] theorem drawnAs_rounds (u : Use) (family : Family) (ring : Ring) (count : Usize) (unit : program.Unit) (slot : Usize) (sealed : Bool) : (drawnAs u family ring count unit slot sealed c).2.plan.rounds = c.plan.rounds := rfl
@[simp] theorem drawnAs_nodes (u : Use) (family : Family) (ring : Ring) (count : Usize) (unit : program.Unit) (slot : Usize) (sealed : Bool) : (drawnAs u family ring count unit slot sealed c).2.plan.nodes = snoc c.plan.nodes (drawnNodeAs c u family ring count unit slot sealed) := rfl
@[simp] theorem drawnAs_regions (u : Use) (family : Family) (ring : Ring) (count : Usize) (unit : program.Unit) (slot : Usize) (sealed : Bool) : (drawnAs u family ring count unit slot sealed c).2.plan.regions = vec (grownAs c u family unit slot (room ring count.val)) := rfl
@[simp] theorem drawnAs_slot (u : Use) (family : Family) (ring : Ring) (count : Usize) (unit : program.Unit) (slot : Usize) (sealed : Bool) : (drawnAs u family ring count unit slot sealed c).2.slot = c.slot := rfl
@[simp] theorem drawnAs_follows (u : Use) (family : Family) (ring : Ring) (count : Usize) (unit : program.Unit) (slot : Usize) (sealed : Bool) : (drawnAs u family ring count unit slot sealed c).2.follows = c.follows := rfl
@[simp] theorem drawnAs_packs (u : Use) (family : Family) (ring : Ring) (count : Usize) (unit : program.Unit) (slot : Usize) (sealed : Bool) : (drawnAs u family ring count unit slot sealed c).2.packs = c.packs := rfl
@[simp] theorem drawnAs_name (u : Use) (family : Family) (ring : Ring) (count : Usize) (unit : program.Unit) (slot : Usize) (sealed : Bool) : (drawnAs u family ring count unit slot sealed c).2.«name» = c.«name» := rfl
@[simp] theorem drawnAs_growth (u : Use) (family : Family) (ring : Ring) (count : Usize) (unit : program.Unit) (slot : Usize) (sealed : Bool) : (drawnAs u family ring count unit slot sealed c).2.growth = c.growth := rfl
@[simp] theorem drawnAs_wide (u : Use) (family : Family) (ring : Ring) (count : Usize) (unit : program.Unit) (slot : Usize) (sealed : Bool) : (drawnAs u family ring count unit slot sealed c).2.wide = c.wide := rfl
@[simp] theorem drawnAs_refused (u : Use) (family : Family) (ring : Ring) (count : Usize) (unit : program.Unit) (slot : Usize) (sealed : Bool) : (drawnAs u family ring count unit slot sealed c).2.refused = false ↔
    c.refused = false ∧ (Admits c family ∧ (family = .All ∨ ¬ Binary ring ∧ unit ≠ .Large)) ∧ 0 < count.val := by
  unfold drawnAs; rw [addNode_refused, need_refused, and_assoc]
theorem drawn_as (u : Use) (family : Family) (ring : Ring) (count : Usize) (sealed : Bool) :
    drawn u family ring count sealed c = drawnAs u family ring count (unitOf ring) (slotOf c ring) sealed c := rfl

@[simp] theorem apartAs_fst (u : Use) (ring : Ring) (count slot : Usize) (copy : Option Usize) (unit : program.Unit) (sealed : Bool) : (apartAs u ring count slot copy unit sealed c).1 = word c.plan.nodes.val.length := rfl
@[simp] theorem apartAs_terms (u : Use) (ring : Ring) (count slot : Usize) (copy : Option Usize) (unit : program.Unit) (sealed : Bool) : (apartAs u ring count slot copy unit sealed c).2.plan.terms = c.plan.terms := rfl
@[simp] theorem apartAs_parties (u : Use) (ring : Ring) (count slot : Usize) (copy : Option Usize) (unit : program.Unit) (sealed : Bool) : (apartAs u ring count slot copy unit sealed c).2.plan.parties = c.plan.parties := rfl
@[simp] theorem apartAs_steps (u : Use) (ring : Ring) (count slot : Usize) (copy : Option Usize) (unit : program.Unit) (sealed : Bool) : (apartAs u ring count slot copy unit sealed c).2.plan.steps = c.plan.steps := rfl
@[simp] theorem apartAs_publics (u : Use) (ring : Ring) (count slot : Usize) (copy : Option Usize) (unit : program.Unit) (sealed : Bool) : (apartAs u ring count slot copy unit sealed c).2.plan.publics = c.plan.publics := rfl
@[simp] theorem apartAs_lines (u : Use) (ring : Ring) (count slot : Usize) (copy : Option Usize) (unit : program.Unit) (sealed : Bool) : (apartAs u ring count slot copy unit sealed c).2.plan.lines = c.plan.lines := rfl
@[simp] theorem apartAs_ties (u : Use) (ring : Ring) (count slot : Usize) (copy : Option Usize) (unit : program.Unit) (sealed : Bool) : (apartAs u ring count slot copy unit sealed c).2.plan.ties = c.plan.ties := rfl
@[simp] theorem apartAs_numbers (u : Use) (ring : Ring) (count slot : Usize) (copy : Option Usize) (unit : program.Unit) (sealed : Bool) : (apartAs u ring count slot copy unit sealed c).2.plan.numbers = c.plan.numbers := rfl
@[simp] theorem apartAs_factors (u : Use) (ring : Ring) (count slot : Usize) (copy : Option Usize) (unit : program.Unit) (sealed : Bool) : (apartAs u ring count slot copy unit sealed c).2.plan.factors = c.plan.factors := rfl
@[simp] theorem apartAs_factors_ready (u : Use) (ring : Ring) (count slot : Usize) (copy : Option Usize) (unit : program.Unit) (sealed : Bool) : (apartAs u ring count slot copy unit sealed c).2.plan.factors_ready = c.plan.factors_ready := rfl
@[simp] theorem apartAs_own_wires (u : Use) (ring : Ring) (count slot : Usize) (copy : Option Usize) (unit : program.Unit) (sealed : Bool) : (apartAs u ring count slot copy unit sealed c).2.plan.own_wires = c.plan.own_wires := rfl
@[simp] theorem apartAs_link (u : Use) (ring : Ring) (count slot : Usize) (copy : Option Usize) (unit : program.Unit) (sealed : Bool) : (apartAs u ring count slot copy unit sealed c).2.plan.link = c.plan.link := rfl
@[simp] theorem apartAs_weighed (u : Use) (ring : Ring) (count slot : Usize) (copy : Option Usize) (unit : program.Unit) (sealed : Bool) : (apartAs u ring count slot copy unit sealed c).2.plan.weighed = c.plan.weighed := rfl
@[simp] theorem apartAs_folds (u : Use) (ring : Ring) (count slot : Usize) (copy : Option Usize) (unit : program.Unit) (sealed : Bool) : (apartAs u ring count slot copy unit sealed c).2.plan.folds = c.plan.folds := rfl
@[simp] theorem apartAs_run (u : Use) (ring : Ring) (count slot : Usize) (copy : Option Usize) (unit : program.Unit) (sealed : Bool) : (apartAs u ring count slot copy unit sealed c).2.plan.run = c.plan.run := rfl
@[simp] theorem apartAs_checks (u : Use) (ring : Ring) (count slot : Usize) (copy : Option Usize) (unit : program.Unit) (sealed : Bool) : (apartAs u ring count slot copy unit sealed c).2.plan.checks = c.plan.checks := rfl
@[simp] theorem apartAs_rounds (u : Use) (ring : Ring) (count slot : Usize) (copy : Option Usize) (unit : program.Unit) (sealed : Bool) : (apartAs u ring count slot copy unit sealed c).2.plan.rounds = c.plan.rounds := rfl
@[simp] theorem apartAs_nodes (u : Use) (ring : Ring) (count slot : Usize) (copy : Option Usize) (unit : program.Unit) (sealed : Bool) : (apartAs u ring count slot copy unit sealed c).2.plan.nodes = snoc c.plan.nodes (apartNodeAs c ring count slot sealed) := rfl
@[simp] theorem apartAs_regions (u : Use) (ring : Ring) (count slot : Usize) (copy : Option Usize) (unit : program.Unit) (sealed : Bool) : (apartAs u ring count slot copy unit sealed c).2.plan.regions = snoc c.plan.regions (apartRegionAs u ring count slot copy unit) := rfl
@[simp] theorem apartAs_slot (u : Use) (ring : Ring) (count slot : Usize) (copy : Option Usize) (unit : program.Unit) (sealed : Bool) : (apartAs u ring count slot copy unit sealed c).2.slot = c.slot := rfl
@[simp] theorem apartAs_follows (u : Use) (ring : Ring) (count slot : Usize) (copy : Option Usize) (unit : program.Unit) (sealed : Bool) : (apartAs u ring count slot copy unit sealed c).2.follows = c.follows := rfl
@[simp] theorem apartAs_packs (u : Use) (ring : Ring) (count slot : Usize) (copy : Option Usize) (unit : program.Unit) (sealed : Bool) : (apartAs u ring count slot copy unit sealed c).2.packs = c.packs := rfl
@[simp] theorem apartAs_name (u : Use) (ring : Ring) (count slot : Usize) (copy : Option Usize) (unit : program.Unit) (sealed : Bool) : (apartAs u ring count slot copy unit sealed c).2.«name» = c.«name» := rfl
@[simp] theorem apartAs_growth (u : Use) (ring : Ring) (count slot : Usize) (copy : Option Usize) (unit : program.Unit) (sealed : Bool) : (apartAs u ring count slot copy unit sealed c).2.growth = c.growth := rfl
@[simp] theorem apartAs_wide (u : Use) (ring : Ring) (count slot : Usize) (copy : Option Usize) (unit : program.Unit) (sealed : Bool) : (apartAs u ring count slot copy unit sealed c).2.wide = c.wide := rfl
@[simp] theorem apartAs_refused (u : Use) (ring : Ring) (count slot : Usize) (copy : Option Usize) (unit : program.Unit) (sealed : Bool) : (apartAs u ring count slot copy unit sealed c).2.refused = false ↔ c.refused = false ∧ 0 < count.val := by
  unfold apartAs; rw [addNode_refused]
/-- The second forms of a drawn wire. -/
theorem second_eq {w : Wire} {r a : Usize} (e : (wire c w).op = .Drawn r a) (ring : Ring) (sealed : Bool) : second w ring sealed c =
    addNode ⟨ring, (wire c w).count, 0#usize, 0#u32, false, slotOf c ring, sealed, .Second r a⟩ c := by simp only [second, e]

@[simp] theorem apart_fst (u : Use) (ring : Ring) (count slot : Usize) (copy : Option Usize) : (apart u ring count slot copy c).1 = word c.plan.nodes.val.length := rfl
@[simp] theorem apart_terms (u : Use) (ring : Ring) (count slot : Usize) (copy : Option Usize) : (apart u ring count slot copy c).2.plan.terms = c.plan.terms := rfl
@[simp] theorem apart_parties (u : Use) (ring : Ring) (count slot : Usize) (copy : Option Usize) : (apart u ring count slot copy c).2.plan.parties = c.plan.parties := rfl
@[simp] theorem apart_nodes (u : Use) (ring : Ring) (count slot : Usize) (copy : Option Usize) : (apart u ring count slot copy c).2.plan.nodes = snoc c.plan.nodes (apartNode c ring count slot) := rfl
@[simp] theorem apart_steps (u : Use) (ring : Ring) (count slot : Usize) (copy : Option Usize) : (apart u ring count slot copy c).2.plan.steps = c.plan.steps := rfl
@[simp] theorem apart_publics (u : Use) (ring : Ring) (count slot : Usize) (copy : Option Usize) : (apart u ring count slot copy c).2.plan.publics = c.plan.publics := rfl
@[simp] theorem apart_lines (u : Use) (ring : Ring) (count slot : Usize) (copy : Option Usize) : (apart u ring count slot copy c).2.plan.lines = c.plan.lines := rfl
@[simp] theorem apart_regions (u : Use) (ring : Ring) (count slot : Usize) (copy : Option Usize) : (apart u ring count slot copy c).2.plan.regions = snoc c.plan.regions (apartRegion u ring count slot copy) := rfl
@[simp] theorem apart_ties (u : Use) (ring : Ring) (count slot : Usize) (copy : Option Usize) : (apart u ring count slot copy c).2.plan.ties = c.plan.ties := rfl
@[simp] theorem apart_numbers (u : Use) (ring : Ring) (count slot : Usize) (copy : Option Usize) : (apart u ring count slot copy c).2.plan.numbers = c.plan.numbers := rfl
@[simp] theorem apart_factors (u : Use) (ring : Ring) (count slot : Usize) (copy : Option Usize) : (apart u ring count slot copy c).2.plan.factors = c.plan.factors := rfl
@[simp] theorem apart_factors_ready (u : Use) (ring : Ring) (count slot : Usize) (copy : Option Usize) : (apart u ring count slot copy c).2.plan.factors_ready = c.plan.factors_ready := rfl
@[simp] theorem apart_own_wires (u : Use) (ring : Ring) (count slot : Usize) (copy : Option Usize) : (apart u ring count slot copy c).2.plan.own_wires = c.plan.own_wires := rfl
@[simp] theorem apart_link (u : Use) (ring : Ring) (count slot : Usize) (copy : Option Usize) : (apart u ring count slot copy c).2.plan.link = c.plan.link := rfl
@[simp] theorem apart_weighed (u : Use) (ring : Ring) (count slot : Usize) (copy : Option Usize) : (apart u ring count slot copy c).2.plan.weighed = c.plan.weighed := rfl
@[simp] theorem apart_folds (u : Use) (ring : Ring) (count slot : Usize) (copy : Option Usize) : (apart u ring count slot copy c).2.plan.folds = c.plan.folds := rfl
@[simp] theorem apart_run (u : Use) (ring : Ring) (count slot : Usize) (copy : Option Usize) : (apart u ring count slot copy c).2.plan.run = c.plan.run := rfl
@[simp] theorem apart_checks (u : Use) (ring : Ring) (count slot : Usize) (copy : Option Usize) : (apart u ring count slot copy c).2.plan.checks = c.plan.checks := rfl
@[simp] theorem apart_rounds (u : Use) (ring : Ring) (count slot : Usize) (copy : Option Usize) : (apart u ring count slot copy c).2.plan.rounds = c.plan.rounds := rfl
@[simp] theorem apart_slot (u : Use) (ring : Ring) (count slot : Usize) (copy : Option Usize) : (apart u ring count slot copy c).2.slot = c.slot := rfl
@[simp] theorem apart_follows (u : Use) (ring : Ring) (count slot : Usize) (copy : Option Usize) : (apart u ring count slot copy c).2.follows = c.follows := rfl
@[simp] theorem apart_packs (u : Use) (ring : Ring) (count slot : Usize) (copy : Option Usize) : (apart u ring count slot copy c).2.packs = c.packs := rfl
@[simp] theorem apart_name (u : Use) (ring : Ring) (count slot : Usize) (copy : Option Usize) : (apart u ring count slot copy c).2.«name» = c.«name» := rfl
@[simp] theorem apart_wide (u : Use) (ring : Ring) (count slot : Usize) (copy : Option Usize) : (apart u ring count slot copy c).2.wide = c.wide := rfl
@[simp] theorem apart_growth (u : Use) (ring : Ring) (count slot : Usize) (copy : Option Usize) : (apart u ring count slot copy c).2.growth = c.growth := rfl
@[simp] theorem apart_refused (u : Use) (ring : Ring) (count slot : Usize) (copy : Option Usize) : (apart u ring count slot copy c).2.refused = false ↔ c.refused = false ∧ 0 < count.val := by
  unfold apart apartAs; rw [addNode_refused]

theorem told_eq (s : Step) : told s c = (let u := addShown s.ring s.count s.round false c
    let p := addStep { s with «public» := some u.1 } u.2; ((p.1, u.1), p.2)) := rfl
@[simp] theorem told_fst (s : Step) : (told s c).1 = (word c.plan.steps.val.length, word c.plan.publics.val.length) := rfl
@[simp] theorem told_terms (s : Step) : (told s c).2.plan.terms = c.plan.terms := rfl
@[simp] theorem told_parties (s : Step) : (told s c).2.plan.parties = c.plan.parties := rfl
@[simp] theorem told_nodes (s : Step) : (told s c).2.plan.nodes = c.plan.nodes := rfl
@[simp] theorem told_steps (s : Step) : (told s c).2.plan.steps = snoc c.plan.steps { s with «public» := some (word c.plan.publics.val.length) } := rfl
@[simp] theorem told_publics (s : Step) : (told s c).2.plan.publics = snoc c.plan.publics ⟨s.ring, s.count, s.round, false⟩ := rfl
@[simp] theorem told_lines (s : Step) : (told s c).2.plan.lines = c.plan.lines := rfl
@[simp] theorem told_regions (s : Step) : (told s c).2.plan.regions = c.plan.regions := rfl
@[simp] theorem told_ties (s : Step) : (told s c).2.plan.ties = c.plan.ties := rfl
@[simp] theorem told_numbers (s : Step) : (told s c).2.plan.numbers = c.plan.numbers := rfl
@[simp] theorem told_factors (s : Step) : (told s c).2.plan.factors = c.plan.factors := rfl
@[simp] theorem told_factors_ready (s : Step) : (told s c).2.plan.factors_ready = c.plan.factors_ready := rfl
@[simp] theorem told_own_wires (s : Step) : (told s c).2.plan.own_wires = c.plan.own_wires := rfl
@[simp] theorem told_link (s : Step) : (told s c).2.plan.link = c.plan.link := rfl
@[simp] theorem told_weighed (s : Step) : (told s c).2.plan.weighed = c.plan.weighed := rfl
@[simp] theorem told_folds (s : Step) : (told s c).2.plan.folds = c.plan.folds := rfl
@[simp] theorem told_run (s : Step) : (told s c).2.plan.run = c.plan.run := rfl
@[simp] theorem told_checks (s : Step) : (told s c).2.plan.checks = c.plan.checks := rfl
@[simp] theorem told_rounds (s : Step) : (told s c).2.plan.rounds = c.plan.rounds := rfl
@[simp] theorem told_slot (s : Step) : (told s c).2.slot = c.slot := rfl
@[simp] theorem told_follows (s : Step) : (told s c).2.follows = c.follows := rfl
@[simp] theorem told_packs (s : Step) : (told s c).2.packs = c.packs := rfl
@[simp] theorem told_name (s : Step) : (told s c).2.«name» = c.«name» := rfl
@[simp] theorem told_wide (s : Step) : (told s c).2.wide = c.wide := rfl
@[simp] theorem told_growth (s : Step) : (told s c).2.growth = c.growth := rfl
@[simp] theorem told_refused (s : Step) : (told s c).2.refused = false ↔ c.refused = false ∧
    0 < s.round.val ∧ 0 < s.count.val ∧ s.senders.val ≠ 0 ∧ Within s.senders c.plan.parties.preparers := need_refused ..

theorem masked_eq (s : Step) (family : Family) (known : U32) : masked s family known c = (
    let a := drawn .Mask family s.ring s.count false c
    let u := addShown s.ring s.count s.round false a.2
    let o := addNode ⟨s.ring, s.count, s.round, known, false, slotOf c s.ring, false, .Shown⟩ u.2
    let p := addStep { s with mask := some a.1, «public» := some u.1, out := some o.1 } o.2
    (o.1, p.2)) := rfl
/-- The wire that a masked place gives. -/
def outOf (s : Step) (family : Family) : Wire := word (snoc c.plan.nodes (drawnNode c .Mask family s.ring s.count false)).val.length
theorem outOf_val (s : Step) (family : Family) (h : c.plan.nodes.val.length + 1 < 2 ^ 32) :
    (outOf c s family).val = c.plan.nodes.val.length + 1 := by
  rw [outOf, snoc_val _ h, List.length_append, List.length_singleton, word_val h]
@[simp] theorem masked_fst (s : Step) (family : Family) (known : U32) : (masked s family known c).1 = outOf c s family := rfl
@[simp] theorem masked_terms (s : Step) (family : Family) (known : U32) : (masked s family known c).2.plan.terms = c.plan.terms := rfl
@[simp] theorem masked_parties (s : Step) (family : Family) (known : U32) : (masked s family known c).2.plan.parties = c.plan.parties := rfl
@[simp] theorem masked_nodes (s : Step) (family : Family) (known : U32) : (masked s family known c).2.plan.nodes = snoc (snoc c.plan.nodes (drawnNode c .Mask family s.ring s.count false))
    ⟨s.ring, s.count, s.round, known, false, slotOf c s.ring, false, .Shown⟩ := rfl
@[simp] theorem masked_steps (s : Step) (family : Family) (known : U32) : (masked s family known c).2.plan.steps = snoc c.plan.steps
    { s with mask := some (word c.plan.nodes.val.length), «public» := some (word c.plan.publics.val.length), out := some (outOf c s family) } := rfl
@[simp] theorem masked_publics (s : Step) (family : Family) (known : U32) : (masked s family known c).2.plan.publics = snoc c.plan.publics ⟨s.ring, s.count, s.round, false⟩ := rfl
@[simp] theorem masked_lines (s : Step) (family : Family) (known : U32) : (masked s family known c).2.plan.lines = c.plan.lines := rfl
@[simp] theorem masked_regions (s : Step) (family : Family) (known : U32) : (masked s family known c).2.plan.regions = vec (grown c .Mask family s.ring s.count) := rfl
@[simp] theorem masked_ties (s : Step) (family : Family) (known : U32) : (masked s family known c).2.plan.ties = c.plan.ties := rfl
@[simp] theorem masked_numbers (s : Step) (family : Family) (known : U32) : (masked s family known c).2.plan.numbers = c.plan.numbers := rfl
@[simp] theorem masked_factors (s : Step) (family : Family) (known : U32) : (masked s family known c).2.plan.factors = c.plan.factors := rfl
@[simp] theorem masked_factors_ready (s : Step) (family : Family) (known : U32) : (masked s family known c).2.plan.factors_ready = c.plan.factors_ready := rfl
@[simp] theorem masked_own_wires (s : Step) (family : Family) (known : U32) : (masked s family known c).2.plan.own_wires = c.plan.own_wires := rfl
@[simp] theorem masked_link (s : Step) (family : Family) (known : U32) : (masked s family known c).2.plan.link = c.plan.link := rfl
@[simp] theorem masked_weighed (s : Step) (family : Family) (known : U32) : (masked s family known c).2.plan.weighed = c.plan.weighed := rfl
@[simp] theorem masked_folds (s : Step) (family : Family) (known : U32) : (masked s family known c).2.plan.folds = c.plan.folds := rfl
@[simp] theorem masked_run (s : Step) (family : Family) (known : U32) : (masked s family known c).2.plan.run = c.plan.run := rfl
@[simp] theorem masked_checks (s : Step) (family : Family) (known : U32) : (masked s family known c).2.plan.checks = c.plan.checks := rfl
@[simp] theorem masked_rounds (s : Step) (family : Family) (known : U32) : (masked s family known c).2.plan.rounds = c.plan.rounds := rfl
@[simp] theorem masked_slot (s : Step) (family : Family) (known : U32) : (masked s family known c).2.slot = c.slot := rfl
@[simp] theorem masked_follows (s : Step) (family : Family) (known : U32) : (masked s family known c).2.follows = c.follows := rfl
@[simp] theorem masked_packs (s : Step) (family : Family) (known : U32) : (masked s family known c).2.packs = c.packs := rfl
@[simp] theorem masked_name (s : Step) (family : Family) (known : U32) : (masked s family known c).2.«name» = c.«name» := rfl
@[simp] theorem masked_wide (s : Step) (family : Family) (known : U32) : (masked s family known c).2.wide = c.wide := rfl
@[simp] theorem masked_growth (s : Step) (family : Family) (known : U32) : (masked s family known c).2.growth = c.growth := rfl
@[simp] theorem masked_refused (s : Step) (family : Family) (known : U32) : (masked s family known c).2.refused = false ↔ c.refused = false ∧
    (Admits c family ∧ (family = .All ∨ ¬ Binary s.ring ∧ unitOf s.ring ≠ .Large)) ∧ 0 < s.round.val ∧ 0 < s.count.val ∧ s.senders.val ≠ 0 ∧ Within s.senders c.plan.parties.preparers := by
  rw [masked_eq]
  simp only [addStep_refused, addNode_refused, addShown_refused, drawn_refused, addNode_parties, addShown_parties, drawn_parties]
  tauto

/-! ## The region that a drawn wire reads -/
theorem spotAs_le (u : Use) (family : Family) (unit : program.Unit) (slot : Usize) : spotAs c u family unit slot ≤ c.plan.regions.val.length := by
  unfold spotAs
  cases e : ((List.range c.plan.regions.val.length).filter fun i =>
    { c.plan.regions.val[i]! with len := 0#usize, start := 0#usize } = opensAs u family unit slot).getLast? with
  | none => simp
  | some i => have := List.mem_range.1 (List.mem_filter.1 (List.mem_of_getLast? e)).1; simp; omega
theorem spotAs_spec (u : Use) (family : Family) (unit : program.Unit) (slot : Usize) (h : spotAs c u family unit slot < c.plan.regions.val.length) :
    { region c.plan (spotAs c u family unit slot) with len := 0#usize, start := 0#usize } = opensAs u family unit slot := by
  unfold spotAs at h ⊢
  cases e : ((List.range c.plan.regions.val.length).filter fun i =>
    { c.plan.regions.val[i]! with len := 0#usize, start := 0#usize } = opensAs u family unit slot).getLast? with
  | none => rw [e] at h; simp at h
  | some i => simpa [region] using (List.mem_filter.1 (List.mem_of_getLast? e)).2
theorem beforeAs_old (u : Use) (family : Family) (unit : program.Unit) (slot : Usize) (h : spotAs c u family unit slot < c.plan.regions.val.length) :
    beforeAs c u family unit slot = region c.plan (spotAs c u family unit slot) := by simp [beforeAs, region, h]
theorem beforeAs_new (u : Use) (family : Family) (unit : program.Unit) (slot : Usize) (h : ¬ spotAs c u family unit slot < c.plan.regions.val.length) :
    beforeAs c u family unit slot = opensAs u family unit slot := by simp [beforeAs, List.getD, List.getElem?_eq_none (Nat.le_of_not_lt h)]
/-- The region that is read agrees with the one that would be opened, up to its length and start. -/
theorem beforeAs_spec (u : Use) (family : Family) (unit : program.Unit) (slot : Usize) :
    { beforeAs c u family unit slot with len := 0#usize, start := 0#usize } = opensAs u family unit slot := by
  by_cases h : spotAs c u family unit slot < c.plan.regions.val.length
  · rw [beforeAs_old c _ _ _ _ h, spotAs_spec c _ _ _ _ h]
  · rw [beforeAs_new c _ _ _ _ h]; rfl
theorem beforeAs_fields (u : Use) (family : Family) (unit : program.Unit) (slot : Usize) : let G := beforeAs c u family unit slot
    G.stream = u ∧ G.family = family ∧ G.unit = unit ∧ G.slot = slot ∧ G.also = 0#u32 ∧ G.«name» = (0#usize, 0#usize) ∧
      G.copy = none ∧ G.apart = false := by
  have := beforeAs_spec c u family unit slot
  simp only [opensAs, Region.mk.injEq] at this
  tauto
theorem grownAs_length (u : Use) (family : Family) (unit : program.Unit) (slot : Usize) (k : ℕ) :
    (grownAs c u family unit slot k).length = max c.plan.regions.val.length (spotAs c u family unit slot + 1) := by
  have := spotAs_le c u family unit slot
  unfold grownAs; split <;> simp <;> omega
theorem grownAs_spot (u : Use) (family : Family) (unit : program.Unit) (slot : Usize) (k : ℕ) : (grownAs c u family unit slot k)[spotAs c u family unit slot]! =
    { beforeAs c u family unit slot with len := word ((beforeAs c u family unit slot).len.val + k) } := by
  have := grownAs_length c u family unit slot k
  rw [getElem!_pos _ _ (by omega)]
  simp [grownAs]
theorem grownAs_other (u : Use) (family : Family) (unit : program.Unit) (slot : Usize) (k : ℕ) {r : ℕ} (hr : r < c.plan.regions.val.length)
    (h : r ≠ spotAs c u family unit slot) : (grownAs c u family unit slot k)[r]! = region c.plan r := by
  simp [grownAs, region, List.getElem?_set_ne h.symm, List.getElem?_append_left hr]

theorem spot_le (u : Use) (family : Family) (ring : Ring) : spot c u family ring ≤ c.plan.regions.val.length := spotAs_le ..
theorem spot_spec (u : Use) (family : Family) (ring : Ring) (h : spot c u family ring < c.plan.regions.val.length) :
    { region c.plan (spot c u family ring) with len := 0#usize, start := 0#usize } = opens c u family ring := spotAs_spec _ _ _ _ _ h
theorem before_old (u : Use) (family : Family) (ring : Ring) (h : spot c u family ring < c.plan.regions.val.length) :
    before c u family ring = region c.plan (spot c u family ring) := beforeAs_old _ _ _ _ _ h
theorem before_new (u : Use) (family : Family) (ring : Ring) (h : ¬ spot c u family ring < c.plan.regions.val.length) :
    before c u family ring = opens c u family ring := beforeAs_new _ _ _ _ _ h
theorem before_spec (u : Use) (family : Family) (ring : Ring) :
    { before c u family ring with len := 0#usize, start := 0#usize } = opens c u family ring := beforeAs_spec ..
theorem before_fields (u : Use) (family : Family) (ring : Ring) : let G := before c u family ring
    G.stream = u ∧ G.family = family ∧ G.unit = unitOf ring ∧ G.slot = slotOf c ring ∧ G.also = 0#u32 ∧ G.«name» = (0#usize, 0#usize) ∧
      G.copy = none ∧ G.apart = false := beforeAs_fields ..
theorem grown_length (u : Use) (family : Family) (ring : Ring) (count : Usize) :
    (grown c u family ring count).length = max c.plan.regions.val.length (spot c u family ring + 1) := grownAs_length ..
theorem grown_spot (u : Use) (family : Family) (ring : Ring) (count : Usize) : (grown c u family ring count)[spot c u family ring]! =
    { before c u family ring with len := word ((before c u family ring).len.val + room ring count.val) } := grownAs_spot ..
theorem grown_other (u : Use) (family : Family) (ring : Ring) (count : Usize) {r : ℕ} (hr : r < c.plan.regions.val.length)
    (h : r ≠ spot c u family ring) : (grown c u family ring count)[r]! = region c.plan r := grownAs_other _ _ _ _ _ _ hr h

end Refine.SeedEngine.Batch.Build
