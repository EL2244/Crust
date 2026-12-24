import Refine.SeedEngine.Statement.Runs
import Refine.SeedEngine.Statement.Growth
import Refine.SeedEngine.Statement.Draw
import Refine.SeedEngine.Proof.Program.Sound
/-! # What each program under construction keeps, refused or not -/
noncomputable section
namespace Refine.SeedEngine.Batch.Full
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open seed_engine.program hiding Ring Unit
open Build (word ruled vec snoc Makes most need wire addNode addShown bare addStep addLine told head word_val vec_val snoc_val le_most most_le
  most_append length_le_sum upto knows Admits)

/-- Whether the programs at hand are firm. Where nothing is said, they are not. -/
class Mode where
  firm : Bool
instance (priority := low) plainMode : Mode := ⟨false⟩
/-- The rings of forms, and those of wires. -/
def FormRing [M : Mode] (r : Ring) : Prop := Served r ∨ M.firm = true ∧ ∃ n, r = .Z n ∧ 1 ≤ n.val ∧ n.val ≤ 41
def WireRing [M : Mode] (r : Ring) : Prop := FormRing r ∨ M.firm = true ∧ ∃ n, r = .L n ∧ 1 ≤ n.val ∧ n.val ≤ 41
instance [Mode] {r} : Coe (Served r) (FormRing r) := ⟨.inl⟩
instance [Mode] {r} : Coe (FormRing r) (WireRing r) := ⟨.inl⟩
theorem Served.form [Mode] {r} (h : Served r) : FormRing r := .inl h
theorem Served.wire [Mode] {r} (h : Served r) : WireRing r := .inl (.inl h)
theorem FormRing.wire [Mode] {r} (h : FormRing r) : WireRing r := .inl h
theorem FormRing.served {r} (h : FormRing r) : Served r := h.resolve_right (nomatch ·.1)
theorem WireRing.served {r} (h : WireRing r) : Served r := (h.resolve_right (nomatch ·.1)).served
/-- A position takes four ranges of blocks. The size of a firm program counts them, and that of a plain one counts positions. -/
def scale [M : Mode] : ℕ := if M.firm then 4 else 1
/-- The ranges under the size n, and the size under which positions lie below 2^16. -/
def topRange [M : Mode] (n : ℕ) : ℕ := if M.firm then n else 4 * n
def far [M : Mode] : ℕ := if M.firm then 2 ^ 18 - 4 else 2 ^ 16 - 1
theorem topRange_of [M : Mode] {x n : ℕ} (h : scale * x ≤ n) : 4 * x ≤ topRange n := by unfold scale topRange at *; split_ifs at * <;> omega
theorem topRange_far [M : Mode] : topRange far = 2 ^ 18 - 4 := by unfold topRange far; split_ifs <;> rfl
theorem far_of [M : Mode] {x : ℕ} (h : x < 2 ^ 16) : scale * x ≤ far := by unfold scale far; split_ifs <;> omega
theorem of_far [M : Mode] {x : ℕ} (h : scale * x ≤ far) : x < 2 ^ 16 := by have := topRange_of h; rw [topRange_far] at this; omega
/-- The whole products of the dot of a line, with the entries that its sides read, and the lanes of its star. -/
def joinedOf (L : Line) : ℕ := L.dot.elim 0 fun d => d.inner.val * d.outer.val + max d.rows.val d.cols.val * d.inner.val * d.outer.val
def starOf (P : Plan) (L : Line) : ℕ := ((starWires L.form).map fun w => (node P w).count.val).sum
/-- The last round with a reveal. -/
def revealOf (P : Plan) : ℕ := most ((tallies P).map (·.commit.val + 1))
/-- The lists that a firm plan adds. -/
structure Extra (nodes steps ties tagged : ℕ) (follows : Bool) (checks : List runs.Checked) (n : ℕ) (F : firm.Firm) : Prop where
  lengths : F.tallies.val.length ≤ n ∧ F.bare.val.length ≤ n ∧ F.summed.val.length ≤ n ∧ tagged ≤ F.tallies.val.length
  tallies : ∀ k ∈ F.tallies.val, k.commit.val + 1 ≤ n ∧ k.wires.2.val ≤ nodes
  summed : (∀ a ∈ F.summed.val, a.tie.val < ties ∧ a.place.val < steps) ∧ (F.summed.val.map (·.tie)).Nodup
  modes : follows = true ∧ checks = [] ∧ F.appended.1.val ≤ n ∧ F.appended.2.val ≤ n
/-- The places of the rounds up to R among the first k places. -/
def filedTo (P : Plan) (k R : ℕ) : List (List ℕ) :=
  (List.range' 1 R).map fun r => (List.range k).filter fun p => (step P p).round.val = r
/-- A region starts within s blocks of a multiple of 2^32. -/
def Starts [M : Mode] (start n s : ℕ) : Prop := start ≤ 2 ^ 32 * (topRange n + 3) + s ∧ start % 2 ^ 32 ≤ s
/-- Lengths, counts and rounds are at most n, and all names point at something. -/
structure Firm [M : Mode] (c : Program) (n : ℕ) : Prop where
  small : n < 2 ^ 32 - 2 ^ 22
  terms : Valid c.plan.terms
  slot : c.slot.val < 32
  position : scale * c.«name».2.val ≤ n
  lengths : c.plan.nodes.val.length ≤ n ∧ c.plan.publics.val.length ≤ n ∧ c.plan.ties.val.length ≤ n ∧ c.plan.factors.val.length ≤ n ∧
    c.plan.folds.val.length ≤ n ∧ c.plan.checks.val.length ≤ n ∧ c.growth.ahead.val.length ≤ n
  sums : (c.plan.steps.val.map fun s => s.count.val + 1).sum ≤ n ∧ (c.plan.regions.val.map fun G => G.len.val + 1).sum ≤ n ∧
    (c.plan.lines.val.map fun L => (L.count.val + 1) * (L.form.products.val.length + 1) + joinedOf L).sum ≤ n ∧
    (c.plan.numbers.val.map fun x => 16 * x.bits.val.length + 1).sum ≤ n
  nodes : ∀ x ∈ c.plan.nodes.val, WireRing x.ring ∧ x.count.val ≤ n ∧ x.ready.val ≤ n ∧ x.slot.val < 32 ∧
    (∀ a b, x.op = .Second a b ∨ x.op = .Drawn a b → x.op = .Drawn a b ∧ a.val < c.plan.regions.val.length) ∧ ∀ a, x.op = .Low a → M.firm = true ∧ a.val < c.plan.nodes.val.length
  publics : ∀ x ∈ c.plan.publics.val, x.count.val ≤ n ∧ x.ready.val ≤ n
  steps : ∀ s ∈ c.plan.steps.val, s.round.val ≤ n ∧ s.slot.val < 32 ∧ (s.form.isSome → s.dot = none → 0 < s.round.val) ∧
    (c.refused = false → 0 < s.round.val) ∧ (∀ a ∈ s.mask, a.val < c.plan.nodes.val.length) ∧
    ∀ u ∈ s.public, u.val < c.plan.publics.val.length
  lines : ∀ L ∈ c.plan.lines.val, WireRing L.ring ∧ (∀ w ∈ starWires L.form, M.firm = true ∧ w < c.plan.nodes.val.length) ∧
    (L.dot = none → formWires L.form ≠ []) ∧
    (∀ w ∈ lineWires L, w < c.plan.nodes.val.length) ∧ (∀ u ∈ L.public, u.val < c.plan.publics.val.length) ∧ ∀ s ∈ L.slot, s.val < 32
  ties : ∀ t < c.plan.ties.val.length, tied c.plan t ≤ n ∧ ∀ w ∈ sides c.plan t, w < c.plan.nodes.val.length
  numbers : ∀ x ∈ c.plan.numbers.val, x.modulus.val ≤ 1 ∧ x.count.val ≤ n ∧ ∀ b ∈ x.bits.val, b.1.val < c.plan.nodes.val.length
  factors : c.plan.factors_ready.val ≤ n ∧ ∀ x ∈ c.plan.factors.val, x.val ≤ n
  regions : ∀ r < c.plan.regions.val.length, let G := region c.plan r
    (G.unit = .Word ∨ G.unit = .String ∨ G.unit = .Short ∨ M.firm = true ∧ ∃ k, Numbered k G.unit) ∧ scale * G.«name».2.val ≤ n ∧
    (∀ i ∈ G.copy, i.val < r) ∧ Starts G.start.val n ((c.plan.regions.val.take r).map fun H => H.len.val + 1).sum ∧
    (G.copy = none → G.apart = false → ∀ k < (listed G.also.val).length,
      r + 1 + k < c.plan.regions.val.length ∧ (region c.plan (r + 1 + k)).slot = word (listed G.also.val)[k]!)
  checks : ∀ k ∈ c.plan.checks.val, k.verdict.val ≤ n
  grown : c.growth.covered.val.length ≤ c.plan.lines.val.length ∧ c.growth.steps.val ≤ c.plan.steps.val.length ∧
    c.growth.nodes.val ≤ c.plan.nodes.val.length ∧ c.growth.regions.val ≤ c.plan.regions.val.length ∧
    c.growth.tagged.1.val ≤ c.plan.lines.val.length ∧ c.growth.tagged.2.1.val ≤ c.plan.checks.val.length ∧
    c.growth.tagged.2.2.val ≤ c.growth.ahead.val.length
  ahead : ∀ a ∈ c.growth.ahead.val, a.place.val < c.plan.steps.val.length ∧ a.dot.rows.val = 1 ∧ a.dot.cols.val = 1 ∧
    (∀ w ∈ [a.linear, a.dot.left.wire, a.inner.left.wire, a.inner.right.wire], w.val < c.plan.nodes.val.length) ∧
      FormRing (node c.plan a.inner.left.wire.val).ring
  rounds : c.plan.rounds.val.length ≤ max (lastRound c.plan) (revealOf c.plan) ∧
    (∀ p < c.growth.steps.val, 0 < (step c.plan p).round.val ∧ (step c.plan p).round.val ≤ c.plan.rounds.val.length) ∧
    c.plan.rounds.val.map (fun v => nats v.val) = filedTo c.plan c.growth.steps.val c.plan.rounds.val.length
  mode : c.plan.firm.isSome = M.firm
  forced : ∀ S ∈ c.plan.seals, S.forced.val.length ≤ c.plan.steps.val.length
  stars : (c.plan.lines.val.map (starOf c.plan)).sum ≤ n
  extra : ∀ F ∈ c.plan.firm, Extra c.plan.nodes.val.length c.plan.steps.val.length c.plan.ties.val.length c.growth.tallies.val c.follows
    c.plan.checks.val n F
  wide : ∀ b ∈ c.wide, 1 ≤ b.val ∧ b.val ≤ 41
theorem Firm.plain {c n} (h : Firm c n) : c.plan.firm = none := Option.not_isSome_iff_eq_none.1 (by rw [h.mode]; nofun)
theorem Firm.latest {c n} (h : Firm c n) : c.plan.rounds.val.length ≤ lastRound c.plan := by
  simpa [revealOf, tallies, h.plain, most] using h.rounds.1
theorem Firm.starless {c n L} (h : Firm c n) (hL : L ∈ c.plan.lines.val) : L.form.star = none := by
  cases e : L.form.star with
  | none => rfl
  | some a => exact nomatch ((h.lines L hL).2.1 a.1.val (by simp [starWires, e])).1
theorem Firm.lowless {c n x} (h : Firm c n) (hx : x ∈ c.plan.nodes.val) (a) : x.op ≠ .Low a := fun e =>
  nomatch ((h.nodes x hx).2.2.2.2.2 a e).1
theorem Firm.secondless [Mode] {c n x} (h : Firm c n) (hx : x ∈ c.plan.nodes.val) (a b) : x.op ≠ .Second a b := fun e =>
  nomatch e.symm.trans ((h.nodes x hx).2.2.2.2.1 a b (.inl e)).1
theorem scale_plain : scale = 1 := rfl
theorem stars_none {f : Form} (h : f.star = none) : starWires f = [] := by simp [starWires, h]

/-! ## Lists -/
theorem word_le (x : ℕ) : (word x).val ≤ x := by
  show (BitVec.ofNat _ x).toNat ≤ x
  rw [BitVec.toNat_ofNat]; exact Nat.mod_le ..
theorem word_mod (x : ℕ) : (word x).val % 2 ^ 32 = x % 2 ^ 32 := by
  show (BitVec.ofNat _ x).toNat % _ = _
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by rcases System.Platform.numBits_eq with e | e <;> simp [e]))
theorem mem_get {α : Type} [Inhabited α] {l : List α} {i : ℕ} (h : i < l.length) : l[i]! ∈ l := by
  rw [getElem!_pos l i h]; exact List.getElem_mem h
theorem get_left {α : Type} [Inhabited α] {l : List α} (t : List α) {i : ℕ} (h : i < l.length) : (l ++ t)[i]! = l[i]! := by
  simp [List.getElem?_append_left h]
theorem get_right {α : Type} [Inhabited α] (l t : List α) (i : ℕ) : (l ++ t)[l.length + i]! = t[i]! := by
  simp [List.getElem?_append_right]
theorem sum_take {α : Type} [Inhabited α] (f : α → ℕ) (l : List α) : ∀ r ≤ l.length,
    ((l.take r).map f).sum = ∑ i ∈ Finset.range r, f l[i]!
  | 0, _ => by simp
  | r + 1, h => by
    rw [List.take_succ_eq_append_getElem h, List.map_append, List.sum_append, sum_take f l r (by omega), Finset.sum_range_succ,
      getElem!_pos l r h]; simp
theorem sum_all {α : Type} [Inhabited α] (f : α → ℕ) (l : List α) : (l.map f).sum = ∑ i ∈ Finset.range l.length, f l[i]! := by
  rw [← sum_take f l _ le_rfl, List.take_length]
theorem map_mapIdx {α β : Type} (l : List α) (g : ℕ → α → α) (f : α → β) (h : ∀ i x, f (g i x) = f x) : (l.mapIdx g).map f = l.map f :=
  List.ext_getElem (by simp) fun i _ _ => by simp [h]
theorem of_mapIdx {α : Type} {l : List α} {g : ℕ → α → α} {y : α} (h : y ∈ l.mapIdx g) : ∃ i, ∃ x ∈ l, y = g i x := by
  obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 h
  exact ⟨i, _, List.getElem_mem hi, rfl⟩
theorem of_mapIdx' {α β : Type} {l : List α} {g : ℕ → α → β} {y : β} (h : y ∈ l.mapIdx g) : ∃ i, ∃ x ∈ l, y = g i x := by
  obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 h
  exact ⟨i, _, List.getElem_mem hi, rfl⟩
theorem get_mapIdx {α : Type} [Inhabited α] {l : List α} (g : ℕ → α → α) {i : ℕ} (h : i < l.length) : (l.mapIdx g)[i]! = g i l[i]! := by
  rw [getElem!_pos _ _ (by simpa using h), getElem!_pos l _ h]; simp
theorem unitOf_served {ring : Ring} (h : Served ring) : unitOf ring = .Word ∨ unitOf ring = .String ∨ unitOf ring = .Short := by
  rcases h with (rfl | rfl | rfl | rfl) | rfl | rfl <;> simp [unitOf]
theorem blocks_le (u : program.Unit) (len : ℕ) : blocks u len ≤ len := by
  unfold blocks upto; split_ifs <;> omega
theorem blocks_of {u : program.Unit} (h : u = .Word ∨ u = .String ∨ u = .Short) (len : ℕ) :
    blocksOf u len = blocks u len ∧ unitBytes u ≤ 8 := by
  rcases h with rfl | rfl | rfl <;> simp [blocksOf, blocks, upto, unitBytes]
theorem blocksOf_le [M : Mode] {u : program.Unit} (h : u = .Word ∨ u = .String ∨ u = .Short ∨ M.firm = true ∧ ∃ k, Numbered k u) (len : ℕ) :
    blocksOf u len ≤ len := by
  rcases h with rfl | rfl | rfl | ⟨-, k, x, rfl, e⟩ <;> simp only [blocksOf, unitBytes, reduceCtorEq, if_true, if_false]
  iterate 3 omega
  split_ifs at e <;> rw [e] <;> omega
theorem room_mono (ring : Ring) {a b : ℕ} (h : a ≤ b) : room ring a ≤ room ring b := by
  unfold room; split
  · omega
  · cases ring <;> simp only [Build.room] <;> omega
theorem room_most {ring : Ring} (h : Served ring) (a : ℕ) : room ring a ≤ 26 * a := by
  rcases h with (rfl | rfl | rfl | rfl) | rfl | rfl <;> simp [room, Build.room] <;> omega

variable [M : Mode]
theorem unitOf_wire {ring : Ring} (h : WireRing ring) :
    unitOf ring = .Word ∨ unitOf ring = .String ∨ unitOf ring = .Short ∨ M.firm = true ∧ ∃ k, Numbered k (unitOf ring) := by
  rcases h with (h | ⟨m, k, rfl, -⟩) | ⟨m, k, rfl, -⟩
  · exact (unitOf_served h).imp id (.imp id .inl)
  all_goals
    refine .inr (.inr (.inr ⟨m, k.val, _, by simp [unitOf, Build.unitOf]; rfl, ?_⟩))
    split_ifs <;> exact word_val (by norm_num)
theorem room_wire {ring : Ring} (h : WireRing ring) (a : ℕ) : room ring a ≤ 256 * a := by
  rcases h with (h | ⟨-, k, rfl, -⟩) | ⟨-, k, rfl, -⟩
  · have := room_most h a; omega
  all_goals simp [room, Build.room]
  omega
theorem Starts.mono {a n m s t : ℕ} (h : Starts a n s) (h1 : n ≤ m) (h2 : s ≤ t) : Starts a m t :=
  ⟨h.1.trans (Nat.add_le_add (Nat.mul_le_mul_left _ (by unfold topRange; split <;> omega)) h2), h.2.trans h2⟩
theorem Starts.low {a n s : ℕ} (h : a ≤ s) : Starts a n s := ⟨h.trans (Nat.le_add_left ..), (Nat.mod_le ..).trans h⟩

/-! ## Regions -/
/-- The rule of Firm on a list of regions. -/
def Laid (l : List Region) (n : ℕ) : Prop := ∀ r < l.length, let G := l[r]!
  (G.unit = .Word ∨ G.unit = .String ∨ G.unit = .Short ∨ M.firm = true ∧ ∃ k, Numbered k G.unit) ∧ scale * G.«name».2.val ≤ n ∧
  (∀ i ∈ G.copy, i.val < r) ∧ Starts G.start.val n ((l.take r).map fun H => H.len.val + 1).sum ∧
  (G.copy = none → G.apart = false → ∀ k < (listed G.also.val).length,
    r + 1 + k < l.length ∧ l[r + 1 + k]!.slot = word (listed G.also.val)[k]!)
theorem Laid.append {l : List Region} {n : ℕ} (h : Laid l n) (t : List Region) (ht : ∀ i < t.length, let G := t[i]!
    (G.unit = .Word ∨ G.unit = .String ∨ G.unit = .Short ∨ M.firm = true ∧ ∃ k, Numbered k G.unit) ∧ scale * G.«name».2.val ≤ n ∧
    (∀ j ∈ G.copy, j.val < l.length + i) ∧ G.start.val = 0 ∧
    (G.copy = none → G.apart = false → ∀ k < (listed G.also.val).length,
      i + 1 + k < t.length ∧ t[i + 1 + k]!.slot = word (listed G.also.val)[k]!)) : Laid (l ++ t) n := by
  intro r hr
  by_cases e : r < l.length
  · obtain ⟨a, b, d, f, g⟩ := h r e
    simp only [get_left t e, List.take_append_of_le_length e.le]
    refine ⟨a, b, d, f, fun x y k hk => ?_⟩
    obtain ⟨u, v⟩ := g x y k hk
    exact ⟨by simp; omega, by rw [get_left t u]; exact v⟩
  · obtain ⟨i, rfl⟩ : ∃ i, r = l.length + i := ⟨r - l.length, by omega⟩
    obtain ⟨a, b, d, f, g⟩ := ht i (by simpa using hr)
    simp only [get_right]
    refine ⟨a, b, d, by rw [f]; exact .low (Nat.zero_le _), fun x y k hk => ?_⟩
    obtain ⟨u, v⟩ := g x y k hk
    exact ⟨by simp; omega, by rw [show l.length + i + 1 + k = l.length + (i + 1 + k) by omega, get_right]; exact v⟩
/-- Regions may grow, close, change their stream and move within the bound. -/
theorem Laid.change {l l' : List Region} {n : ℕ} (h : Laid l n) (hl : l'.length = l.length) (hs : ∀ i < l.length,
    l'[i]!.unit = l[i]!.unit ∧ l'[i]!.«name» = l[i]!.«name» ∧ l'[i]!.copy = l[i]!.copy ∧ l'[i]!.slot = l[i]!.slot ∧
    l'[i]!.also = l[i]!.also ∧ (l'[i]!.apart = false → l[i]!.apart = false) ∧ l[i]!.len.val ≤ l'[i]!.len.val ∧
    Starts l'[i]!.start.val n ((l.take i).map fun H => H.len.val + 1).sum) : Laid l' n := by
  intro r hr
  rw [hl] at hr
  obtain ⟨a, b, d, -, g⟩ := h r hr
  obtain ⟨e1, e2, e3, -, e5, e6, -, e8⟩ := hs r hr
  simp only [e1, e2, e3, e5, hl]
  refine ⟨a, b, d, e8.mono le_rfl ?_, fun x y k hk => ?_⟩
  · rw [sum_take _ _ _ hr.le, sum_take _ _ _ (by omega)]
    exact Finset.sum_le_sum fun i hi => Nat.succ_le_succ (hs i (by have := Finset.mem_range.1 hi; omega)).2.2.2.2.2.2.1
  · obtain ⟨u, v⟩ := g x (e6 y) k hk
    exact ⟨u, (hs _ u).2.2.2.1.trans v⟩
theorem Laid.mono {l : List Region} {n m : ℕ} (h : Laid l n) (hm : n ≤ m) : Laid l m := fun r hr => by
  obtain ⟨a, b, d, f, g⟩ := h r hr
  exact ⟨a, b.trans hm, d, f.mono hm le_rfl, g⟩

variable {c : Program} {n m : ℕ}
theorem Firm.laid (h : Firm c n) : Laid c.plan.regions.val n := h.regions
theorem Firm.mono (h : Firm c n) (hm : n ≤ m) (hs : m < 2 ^ 32 - 2 ^ 22) : Firm c m :=
  { h with
    small := hs, position := h.position.trans hm, lengths := by have := h.lengths; omega, sums := by have := h.sums; omega
    nodes := fun x hx => by obtain ⟨a, b, d, e⟩ := h.nodes x hx; exact ⟨a, b.trans hm, d.trans hm, e⟩
    publics := fun x hx => ⟨(h.publics x hx).1.trans hm, (h.publics x hx).2.trans hm⟩
    steps := fun x hx => ⟨(h.steps x hx).1.trans hm, (h.steps x hx).2⟩
    ties := fun x hx => ⟨(h.ties x hx).1.trans hm, (h.ties x hx).2⟩
    numbers := fun x hx => by obtain ⟨a, b, d⟩ := h.numbers x hx; exact ⟨a, b.trans hm, d⟩
    factors := ⟨h.factors.1.trans hm, fun x hx => (h.factors.2 x hx).trans hm⟩
    regions := h.laid.mono hm, checks := fun x hx => (h.checks x hx).trans hm, stars := h.stars.trans hm
    extra := fun F e => let x := h.extra F e
      ⟨by have := x.lengths; omega, fun k hk => ⟨(x.tallies k hk).1.trans hm, (x.tallies k hk).2⟩, x.summed, x.modes.1, x.modes.2.1,
        x.modes.2.2.1.trans hm, x.modes.2.2.2.trans hm⟩ }
theorem Firm.need (h : Firm c n) (p : Prop) : Firm (need c p) n :=
  { h with
    steps := fun s hs => by
      obtain ⟨a, b, d, e, f⟩ := h.steps s hs
      exact ⟨a, b, d, fun r => e ((Build.need_refused ..).1 r).1, f⟩
    extra := fun F e => { h.extra F e with } }
theorem Firm.atSlot (h : Firm c n) {s : Usize} (hs : s.val < 32) : Firm { c with slot := s } n :=
  { h with slot := hs, extra := fun F e => { h.extra F e with } }
theorem Firm.slotOf_lt (h : Firm c n) (ring : Ring) : (slotOf c ring).val < 32 := by
  unfold slotOf; split
  · simp
  · exact h.slot
theorem Firm.steps_le (h : Firm c n) : c.plan.steps.val.length ≤ n := (length_le_sum _ _ fun _ => by omega).trans h.sums.1
theorem Firm.regions_le (h : Firm c n) : c.plan.regions.val.length ≤ n := (length_le_sum _ _ fun _ => by omega).trans h.sums.2.1
theorem Firm.lines_le (h : Firm c n) : c.plan.lines.val.length ≤ n :=
  (length_le_sum _ _ fun _ => (Nat.mul_pos (by omega) (by omega)).trans_le (Nat.le_add_right ..)).trans h.sums.2.2.1
theorem Firm.numbers_le (h : Firm c n) : c.plan.numbers.val.length ≤ n := (length_le_sum _ _ fun _ => by omega).trans h.sums.2.2.2
theorem Firm.wire (h : Firm c n) {w : ℕ} (hw : w < c.plan.nodes.val.length) : let x := node c.plan w
    WireRing x.ring ∧ x.count.val ≤ n ∧ x.ready.val ≤ n ∧ x.slot.val < 32 ∧ (∀ a b, x.op = .Second a b ∨ x.op = .Drawn a b → x.op = .Drawn a b ∧ a.val < c.plan.regions.val.length) ∧
      ∀ a, x.op = .Low a → M.firm = true ∧ a.val < c.plan.nodes.val.length :=
  h.nodes _ (mem_get hw)
theorem Firm.shown (h : Firm c n) {p : ℕ} (hp : p < c.plan.publics.val.length) :
    (shown c.plan p).count.val ≤ n ∧ (shown c.plan p).ready.val ≤ n := h.publics _ (mem_get hp)
theorem Firm.region_len (h : Firm c n) {G : Region} (hG : G ∈ c.plan.regions.val) : G.len.val + 1 ≤ n :=
  (List.le_sum_of_mem (List.mem_map_of_mem (f := fun G : Region => G.len.val + 1) hG)).trans h.sums.2.1
theorem Firm.readyOf_le (h : Firm c n) {f : Form} (hf : ∀ w ∈ formWires f, w < c.plan.nodes.val.length) : readyOf c f ≤ n :=
  most_le fun x hx => by
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
    exact (h.wire (hf w hw)).2.2.1
theorem Firm.most_ready (h : Firm c n) {l : List Wire} (hl : ∀ w ∈ l, w.val < c.plan.nodes.val.length) :
    most (l.map fun x => (Build.wire c x).ready.val) ≤ n :=
  most_le fun x hx => by
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
    exact (h.wire (hl w hw)).2.2.1
theorem Firm.head (h : Firm c n) {f : Form} (h1 : formWires f ≠ []) (h2 : ∀ w ∈ formWires f, w < c.plan.nodes.val.length) :
    let x := head c f
    WireRing x.ring ∧ x.count.val ≤ n ∧ x.ready.val ≤ n ∧ x.slot.val < 32 ∧ (∀ a b, x.op = .Second a b ∨ x.op = .Drawn a b → x.op = .Drawn a b ∧ a.val < c.plan.regions.val.length) ∧
      ∀ a, x.op = .Low a → M.firm = true ∧ a.val < c.plan.nodes.val.length :=
  h.wire (h2 _ (mem_get (List.length_pos_iff.2 h1)))
theorem Firm.slots_le (h : Firm c n) : c.plan.terms.slots.val ≤ 16 ∧ c.plan.terms.n.val ≤ 31 := by
  obtain ⟨a, b, d, -, e, f, -⟩ := h.terms; omega

end Refine.SeedEngine.Batch.Full
