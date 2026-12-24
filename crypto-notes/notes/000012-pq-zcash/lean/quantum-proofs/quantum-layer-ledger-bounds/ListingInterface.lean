import TileListing
import NoDoubleSpend
/-! Rule C6 at the design's constants meets the listing facts, and supplies the hypotheses of the no-double-spend theorem. -/
namespace Glue
open TileListing

/-- An era table: row y = (start, w, k) of the era that holds epoch y. Eras are intervals of len w k epochs, 2 to Q. -/
structure Table (row : Nat → Nat × Nat × Nat) (Q : Nat) : Prop where
  mem : ∀ y, (row y).1 ≤ y ∧ y < (row y).1 + len (row y).2.1 (row y).2.2
  size : ∀ y, 2 ≤ len (row y).2.1 (row y).2.2 ∧ len (row y).2.1 (row y).2.2 ≤ Q
  ord : ∀ x y, x < y → row x = row y ∨ x < (row y).1
  same : ∀ x y, (row x).1 ≤ y → y < (row x).1 + len (row x).2.1 (row x).2.2 → row y = row x
/-- The schedule of a table, with X = 2 and covers of seven tiles. -/
abbrev sched (row : Nat → Nat × Nat × Nat) (Q : Nat) : Sched := ofCa (eraCa row) Q 2 7

/-- c t is the state after block t, and B t says which whole tiles are ready at t. -/
structure Chain (S : Sched) (B : Nat → Blk) (c : Nat → St) : Prop where
  ok : ∀ t, (B t).OK S ∧ (B t).U = Uof t
  z : Block S .init (B 0) (c 0)
  s : ∀ t, Block S (c t) (B (t + 1)) (c (t + 1))
/-- The frontier f_0, with D_s = 2048. -/
def f0 (c : Nat → St) (h : Nat) : Nat := F (c (h - 2048)).lane

theorem Block.U {S s B s'} (h : Block S s B s') : s'.U = B.U := by obtain ⟨_, -, rfl⟩ := h; rfl
variable {S : Sched} {B : Nat → Blk} {c : Nat → St}
theorem Chain.U (h : Chain S B c) : ∀ t, (c t).U = Uof t
  | 0 => (Block.U h.z).trans (h.ok 0).2
  | t + 1 => (Block.U (h.s t)).trans (h.ok _).2
theorem Chain.le (h : Chain S B c) (t) : (c t).U ≤ (B (t + 1)).U := by
  rw [h.U, (h.ok _).2]; exact (Uof_step t).1
theorem Chain.step (h : Chain S B c) (t) : Run S (c t) (c (t + 1)) := .step (.refl _) (h.ok _).1 (h.le t) (h.s t)
theorem Chain.run (h : Chain S B c) : ∀ t, Run S .init (c t)
  | 0 => .step (.refl _) (h.ok 0).1 (Nat.zero_le _) h.z
  | t + 1 => (h.run t).trans (h.step t)

/-- Whatever tiles are ready, the rule yields a chain. -/
theorem chain_exists (ok : S.OK) (hB : ∀ t, (B t).OK S ∧ (B t).U = Uof t) : ∃ c, Chain S B c := by
  let c : Nat → St := fun t => Nat.rec (block S .init (B 0)) (fun t s => block S s (B (t + 1))) t
  have z := (Block.eq ok (inv_init S) (hB 0).1 (Nat.zero_le _)).2 rfl
  have u : ∀ t, (c t).U ≤ (B (t + 1)).U := fun t => by
    have : (c t).U = (B t).U := by cases t <;> rfl
    rw [this, (hB _).2, (hB _).2]; exact (Uof_step t).1
  have I : ∀ t, Inv S (c t) := fun t => by
    induction t with
    | zero => exact (block_spec ok (inv_init S) (hB 0).1 (Nat.zero_le _)).1
    | succ t ih => exact (block_spec ok ih (hB _).1 (u t)).1
  exact ⟨c, hB, z, fun t => (Block.eq ok (I t) (hB _).1 (u t)).2 rfl⟩

variable {row : Nat → Nat × Nat × Nat} {Q : Nat}
theorem Table.facts (T : Table row Q) : (sched row Q).OK ∧ (sched row Q).Lam ∧ (∀ y, (row y).1 ≤ eraCa row y) ∧
    ∀ x, ∀ v ∈ (sched row Q).A x, ∀ y, x ≤ y → y < v.b → v ∈ (sched row Q).A y :=
  era_instance row Q 2 7 (by decide) (fun y => (T.mem y).1) T.ord

/-- (T1), the clauses on epochs: every epoch of a tile listed at height t is closed, lies in the tile's node, and lies in one era. -/
theorem listed_closed (T : Table row Q) (h : Chain (sched row Q) B c) (t) : ∀ w ∈ (c t).covers, ∀ J ∈ w,
    ∀ y, J.lo ≤ y → y < J.hi → (y + 1) * 4096 + 512 ≤ t ∧ J.v ∈ (sched row Q).A y ∧ row y = row (J.hi - 1) := by
  intro w hw J hJ y h1 h2
  obtain ⟨ok, -, e, conv⟩ := T.facts
  obtain ⟨a, b⟩ := written ok (h.run t) conv w hw J hJ y h1 h2
  rw [h.U, Uof_spec] at b
  refine ⟨(Nat.le_add_right _ 128).trans ((Nat.le_add_right _ 896).trans b), a, ?_⟩
  simp only [ofCa, clOf, List.mem_cons, List.mem_map, List.mem_filter, decide_eq_true_eq] at a
  rcases a with a | ⟨z, a, a'⟩
  · rw [show J.hi = y + 1 from congrArg Node.b a]; rfl
  · have := e z
    have := (T.mem z).2
    simp only [Tile.hi, ← a'] at h2 ⊢
    exact T.same z y (by omega) (by omega)

/-- (T2). -/
theorem frontier (T : Table row Q) (h : Chain (sched row Q) B c) : Monotone (f0 c) ∧ ∀ a, f0 c a ≤ Uof (a - 2048) := by
  have m : Monotone fun t => F (c t).lane :=
    monotone_nat_of_le_succ fun t => (TileListing.monotone T.facts.1 (h.run t) (h.step t)).1
  exact ⟨fun a b e => m (by omega), fun a => h.U _ ▸ (invariants T.facts.1 (h.run _)).2.1⟩

/-- (T3). -/
theorem unit_listed (T : Table row Q) (h : Chain (sched row Q) B c) :
    ∀ t y, y < Uof t → ∃ w ∈ (c t).covers, (⟨(sched row Q).unit y, y⟩ : Tile) ∈ w
  | 0, y, hy => by simp [Uof] at hy
  | t + 1, y, hy => by
      by_cases o : y < Uof t
      · obtain ⟨w, a, b⟩ := unit_listed T h t y o
        exact ⟨w, (TileListing.monotone T.facts.1 (h.run t) (h.step t)).2.subset a, b⟩
      · refine ⟨_, (lane_U T.facts.1 (h.run t) (h.ok _).1 (h.le t) (h.s t)).1, List.mem_map.2 ⟨y, ?_, rfl⟩⟩
        have := Uof_step t
        rw [List.mem_range'_1, (h.ok _).2]
        simp only [ofCa]; omega

theorem built (T : Table row Q) (h : Chain (sched row Q) B c) (all : ∀ t, ∀ y < Uof t, (sched row Q).cl y ∈ (B t).avail) (t) :
    F (c t).lane = (B t).U ∧ canonL (sched row Q).cl (c t).lane = true := by
  obtain ⟨ok, lam, -, -⟩ := T.facts
  induction t with
  | zero => exact native ok lam (.refl _) (h.ok 0).1 (Nat.zero_le _) h.z (fun y hy => all 0 y ((h.ok 0).2 ▸ hy)) rfl
  | succ t ih => exact native ok lam (h.run t) (h.ok _).1 (h.le t) (h.s t) (fun y hy => all _ y ((h.ok _).2 ▸ hy)) ih.2

/-- (T4), when validators build every tile: once U reaches the end of the era of epoch y, the era node's whole tile is listed. -/
theorem era_listed (T : Table row Q) (h : Chain (sched row Q) B c) (all : ∀ t, ∀ y < Uof t, (sched row Q).cl y ∈ (B t).avail)
    (t y) (e : Uof t = (row y).1 + len (row y).2.1 (row y).2.2) :
    ∃ w ∈ (c t).covers, (⟨⟨(row y).1, Uof t, 0⟩, (row y).1⟩ : Tile) ∈ w := by
  have ok := T.facts.1
  have n := built T h all
  have sz := (T.size y).1
  obtain ⟨I, -, -, nd, -⟩ := invariants ok (h.run t)
  have f := (n t).1.trans (h.ok t).2
  obtain ⟨J, hJ, -, b⟩ := tiles_cover _ _ _ I (Uof t - 1) (Nat.zero_le _) (by omega)
  have hi : J.v.b = Uof t := by have := (tiles_mem _ _ _ I J hJ).2.2; simp only [Tile.hi] at *; omega
  have r := T.same y (Uof t - 1) (by omega) (by omega)
  have ca : eraCa row (Uof t - 1) = (row y).1 := by unfold eraCa; rw [r]; exact cb_last _ _ _ _ _ (by omega)
  have lo : J.lo = (row y).1 := by
    have := List.all_eq_true.1 (n t).2 J hJ
    simpa [ofCa, clOf, Tile.hi, hi, ca] using this
  have v : J.v = ⟨(row y).1, Uof t, 0⟩ := by
    have a := (nd J (.inl hJ)).1
    simp only [ofCa, clOf, List.mem_cons, List.mem_map] at a
    rcases a with a | ⟨z, -, a⟩
    · rw [a] at hi; simp only at hi; omega
    · rw [← a] at hi ⊢
      obtain rfl : z = Uof t - 1 := by simp only at hi; omega
      rw [ca]; congr 1
  have : J = ⟨⟨(row y).1, Uof t, 0⟩, (row y).1⟩ := by rw [← v, ← lo]
  rw [← this]
  cases t with
  | zero => exact lane_listed ok (.refl _) (h.ok 0).1 (Nat.zero_le _) h.z J hJ
  | succ t => exact lane_listed ok (h.run t) (h.ok _).1 (h.le t) (h.s t) J hJ

/-- The default table: eras of 126 epochs, with (w, k) = (4, 5). -/
def row126 (y : Nat) : Nat × Nat × Nat := (y / 126 * 126, 4, 5)
theorem table126 : Table row126 126 := by
  have l : len 4 5 = 126 := by decide
  exact ⟨fun y => by simp only [row126, l]; omega, fun y => by simp [row126, l],
    fun x y h => by simp only [row126, Prod.mk.injEq, and_true]; omega,
    fun x y => by simp only [row126, l, Prod.mk.injEq, and_true]; omega⟩
/-- On it there is a chain on which validators build every tile. -/
theorem default_chain : ∃ B c, Chain (sched row126 126) B c ∧ ∀ t, ∀ y < Uof t, (sched row126 126).cl y ∈ (B t).avail := by
  have T := table126
  generalize row126 = row at T
  obtain ⟨c, h⟩ := chain_exists (B := fun t => ⟨Uof t, (List.range (Uof t)).map (sched row 126).cl⟩) T.facts.1 fun t => ⟨fun w hw => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hw
    have a := T.facts.2.2.1 y
    have b := T.mem y
    have c := (T.size y).2
    have d := (T.facts.2.1.b y).2
    refine ⟨?_, List.mem_range.1 hy⟩
    simp only [ofCa, clOf, List.mem_cons, List.mem_map, List.mem_filter, List.mem_range'_1, decide_eq_true_eq] at d ⊢
    exact .inr ⟨y, by omega, rfl⟩, rfl⟩
  exact ⟨_, c, h, fun t y hy => List.mem_map.2 ⟨y, List.mem_range.2 hy, rfl⟩⟩

open NoDoubleSpend
variable {Note In Id Lab Key CK : Type} [DecidableEq Note] [DecidableEq In] [DecidableEq Id] [DecidableEq Key] [DecidableEq CK]
/-- The ledger runs on the design's clock, with the frontier of the chain c. -/
structure Clock (X : Era Note In Id Lab Key CK) (c : Nat → St) : Prop where
  lo : ∀ t, X.lo t = t - 512
  ep : ∀ t, X.ep t = t / 4096
  f0 : ∀ t, X.f0 t = f0 c t

/-- The record that validators build for a tile from all the entries filed in its interval. -/
def build (X : Era Note In Id Lab Key CK) (g : Node → Nat ⊕ In) (src : List (EPay Id Lab × Nat)) (J : Tile) : Rec (Nat ⊕ In) Key :=
  ⟨g J.v, J.lo, J.hi, (src.filter fun a => J.lo ≤ a.2 ∧ a.2 < J.hi).map (X.params.ext · (g J.v))⟩

/-- On that clock the three monotonicity hypotheses of Era.OK hold, and the ledger admits every tile that the rule lists.
g names the nodes, and the hypothesis on inI says that the ledger's table has each node at each of its epochs. -/
theorem listed_ok (T : Table row Q) (h : Chain (sched row Q) B c) (X : Era Note In Id Lab Key CK) (k : Clock X c) :
    (Monotone X.lo ∧ Monotone X.ep ∧ Monotone X.f0) ∧
    ∀ g : Node → Nat ⊕ In, (∀ x, ∀ v ∈ (sched row Q).A x, X.params.inI (g v) x = true) →
      ∀ st : State Note (Nat ⊕ In) (EPay Id Lab) Key CK, ∀ w ∈ (c st.t).covers, ∀ J ∈ w,
        (step X.params st (.admit (build X g st.hist J))).isSome := by
  refine ⟨⟨fun a b e => by rw [k.lo, k.lo]; omega, fun a b e => by rw [k.ep, k.ep]; omega,
    fun a b e => by rw [k.f0, k.f0]; exact (frontier T h).1 e⟩, fun g hI st w hw J hJ => ?_⟩
  have a := listed_closed T h st.t w hw J hJ
  have b := ((invariants T.facts.1 (h.run st.t)).2.2.2.1 J (Or.inr ⟨w, hw, hJ⟩)).2.2.1
  have : tileOK X.params st (build X g st.hist J) :=
    ⟨fun x h1 h2 => hI x _ (a x h2 h1).2.1, by
      have := (a (J.hi - 1) (by simp only [Tile.hi]; omega) (by simp only [Tile.hi]; omega)).1
      simp only [build, Era.params, k.lo, k.ep, Tile.hi] at *; omega,
    fun e he h1 h2 => List.mem_map.2 ⟨e, List.mem_filter.2 ⟨he, decide_eq_true ⟨h1, h2⟩⟩, rfl⟩⟩
  simp [step, this]

/-! The default design: four label slots, bridges over the last three epochs, and any PRF values, keys and checkpoint hash. -/
def lvK (g : Nat → Nat → Nat → Nat → Nat) (w : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, s, _ => s
  | k+1, a, s, y => if y < a + len w (k+1) then g (k+1) a (w+1) y else lvK g w k (a + len w (k+1)) s y
/-- The label slot, from 1, of the node that closes after y; s is that of the enclosing node. -/
def lv : Nat → Nat → Nat → Nat → Nat → Nat
  | 0 => fun _ _ s _ => s
  | w+1 => lvK (lv w) w
/-- An added unit (id 1) has the slot below that of the node that closes with it. Slots count from 0 here. -/
def slot (v : Node) : Nat := lv 4 5 0 5 ((v.b - 1) % 126) - 1 - v.id
def inner (v : Node) : Bool := v.b - v.a != 126
abbrev S126 := sched row126 126

def design (c : Nat → St) (birth : Note → Nat) (p : Note → Nat → Id) (r : Note → Node → Lab) (kE : Id → Key)
    (kI : Option Lab → Id → Key) (ck : Note → Nat → Nat → CK) : Era Note Node Id Lab Key CK where
  lo t := t - 512
  ep t := t / 4096
  f0 := f0 c
  start j := 126 * j
  era e := e / 126
  brs j := 126 * (j + 1) - 3
  sched x := (List.range 4).map fun s => ((S126.A x).find? fun v => inner v && slot v == s).getD ⟨x, x, 2 + s⟩
  slot := slot
  a := Node.a
  b := Node.b
  adm v := inner v && (v == S126.cl (v.b - 1) || v == S126.unit v.a)
  eraOf v := v.a / 126
  birth := birth
  p := p
  r := r
  kE := kE
  kI := kI
  ck := ck
  byValue := true
def name (v : Node) : Nat ⊕ Node := if inner v then .inr v else .inl (v.a / 126)

theorem ca126 (y) : eraCa row126 y = cb 4 5 0 0 (y % 126) + y / 126 * 126 := by
  have := cb_shift (y / 126 * 126) 4 5 0 0 (y % 126)
  rw [Nat.zero_add, Nat.mod_add_div' y 126] at this
  exact this
set_option synthInstance.maxSize 4096 in
/-- The slot clause, computed on one era. -/
theorem slots126 : ∀ y < 126, (cb 4 5 0 0 y ≤ y ∧ (y < 125 → lv 4 5 0 5 y ≤ 4) ∧ (y = 125 → cb 4 5 0 0 y = 0) ∧
    1 ≤ lv 4 5 0 5 y ∧ lv 4 5 0 5 y ≤ 5 ∧ (cb 4 5 0 0 y ≠ y → 2 ≤ lv 4 5 0 5 y)) ∧
    ∀ z < 125, y ≤ z → cb 4 5 0 0 z ≤ y → (y < z → lv 4 5 0 5 y ≠ lv 4 5 0 5 z) ∧
      (cb 4 5 0 0 y ≠ y → lv 4 5 0 5 y - 1 ≠ lv 4 5 0 5 z) := by decide +kernel

theorem mem126 {x v} : v ∈ S126.A x ↔ v = S126.unit x ∨ ∃ y, x ≤ y ∧ y / 126 = x / 126 ∧ eraCa row126 y ≤ x ∧ v = S126.cl y := by
  simp only [ofCa, List.mem_cons, List.mem_map, List.mem_filter, List.mem_range'_1, decide_eq_true_eq]
  refine or_congr_right ⟨fun ⟨y, a, b⟩ => ⟨y, a.1.1, by have := ca126 y; omega, a.2, b.symm⟩,
    fun ⟨y, a, b, c, d⟩ => ⟨y, ⟨⟨a, by omega⟩, c⟩, d.symm⟩⟩

theorem slot_inj {x u v} (hu : u ∈ S126.A x) (hv : v ∈ S126.A x) (iu : inner u) (iv : inner v) :
    slot v < 4 ∧ (slot u = slot v → u = v) := by
  have sx := slots126 (x % 126) (Nat.mod_lt _ (by decide))
  have cx := ca126 x
  have un : cb 4 5 0 0 (x % 126) = x % 126 → S126.unit x = S126.cl x := fun e => by
    have : eraCa row126 x = x := by omega
    simp [ofCa, clOf, this]
  have cl : ∀ {w}, w ∈ S126.A x → inner w → (cb 4 5 0 0 (x % 126) ≠ x % 126 ∧ w = ⟨x, x + 1, 1⟩) ∨
      ∃ y, x ≤ y ∧ y / 126 = x / 126 ∧ cb 4 5 0 0 (y % 126) ≤ x % 126 ∧ y % 126 < 125 ∧ w = ⟨eraCa row126 y, y + 1, 0⟩ := by
    intro w hw iw
    have k : ∀ y, x ≤ y → y / 126 = x / 126 → eraCa row126 y ≤ x → w = S126.cl y → ∃ y, x ≤ y ∧ y / 126 = x / 126 ∧
        cb 4 5 0 0 (y % 126) ≤ x % 126 ∧ y % 126 < 125 ∧ w = ⟨eraCa row126 y, y + 1, 0⟩ := fun y a b c d => by
      have cy := ca126 y
      have sy := (slots126 (y % 126) (Nat.mod_lt _ (by decide))).1.2.2.1
      have : y + 1 - eraCa row126 y ≠ 126 := by simpa [inner, d, ofCa, clOf] using iw
      exact ⟨y, a, b, by omega, by omega, d⟩
    rcases mem126.1 hw with e | ⟨y, a, b, c, d⟩
    · by_cases q : cb 4 5 0 0 (x % 126) = x % 126
      · exact .inr (k x le_rfl rfl (by omega) (e.trans (un q)))
      · have : eraCa row126 x ≠ x := by omega
        exact .inl ⟨q, by simp [e, ofCa, this]⟩
    · exact .inr (k y a b c d)
  rcases cl hu iu with ⟨q, rfl⟩ | ⟨y, a, b, c, d, rfl⟩ <;> rcases cl hv iv with ⟨q', rfl⟩ | ⟨z, a', b', c', d', rfl⟩ <;>
    simp only [slot, Nat.add_sub_cancel, Nat.sub_zero]
  · exact ⟨by omega, fun _ => trivial⟩
  · have := (slots126 (z % 126) (by omega)).1
    have := (sx.2 (z % 126) d' (by omega) c').2 q
    exact ⟨by omega, fun _ => by omega⟩
  · have := (slots126 (y % 126) (by omega)).1
    have := (sx.2 (y % 126) d (by omega) c).2 q'
    exact ⟨by omega, fun _ => by omega⟩
  · have sy := slots126 (y % 126) (by omega)
    have sz := slots126 (z % 126) (by omega)
    refine ⟨by omega, fun e => ?_⟩
    have : y = z := by
      rcases Nat.lt_trichotomy y z with l | l | l
      · have := (sy.2 (z % 126) d' (by omega) (by omega)).1 (by omega); omega
      · exact l
      · have := (sz.2 (y % 126) d (by omega) (by omega)).1 (by omega); omega
    rw [this]

/-- At the design's constants and default table, with the frontier that the listing rule sets: the hypotheses of
era_no_double_spend hold, and the ledger admits every tile that the rule lists. -/
theorem design_ok (h : Chain S126 B c) (birth : Note → Nat) (p : Note → Nat → Id) (r : Note → Node → Lab) (kE : Id → Key)
    (kI : Option Lab → Id → Key) (ck : Note → Nat → Nat → CK) : let X := design c birth p r kE kI ck
    X.OK ∧ ∀ st : State Note (Nat ⊕ Node) (EPay Id Lab) Key CK, ∀ w ∈ (c st.t).covers, ∀ J ∈ w,
      (step X.params st (.admit (build X name st.hist J))).isSome := by
  intro X
  obtain ⟨⟨m1, m2, m3⟩, t⟩ := listed_ok table126 h X ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  refine ⟨⟨m1, m2, m3, fun e => (by omega : 126 * (e / 126) ≤ e ∧ e < 126 * (e / 126 + 1)),
    fun a b e => (by omega : 126 * a ≤ 126 * b), fun j => (by omega : 126 * j ≤ 126 * (j + 1) - 3), fun v x ad h1 h2 => ?_⟩, t name fun x v hv => ?_⟩
  · change (inner v && (v == S126.cl (v.b - 1) || v == S126.unit v.a)) = true at ad
    change v.a ≤ x at h1
    change x < v.b at h2
    show ((List.range 4).map fun s => ((S126.A x).find? fun v => inner v && slot v == s).getD ⟨x, x, 2 + s⟩)[slot v]? = some v ∧
      v.a / 126 = x / 126
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at ad
    have cv := ca126 (v.b - 1)
    have hv : v ∈ S126.A x ∧ v.a / 126 = x / 126 := by
      rcases ad.2 with e | e
      · have a : v.a = eraCa row126 (v.b - 1) := congrArg Node.a e
        exact ⟨mem126.2 (.inr ⟨v.b - 1, by omega, by omega, by omega, e⟩), by omega⟩
      · have b : v.b = v.a + 1 := congrArg Node.b e
        obtain rfl : x = v.a := by omega
        exact ⟨mem126.2 (.inl e), rfl⟩
    refine ⟨?_, hv.2⟩
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 ((List.find?_isSome (p := fun w => inner w && slot w == slot v)).2
      ⟨v, hv.1, by simp [ad.1]⟩)
    have q := List.find?_some hu
    simp only [Bool.and_eq_true, beq_iff_eq] at q
    have s := slot_inj (List.mem_of_find?_eq_some hu) hv.1 q.1 ad.1
    rw [List.getElem?_map, List.getElem?_range s.1, Option.map_some, hu, s.2 q.2]; rfl
  · have m := table126.facts.1.mem x v hv
    unfold name
    split_ifs with i
    · show (inner v && (v == S126.cl (v.b - 1) || v == S126.unit v.a) && decide (v.a ≤ x ∧ x < v.b)) = true
      simp only [i, Bool.true_and, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
      refine ⟨?_, m⟩
      rcases mem126.1 hv with rfl | ⟨y, -, -, -, rfl⟩
      exacts [.inr rfl, .inl rfl]
    · refine decide_eq_true (?_ : 126 * (v.a / 126) ≤ x ∧ x < 126 * (v.a / 126 + 1))
      simp only [inner, bne_iff_ne, ne_eq, not_not] at i
      rcases mem126.1 hv with rfl | ⟨y, a, b, d, rfl⟩
      · simp [ofCa] at i
      · have := ca126 y
        simp only [ofCa, clOf] at i ⊢; omega

theorem ticks {Node Pay : Type} [DecidableEq Node] (P : Params Note Node Pay Key CK) (l) : ∀ k (st : State Note Node Pay Key CK), st.win = [] →
    run P st (List.replicate k .tick ++ l) = run P { st with t := st.t + k } l
  | 0, _, _ => rfl
  | k + 1, st, w => by
      rw [List.replicate_succ, List.cons_append, run, step, Option.bind_some, ticks P l k _ (by simp [w])]
      simp only [w, List.filter_nil, Nat.add_assoc, Nat.add_comm 1]
/-- The design accepts a spend: a note of epoch 0, at anchor 7,680 in block 7,682, with a cover of seven records that holds
the tile of epoch 0, a dummy slot and two outputs.  When validators build every tile, the frontier there is 1 and the
design refuses the spend without the tile. -/
theorem design_spends (h : Chain S126 B c) (birth : Note → Nat) (p : Note → Nat → Id) (r : Note → Node → Lab) (kE : Id → Key)
    (kI : Option Lab → Id → Key) (ck : Note → Nat → Nat → CK) (n o o' : Note) (b : birth n = 0) (bo : birth o = 1 ∧ birth o' = 1)
    (d : Id) (ls : List Lab) (hd : d ≠ p n 0) :
    let T : Rec (Nat ⊕ Node) Key := ⟨.inr ⟨0, 1, 0⟩, 0, 1, []⟩
    let Z : Rec (Nat ⊕ Node) Key := ⟨.inl 0, 2 ^ 63, 0, []⟩
    let go := fun used => run (design c birth p r kE kI ck).params init (.mint n :: (List.replicate 7680 .tick ++
      [.admit T, .cover (T :: List.replicate 6 Z), .tick, .tick, .tx [⟨7680, none, none, 0,
        [.spend ⟨n, .root 0, (T, used) :: List.replicate 6 (Z, false), 7680⟩, .dummy (d, ls, none)], [.note o, .note o']⟩]]))
    (go true).isSome ∧ ((∀ t, ∀ y < Uof t, S126.cl y ∈ (B t).avail) → go false = none) := by
  have f : f0 c 7680 ≤ 1 := (frontier table126 h).2 7680
  have a : (inner ⟨0, 1, 0⟩ && ((⟨0, 1, 0⟩ : Node) == S126.cl 0 || (⟨0, 1, 0⟩ : Node) == S126.unit 0)) = true := by decide +kernel
  intro T Z go
  suffices (go true).isSome ∧ (f0 c 7680 = 1 → go false = none) from this.imp_right fun k all =>
    k ((built table126 h all _).1.trans ((h.ok _).2.trans (by decide)))
  have m : step (design c birth p r kE kI ck).params init (.mint n) = some ⟨0, [], [], [], [], [(n, 0)], [], []⟩ :=
    if_pos (c := (design c birth p r kE kI ck).params.birth n = (design c birth p r kE kI ck).params.ep 0) b
  have e : ∀ l, run (design c birth p r kE kI ck).params init (.mint n :: (List.replicate 7680 .tick ++ l))
      = run (design c birth p r kE kI ck).params ⟨0 + 7680, [], [], [], [], [(n, 0)], [], []⟩ l := fun l => by
    rw [run, m, Option.bind_some, ticks _ _ _ _ rfl]
  rw [show go true = _ from e _, show go false = _ from e _]
  clear e m go
  have t : tileOK (design c birth p r kE kI ck).params ⟨0 + 7680, [], [], [], [], [(n, 0)], [], []⟩ T :=
    ⟨fun x (hx : x < 1) _ => by obtain rfl : x = 0 := by omega
                                exact Bool.and_eq_true_iff.2 ⟨a, rfl⟩, (by decide : 1 ≤ (0 + 7680 - 512) / 4096), nofun⟩
  have g : (design c birth p r kE kI ck).params.f 7680 = f0 c 7680 :=
    (congrArg (max (f0 c 7680)) (if_pos (by decide : 7680 / 4096 / 126 = 0))).trans (Nat.max_zero _)
  have l : (design c birth p r kE kI ck).params.lo 7682 ≤ 7680 := (by decide : 7682 - 512 ≤ 7680)
  have bo : (design c birth p r kE kI ck).params.birth o = (design c birth p r kE kI ck).params.ep 7682 ∧
      (design c birth p r kE kI ck).params.birth o' = (design c birth p r kE kI ck).params.ep 7682 :=
    ⟨bo.1.trans (by decide : 1 = 7682 / 4096), bo.2.trans (by decide : 1 = 7682 / 4096)⟩
  have cf : let P := (design c birth p r kE kI ck).params
      P.conf ((d, ls, none), P.ep 7680) (P.pub n (P.ep 7680), P.ep 7680) = false := by
    intro P
    rw [show P.ep 7680 = 1 from (by decide : 7680 / 4096 = 1)]
    have q : (P.pub n 1).2.2 = none :=
      if_neg (t := some (p n (1 / 126 + 1))) (by decide : ¬ 126 * (1 / 126 + 1) - 3 ≤ 1)
    have q' : (P.pub n 1).1 = p n 0 := rfl
    generalize P.pub n 1 = y at q q'
    obtain ⟨_, _, _⟩ := y
    cases q; cases q'
    show ([(1 / 126, d)].any fun x => [(1 / 126, p n 0)].any fun y => (true || decide (x.1 = y.1)) && decide (x.2 = y.2)) = false
    simp [hd]
  have b : (design c birth p r kE kI ck).params.birth n = 0 := b
  have ru : (design c birth p r kE kI ck).params.rule = .inOrder := rfl
  generalize (design c birth p r kE kI ck).params = P at *
  simp -implicitDefEqProofs only [run, step, if_pos t, Option.bind_some]
  simp +contextual [T, Z, isNull, portOK, chain, partOK, slotsOK, slotOK, witOK, srcOK, srcC, NoDoubleSpend.ptr, file, file1, entry,
    outOK, List.replicate, b, bo, cf, f, g, l, ru]
#print axioms design_spends
#print axioms design_ok
#print axioms chain_exists
#print axioms listed_closed
#print axioms frontier
#print axioms unit_listed
#print axioms era_listed
#print axioms default_chain
#print axioms listed_ok
end Glue
