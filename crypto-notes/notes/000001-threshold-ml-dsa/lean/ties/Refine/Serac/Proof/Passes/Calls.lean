import Refine.Serac.Proof.Joined.Scripts
import Refine.Serac.Proof.Passes.Rounds
import Refine.Serac.Statement.Programs
import Refine.NunatakCores.Proof.Layout.Tools
import Refine.SeedEngine.Proof.Program.Closed.Passes
/-! # On one slot, the calls of a program with no tie are not refused -/
noncomputable section
namespace Refine.Serac.Proof.Pass
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Build Classical
open seed_engine.program (Plan Program Wire Public Form Op Line)
open Refine.NunatakCores (Build Build.call Build.act Build.look Build.turn Build.source Build.given Build.open Build.product word32 gates)
open Refine.NunatakCores.Proof (spec_of_eq call_eq act_eq Counted Steady)
open Refine.NunatakCores.Proof.Pass (Deep)
open nunatak_cores.circuit (Builder)

/-- The wires whose low bits are read. -/
def lowOf : Op → Option ℕ | .Low a => some a.val | _ => none
def lows (c : Builder) : List ℕ := (c.P.nodes.val.map (·.op)).filterMap lowOf
/-- The line opens a square, or reads bits and given wires alone. -/
def Spares (P : Plan) (L : Line) : Prop := (L.public.isSome ∧ ∃ x, L.form.products.val = [(x, x)] ∧ L.form.linear = some x ∧ L.form.star = none) ∨
  ∀ w ∈ reads L.form, (node P w).ring = .Bit ∨ (node P w).op = .Given
structure Fine (c : Builder) : Prop where
  ok : c.program.refused = false
  one : c.P.terms.slots.val = 1 ∧ c.program.wide = none
  sets : c.P.parties.preparers = c.wide ∧ 2 * c.P.terms.f.val < card c.wide
  untied : c.P.ties.val = [] ∧ c.P.numbers.val = []
  zero : .Zero ∉ c.P.nodes.val.map (·.op)
  lows : (lows c).Nodup ∧ ∀ w ∈ lows c, w < c.P.nodes.val.length ∧ (node c.P w).ring ≠ .Bit ∧ (node c.P w).op ≠ .Given
  lines : ∀ L ∈ c.P.lines.val, Spares c.P L
/-- The size is n at most, and each round has added 33,040 to n. -/
def Good (c : Builder) (n : ℕ) : Prop := (∃ k ≤ n, Built c.program k ∧ Deep (n / 33040) c.program) ∧ Fine c
/-- c' goes on from c, and reads the low bits of the wires l too. -/
structure Adds (l : List ℕ) (c c' : Builder) : Prop where
  ext : Extends c.program c'.program
  wide : c'.wide = c.wide
  units : ∀ r < c.P.regions.val.length, (region c'.P r).unit = (region c.P r).unit
  lows : lows c' = lows c ++ l
abbrev Same := Adds []
def More (c c' : Builder) : Prop := ∃ l, Adds l c c'
/-- A wire that forms may read. -/
def Clear (c : Builder) (w : Wire) (ring : Ring) (k : ℕ) : Prop := Has c.program w.val ∧ IsWire c.P w.val ring k ∧ (node c.P w.val).sealed = false
/-- A source modulo 2^b. -/
def Drawn (c : Builder) (w : Wire) (k : ℕ) : Prop := ∃ b, Clear c w (.Z b) k ∧
  ∃ r i y, (node c.P w.val).op = .Drawn r i ∧ r.val < c.P.regions.val.length ∧ (region c.P r.val).unit = .Number y
def Gift (c : Builder) (w : Wire) (b : Usize) (k : ℕ) : Prop := Clear c w (.Z b) k ∧ (node c.P w.val).op = .Given
/-- The panel U has more than m f members. -/
def Seats (c : Builder) (U : U32) (m : ℕ) : Prop := m * c.P.terms.f.val < card U ∧ Within U c.wide

variable {c c' d : Builder} {l l' : List ℕ} {n k K : ℕ} {w : Wire} {ring : Ring}
theorem Adds.refl (c : Builder) : Same c c := ⟨.refl _, rfl, fun _ _ => rfl, by simp⟩
theorem Adds.trans (a : Adds l c c') (b : Adds l' c' d) : Adds (l ++ l') c d :=
  ⟨a.ext.trans b.ext, b.wide.trans a.wide, fun r h => (b.units r (h.trans_le a.ext.regions.1)).trans (a.units r h), by rw [b.lows, a.lows, List.append_assoc]⟩
theorem Adds.more (a : Adds l c c') : More c c' := ⟨l, a⟩
theorem More.trans (a : More c c') (b : More c' d) : More c d := let ⟨_, a⟩ := a; let ⟨_, b⟩ := b; ⟨_, a.trans b⟩
theorem Good.mono (h : Good c n) {m} (hm : n ≤ m) : Good c m := 
  let ⟨⟨k, a, b, d⟩, f⟩ := h; ⟨⟨k, a.trans hm, b, d.mono (Nat.div_le_div_right hm)⟩, f⟩
theorem same : Counted Good Same := ⟨.refl, Adds.trans, fun h e => h.mono e⟩
theorem more : Counted Good More := ⟨fun c => (Adds.refl c).more, More.trans, fun h e => h.mono e⟩
theorem Clear.later (h : Clear c w ring k) (e : More c c') : Clear c' w ring k :=
  let ⟨_, e⟩ := e; let x := e.ext.node h.1.1
  ⟨e.ext.has _ h.1, ⟨x.1, x.2.1.trans h.2.1.2.1, x.2.2.1 ▸ h.2.1.2.2⟩, x.2.2.2.2.2.2.1.trans h.2.2⟩
theorem Drawn.later (h : Drawn c w k) (e : More c c') : Drawn c' w k :=
  let ⟨b, h, r, i, y, o, u, v⟩ := h; let ⟨_, a⟩ := e
  ⟨b, h.later e, r, i, y, (a.ext.node h.1.1).2.2.2.2.2.2.2.1.trans o, u.trans_le a.ext.regions.1, (a.units _ u).trans v⟩
theorem Gift.later {b} (h : Gift c w b k) (e : More c c') : Gift c' w b k :=
  ⟨h.1.later e, let ⟨_, a⟩ := e; (a.ext.node h.1.1.1).2.2.2.2.2.2.2.1.trans h.2⟩
theorem Seats.later {U m} (h : Seats c U m) (e : More c c') : Seats c' U m := let ⟨_, a⟩ := e; ⟨a.ext.fixed.1 ▸ h.1, a.wide ▸ h.2⟩
theorem shown_later {u} (h : IsShown c.P u .Bit k) (e : More c c') : IsShown c'.P u .Bit k :=
  let ⟨_, a⟩ := e; (NunatakCores.Proof.grows_of_extends a.ext).isShown h
theorem Good.wide (h : Good c n) : Seats c c.wide 2 := ⟨h.2.sets.2, Nat.and_self _⟩
theorem Good.sound (h : Good c n) : ∃ k ≤ n, Sound c.program k := let ⟨k, a, b⟩ := h.1; ⟨k, a, b.1.sound⟩
theorem Good.slot (h : Good c n) {s : Usize} (hs : s.val < c.P.terms.slots.val) : s = c.program.slot := by
  obtain ⟨_, -, b⟩ := h.sound
  have := b.slot; have := h.2.one.1
  exact UScalar.eq_of_val_eq (by simp only [Builder.P] at *; omega)
theorem Good.here (h : Good c n) {w : ℕ} (hw : w < c.P.nodes.val.length) : (node c.P w).slot = c.program.slot :=
  let ⟨_, _, b⟩ := h.sound; h.slot (b.wire hw).2.2.2.1
theorem Good.bits (h : Good c n) (a : Clear c w .Bit k) {m : Usize} (e : m.val = k) : IsBits c.program w m :=
  ⟨a.2.1.2.1, UScalar.eq_of_val_eq (a.2.1.2.2.trans e.symm), .inr (h.here a.1.1)⟩
theorem units_grown {x : Program} {u y t s m} (hs : Sound c.program n) (e : x.plan.regions = vec (grownAs c.program u y t s m)) :
    ∀ r < c.P.regions.val.length, (region x.plan r).unit = (region c.P r).unit := fun r hr => by
  rw [show region x.plan r = (grownAs c.program u y t s m)[r]! by rw [region, e, hs.grownAs_val]]
  by_cases a : r = spotAs c.program u y t s
  · rw [a, grownAs_spot, beforeAs_old _ _ _ _ _ (a ▸ hr)]
  · rw [grownAs_other _ _ _ _ _ _ hr a]
/-- After a call that is not refused and adds wires with these ops. -/
theorem Good.next (h : Good c n) {x : Call} (ok : x.Ok c.program) (hk : x.cost c.program ≤ K) (hn : n + K < 2 ^ 31) (ops : List Op)
    (hx : May c.program x → ∀ j, Sound c.program j → j + K < 2 ^ 31 → let y := x.next c.program
      y.refused = false ∧ y.wide = c.program.wide ∧ (y.plan.ties = c.P.ties ∧ y.plan.numbers = c.P.numbers) ∧
      y.plan.nodes.val.map (·.op) = c.P.nodes.val.map (·.op) ++ ops ∧ (∀ r < c.P.regions.val.length, (region y.plan r).unit = (region c.P r).unit) ∧
      ∀ L ∈ y.plan.lines.val, L ∈ c.P.lines.val ∨ Spares c.P L ∧ ∀ w ∈ reads L.form, w < c.P.nodes.val.length)
    (hz : .Zero ∉ ops := by simp) (hl : ops.filterMap lowOf = [] ∨ ∃ a : Wire, ops.filterMap lowOf = [a.val] ∧ a.val ∉ lows c ∧ ∃ k, Drawn c a k := by simp [lowOf])
    (ht : Deep (n / 33040) c.program → Soon ((n + K) / 33040) c.program x := by exact fun _ => trivial) :
    May c.program x ∧ Good { c with program := x.next c.program } (n + K) ∧ Adds (ops.filterMap lowOf) c { c with program := x.next c.program } := by
  obtain ⟨⟨j, a, b, dp⟩, f⟩ := h
  have m : May c.program x := ⟨j, b, ok, by omega⟩
  obtain ⟨r, x1, x2, x3, x4, x5⟩ := hx m j b.sound (by omega)
  have e := m.extends
  have lo : lows { c with program := x.next c.program } = lows c ++ ops.filterMap lowOf := by simp only [lows, Builder.P, x3, List.filterMap_append]
  have old : ∀ w, w < c.P.nodes.val.length ∧ (node c.P w).ring ≠ .Bit ∧ (node c.P w).op ≠ .Given → w < (x.next c.program).plan.nodes.val.length ∧
      (node (x.next c.program).plan w).ring ≠ .Bit ∧ (node (x.next c.program).plan w).op ≠ .Given := fun w q =>
    let y := e.node q.1; ⟨y.1, y.2.1 ▸ q.2.1, y.2.2.2.2.2.2.2.1 ▸ q.2.2⟩
  refine ⟨m, ⟨⟨_, le_rfl, .call x b ok (by omega) hn, deep_next (dp.mono (by omega)) m (ht dp)⟩, r, ⟨e.fixed.1 ▸ f.one.1, x1.trans f.one.2⟩, ⟨e.fixed.2 ▸ f.sets.1, e.fixed.1 ▸ f.sets.2⟩,
    ⟨x2.1 ▸ f.untied.1, x2.2 ▸ f.untied.2⟩, by simpa only [Builder.P, x3, List.mem_append, not_or] using ⟨f.zero, hz⟩, ?_, fun L q => ?_⟩, e, rfl, x4, lo⟩
  · rw [lo]
    rcases hl with z | ⟨a, z, u, _, _, v, _, _, _, o, -⟩ <;> rw [z]
    · simpa using ⟨f.lows.1, fun w q => old w (f.lows.2 w q)⟩
    · refine ⟨List.nodup_append.2 ⟨f.lows.1, by simp, fun x q y m e => u (by rw [← List.mem_singleton.1 m, ← e]; exact q)⟩, fun w q => old w ?_⟩
      rcases List.mem_append.1 q with q | q
      · exact f.lows.2 w q
      · rw [List.mem_singleton.1 q, v.2.1.2.1, o]; exact ⟨v.1.1, nofun, nofun⟩
  · obtain ⟨s, t⟩ := (x5 L q).elim (fun q => ⟨f.lines L q, (b.sound.lines L q).2.2.2.2.1⟩) id
    exact s.imp_right fun s w hw => let y := e.node (t w hw); (s w hw).imp y.2.1.trans y.2.2.2.2.2.2.2.1.trans
theorem clear_of {x : Program} {y} (h : Made c.program x w y) (a : y.ring = ring) (b : y.count.val = k) (e : y.sealed = false := by rfl) :
    Clear { c with program := x } w ring k := ⟨h.has, ⟨h.has.1, by rw [h.node, a], by rw [h.node, b]⟩, (congrArg (·.sealed) h.node).trans e⟩
/-- A form whose wires have one ring and count. -/
theorem Good.sends (h : Good c n) {f : Form} {kind U m} (h0 : formWires f ≠ []) (hr : ring = .Bit ∨ ∃ b, ring = .Z b)
    (hw : ∀ w ∈ formWires f, ∃ a : Wire, w = a.val ∧ Clear c a ring k) (hU : Seats c U m) (hm : m = 2 ∨ m = 1 ∧ f.products.val = [] ∧ f.star = none)
    (hs : ∀ s ∈ f.star, ∃ p, (∃ b, ring = .Z b) ∧ 256 ∣ k ∧ Clear c s.1 ring (p * k) ∧ Clear c s.2 ring (256 * p)) :
    Named c.program f ∧ (head c.program f).ring = ring ∧ (head c.program f).count.val = k ∧ (head c.program f).slot = c.program.slot ∧
      Sendable c.program kind f U 0#usize ∧ U.val ≠ 0 ∧ Within U c.P.parties.preparers := by
  obtain ⟨a, ea, ra⟩ := hw (formWires f)[0]! (by cases e : formWires f <;> simp_all)
  have hd : head c.program f = node c.P a.val := by rw [← ea]; rfl
  have z : c.program.slot.val = 0 := by rw [← h.slot (s := 0#usize) (by simp [h.2.one.1])]; rfl
  refine ⟨⟨h0, fun w q => ?_⟩, hd ▸ ra.2.1.2.1, hd ▸ ra.2.1.2.2, hd ▸ h.here ra.1.1, ⟨fun w q => ?_, ?_, .inr (by rw [hd, h.here ra.1.1, z]), ?_, fun s q => ?_⟩,
    fun e => by simpa [card, e, members] using hU.1, h.2.sets.1 ▸ hU.2⟩
  · rcases List.mem_append.1 q with q | q
    · obtain ⟨b, rfl, y⟩ := hw w q; exact y.1
    · obtain ⟨s, e, q⟩ := List.mem_flatMap.1 q
      obtain ⟨_, -, -, u, v⟩ := hs s (Option.mem_toList.1 e)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at q
      rcases q with rfl | rfl; exacts [u.1, v.1]
  · obtain ⟨b, rfl, y⟩ := hw w q
    rw [hd, word_of_val]
    exact ⟨y.2.1.2.1.trans ra.2.1.2.1.symm, UScalar.eq_of_val_eq (y.2.1.2.2.trans ra.2.1.2.2.symm), .inr (h.here y.1.1),
      (h.here y.1.1).trans (h.here ra.1.1).symm, y.2.2⟩
  · have := hU.1
    unfold Panel
    rcases hm with rfl | ⟨rfl, u, v⟩
    · split <;> simp only [Builder.P] at * <;> omega
    · simpa [u, v] using this
  · rw [hd, ra.2.1.2.1]; rcases hr with rfl | ⟨_, rfl⟩ <;> simp [Build.Inner]
  · obtain ⟨p, u, v, x, y⟩ := hs s q
    rw [hd, ra.2.1.2.1, ra.2.1.2.2]
    refine ⟨⟨p, y.2.1, .inl ⟨u, v, x.2.1⟩⟩, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl | rfl); exacts [⟨.inr (h.here x.1.1), x.2.2⟩, ⟨.inr (h.here y.1.1), y.2.2⟩]
theorem Fine.once (f : Fine c) (hs : Sound c.program n) : ServeOnce c.P := fun s a y d w e => by
  have lt := (hs.steps s a).2.2.2.2 y d
  have m : node c.P y.val ∈ c.P.nodes.val := by simp [node, show y.val < c.P.nodes.val.length from lt]
  have mem : w.val ∈ Pass.lows c := List.mem_filterMap.2 ⟨_, List.mem_map_of_mem m, by rw [e]; rfl⟩
  refine ⟨?_, fun L q r => (f.lines L q).resolve_right fun z => ?_⟩
  · rw [← List.count_eq_one_of_mem f.lows.1 mem, Pass.lows, List.count_filterMap, List.countP_map, List.countP_eq_length_filter]
    congr 1
    refine List.filter_congr fun x _ => ?_
    cases q : x.op <;> simp [lowOf, q, UScalar.eq_equiv, Bool.beq_eq_decide_eq]
  · exact (z _ r).elim (f.lows.2 _ mem).2.1 (f.lows.2 _ mem).2.2
/-- finish takes the program. -/
theorem Good.finish (g : Good c n) (hn : n < 2 ^ 31) (hl : c.P.lines.val ≠ []) : (finish c.program).isSome := by
  obtain ⟨⟨j, -, h, dp⟩, f⟩ := g
  replace dp := dp.mono (m := 65000) (by omega)
  clear hn
  generalize j = n at h
  have lt := h.lt
  have once := f.once h.sound
  obtain ⟨i1, -, -, -, -, -, -, -, e1, -⟩ := linked_spec h
  unfold Build.finish closed
  rw [e1 f.untied.1] at i1 ⊢
  have w1 := weighedOf_le i1.1
  have wv : (weigh (Build.opening c.program)).plan.weighed.val = weighedOf (Build.opening c.program) := word_val (by omega)
  have ok2 : (weigh (Build.opening c.program)).refused = false :=
    (need_refused ..).2 ⟨f.ok, fun L a => ⟨h.reshaped f.ok L a, by simp [Build.opening, f.one.2]⟩⟩
  have x := checked_spec (c := weigh (Build.opening c.program)) (n := n + 2 ^ 20 + 200) ((weigh_inv i1).mono (by omega) (by omega)) (by omega) (by omega)
  have few := rounds_le dp (by omega) (by omega) x
  generalize checked (weigh (Build.opening c.program)) = d at *
  exact (congrArg Option.isSome (if_pos ⟨f.ok, by simp [f.untied.1, f.untied.2], (need_refused ..).2 ⟨x.passes ok2,
    .inl ⟨x.grown.ext.fixed.1 ▸ f.one.1, by omega⟩, folds_ne h f.ok hl x⟩, once, .inr ⟨fun y a e => f.zero (e ▸ List.mem_map_of_mem a), by simp [f.untied.1], .inl f.one.1⟩⟩)).trans rfl

/-! ## The calls -/
theorem one_more {x : Program} {y} (hs : Sound c.program n) (e : x.plan.nodes = snoc c.P.nodes y) :
    x.plan.nodes.val.map (·.op) = c.P.nodes.val.map (·.op) ++ [y.op] := by rw [e, hs.snoc_nodes, List.map_append]; rfl
theorem product_wires (a b : Wire) (e) : formWires (Build.product a b e) = [a.val, b.val] ++ e.toList.map (·.val) := NunatakCores.Proof.product_wires a b e
variable (W : Words64) (h : Good c n)
include h in
theorem gate_ok {x : Call} {g : Program → Result (Wire × Program)} {r : Wire × Program} {y} (ok : x.Ok c.program) (hk : x.cost c.program ≤ K)
    (hn : n + K < 2 ^ 31) (e : x.next c.program = r.2) (run : May c.program x → g c.program = .ok r) (op : Op) (ho : op ≠ .Zero ∧ lowOf op = none)
    (fr : ∃ b, r.2 = { c.program with plan.nodes := snoc c.P.nodes y, refused := b }) (hy : y.op = op)
    (eff : May c.program x → ∃ z, Made c.program r.2 r.1 z ∧ z.ring = .Bit ∧ z.count.val = k ∧ z.sealed = false ∧ r.2.refused = false)
    (ht : ∀ k, Soon k c.program x := by exact fun _ => trivial) :
    Build.call g c ⦃ w c' => Good c' (n + K) ∧ Same c c' ∧ Clear c' w .Bit k ⦄ := by
  obtain ⟨b, fr⟩ := fr
  obtain ⟨m, a, s⟩ := h.next ok hk hn [op] (fun m j hs _ => by
    rw [e]; exact ⟨(eff m).choose_spec.2.2.2.2, by rw [fr], by rw [fr]; exact ⟨rfl, rfl⟩, hy ▸ one_more hs (by rw [fr]), by rw [fr]; exact fun _ _ => rfl,
      by rw [fr]; exact fun _ => .inl⟩) (by simpa using ho.1.symm) (by simp [ho.2]) fun _ => ht _
  obtain ⟨z, u, z1, z2, z3, -⟩ := eff m
  rw [e] at a s
  exact spec_of_eq (call_eq (run m)) ⟨a, by simpa [ho.2] using s, clear_of u z1 z2 z3⟩
include W h
theorem keep_ok {M l e} (hk : 0 < k ∧ k ≤ M) (hM : 33040 ≤ M) (hn : n + (l.length + 3) * (M + 8) < 2 ^ 31) (h0 : l ≠ []) (hl : ∀ x ∈ l, Clear c x.1 .Bit k ∧ Clear c x.2 .Bit k)
    (he : ∀ a ∈ e, Clear c a .Bit k) : NunatakCores.Gate.keep gates l e c ⦃ w c' => Good c' (n + (l.length + 3) * (M + 8)) ∧ Same c c' ∧ Clear c' w .Bit k ⦄ := by
  have v : (vec l).val = l := vec_val (by nlinarith)
  have all : ∀ w ∈ formWires ⟨vec l, e, none⟩, ∃ a : Wire, w = a.val ∧ Clear c a .Bit k := by
    intro w hw
    simp only [formWires, v, List.mem_append, List.mem_flatMap, List.mem_map, Option.mem_toList] at hw
    rcases hw with ⟨x, hx, hw⟩ | ⟨x, hx, rfl⟩
    · simp at hw; rcases hw with rfl | rfl; exacts [⟨_, rfl, (hl x hx).1⟩, ⟨_, rfl, (hl x hx).2⟩]
    · exact ⟨x, rfl, he x hx⟩
  obtain ⟨f1, f2, f3, f4, f5⟩ := h.sends (kind := .Kept) (f := ⟨vec l, e, none⟩) (by cases l <;> simp_all [formWires]) (.inl rfl) all h.wide (.inl rfl) nofun
  obtain ⟨m, a, s⟩ := h.next (x := .keep ⟨vec l, e, none⟩ c.wide 0#usize) (K := (l.length + 3) * (M + 8)) f1
    (by have := NunatakCores.Proof.room_bit k
        simp only [Call.cost, f2, f3, v, starWires, Option.toList_none, List.flatMap_nil, List.map_nil, List.sum_nil, show (0#usize).val = 0 from rfl]
        nlinarith) hn [_, .Shown] (fun m j hs _ => by
      refine ⟨(keep_effect m).2.2.2 ⟨h.2.ok, f5.1, by rw [show (sends _ _ _ _ _).ring = _ from f2, slotOf_bit]; exact f4.symm, f3.symm ▸ hk.1, f5.2⟩,
        by simp only [Call.next, keep, addLine_wide, masked_wide, need_wide], ⟨m.linked.1, m.linked.2.1⟩, ?_,
        units_grown hs (by simp only [Call.next, keep, addLine_regions, masked_regions]; rfl), fun L q => ?_⟩
      · simp only [Call.next, keep, addLine_nodes, masked_nodes, need_plan, hs.snoc_two, List.map_append]; rfl
      · simp only [Call.next, keep, addLine_lines, masked_lines, need_plan] at q
        refine (NunatakCores.Proof.mem_snoc q).imp_right fun q => ?_
        subst q
        exact ⟨.inr fun w q => let ⟨_, a, b⟩ := all w (reads_none (f := ⟨vec l, e, none⟩) rfl ▸ q); .inl (a ▸ b.2.1.2.1), fun w q => (f1.2 w q).1⟩)
    (by simp [drawnNodeAs]) (by simp [drawnNodeAs, lowOf]) fun d => one_round d _ (by nlinarith)
  have x := clear_of (keep_effect m).1 f2 f3
  refine spec_of_eq (call_eq (f := (Program.keep · ⟨vec l, e, none⟩ c.wide 0#usize)) (((calls_holds W).2 _).2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ _ m)) ?_
  dsimp only [Call.next] at a s ⊢
  exact ⟨a, s, x⟩
omit h in
theorem summed {M : ℕ} (hk : 0 < k ∧ k ≤ M) (hM : 33040 ≤ M) :
    Joined.Summed sums Good Same (Clear · · .Bit k) (fun c u => IsShown c.P u.val .Bit k) (M + 8) := by
  have C := (calls_holds W).2
  refine ⟨⟨same, fun e a => a.later e.more, fun e a => shown_later a e.more, fun _ a => NunatakCores.Proof.ready_ok' W a.1.1, ?_, ?_, ?_, ?_,
    fun h hn h0 hl he => keep_ok W h hk hM hn h0 hl he⟩, ?_, by omega⟩
  · exact fun {c n a b} h hn ha hb => gate_ok h (x := .xor a b) (g := (Program.xor · a b)) ⟨ha.1, hb.1⟩ le_rfl hn rfl ((C _).2.2.2.2.2.2.2.1 _ _) (.Xor a b)
      ⟨nofun, rfl⟩ ⟨_, rfl⟩ rfl fun m => let ⟨_, _, x, y⟩ := xor_effect m
      ⟨_, x, rfl, ha.2.1.2.2, rfl, y.2 ⟨h.2.ok, h.bits ha ha.2.1.2.2, h.bits hb ha.2.1.2.2, ha.2.1.2.2.symm ▸ hk.1⟩⟩
  · exact fun {c n a} h hn ha => gate_ok h (x := .not a) (g := (Program.not · a)) ha.1 le_rfl hn rfl ((C _).2.2.2.2.2.2.2.2.1 _) (.Not a)
      ⟨nofun, rfl⟩ ⟨_, rfl⟩ rfl fun m => let ⟨x, y⟩ := not_effect m
      ⟨_, x, rfl, ha.2.1.2.2, rfl, y.2 ⟨h.2.ok, h.bits ha ha.2.1.2.2, ha.2.1.2.2.symm ▸ hk.1⟩⟩
  · exact fun {c n a p} h hn ha hp => gate_ok h (x := .and a p) (g := (Program.and · a p)) ⟨ha.1, hp.1⟩ le_rfl hn rfl ((C _).2.2.2.2.2.2.2.2.2.1 _ _)
      (.And a p) ⟨nofun, rfl⟩ ⟨_, rfl⟩ rfl fun m => let ⟨_, _, x, y⟩ := withPublic_effect (.And a p) (.inl m)
      ⟨_, x, rfl, hp.2.2.1, rfl, y.2 ⟨h.2.ok, h.bits ha hp.2.2.1, hp.2.1, hp.2.2.1.symm ▸ hk.1⟩⟩
  · exact fun {c n a p} h hn ha hp => gate_ok h (x := .flip a p) (g := (Program.flip · a p)) ⟨ha.1, hp.1⟩ le_rfl hn rfl ((C _).2.2.2.2.2.2.2.2.2.2.1 _ _)
      (.Flip a p) ⟨nofun, rfl⟩ ⟨_, rfl⟩ rfl fun m => let ⟨_, _, x, y⟩ := withPublic_effect (.Flip a p) (.inr m)
      ⟨_, x, rfl, hp.2.2.1, rfl, y.2 ⟨h.2.ok, h.bits ha hp.2.2.1, hp.2.1, hp.2.2.1.symm ▸ hk.1⟩⟩
  · intro c n l b h hn h0 hl
    have v : (vec l).slice.val = l := NunatakCores.Proof.slice_val (by omega)
    have e0 := (hl _ (show l[0]! ∈ l by cases l <;> simp_all)).2.1.2.2
    exact gate_ok h (x := .sumOf l b) (g := (Program.sum_of · (vec l).slice b)) ⟨h0, fun x a => (hl x a).1⟩ le_rfl hn rfl
      (fun m => ((C _).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (vec l).slice b (v.symm ▸ m)).trans (by rw [v])) (.Sum (vec l) b)
      ⟨nofun, rfl⟩ ⟨_, rfl⟩ rfl fun m => let ⟨_, _, _, _, _, _, x, y⟩ := sumOf_effect m
      ⟨_, x, rfl, e0, rfl, y.2 ⟨h.2.ok, fun x a => h.bits (hl x a) e0, e0.symm ▸ hk.1⟩⟩
theorem source_ok (k0 : 0 < k) (hn : n + (12 * k + 3) < 2 ^ 31) (hr : ring = .Bit ∨ ring = .K ∨ ring = .P ∨ ∃ b, ring = .Z b ∧ 1 ≤ b.val ∧ b.val ≤ 41) :
    Build.source .All ring k c ⦃ w c' => Good c' (n + (12 * k + 3)) ∧ Same c c' ∧ Clear c' w ring k ∧ c.P.nodes.val.length ≤ w.val ∧
      ((∃ b, ring = .Z b) → Drawn c' w k) ⦄ := by
  have v : (word k).val = k := word_val (by omega)
  have r : Build.RingOk ring ∧ room ring k ≤ 11 * k + 1 ∧ ¬ Build.Inner ring := by
    rcases hr with rfl | rfl | rfl | ⟨b, rfl, q⟩ <;> simp [Build.RingOk, PlainRing, WideRing, room, Build.Inner] <;> omega
  obtain ⟨m, a, s⟩ := h.next (x := .source .All ring (word k)) (K := 12 * k + 3) r.1 (by simp only [Call.cost, v]; omega) hn [_]
    (fun m j hs _ => ⟨(source_effect' m).choose_spec.2.2.2 ⟨h.2.ok, r.2.2, ⟨trivial, .inl rfl⟩, by omega⟩, rfl, ⟨rfl, rfl⟩, one_more hs rfl,
      units_grown hs rfl, fun _ => .inl⟩) (by simp [drawnNodeAs]) (by simp [drawnNodeAs, lowOf])
  obtain ⟨_, x, ⟨G, i, o, u, -⟩, -⟩ := source_effect' m
  obtain ⟨j, hs, -⟩ := m.sound
  refine spec_of_eq (call_eq (((calls_holds W).2 _).2.2.1 _ _ _ m)) ⟨a, s, clear_of x rfl v, x.new, fun ⟨b, e⟩ => ⟨b, clear_of x e v, G, i, ?_⟩⟩
  subst e
  have q : node (source .All (.Z b) (word k) c.program).2.plan (source .All (.Z b) (word k) c.program).1.val =
      drawnNode c.program .Source .All (.Z b) (word k) false := by
    show (snoc c.P.nodes _).val[(word c.P.nodes.val.length).val]! = _
    rw [hs.snoc_nodes, hs.word_nodes, getElem!_pos _ _ (by simp), List.getElem_concat_length rfl]; rfl
  obtain ⟨rfl, -⟩ := Op.Drawn.inj (o.symm.trans (congrArg (·.op) q))
  refine ⟨word (if b.val ≤ 16 then 2 else if b.val ≤ 32 then 4 else 8), o, u, ?_⟩
  show ((vec (grownAs c.program _ _ _ _ _)).val[(word _).val]!).unit = _
  rw [hs.grownAs_val, hs.spot_val]
  exact (congrArg (·.unit) (grownAs_spot ..)).trans (beforeAs_fields ..).2.2.1
theorem given_ok {b : Usize} {t} (k0 : 0 < k) (hn : n + (k + 33041 * t + 1) < 2 ^ 31) (hb : 1 ≤ b.val ∧ b.val ≤ 41) :
    Build.given (.Z b) k t 0 c ⦃ w c' => Good c' (n + (k + 33041 * t + 1)) ∧ Same c c' ∧ Gift c' w b k ⦄ := by
  have v : (word k).val = k := word_val (by omega)
  have u : (word t).val = t := word_val (by omega)
  obtain ⟨m, a, s⟩ := h.next (x := .given (.Z b) (word k) (word t) (word32 0)) (K := k + 33041 * t + 1) (ok_z hb) (by simp only [Call.cost, v, u]; omega) hn [.Given]
    (ht := fun _ => show (word t).val ≤ _ by omega)
    fun m j hs _ => ⟨(given_effect' m).2.2 ⟨h.2.ok, .inl rfl, by simp [Build.Inner], by omega⟩, rfl, ⟨rfl, rfl⟩, (one_more hs rfl).trans rfl, fun _ _ => rfl, fun _ => .inl⟩
  exact spec_of_eq (call_eq (((calls_holds W).2 _).2.2.2.2.1 _ _ _ _ m)) ⟨a, s, clear_of (given_effect' m).1 rfl v, congrArg (·.op) (given_effect' m).1.node⟩
theorem open_ok {f : Form} {b : Usize} {U m} (k0 : 0 < k) (h0 : formWires f ≠ []) (hw : ∀ w ∈ formWires f, ∃ a : Wire, w = a.val ∧ Clear c a (.Z b) k)
    (hU : Seats c (word32 U) m) (hm : m = 2 ∨ m = 1 ∧ f.products.val = [] ∧ f.star = none)
    (hs : ∀ s ∈ f.star, ∃ p ≤ 5, 256 ∣ k ∧ Clear c s.1 (.Z b) (p * k) ∧ Clear c s.2 (.Z b) (256 * p)) (hp : f.products.val.length ≤ 1)
    (sp : (∃ x, f.products.val = [(x, x)] ∧ f.linear = some x ∧ f.star = none) ∨ ∀ w ∈ reads f, (node c.P w).op = .Given)
    (hn : n + 20 * (k + 1800) < 2 ^ 31) : Build.open f U c ⦃ _u c' => Good c' (n + 20 * (k + 1800)) ∧ Same c c' ∧ c'.P.lines.val ≠ [] ⦄ := by
  obtain ⟨f1, f2, f3, -, f5⟩ := h.sends (kind := .Open) h0 (.inr ⟨b, rfl⟩) hw hU hm fun s q => let ⟨p, _, x⟩ := hs s q; ⟨p, ⟨b, rfl⟩, x⟩
  have st : ((starWires f).map fun w => (node c.P w).count.val).sum ≤ 5 * k + 1280 := by
    unfold starWires
    cases e : f.star with
    | none => simp
    | some s =>
      obtain ⟨p, l, -, u, v⟩ := hs s e
      have := Nat.mul_le_mul_right k l
      simp [u.2.1.2.2, v.2.1.2.2]; omega
  have : (f.products.val.length + 2) * (k + 1) ≤ 3 * (k + 1) := Nat.mul_le_mul_right _ (by omega)
  obtain ⟨m, a, s⟩ := h.next (x := .open f (word32 U) 0#usize) (K := 20 * (k + 1800)) f1
    (by simp only [Call.cost, f2, f3, room_z, show (0#usize).val = 0 from rfl, Builder.P] at *; omega) hn [] (ht := fun d => one_round d _ (by omega))
    fun m j hs _ => ⟨(open_effect m).2.2.2 ⟨h.2.ok, f5.1, f3.symm ▸ k0, f5.2⟩, rfl, ⟨rfl, rfl⟩, (List.append_nil _).symm, fun _ _ => rfl,
      fun L q => (NunatakCores.Proof.mem_snoc q).imp_right fun q => by
        subst q; exact ⟨sp.imp (fun x => ⟨rfl, x⟩) fun x w q => .inr (x w q), fun w q => (f1.2 w q).1⟩⟩
  obtain ⟨j, hs, -⟩ := m.sound
  exact spec_of_eq (call_eq (((calls_holds W).2 _).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ _ m)) ⟨a, s, fun e => by simpa using (hs.snoc_lines _).symm.trans e⟩
theorem square_ok {b : ℕ} (k0 : 0 < k) (hb : 1 ≤ b ∧ b ≤ 41) (hn : n + 40 * (k + 1800) < 2 ^ 31) : square c.wide.val b k c ⦃ x c' =>
    Good c' (n + 40 * (k + 1800)) ∧ Same c c' ∧ Drawn c' x.1 k ∧ c.P.nodes.val.length ≤ x.1.val ∧ c'.P.lines.val ≠ [] ⦄ := by
  have le : n + (12 * k + 3) + 20 * (k + 1800) ≤ n + 40 * (k + 1800) := by omega
  refine NunatakCores.Proof.seq (source_ok W h k0 (by omega) (.inr (.inr (.inr ⟨_, rfl, by rw [word_val (by omega)]; exact hb⟩)))) fun a d ⟨s, e, x, y, z⟩ => ?_
  have v : (Build.product a a (some a)).products.val = [(a, a)] := vec_val (by simp)
  refine NunatakCores.Proof.seq (open_ok W s (b := word b) k0 (by simp [product_wires]) (by simpa [product_wires] using ⟨a, rfl, x⟩)
    (by rw [word32, ← set_eq rfl, ← e.wide]; exact s.wide) (.inl rfl) nofun (by simp [v]) (.inl ⟨a, v, rfl, rfl⟩) (le.trans_lt hn)) ?_
  rintro _ d' ⟨s', e', l⟩
  exact .ret ⟨s'.mono le, e.trans e', (z ⟨_, rfl⟩).later e'.more, y, l⟩
theorem low_ok {a : Wire} (k0 : 0 < k) (hn : n + 1 < 2 ^ 31) (ha : Drawn c a k) (hl : a.val ∉ lows c) :
    Build.call (Program.low · a) c ⦃ w c' => Good c' (n + 1) ∧ Adds [a.val] c c' ∧ Clear c' w .Bit k ⦄ := by
  obtain ⟨b, x, -⟩ := id ha
  obtain ⟨m, s, e⟩ := h.next (x := .low a) (K := 1) x.1 le_rfl hn [.Low a] (fun m j hs _ => ⟨(low_effect m).2.2 ⟨h.2.ok,
    ⟨⟨b, x.2.1.2.1⟩, x.2.2, .inr (h.here x.1.1)⟩, x.2.1.2.2.symm ▸ k0⟩, rfl, ⟨rfl, rfl⟩, (one_more hs rfl).trans rfl, fun _ _ => rfl, fun _ => .inl⟩) (by simp)
    (.inr ⟨a, rfl, hl, _, ha⟩)
  exact spec_of_eq (call_eq (f := (Program.low · a)) (((calls_holds W).2 _).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1 _ m))
    ⟨s, e, clear_of (low_effect m).1 rfl x.2.1.2.2⟩
theorem under_ok {a b w : Wire} {e} (k0 : 0 < k) (hn : n + (4 * k + 33049) < 2 ^ 31) (ha : Clear c a .Bit k) (hb : Clear c b .Bit k) (he : ∀ x ∈ e, Clear c x .Bit k)
    (hw : Drawn c w k) (hl : w.val ∉ lows c) : Build.call (Program.keep_under · (Build.product a b e) (word32 c.wide.val) 0#usize w) c ⦃ x c' =>
      Good c' (n + (4 * k + 33049)) ∧ Adds [w.val] c c' ∧ x.2.val < c'.P.publics.val.length ⦄ := by
  obtain ⟨y, x, r, i, z, o, -, u⟩ := id hw
  have v : (Build.product a b e).products.val = [(a, b)] := vec_val (by simp)
  have all : ∀ w ∈ formWires (Build.product a b e), ∃ a : Wire, w = a.val ∧ Clear c a .Bit k := by
    simp only [product_wires, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map, Option.mem_toList]
    rintro _ ((rfl | rfl) | ⟨t, q, rfl⟩); exacts [⟨_, rfl, ha⟩, ⟨_, rfl, hb⟩, ⟨_, rfl, he t q⟩]
  rw [word32, ← set_eq rfl]
  obtain ⟨f1, f2, f3, f4, f5⟩ := h.sends (kind := .Kept) (by simp [product_wires]) (.inl rfl) all h.wide (.inl rfl) nofun
  obtain ⟨m, s, t⟩ := h.next (x := .keepUnder (Build.product a b e) c.wide 0#usize w) (K := 4 * k + 33049) ⟨f1, x.1⟩
    (by have := NunatakCores.Proof.room_bit k
        simp only [Call.cost, f2, f3, v, starWires, show (Build.product a b e).star = none from rfl, Option.toList_none, List.flatMap_nil, List.map_nil,
          List.sum_nil, show (0#usize).val = 0 from rfl, List.length_singleton]
        omega) hn [.Low w, .Shown] (fun m j hs _ => by
      obtain ⟨-, x2, -, -, x5, -⟩ := keepUnder_facts hs (Build.product a b e) c.wide 0#usize w
      have fr := keepUnder_frame c.program (Build.product a b e) c.wide 0#usize w
      refine ⟨(keepUnder_effect m).2.2.2.2.2 ⟨h.2.ok, ⟨f5.1, f2, UScalar.eq_of_val_eq (x.2.1.2.2.trans f3.symm), f4.symm, r, i, z, o, u⟩,
        ⟨⟨y, x.2.1.2.1⟩, x.2.2, .inr (h.here x.1.1)⟩, f3.symm ▸ k0, f5.2⟩, fr.2.2.2.2.2.2.2.2.2.2, ⟨fr.2.2.2.2.2.1, fr.2.2.2.2.2.2.1⟩,
        by simp only [Call.next, x2, List.map_append]; rfl, fun r _ => by simp only [Call.next, region, fr.2.2.1], fun L q => ?_⟩
      refine (List.mem_append.1 (x5 ▸ q)).imp_right fun q => ?_
      rw [List.mem_singleton.1 q]
      exact ⟨.inr fun w q => let ⟨_, u, v⟩ := all w (reads_none (f := Build.product a b e) rfl ▸ q); .inl (u ▸ v.2.1.2.1), fun w q => (f1.2 w q).1⟩) (by simp) (.inr ⟨w, rfl, hl, _, hw⟩)
    fun d => one_round d _ (by omega)
  exact spec_of_eq (call_eq (f := (Program.keep_under · (Build.product a b e) c.wide 0#usize w))
    (((calls_holds W).2 _).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2 _ _ _ _ m)) ⟨s, t, (keepUnder_effect m).2.1.2.1⟩
theorem up_ok (k0 : 0 < k) (hn : n + (2 * k + 4) < 2 ^ 31) :
    Build.call (Program.source_up · (word k)) c ⦃ _x c' => Good c' (n + (2 * k + 4)) ∧ Same c c' ⦄ := by
  have v : (word k).val = k := word_val (by omega)
  obtain ⟨m, s, e⟩ := h.next (x := .sourceUp (word k)) (K := 2 * k + 4) trivial (by simp only [Call.cost, v]; omega) hn [_, _] (fun m j hs _ => by
    obtain ⟨-, -, x3, x4, -, x6⟩ := twofold_lists hs (ring' := .P) ok_17 (word k) unit_up false true (by show j + (word k).val + _ + 1 < _; omega)
    obtain ⟨N, R, b, fr⟩ := twofold_frame c.program (word k) (.inl rfl)
    exact ⟨x6.2 ⟨h.2.ok, by omega⟩, by simp only [Call.next]; rw [fr], ⟨m.linked.1, m.linked.2.1⟩, (congrArg _ x3).trans (List.map_append ..), units_grown hs x4,
      fun L q => .inl (by simp only [Call.next] at q; rwa [fr] at q)⟩)
  exact spec_of_eq (call_eq (f := (Program.source_up · (word k))) (((calls_holds W).2 _).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.1 _ m)) ⟨s, e⟩
theorem down_ok (k0 : 0 < k) (hn : n + (2 * k + 4) < 2 ^ 31) :
    Build.call (Program.source_down · (word k)) c ⦃ _x c' => Good c' (n + (2 * k + 4)) ∧ Same c c' ⦄ := by
  have v : (word k).val = k := word_val (by omega)
  obtain ⟨m, s, e⟩ := h.next (x := .sourceDown (word k)) (K := 2 * k + 4) trivial (by simp only [Call.cost, v]; omega) hn [_, _] (fun m j hs _ => by
    obtain ⟨-, -, x3, x4, -, x6⟩ := twofold_lists hs (ring' := zRing 41) ok_p (word k) unit_down true false (by show j + (word k).val + _ + 1 < _; omega)
    obtain ⟨N, R, b, fr⟩ := twofold_frame c.program (word k) (.inr (.inl rfl))
    exact ⟨x6.2 ⟨h.2.ok, by omega⟩, by simp only [Call.next]; rw [fr], ⟨m.linked.1, m.linked.2.1⟩, (congrArg _ x3).trans (List.map_append ..), units_grown hs x4,
      fun L q => .inl (by simp only [Call.next] at q; rwa [fr] at q)⟩)
  exact spec_of_eq (call_eq (f := (Program.source_down · (word k))) (((calls_holds W).2 _).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.1 _ m)) ⟨s, e⟩
theorem public_ok {t : Usize} (hn : n + (k + 33041 * t.val + 1) < 2 ^ 31) : Build.call (Program.given_public · (word k) t) c ⦃ u c' =>
    Good c' (n + (k + 33041 * t.val + 1)) ∧ Same c c' ∧ IsShown c'.P u.val .Bit k ⦄ := by
  have v : (word k).val = k := word_val (by omega)
  obtain ⟨m, s, e⟩ := h.next (x := .givenPublic (word k) t) (K := k + 33041 * t.val + 1) trivial (by simp only [Call.cost, v]; omega) hn []
    (ht := fun _ => show t.val ≤ _ by omega)
    fun _ _ _ _ => ⟨h.2.ok, rfl, ⟨rfl, rfl⟩, (List.append_nil _).symm, fun _ _ => rfl, fun _ => .inl⟩
  exact spec_of_eq (call_eq (((calls_holds W).2 _).2.2.2.2.2.2.1 _ _ m)) ⟨s, e,
    let x := NunatakCores.Proof.told_shown (givenPublic_effect m).1; ⟨x.1, x.2.1, x.2.2.1.trans v, x.2.2.2⟩⟩
theorem output_ok (hn : n + 1 < 2 ^ 31) (hw : Clear c w ring k) : Build.act (Program.output · w) c ⦃ _a c' => Good c' (n + 1) ∧ Same c c' ⦄ := by
  obtain ⟨m, s, e⟩ := h.next (x := .output w) (K := 1) hw.1 le_rfl hn [] fun _ j hs _ => ⟨h.2.ok, rfl, ⟨rfl, rfl⟩, by
    have := hs.nodes_lt
    have l : w.val < c.program.plan.nodes.val.length := hw.1.1
    simp only [Call.next, output, List.append_nil]
    rw [vec_val (by simp; omega), List.map_set]
    exact List.ext_getElem (by simp) fun i _ _ => by rw [List.getElem_set]; split <;> simp_all [wire, node], fun _ _ => rfl, fun _ => .inl⟩
  exact spec_of_eq (act_eq (((calls_holds W).2 _).2.1 _ m)) ⟨s, e⟩
theorem turn_ok (hn : n + 1 < 2 ^ 31) : Build.turn 0 c ⦃ _a c' => Good c' (n + 1) ∧ Same c c' ⦄ := by
  obtain ⟨m, s, e⟩ := h.next (x := .turnTo (word 0)) (K := 1) (by show (word 0).val < _; rw [word_val (by norm_num), h.2.one.1]; norm_num) le_rfl hn []
    fun _ _ _ _ => ⟨h.2.ok, rfl, ⟨rfl, rfl⟩, (List.append_nil _).symm, fun _ _ => rfl, fun _ => .inl⟩
  exact spec_of_eq (act_eq (((calls_holds W).2 _).1 _ m)) ⟨s, e⟩
theorem ready_ok {u : Public} (hu : u.val < c.P.publics.val.length) : Build.look (Program.ready_public · u) c ⦃ a c' => a ≤ n / 33040 ∧ c' = c ⦄ := by
  obtain ⟨j, l, -, hs⟩ := h.1
  simp only [Build.look, ((calls_holds W).2 c.program).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 u hu, bind_tc_ok]
  exact .ret ⟨hs.shown _, rfl⟩

end Refine.Serac.Proof.Pass
