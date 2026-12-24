import Refine.FrazilRobust.Proof.Safe.Plans.Facts
import Refine.SeedEngineFirm.Statement.Rest
import Rust.Std.Spec
/-! # A firm program while it grows -/
noncomputable section
namespace Refine.RobustPlans
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Refine.SeedEngine Refine.SeedEngine.Batch Classical
open seed_engine.program (Plan Program Wire Public Form Node Shown Step Region Line)
open Refine.SeedEngine.Batch.Build (word vec snoc most card)
open Refine.SeedEngineFirm (span)
open Refine.SeedEngineFirm.Builder (Built May Call)
variable {c c' c'' : Program} {n m : ℕ} {α β : Type}

/-- The claims on the builder that these proofs read. -/
structure Engine : Prop where
  starts : SeedEngineFirm.Builder.Starts
  first : SeedEngineFirm.Builder.FirstCalls
  later : SeedEngineFirm.Builder.LaterCalls
  firm : SeedEngineFirm.Builder.FirmCalls
  finishes : SeedEngineFirm.Builder.Finishes
  closes : SeedEngineFirm.Builder.Closes
  grown : SeedEngineFirm.Builder.Grown
  getters : SeedEngineFirm.Getters

/-! ## Words and lists -/
theorem vec_val {l : List α} (h : l.length < 2 ^ 32) : (vec l).val = l := by
  have : l.length ≤ Usize.max := by scalar_tac
  simp [Build.vec, this]
theorem snoc_val {v : alloc.vec.Vec α} {x : α} (h : v.val.length + 1 < 2 ^ 32) : (snoc v x).val = v.val ++ [x] := vec_val (by simpa using h)
@[simp] theorem nil_val : (vec ([] : List α)).val = [] := vec_val (by simp)
theorem wval {n : ℕ} (h : n < 2 ^ 32) : (word n).val = n := by
  have := System.Platform.numBits_eq
  show (BitVec.ofNat _ n).toNat = n
  rw [BitVec.toNat_ofNat]
  refine Nat.mod_eq_of_lt (h.trans_le (Nat.pow_le_pow_right (by norm_num) ?_))
  show 32 ≤ System.Platform.numBits
  omega
theorem wval_le (n : ℕ) : (word n).val ≤ n := Nat.mod_le ..
theorem word_self (w : Usize) : word w.val = w := UScalar.eq_of_val_eq (by
  show (BitVec.ofNat _ w.bv.toNat).toNat = w.bv.toNat
  simp)
theorem set_self (U : U32) : Build.set U.val = U := UScalar.eq_of_val_eq (by
  show (BitVec.ofNat _ U.bv.toNat).toNat = U.bv.toNat
  simp)
theorem prefix_get [Inhabited α] {a b : List α} (h : a <+: b) {i : ℕ} (hi : i < a.length) : i < b.length ∧ b[i]! = a[i]! := by
  obtain ⟨t, rfl⟩ := h
  exact ⟨by simp; omega, by simp [List.getElem?_append_left hi]⟩
theorem bang_mem [Inhabited α] {l : List α} {i : ℕ} (h : i < l.length) : l[i]! ∈ l := by
  rw [getElem!_pos l i h]; exact List.getElem_mem h
theorem bang_of [Inhabited α] {l : List α} {x : α} (h : x ∈ l) : ∃ i < l.length, l[i]! = x :=
  let ⟨i, hi, e⟩ := List.getElem_of_mem h; ⟨i, hi, (getElem!_pos l i hi).trans e⟩
theorem most_le {l : List ℕ} {t : ℕ} (h : ∀ x ∈ l, x ≤ t) : most l ≤ t := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih => exact max_le (h a (by simp)) (ih fun x hx => h x (by simp [hx]))
theorem le_most {l : List ℕ} {x : ℕ} (h : x ∈ l) : x ≤ most l := by
  induction l with
  | nil => cases h
  | cons a l ih => exact (List.mem_cons.1 h).elim (fun e => e ▸ le_max_left ..) fun m => (ih m).trans (le_max_right ..)
theorem most_map {l : List α} {f : α → ℕ} {t : ℕ} (h : ∀ x ∈ l, f x ≤ t) : most (l.map f) ≤ t :=
  most_le fun _ m => let ⟨x, a, e⟩ := List.mem_map.1 m; e ▸ h x a
theorem need_ok {p : Prop} : (Build.need c p).refused = false ↔ c.refused = false ∧ p := by simp [Build.need]
theorem of_eq {x : Result α} {a : α} {Q : α → Prop} (e : x = ok a) (h : Q a) : x ⦃ Q ⦄ := by rw [e]; exact .ret h
theorem then_spec {C : Type} {x : StateT C Result α} {f : α → StateT C Result β} {c : C} {P : α → C → Prop} {Q : β × C → Prop}
    (h : x c ⦃ a d => P a d ⦄) (k : ∀ a d, P a d → f a d ⦃ r => Q r ⦄) : (x >>= f) c ⦃ r => Q r ⦄ :=
  spec_bind (m := x c) h fun ⟨a, d⟩ p => k a d p
theorem map_spec {C : Type} {x : StateT C Result α} {f : α → β} {c : C} {P : α → C → Prop} {Q : β × C → Prop}
    (h : x c ⦃ a d => P a d ⦄) (k : ∀ a d, P a d → Q (f a, d)) : (f <$> x) c ⦃ r => Q r ⦄ :=
  spec_bind (m := x c) h fun ⟨a, d⟩ p => .ret (k a d p)

/-! ## What calls keep and add -/
/-- The program without its lists, its slot and its refusal. -/
def shell (c : Program) : Program := { c with
  plan.nodes := vec [], plan.publics := vec [], plan.steps := vec [], plan.lines := vec [], plan.regions := vec [], plan.seals := none
  slot := 0#usize, refused := false }
/-- The last round of a place. -/
def top (P : Plan) : ℕ := most (P.steps.val.map (·.round.val))
/-- Regions take all sets in one slot under the present name, and a run has no source. -/
def Zoned (c : Program) : Prop := ∀ G ∈ c.plan.regions.val, G.family = .All ∧ G.also.val = 0 ∧ G.«name» = c.«name» ∧
  (G.stream = .Mask ∨ G.stream = .Blind ∨ G.stream = .Source ∧ c.plan.run = false)
def Units (P P' : Plan) : Prop := P'.regions.val.length ≤ P.regions.val.length + 1 ∧ ∀ r < P.regions.val.length,
  r < P'.regions.val.length ∧ (region P' r).stream = (region P r).stream ∧ (region P' r).unit = (region P r).unit
/-- P' keeps the parts of P. -/
structure Grows (P P' : Plan) : Prop where
  node : ∀ w < P.nodes.val.length, w < P'.nodes.val.length ∧ node P' w = { node P w with output := (node P' w).output }
  steps : P.steps.val <+: P'.steps.val
  publics : P.publics.val <+: P'.publics.val
  region : ∀ r < P.regions.val.length, r < P'.regions.val.length ∧ (region P' r).stream = (region P r).stream
theorem Grows.refl (P : Plan) : Grows P P := ⟨fun _ h => ⟨h, rfl⟩, List.prefix_rfl, List.prefix_rfl, fun _ h => ⟨h, rfl⟩⟩
theorem Grows.trans {P Q R : Plan} (a : Grows P Q) (b : Grows Q R) : Grows P R :=
  ⟨fun w h => let ⟨x, y⟩ := a.node w h; let ⟨z, u⟩ := b.node w x; ⟨z, by rw [u, y]⟩, a.steps.trans b.steps, a.publics.trans b.publics,
    fun r h => let ⟨x, y⟩ := a.region r h; let ⟨z, u⟩ := b.region r x; ⟨z, u.trans y⟩⟩
section
variable {P P' : Plan} (g : Grows P P')
include g
theorem Grows.le : P.nodes.val.length ≤ P'.nodes.val.length := le_of_forall_lt fun _ h => (g.node _ h).1
theorem Grows.isWire {w r k} (h : IsWire P w r k) : IsWire P' w r k := by
  obtain ⟨a, b, d⟩ := h; obtain ⟨x, y⟩ := g.node w a; exact ⟨x, by rw [y]; exact b, by rw [y]; exact d⟩
theorem Grows.op {w} (h : w < P.nodes.val.length) : (Batch.node P' w).op = (Batch.node P w).op := by rw [(g.node w h).2]
theorem Grows.ready {w} (h : w < P.nodes.val.length) : (Batch.node P' w).ready = (Batch.node P w).ready := by rw [(g.node w h).2]
theorem Grows.slot {w} (h : w < P.nodes.val.length) : (Batch.node P' w).slot = (Batch.node P w).slot := by rw [(g.node w h).2]
theorem Grows.shown {u} (h : u < P.publics.val.length) : u < P'.publics.val.length ∧ shown P' u = shown P u := prefix_get g.publics h
theorem Grows.isShown {u r k} (h : IsShown P u r k) : IsShown P' u r k := by
  obtain ⟨x, y⟩ := g.shown h.1; exact ⟨x, by rw [y]; exact h.2⟩
theorem Grows.top : top P ≤ top P' := most_map fun _ m => le_most (List.mem_map_of_mem (g.steps.subset m))
end
/-- c' has these wires, public vectors, places and lines more. -/
structure Adds (c c' : Program) (ns : List Node) (us : List Shown) (ss : List Step) (ls : List Line) : Prop where
  nodes : c'.plan.nodes.val = c.plan.nodes.val ++ ns
  publics : c'.plan.publics.val = c.plan.publics.val ++ us
  steps : c'.plan.steps.val = c.plan.steps.val ++ ss
  lines : c'.plan.lines.val = c.plan.lines.val ++ ls
  same : shell c' = shell c ∧ c'.slot = c.slot
  units : Units c.plan c'.plan ∧ (Zoned c → Zoned c')
theorem units_refl (P : Plan) : Units P P := ⟨Nat.le_succ _, fun _ h => ⟨h, rfl, rfl⟩⟩
section
variable {ns us ss ls} (A : Adds c c' ns us ss ls)
include A
theorem Adds.old {w} (h : w < c.plan.nodes.val.length) : node c'.plan w = node c.plan w := by simp [node, A.nodes, List.getElem?_append_left h]
theorem Adds.new {i} (h : i < ns.length) : node c'.plan (c.plan.nodes.val.length + i) = ns[i] := by
  simp [node, A.nodes, h]
theorem Adds.grows : Grows c.plan c'.plan :=
  ⟨fun w h => ⟨by simp [A.nodes]; omega, by rw [A.old h]⟩, A.steps ▸ List.prefix_append .., A.publics ▸ List.prefix_append ..,
    fun r h => ⟨(A.units.1.2 r h).1, (A.units.1.2 r h).2.1⟩⟩
/-- The same call inside a change of packing. -/
theorem Adds.packed {b p on} (e : c = { Build.need b p with packs := on }) : Adds b { c' with packs := b.packs } ns us ss ls := by
  subst e
  exact ⟨A.nodes, A.publics, A.steps, A.lines, ⟨congrArg (fun x : Program => { x with packs := b.packs }) A.same.1, A.same.2⟩, A.units⟩
theorem Adds.line (hl : c'.plan.lines.val.length + 1 < 2 ^ 32) (ring count f w u s r) : Adds c (Build.addLine ring count f w u s r c') ns us ss
    (ls ++ [⟨ring, count, f, w, u, s, Build.ruled r, none, vec [], 0#usize⟩]) :=
  ⟨A.nodes, A.publics, A.steps, (snoc_val hl).trans (by rw [A.lines, List.append_assoc]), A.same, A.units⟩
theorem Adds.needs {b p} (e : c = Build.need b p) : Adds b c' ns us ss ls := by
  subst e; exact ⟨A.nodes, A.publics, A.steps, A.lines, A.same, A.units⟩
theorem Adds.addNode (hl : c'.plan.nodes.val.length + 1 < 2 ^ 32) (x) : Adds c (Build.addNode x c').2 (ns ++ [x]) us ss ls :=
  ⟨(snoc_val hl).trans (by rw [A.nodes, List.append_assoc]), A.publics, A.steps, A.lines, A.same, A.units⟩
theorem Adds.addTold (hl : c'.plan.publics.val.length + 1 < 2 ^ 32) (hs : c'.plan.steps.val.length + 1 < 2 ^ 32) (s : Step) :
    Adds c (Build.told s c').2 ns (us ++ [⟨s.ring, s.count, s.round, false⟩]) (ss ++ [{ s with «public» := some (word c'.plan.publics.val.length) }]) ls :=
  ⟨A.nodes, (snoc_val hl).trans (by rw [A.publics, List.append_assoc]), (snoc_val hs).trans (by rw [A.steps, List.append_assoc]), A.lines, A.same, A.units⟩
end
/-- All lists are short. -/
def Short (c : Program) : Prop := c.plan.nodes.val.length < 2 ^ 31 ∧ c.plan.publics.val.length < 2 ^ 31 ∧ c.plan.steps.val.length < 2 ^ 31 ∧
  c.plan.lines.val.length < 2 ^ 31 ∧ c.plan.regions.val.length < 2 ^ 31
theorem node_adds (h : Short c) (x : Node) (p : Prop) : Adds c (Build.addNode x (Build.need c p)).2 [x] [] [] [] :=
  ⟨snoc_val (v := c.plan.nodes) (by have := h.1; omega), by simp; rfl, by simp; rfl, by simp; rfl, ⟨rfl, rfl⟩, units_refl _, id⟩
theorem told_adds (h : Short c) (s : Step) (p : Prop) : Adds c (Build.told s (Build.need c p)).2 [] [⟨s.ring, s.count, s.round, false⟩]
    [{ s with «public» := some (word c.plan.publics.val.length) }] [] :=
  ⟨by simp; rfl, snoc_val (v := c.plan.publics) (by have := h.2.1; omega), snoc_val (v := c.plan.steps) (by have := h.2.2.1; omega), by simp; rfl,
    ⟨rfl, rfl⟩, units_refl _, id⟩
/-- A wire over all sets in one slot. -/
theorem drawn_adds (h : Short c) (u ring count) (p : Prop) (hu : u = .Mask ∨ u = .Blind ∨ u = .Source ∧ c.plan.run = false) :
    let a := Full.drawnIn u .All ring count 0#u32 false (Build.need c p)
    a.1 = [word c.plan.nodes.val.length] ∧ (a.2.refused = false ↔ (c.refused = false ∧ p) ∧ 0 < count.val) ∧
    ∃ r i, Adds c a.2 [⟨ring, count, 0#usize, 0#u32, false, Full.slotOf c ring, false, .Drawn r i⟩] [] [] [] ∧
      r.val < a.2.plan.regions.val.length ∧ (region a.2.plan r.val).stream = u ∧ (region a.2.plan r.val).unit = Full.unitOf ring := by
  obtain ⟨h1, -, -, -, h5⟩ := h
  have sl : Full.slotsOf (Build.need c p) ring 0#u32 = [Full.slotOf c ring] := by
    have : listed 0 = [] := by decide
    simp [Full.slotsOf, this]; rfl
  intro a
  let G : Region := ⟨u, .All, Full.unitOf ring, Full.slotOf c ring, 0#u32, c.«name», none, false, 0#usize, 0#usize⟩
  let old := c.plan.regions.val
  let r := (((List.range old.length).filter fun i => { old[i]! with len := 0#usize, start := 0#usize } = G).getLast?).getD old.length
  let all := if r < old.length then old else old ++ [G]
  have hr : r < old.length ∧ { old[r]! with len := 0#usize, start := 0#usize } = G ∨ r = old.length := by
    cases e : ((List.range old.length).filter fun i => { old[i]! with len := 0#usize, start := 0#usize } = G).getLast? with
    | none => exact .inr (by simp only [r, e]; rfl)
    | some i =>
      have m := List.mem_filter.1 (List.mem_of_getLast? e)
      exact .inl (by simp only [r, e, Option.getD_some]; exact ⟨List.mem_range.1 m.1, of_decide_eq_true m.2⟩)
  have ea : a = Full.addNodes [⟨ring, count, 0#usize, 0#u32, false, Full.slotOf c ring, false, .Drawn (word r) all[r]!.len⟩]
      (Build.need { Build.need c p with plan.regions := vec (all.mapIdx fun i H => if r ≤ i ∧ i < r + 1 then
        { H with len := word (H.len.val + Full.room ring count.val) } else H) } (True ∧ 0 < count.val)) := by
    simp only [a, Full.drawnIn, sl]; rfl
  have al : old.length ≤ all.length ∧ all.length ≤ old.length + 1 ∧ r < all.length := by
    simp only [all]; split <;> simp <;> omega
  have ol : old.length < 2 ^ 31 := h5
  have ev : a.2.plan.regions.val = all.mapIdx fun i H => if r ≤ i ∧ i < r + 1 then
      { H with len := word (H.len.val + Full.room ring count.val) } else H := by rw [ea]; exact vec_val (by simp; omega)
  have at' (i) (hi : i < all.length) : region a.2.plan i = { all[i]! with len := (region a.2.plan i).len } := by
    simp only [region, ev, List.getElem!_eq_getElem?_getD, List.getElem?_mapIdx, List.getElem?_eq_getElem hi, Option.map_some, Option.getD_some]
    split <;> rfl
  have wv : (word r).val = r := wval (by omega)
  have o (i) (hi : i < old.length) : all[i]! = old[i]! := by simp only [all]; split <;> simp [List.getElem?_append_left hi]
  have z : all[r]!.stream = u ∧ all[r]!.unit = Full.unitOf ring := by
    rcases hr with hr | hr
    · rw [o r hr.1]; exact ⟨congrArg (·.stream) hr.2, congrArg (·.unit) hr.2⟩
    · simp [all, hr, G]
  refine ⟨by rw [ea]; rfl, by rw [ea]; exact need_ok.trans (by rw [true_and]; exact and_congr_left' need_ok), word r, all[r]!.len,
    ⟨by rw [ea]; exact snoc_val (v := c.plan.nodes) (by omega), by rw [ea]; simp; rfl, by rw [ea]; simp; rfl, by rw [ea]; simp; rfl, by rw [ea]; exact ⟨rfl, rfl⟩,
      ⟨by rw [ev]; simpa using al.2.1, fun i hi => ⟨by rw [ev]; simpa using hi.trans_le al.1, ?_⟩⟩, fun Z H hH => ?_⟩, by rw [wv, ev]; simpa using al.2.2,
    by rw [wv, at' r al.2.2]; exact z⟩
  · rw [at' i (hi.trans_le al.1), o i hi]; exact ⟨rfl, rfl⟩
  · obtain ⟨i, hi, rfl⟩ := bang_of hH
    have hi : i < all.length := by simpa [ev] using hi
    have : a.2.«name» = c.«name» ∧ a.2.plan.run = c.plan.run := by rw [ea]; exact ⟨rfl, rfl⟩
    rw [this.1, this.2, show a.2.plan.regions.val[i]! = _ from at' i hi]
    by_cases q : i < old.length
    · rw [o i q]; exact Z old[i]! (bang_mem q)
    · have : all[i]! = G := by
        simp only [all] at hi ⊢
        split at hi
        · omega
        · rename_i y
          obtain rfl : i = old.length := by simp at hi; omega
          simp [y]
      rw [this]; exact ⟨rfl, rfl, rfl, hu⟩
/-- A kept place over all sets in one slot. -/
theorem masked_adds (h : Short c) (s : Step) (p : Prop) : let a := Full.maskedIn s .All 0#u32 0#u32 (Build.need c p); let k := c.plan.nodes.val.length
    a.1 = [word (k + 1)] ∧ (c.refused = false → p → 0 < s.count.val → 0 < s.round.val → s.senders.val ≠ 0 →
      Build.Within s.senders c.plan.parties.preparers → a.2.refused = false) ∧
    ∃ r i, Adds c a.2 [⟨s.ring, s.count, 0#usize, 0#u32, false, Full.slotOf c s.ring, false, .Drawn r i⟩,
        ⟨s.ring, s.count, s.round, 0#u32, false, Full.slotOf c s.ring, false, .Shown⟩] [⟨s.ring, s.count, s.round, false⟩]
      [{ s with mask := some (word k), «public» := some (word c.plan.publics.val.length), out := some (word (k + 1)), also := vec [] }] [] ∧
      r.val < a.2.plan.regions.val.length ∧ (region a.2.plan r.val).unit = Full.unitOf s.ring := by
  obtain ⟨e, ok, r, i, D, a1, -, a2⟩ := drawn_adds h .Mask s.ring s.count p (.inl rfl)
  obtain ⟨h1, h2, h3, -⟩ := h
  have sl : Full.slotsOf (Build.need c p) s.ring 0#u32 = [Full.slotOf c s.ring] := by
    have : listed 0 = [] := by decide
    simp [Full.slotsOf, this]; rfl
  unfold Full.maskedIn
  rw [sl]
  have pa : (Full.drawnIn .Mask .All s.ring s.count 0#u32 false (Build.need c p)).2.plan.parties = c.plan.parties := rfl
  generalize Full.drawnIn .Mask .All s.ring s.count 0#u32 false (Build.need c p) = d at *
  have n1 := D.nodes; have n2 := D.publics; have n3 := D.steps
  simp only [List.append_nil] at n2 n3
  have l1 : d.2.plan.nodes.val.length = c.plan.nodes.val.length + 1 := by simp [n1]
  refine ⟨by simp [Full.addNodes, Build.addShown, l1], fun x1 x2 x3 x4 x5 x6 => need_ok.2 ⟨ok.2 ⟨⟨x1, x2⟩, x3⟩, x4, x3, x5, pa ▸ x6⟩, r, i,
    ⟨(vec_val (by simp [Build.addShown]; omega)).trans (by simp [Build.addShown, n1]), (snoc_val (v := d.2.plan.publics) (by rw [n2]; omega)).trans (by rw [n2]),
      (snoc_val (v := d.2.plan.steps) (by rw [n3]; omega)).trans (by simp [n3, e, Full.addNodes, Build.addShown, l1, n2]), D.lines, D.same, D.units⟩, a1, a2⟩

end Refine.RobustPlans
