import Refine.SeedEngineFirm.Proof.Sheet.Run.Room
import Refine.SeedEngineFirm.Proof.Mirror.Form
/-! # The entries that the rows of tests add -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Sheet.Run
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof hiding cell
open seed_engine.program hiding Ring Unit members
open seed_engine.program.firm (Test)
open Common (Bytes)
open Prove (Rows Book)
variable {R T : Type} [CommRing R] {C : Field R T} {B : Plan} {t : Test} {x : Mem} {c : Scene}

theorem at_all {α : Type} [Inhabited α] {l : List α} {p : α → Prop} (h : ∀ a ∈ l, p a) {i : ℕ} (hi : i < l.length) : p l[i]! :=
  getElem!_pos l i hi ▸ h _ (List.getElem_mem hi)
/-- The rules on a test that bound its rows. -/
structure Bounded (B : Plan) (t : Test) : Prop where
  few : B.terms.slots.val ≤ 16 ∧ t.lasts.val.length ≤ 32 ∧ t.rows.val.length ≤ 16 ∧ t.levels.val.length ≤ 64
  blocks : ∀ l < t.levels.val.length, 2 ≤ Slots.blocks t l ∧ Slots.blocks t l ≤ 8
  lines : ∀ i ∈ Slots.order t, (line B i).form.products.val = [] ∧ ∀ a ∈ (line B i).form.star, a.2.val < B.nodes.val.length
/-- The whole entries of all claims, and claims with no groups. -/
def wholes (x : Mem) (σ : Slots.Claims R) : ℕ := (σ.map fun p => (p x.points).xw.length).sum
def Ungrouped (x : Mem) (σ : Slots.Claims R) : Prop := σ.length ≤ 16 ∧ ∀ p ∈ σ, ∀ now, (p now).xs = [] ∧ (p now).xw.length = (p x.points).xw.length
theorem slot_sum {γ : Type} (L : List γ) (k f : γ → ℕ) (n : ℕ) {p : ℕ → γ → Bool} (hp : ∀ s a, p s a = true → k a = s) :
    ((List.range n).map fun s => ((L.filter (p s)).map f).sum).sum ≤ (L.map f).sum := by
  have e (s) : ((L.filter (p s)).map f).sum = (L.map fun a => if p s a then f a else 0).sum := by induction L <;> simp [List.filter_cons, *]; split <;> simp [*]
  simp only [e, range_sum, sum_swap]
  refine List.sum_le_sum fun a _ => (Finset.sum_le_sum (g := fun s => if k a = s then f a else 0) fun s _ => ?_).trans (by rw [Finset.sum_ite_eq]; split <;> simp)
  split; exacts [(if_pos (hp _ _ ‹_›)).ge, Nat.zero_le _]
theorem first_claims (h : Bounded B t) (hx : ∀ w < B.nodes.val.length, (C.lanes (x.points w)).length ≤ (node B w).count.val) (w : List R) :
    let σ := (List.range B.terms.slots.val).map (Slots.claim C B t x w true)
    Ungrouped x σ ∧ wholes x σ ≤ ((Slots.order t).map fun i => starLanes B i + Check.joined B i).sum + 32 := by
  have small : ∀ l ∈ Slots.smalls C B t w, ∃ i ∈ Slots.order t, l.1 = line B i := fun l hl => by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hl
    exact ⟨_, at_all (fun _ h => h) (by simp [Slots.order] at hk ⊢; omega), rfl⟩
  have whole : ∀ l ∈ Slots.wholes C B t w, ∃ i ∈ Slots.order t, l.1 = line B i := fun l hl => by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hl
    exact ⟨_, at_all (fun _ h => h) (by simp [Slots.order] at hk ⊢; omega), rfl⟩
  have none {D : Checks R} {y} {l : Line × List R} (e : ∃ i ∈ Slots.order t, l.1 = line B i) : lefts D y l = [] := by
    obtain ⟨i, hi, e⟩ := e; rw [lefts, e, (h.lines i hi).1]; rfl
  refine ⟨⟨by simpa using h.few.1, fun p hp now => ?_⟩, ?_⟩
  · obtain ⟨s, -, rfl⟩ := List.mem_map.1 hp
    refine ⟨List.flatMap_eq_nil_iff.2 fun l hl => none (small l ?_), rfl⟩
    split at hl
    · cases hl
    · exact List.mem_of_mem_filter hl
  have e (s) : ((Slots.wholes C B t w).filter (Check.inSlot s)).flatMap (lefts C.toChecks x.points) = [] :=
    List.flatMap_eq_nil_iff.2 fun l hl => none (whole l (List.mem_of_mem_filter hl))
  simp only [wholes, List.map_map, Function.comp_def, Slots.claim, e, not_true_eq_false, and_false, if_false, List.length_append, List.length_flatMap,
    List.nil_append, List.length_map, List.sum_map_add, Slots.lastsIn]
  have h1 := slot_sum (Slots.smalls C B t w) (·.1.slot.elim 0 (·.val)) (fun l => (Slots.starLefts C x.points l).length) B.terms.slots.val
    (p := Check.inSlot) fun s a => by simp [Check.inSlot]
  have h2 := slot_sum (Slots.smalls C B t w) (·.1.slot.elim 0 (·.val)) (fun l => (dotLefts C.toChecks x.points l).length) B.terms.slots.val
    (p := Check.inSlot) fun s a => by simp [Check.inSlot]
  have h3 := slot_sum t.lasts.val (·.slot.val) (fun _ => 1) B.terms.slots.val (p := fun s a => decide (a.slot.val = s)) (by simp)
  have sub (f : Line × List R → ℕ) (g : ℕ → ℕ) (e : ∀ i ∈ Slots.order t, ∀ y, f (line B i, y) ≤ g i) : ((Slots.smalls C B t w).map f).sum ≤ ((Slots.order t).map g).sum := by
    rw [Slots.smalls, List.map_map, map_of_get (l := Slots.order t) (f := g) rfl fun _ _ => rfl]
    refine (List.sum_le_sum (g := fun k => g (Slots.order t)[k]!) fun k hk => e _ (at_all (fun _ h => h) (by simp [Slots.order] at hk ⊢; omega)) _).trans
      (((List.range_sublist.2 (by simp [Slots.order])).map _).sum_le_sum (by simp))
  have h4 := sub (fun l => (Slots.starLefts C x.points l).length) (starLanes B) fun i hi y => by
    have := (h.lines i hi).2
    cases e : (line B i).form.star with
    | none => simp [Slots.starLefts, e]
    | some a => simpa [Slots.starLefts, starLanes, e] using hx _ (this a e)
  have h5 := sub (fun l => (dotLefts C.toChecks x.points l).length) (Check.joined B) fun i hi y => by
    cases e : (line B i).dot <;> simp [dotLefts, Check.joined, e, joinedLeft, asRead]
    split <;> simp [swapped]
  have := h.few.2.1
  simp only [List.map_const', List.sum_replicate, smul_eq_mul, mul_one] at h3
  omega
theorem size_eq' {p : Check.Parts R} (h : p.xs = []) (b : ℕ) : p.near C.toChecks b = 0 ∨ b = 0 := by
  cases b <;> simp [Parts.near, h, upto]
theorem next_claims {σ : Slots.Claims R} (h : Ungrouped x σ) {b : ℕ} (hb : 2 ≤ b) (a kept z) :
    Ungrouped x (Slots.next C σ x b a kept z) ∧ wholes x (Slots.next C σ x b a kept z) = (σ.map fun p => upto (p x.points).xw.length b).sum := by
  have e (p) (hp : p ∈ σ) (y k) : ((p y).next C.toChecks b a k z).xs = [] ∧ ((p y).next C.toChecks b a k z).xw.length = upto (p x.points).xw.length b := by
    simp [Parts.next, Parts.size, (size_eq' (C := C) (h.2 p hp y).1 b).resolve_right (by omega), Parts.far, (h.2 p hp y).2]
  refine ⟨⟨by simpa [Slots.next] using h.1, fun p hp now => ?_⟩, congrArg List.sum (List.ext_getElem (by simp [Slots.next]) fun i h1 h2 => ?_)⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 hp
    exact ⟨(e _ (List.getElem_mem hi) ..).1, (e _ (List.getElem_mem hi) ..).2.trans (e _ (List.getElem_mem hi) ..).2.symm⟩
  · simp only [Slots.next, List.getElem_map, List.getElem_mapIdx]
    exact (e _ (List.getElem_mem _) ..).2
theorem level_size {σ : ℕ → Slots.Claims R} {l j rest} (h : Ungrouped x (σ l)) (hb : 2 ≤ Slots.blocks t l ∧ Slots.blocks t l ≤ 8) (r : Rows R) :
    let n := ((σ l).map fun p => upto (p x.points).xw.length (Slots.blocks t l)).sum
    rowSize ((Prove.level C B t x j σ rest l).foldl Rows.append r) + 4 * n ≤ rowSize r + 4 * wholes x (σ l) + 398 ∧ n ≤ wholes x (σ l) := by
  intro n
  have := size_fold (Prove.level C B t x j σ rest l) (g := fun _ => n + 1) (fun r a ha => (size_append r a).trans (le_of_eq (by
    obtain ⟨m, -, rfl⟩ := List.mem_map.1 ha
    simp only [List.length_flatten, n, add_right_inj, add_left_inj]
    refine congrArg List.sum (List.ext_getElem (by simp) fun i h1 h2 => ?_)
    simp [Parts.size, (size_eq' (C := C) (h.2 _ (List.getElem_mem (by simpa using h2)) x.points).1 _).resolve_right (show Slots.blocks t l ≠ 0 by omega), Parts.far]))) r
  simp only [Prove.level, List.map_map, Function.comp_def, List.map_const', List.length_range', List.sum_replicate, smul_eq_mul, List.length_map] at this ⊢
  have one {b : ℕ} (hb : 2 ≤ b ∧ b ≤ 8) (N : ℕ) : (2 * b + 2) * upto N b ≤ 4 * N + 24 ∧ upto N b ≤ N := by
    obtain ⟨h1, h2⟩ := hb; unfold upto; interval_cases b <;> omega
  have all {b : ℕ} (hb : 2 ≤ b ∧ b ≤ 8) {n N : ℕ} (h : (2 * b + 2) * n ≤ 4 * N + 384) : (2 * b - 2) * (n + 1) + 4 * n ≤ 4 * N + 398 := by
    obtain ⟨h1, h2⟩ := hb; interval_cases b <;> omega
  have p : ((σ l).map fun p => (2 * Slots.blocks t l + 2) * upto (p x.points).xw.length (Slots.blocks t l)).sum ≤
      ((σ l).map fun p => 4 * (p x.points).xw.length + 24).sum := List.sum_le_sum fun p _ => (one hb _).1
  simp only [List.sum_map_add, List.sum_map_mul_left, List.map_const', List.sum_replicate, smul_eq_mul] at p
  have := h.1
  change _ * n ≤ 4 * wholes x (σ l) + _ at p
  have := all hb (p.trans (show _ ≤ 4 * wholes x (σ l) + 384 by omega))
  exact ⟨by omega, List.sum_le_sum fun p _ => (one hb _).2⟩
theorem tally_size (h : Bounded B t) {j rest o shadow} (cs : List (Check.Parts R)) (r : Rows R) :
    rowSize (Prove.tally C B t x j rest cs o shadow r) ≤ rowSize r + (cs.map fun p => p.xw.length + 1).sum + 97 := by
  obtain ⟨-, h1, h2, -⟩ := h.few
  unfold Prove.tally
  extract_lets lasts entry formed part r1 r2 r3 r4
  have e1 : rowSize r1 ≤ rowSize r + (cs.map fun p => p.xw.length + 1).sum := by
    refine (size_fold _ (fun r a _ => size_append r a) r).trans (Nat.add_le_add_left ?_ _)
    rw [List.map_map, ← List.zipIdx_map_fst 0 cs, List.map_map]
    refine (List.sum_le_sum (g := fun p => p.1.xw.length + 1) fun p _ => by simp).trans (List.Sublist.sum_le_sum (.map _ ?_) (by simp))
    simp only [formed]; split <;> simp
  have e2 : rowSize r2 ≤ rowSize r1 + 32 := (size_fold _ (fun r a _ => size_append r a) r1).trans (by simp [Function.comp_def, lasts, h1])
  have e3 : rowSize r3 ≤ rowSize r2 + 32 := (size_fold _ (g := fun _ => 1) (fun r a _ => (size_product ..).le) r2).trans (by simp [lasts, h1])
  have e4 : rowSize r4 ≤ rowSize r3 + 32 := (size_fold _ (g := fun _ => 2) (fun u b _ => by
    cases b.1 <;> simp only [Option.elim_none, Option.elim_some, le_add_iff_nonneg_right, zero_le]
    cases formed.findIdx? _ <;> simp [rowSize, Rows.input, Rows.product] <;> omega) r3).trans (by simp; omega)
  rw [size_row]; omega
theorem mapM_get {α β : Type} {f : α → Option β} (d : β) : ∀ {L : List α} {σ}, L.mapM f = some σ → ∀ i (h : i < L.length), f L[i] = some (σ.getD i d)
  | a :: L, σ, e, i, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
    obtain ⟨b, e1, s, e2, rfl⟩ := e
    cases i
    exacts [e1, mapM_get d e2 _ (by simpa using h)]
theorem toldIn_size (h : Bounded c.P t) (hx : ∀ w < c.P.nodes.val.length, (C.lanes (c.x.points w)).length ≤ (node c.P w).count.val) {n rest o y z}
    (e : c.toldIn C t n rest o y = some z) : rowSize z.2 ≤ rowSize y + testRoom c.P t := by
  simp only [Scene.toldIn, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
  generalize eS : List.findIdx _ (List.range t.levels.val.length) = stop at e
  obtain ⟨σ, e1, e2⟩ := e
  have le : stop ≤ t.levels.val.length := eS ▸ List.findIdx_le_length.trans_eq List.length_range
  have get (l) (hl : l ≤ stop) : Slots.after C c.P t c.x c.views n true l = some (σ.getD l []) := by
    have := mapM_get [] e1 l (by simp; omega)
    rwa [List.getElem_range] at this
  have few := h.few
  unfold testRoom
  generalize eN : ((Slots.order t).map fun i => starLanes c.P i + Check.joined c.P i).sum = N
  have step (l) : Prove.levels C c.P t c.x c.j (σ.getD · []) (fun l => C.values rest[l]!) (l + 1) y =
      (Prove.level C c.P t c.x c.j (σ.getD · []) (fun l => C.values rest[l]!) l).foldl Rows.append (Prove.levels C c.P t c.x c.j (σ.getD · []) (fun l => C.values rest[l]!) l y) := by
    simp only [Prove.levels, List.range_succ, List.flatMap_append, List.foldl_append, List.flatMap_singleton]
  have main (l) (hl : l ≤ stop) : Ungrouped c.x (σ.getD l []) ∧ wholes c.x (σ.getD l []) ≤ N + 32 ∧
      rowSize (Prove.levels C c.P t c.x c.j (σ.getD · []) (fun l => C.values rest[l]!) l y) + 4 * wholes c.x (σ.getD l []) ≤ rowSize y + 4 * (N + 32) + 398 * l := by
    induction l with
    | zero =>
      have := get 0 hl
      simp only [Slots.after, Slots.first, Option.map_map, Option.map_eq_some_iff, Function.comp] at this
      obtain ⟨w, -, e⟩ := this
      obtain ⟨p1, p2⟩ := first_claims h hx w.1
      rw [e, eN] at p2
      exact ⟨e ▸ p1, p2, by simp only [Prove.levels, List.range_zero, List.flatMap_nil, List.foldl_nil]; omega⟩
    | succ l ih =>
      obtain ⟨p1, p2, p3⟩ := ih (by omega)
      have := get _ hl
      simp only [Slots.after, get l (by omega), Option.bind_some, Slots.fold, Option.map_map, Option.map_eq_some_iff, Function.comp] at this
      obtain ⟨a, ea, e⟩ := this
      have no := List.not_of_lt_findIdx (eS ▸ (show l < stop by omega))
      rw [List.getElem_range, decide_eq_false_iff_not] at no
      rw [if_neg fun k => no ⟨a, ea, k⟩, Option.getD_some] at e
      have hb := h.blocks l (by omega)
      obtain ⟨q1, q2⟩ := next_claims (C := C) p1 hb.1 (t.split && l == 0) (C.values (keptAt c.P c.x (nats t.levels.val)[l]!)) (a.1.getD 0 0)
      obtain ⟨r1, r2⟩ := level_size (C := C) (B := c.P) (σ := (σ.getD · [])) (j := c.j) (rest := fun l => C.values rest[l]!) p1 hb
        (Prove.levels C c.P t c.x c.j (σ.getD · []) (fun l => C.values rest[l]!) l y)
      rw [e] at q1 q2
      rw [step, q2]
      refine ⟨q1, r2.trans p2, r1.trans ?_⟩
      clear * - p3
      omega
  obtain ⟨p1, p2, p3⟩ := main stop le_rfl
  split at e2 <;> cases e2
  · have := (level_size (C := C) (B := c.P) (σ := (σ.getD · [])) (j := c.j) (rest := fun l => C.values rest[l]!) p1 (h.blocks stop ‹_›)
      (Prove.levels C c.P t c.x c.j (σ.getD · []) (fun l => C.values rest[l]!) stop y)).1
    dsimp only at this ⊢
    rw [step]; omega
  · obtain rfl : stop = t.levels.val.length := by omega
    dsimp only
    refine (tally_size h _ _).trans ?_
    have := p1.1
    simp only [List.map_map, Function.comp_def, List.sum_map_add, List.map_const', List.sum_replicate, smul_eq_mul, mul_one]
    unfold wholes at p2
    omega
theorem told_adds (hx : Short c.P c.x) {n v i} (h : Bounded c.P c.tests[i]!) : Adds (c.told n v i) (testRoom c.P c.tests[i]!) fun _ => True := fun w y e => by
  refine ⟨?_, fun _ _ => trivial⟩
  replace e := told_cases e
  dsimp only at e
  split at e
  · obtain ⟨z, e, rfl⟩ := e
    unfold inBook at e
    split at e <;> obtain ⟨u, k, rfl⟩ := Option.map_eq_some_iff.1 e
    · have := toldIn_size (C := fieldK) h (fun w hw => (hx w hw).1) k; simp only [entries_eq]; omega
    · have := toldIn_size (C := fieldF) h (fun w hw => (List.length_map ..).trans_le (hx w hw).2.1) k; simp only [entries_eq]; omega
    · have := toldIn_size (C := fieldP) h (fun w hw => (List.length_map ..).trans_le (hx w hw).2.2.1) k; simp only [entries_eq]; omega
    · have := toldIn_size (C := fieldL _ 17) h (fun w hw => (hx w hw).2.2.2.2 _ _) k; simp only [entries_eq]; omega
  · subst e; exact Nat.le_add_right ..
theorem Online.bounded (h : Online B) {k} (hk : k ∈ tallies B) (ht : t ∈ k.tests.val) : Bounded B t := by
  have few := (h.facts.2.2.2.2.2.2 k hk).2.2.2.2 t ht
  obtain ⟨P, b, F, -, run, rfl⟩ := h
  have O : OnlineOk P := by simpa [run] using F.mode
  have some : ∀ {R T : Type} [CommRing R] {C : Field R T}, Slots.TestOk C P t → Bounded P t := fun k => by
    have v := k.plan.1
    unfold Valid at v
    refine ⟨⟨by omega, few.2, (k.blinds t.rows.val (by simp)).1.elim (by simp +contextual) (by omega), few.1⟩,
      fun l hl => at_all k.counts.2.1 (by simpa [← k.levels.1] using hl), fun i hi => ?_⟩
    have lt : i < P.lines.val.length := (List.mem_append.1 hi).elim (fun a => (k.small i a).1) fun a => (k.whole i a).1
    refine ⟨(at_all O.lines lt).2.1, fun a ha => ?_⟩
    have := (k.lines i hi).2.2.2
    split at this
    · obtain ⟨_, p, -⟩ := this.2.1.1 a ha; exact p.1
    · rw [this.2.2.1] at ha; cases ha
  have : Bounded P t := by rcases ((F.tallies.2 k (by cases b <;> exact hk)).tests t ht).rules with k | k | k | ⟨-, k⟩ <;> exact some k
  exact ⟨by cases b <;> exact this.few, this.blocks, fun i hi => by rw [Mirror.bent_len]; cases b <;> exact this.lines i hi⟩
theorem wanted_lt (h : Online c.P) {lines last} (h1 : ∀ i ∈ lines, i < c.P.lines.val.length) (h2 : ∀ n ∈ c.check, n < (tallies c.P).length) (h3 : last ≤ rounds c.P) :
    ∀ w ∈ c.wanted lines last, w < c.P.nodes.val.length := by
  intro w hw
  simp only [Scene.wanted, List.mem_append, List.mem_flatMap] at hw
  rcases hw with (⟨i, hi, hw⟩ | hw) | ⟨r, hr, i, hi, a, ha, hw⟩
  · exact (at_all h.facts.2.2.2.2.1.lines (h1 i hi)).2.1 w hw
  · cases e : c.check with
    | none => simp [e] at hw
    | some n =>
      have := (at_all h.facts.2.2.2.2.2.2 (h2 n e)).2.2.1
      simp only [e, Option.elim_some, List.mem_range'_1] at hw; omega
  rw [List.mem_range'_1] at hr
  have lt := List.mem_range.1 (List.mem_of_mem_filter hi)
  obtain ⟨-, -, -, -, -, -, -, -, dot, inner, parts, -, mask, -, -, form, -⟩ :=
    (h.place ((h.kind hr.1 (by omega) (at_all (fun _ h => h) lt)).places.2 a ha).1).rules
  rcases hw with ((hw | ⟨f, hf, hw⟩) | hw) | hw
  · simp only [dotWires, List.mem_flatMap, Option.mem_toList, List.mem_cons] at hw
    obtain ⟨d, hd, rfl | hw⟩ := hw
    · exact (dot d hd).1.2.2.2.2.1
    · cases e : (step c.P a.1).inner <;> simp only [e, Option.elim_none, Option.elim_some, List.mem_cons, List.not_mem_nil, or_false] at hw
      · exact hw ▸ ((dot d hd).2.2.2 e).1
      · rcases hw with rfl | rfl; exacts [(inner _ e).2.2.1.2.2.2.2.1, (inner _ e).2.2.2.1]
  · obtain ⟨⟨p1, -, p2⟩, -⟩ := form f (by simpa using hf)
    refine (List.mem_append.1 hw).elim (fun k => (p2 w k).1) fun k => ?_
    simp only [starWires, List.mem_flatMap, Option.mem_toList, List.mem_cons, List.not_mem_nil, or_false] at k
    obtain ⟨s, hs, k⟩ := k
    obtain ⟨_, q1, q2⟩ := p1 s hs
    rcases k with rfl | rfl; exacts [q2.elim (·.2.2.1) (·.2.2.2.1), q1.1]
  · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hw; exact (mask m (by simpa using hm)).1.1
  · obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hw; exact (parts.2 m hm).2.2.2.2.1.1
theorem form_same (aes) (g : Glass) (keys names want) : (g.form aes keys names want).2.plan = g.plan ∧ (g.form aes keys names want).2.shadow = g.shadow := by
  unfold Glass.form
  dsimp only
  split
  · refine List.foldlRecOn (motive := fun s : Bool × Glass => s.2.plan = g.plan ∧ s.2.shadow = g.shadow) _ _ ⟨rfl, rfl⟩ fun s h w _ => ?_
    split
    · cases e : s.2.formOne (keys.elim 0 (·.me.val)) w
      exacts [h, ⟨(Mirror.formOne_same e).1.trans h.1, (Mirror.formOne_same e).2.trans h.2⟩]
    · exact h
  · exact ⟨rfl, rfl⟩
theorem formed_short (W : Words64) {X : Ext} {aes} (A : Aes X aes) (L : Aligns X) {M g keys} (names : Slice (Array U8 64#usize)) (hM : IsMirror M g)
    (F : FirmOk g.plan) (serves : Serves g.plan keys) {want : List ℕ} (lt : ∀ w ∈ want, w < g.plan.nodes.val.length) :
    Short g.bent (g.form aes keys (names.val.map (bytes ·.val)) want).2.mem := by
  have := g.plan.nodes.property
  let v := ((List.range g.plan.nodes.val.length).filter (· ∈ want)).map Build.word
  have ev : ∀ w, w ∈ nats v ↔ w ∈ want := fun w => by
    simp only [v, nats, List.map_map, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq, Function.comp]
    exact ⟨fun ⟨a, h, e⟩ => by rw [← e, Mirror.word_val (by omega)]; exact h.2, fun h => ⟨w, ⟨lt w h, h⟩, Mirror.word_val (by have := lt w h; omega)⟩⟩
  have sub {a b : List ℕ} (e : ∀ w, w ∈ a → w ∈ b) (w) (h : Needs g a w) : Needs g b w := by
    induction h with
    | wanted a b => exact .wanted (e _ a) b
    | read _ a b ih => exact .read ih a b
  have needs : Needs g (nats v) = Needs g want := funext fun w => propext ⟨sub (fun w => (ev w).1) w, sub (fun w => (ev w).2) w⟩
  obtain ⟨s, es⟩ : ∃ s : Slice Wire, s.val = v :=
    ⟨(Build.vec v).deref, (deref_val _).trans (Mirror.vec_val (by simp [v]; exact (List.length_filter_le ..).trans (by simpa)))⟩
  obtain ⟨⟨_, M'⟩, -, -, k, -⟩ := spec_imp_exists (formsWires_holds W X aes A L M g keys names s (firmMirrored_holds _ F) hM serves fun w hw =>
    lt _ ((ev _).1 (List.mem_map_of_mem (es ▸ hw))))
  have same (nm) : g.form aes keys nm (nats v) = g.form aes keys nm want := by simp only [Glass.form, needs]
  rw [es, same] at k
  have := short_of k.store
  rwa [Glass.bent, (form_same ..).1, (form_same ..).2] at this
theorem all_adds (h : Online c.P) (hx : Short c.P c.x) (hw : ∀ w ∈ c.word, ∀ r n, (w r n).qs.length ≤ (asks c.P r)[n]!.count.val)
    (hc : ∀ n ∈ c.check, n < (tallies c.P).length) {last} (hl : last ≤ rounds c.P) (lines y) : Adds (c.all lines last y) (c.room lines last) fun _ => True := by
  unfold Scene.all Scene.room
  refine Adds.bind (Adds.forM fun r hr => ?_) fun _ _ => ?_
  · rw [List.mem_range'_1] at hr
    exact ((Adds.forM fun i hi => vector_adds h hx hw hr.1 (by omega) (List.mem_range.1 (List.mem_of_mem_filter hi))).bind fun _ _ => ends_adds r).mono (add_zero _).le
  cases e : c.check with
  | none => exact (Adds.pure trivial).mono (Nat.zero_le _)
  | some n =>
    have m (i) (hi : i < c.tests.length) : c.tests[i]! ∈ (tallies c.P)[n]!.tests.val := by
      have := at_all (l := c.tests) (fun _ h => h) hi
      rwa [Scene.tests.eq_1 c, e] at this ⊢
    refine (Adds.forM (g := fun _ => 0 + ((List.range c.tests.length).map fun i => testRoom c.P c.tests[i]!).sum) fun n' hn => ?_).mono (le_of_eq ?_)
    · exact Adds.bind (Q := fun _ => True) (.except fun _ _ => trivial) fun v _ => Adds.forM fun i hi => told_adds hx
        (h.bounded (at_all (fun _ h => h) (hc n e)) (m i (List.mem_range.1 hi)))
    · simpa using congrArg List.sum (map_of_get (l := c.tests) (f := testRoom c.P) rfl fun _ _ => rfl).symm
theorem rowsFit : RowsFit := by
  intro W X aes A L M u names p lines check y hM F rowed serves en hl hc e
  unfold Reading.rows at e
  dsimp only at e
  split at e <;> rename_i k
  swap
  · cases e; exact ⟨rfl, rfl, Nat.le_add_right ..⟩
  split at e
  · cases e; exact ⟨rfl, rfl, Nat.le_add_right ..⟩
  split at e
  swap
  · cases e
  obtain ⟨z, ez, rfl⟩ := Option.map_eq_some_iff.1 e
  have on : Online u.g.bent := ⟨_, _, F, rowed, k.2.1, rfl⟩
  have et : tallies u.g.bent = tallies u.g.plan ∧ rounds u.g.bent = rounds u.g.plan ∧ u.g.bent.lines = u.g.plan.lines := by
    unfold Glass.bent; cases u.g.shadow <;> exact ⟨rfl, rfl, rfl⟩
  have last : u.last ≤ rounds u.g.bent := et.2.1 ▸ min_le_right ..
  have hc' : ∀ n ∈ check, n < (tallies u.g.bent).length := et.1 ▸ hc
  have hx := formed_short W A L names hM F serves fun w hw =>
    (wanted_lt (c := u.scene aes p u.g.mem check) on (fun i hi => (hl i hi).trans_eq (by rw [← et.2.2]; rfl)) hc' last w hw).trans_eq Mirror.bent_len
  rw [en] at hx
  refine ⟨rfl, rfl, (all_adds (c := u.scene aes p _ check) on hx (fun w hw r n => ?_) hc' last lines _ _ _ ez).1.trans (le_of_eq rfl)⟩
  obtain ⟨k, -, rfl⟩ := Option.map_eq_some_iff.1 hw
  simp only [wordOf]
  cases askRing _ <;> simp [combine, Vec.qs, Reading.scene]

end Refine.SeedEngineFirm.Proof.Sheet.Run
