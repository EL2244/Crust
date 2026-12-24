import Refine.SeedEngineFirm.Proof.HonestSearch.Levels
import Refine.SeedEngineFirm.Proof.Slots.Steps
import Refine.SeedEngineFirm.Proof.Dispute.Scans
/-! # A true preparer keeps the identities of the first step -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
open seed_engine.firm.dispute
open Common (Bytes)
variable {R T : Type} [CommRing R] {C : Dead R T} {I : field.Whole T} {v : View R} {len : ℕ} {o : Own R} {log : ℕ → ℕ → Bytes} {W : Walk R}

theorem getD_range_map' {α : Type} (n s : ℕ) (f : ℕ → List α) : ((List.range n).map f).getD s [] = if s < n then f s else [] := by
  split <;> simp [*]
theorem map_mapIdx' {α β γ : Type} (l : List α) (f : ℕ → α → β) (g : β → γ) : (l.mapIdx f).map g = l.mapIdx fun k a => g (f k a) :=
  List.ext_getElem (by simp) fun _ _ _ => by simp
theorem mem_cells_iff {l : List (Option Wire)} {w s : ℕ} : (w, s) ∈ cellsOf l ↔ ∃ a, l.getD s none = some a ∧ a.val = w := by
  simp only [cellsOf, List.mem_filterMap, Option.map_eq_some_iff, Prod.mk.injEq, List.mem_zipIdx_iff_getElem?]
  constructor
  · rintro ⟨⟨_, _⟩, e, a, rfl, rfl, rfl⟩; exact ⟨a, by simp [show l[_]? = _ from e], rfl⟩
  · rintro ⟨a, e, rfl⟩
    refine ⟨(some a, s), ?_, a, rfl, rfl, rfl⟩
    cases c : l[s]? <;> simp_all
theorem flatMap_filterMap' {α β γ : Type} (l : List α) (f : α → Option β) (g : β → List γ) :
    (l.filterMap f).flatMap g = l.flatMap fun a => (f a).toList.flatMap g := by
  induction l with
  | nil => rfl
  | cons a l ih => cases e : f a <;> simp [e, ih]
theorem sum_cells (l : List (Option Wire)) (g : ℕ × ℕ → R) : ((cellsOf l).map g).sum = (l.mapIdx fun s b => b.elim 0 fun a => g (a.val, s)).sum := by
  rw [List.mapIdx_eq_zipIdx_map, cellsOf]
  induction l.zipIdx with
  | nil => rfl
  | cons a l ih => obtain ⟨_ | a, s⟩ := a <;> simp [ih]
theorem sum_filter_ite {α : Type} (l : List α) (p : α → Bool) (f : α → R) : ((l.filter p).map f).sum = (l.map fun a => if p a then f a else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => cases e : p a <;> simp [e, ih]
theorem getD_pieces {α : Type} {g : α → List R} {w : ℕ} (hw : ∀ a, (g a).length = w) : ∀ (l : List α) (k : ℕ) (hk : k < l.length) (r : ℕ), r < w →
    ∀ z : List R, (l.flatMap g ++ z).getD (w * k + r) 0 = (g l[k]).getD r 0
  | a :: l, 0, _, r, hr, z => by rw [List.flatMap_cons, List.append_assoc, List.getD_append _ _ _ _ (by rw [hw]; omega)]; simp
  | a :: l, k + 1, hk, r, hr, z => by
    rw [List.flatMap_cons, List.append_assoc, List.getD_append_right _ _ _ _ (by rw [hw]; nlinarith), hw,
      show w * (k + 1) + r - w = w * k + r by rw [mul_add]; omega, getD_pieces hw l k (by simpa using hk) r hr]; rfl
theorem length_pieces {α : Type} {g : α → List R} {w : ℕ} (hw : ∀ a, (g a).length = w) (l : List α) : (l.flatMap g).length = w * l.length := by
  simp [List.length_flatMap, hw, List.map_const', mul_comm]

variable (C v o) in
/-- The point on a blind, and the part that goes with it. -/
def blindAt (w : ℕ) : R := (C.values (v.x.points w)).getD 0 0
variable (v o) in
def partFor (b : Blind) : R := if b.tested < v.t.lasts.val.length then o.replay.x.getD b.slot 0
  else if v.t.rows.val ≠ [] ∧ b.tested = v.t.lasts.val.length then o.replay.rows.getD b.slot 0 else o.gap.getD b.slot 0
theorem blind_of {t : Test} {b} (m : b ∈ blinds t) : let n := t.lasts.val.length
    (∃ h : b.tested < n, b.wire = (t.lasts.val[b.tested]).blind.val ∧ b.slot = (t.lasts.val[b.tested]).slot.val ∧ b.part ≠ none) ∨
    (t.rows.val ≠ [] ∧ b.tested = n ∧ (b.wire, b.slot) ∈ cellsOf t.rows.val ∧ (b.part = none ↔ t.levels.val = [])) ∨
    t.gap.val ≠ [] ∧ b.tested = tested t - 1 ∧ (b.wire, b.slot) ∈ cellsOf t.gap.val ∧ b.part ≠ none := by
  rw [blinds_eq, List.mem_append, List.mem_append] at m
  rcases m with (m | m) | m
  · obtain ⟨k, hk, rfl⟩ := mem_last m; exact .inl ⟨hk, rfl, rfl, by simp⟩
  · obtain ⟨k, -, a, ma, e1, e2, e3, e⟩ := mem_on m
    obtain ⟨-, w, mw, -⟩ := mem_cells ma
    exact .inr (.inl ⟨List.ne_nil_of_mem mw, e2, e1 ▸ e3 ▸ ma, by by_cases c : t.levels.val = [] <;> simp_all⟩)
  · obtain ⟨k, -, a, ma, e1, e2, e3, e⟩ := mem_on m
    obtain ⟨-, w, mw, -⟩ := mem_cells ma
    exact .inr (.inr ⟨List.ne_nil_of_mem mw, e2, e1 ▸ e3 ▸ ma, by simp_all⟩)
theorem on_mem {l i first parts a} (m : a ∈ cellsOf l) : ∃ b ∈ onBlinds l i first parts, b.tested = i ∧ b.slot = a.2 := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem m
  exact ⟨_, List.mem_mapIdx.2 ⟨k, hk, rfl⟩, by split <;> rfl, by split <;> rfl⟩
theorem terms_length (h : Honestly C I v len o log) : o.replay.terms.length = tested v.t := by
  obtain ⟨σ, -, -, e⟩ := h.faithful.replay
  rw [e]; simp only [Slots.replay, Slots.terms, tested, List.length_append, List.length_map]
  split <;> split <;> simp
theorem onStart_eq : onStart C v o = (o.word :: o.replay.terms) ++ (v.t.lasts.val.flatMap (fun a => [o.replay.x.getD a.slot.val 0, blindAt C v a.blind.val]) ++
    ((cellsOf v.t.rows.val).flatMap (fun a => blindAt C v a.1 :: if v.t.levels.val = [] then [] else [o.replay.rows.getD a.2 0]) ++
      (cellsOf v.t.gap.val).flatMap fun a => [blindAt C v a.1, o.gap.getD a.2 0])) := by
  simp only [onStart, cellsOf, flatMap_filterMap', List.append_assoc, Option.toList_map, List.flatMap_map]; rfl
theorem start_length (h : Honestly C I v len o log) : (onStart C v o).length = claimsOf v.t := by
  rw [onStart_eq, claims_eq, gapFrom, rowsFrom, List.length_append, List.length_append, List.length_append, length_pieces (w := 2) fun _ => rfl,
    length_pieces (w := if v.t.levels.val = [] then 1 else 2) fun _ => by split <;> rfl, length_pieces (w := 2) fun _ => rfl, List.length_cons, terms_length h]
  omega
theorem start_claims' (h : Honestly C I v len o log) {b} (m : b ∈ blinds v.t) :
    (onStart C v o).getD b.place 0 = blindAt C v b.wire ∧ ∀ p ∈ b.part, (onStart C v o).getD p 0 = partFor v o b := by
  have l0 : (o.word :: o.replay.terms).length = 1 + tested v.t := by rw [List.length_cons, terms_length h, add_comm]
  have skip : ∀ (a z : List R) (k : ℕ), (a ++ z).getD (a.length + k) 0 = z.getD k 0 := fun a z k => by
    rw [List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left]
  have p2 := fun {α : Type} (g : α → List R) (hw : ∀ a, (g a).length = 2) (l : List α) => length_pieces hw l
  rw [blinds_eq, List.mem_append, List.mem_append] at m
  rw [onStart_eq]
  rcases m with (m | m) | m
  · obtain ⟨k, hk, rfl⟩ := mem_last m
    refine ⟨?_, ?_⟩
    · rw [add_assoc, ← l0, skip, getD_pieces (w := 2) (fun _ => rfl) _ k hk 1 (by omega)]; rfl
    · rintro _ ⟨⟩
      rw [← l0, skip, ← add_zero (2 * k), getD_pieces (w := 2) (fun _ => rfl) _ k hk 0 (by omega), partFor, if_pos hk]; rfl
  · obtain ⟨k, hk, rfl⟩ := List.mem_mapIdx.1 m
    have ne : v.t.rows.val ≠ [] := by obtain ⟨-, w, mw, -⟩ := mem_cells (List.getElem_mem hk); exact List.ne_nil_of_mem mw
    have at' : ∀ r, rowsFrom v.t + r = (o.word :: o.replay.terms).length + ((v.t.lasts.val.flatMap fun a =>
        [o.replay.x.getD a.slot.val 0, blindAt C v a.blind.val]).length + r) := fun r => by rw [l0, p2 _ (fun _ => rfl), rowsFrom]; omega
    by_cases c : v.t.levels.val = []
    · simp only [c, ne_eq, not_true_eq_false, if_false, if_true]
      refine ⟨?_, nofun⟩
      rw [at', skip, skip]
      simpa using getD_pieces (w := 1) (g := fun a : ℕ × ℕ => [blindAt C v a.1]) (fun _ => rfl) _ k hk 0 (by omega) _
    · simp only [c, ne_eq, not_false_eq_true, if_false, if_true]
      refine ⟨?_, ?_⟩
      · rw [at', skip, skip, ← add_zero (2 * k), getD_pieces (w := 2) (fun _ => rfl) _ k hk 0 (by omega)]; rfl
      · rintro _ ⟨⟩
        rw [add_assoc, at', skip, skip, getD_pieces (w := 2) (fun _ => rfl) _ k hk 1 (by omega), partFor, if_neg (lt_irrefl _), if_pos ⟨ne, rfl⟩]; rfl
  · obtain ⟨k, hk, rfl⟩ := List.mem_mapIdx.1 m
    have ne : v.t.gap.val ≠ [] := by obtain ⟨-, w, mw, -⟩ := mem_cells (List.getElem_mem hk); exact List.ne_nil_of_mem mw
    have at' : ∀ r, gapFrom v.t + r = (o.word :: o.replay.terms).length + ((v.t.lasts.val.flatMap fun a =>
        [o.replay.x.getD a.slot.val 0, blindAt C v a.blind.val]).length + (((cellsOf v.t.rows.val).flatMap fun a =>
          blindAt C v a.1 :: if v.t.levels.val = [] then [] else [o.replay.rows.getD a.2 0]).length + r)) := fun r => by
      rw [l0, p2 _ (fun _ => rfl), length_pieces (w := if v.t.levels.val = [] then 1 else 2) fun _ => by split <;> rfl, gapFrom, rowsFrom]; omega
    simp only [if_true]
    refine ⟨?_, ?_⟩
    · rw [at', skip, skip, skip, ← add_zero (2 * k), ← List.append_nil (List.flatMap ..), getD_pieces (w := 2) (fun _ => rfl) _ k hk 0 (by omega)]; rfl
    · rintro _ ⟨⟩
      rw [add_assoc, at', skip, skip, skip, ← List.append_nil (List.flatMap ..), getD_pieces (w := 2) (fun _ => rfl) _ k hk 1 (by omega), partFor,
        if_neg (by simp only [tested, if_neg ne]; omega), if_neg (by rintro ⟨a, b⟩; simp only [tested, if_neg ne, if_neg a] at b; omega)]; rfl
/-- After the last level, X starts with the entry that the replay holds. -/
theorem left_eq (ht : Slots.TestOk C.toField v.P v.t) {σ : ℕ → Slots.Claims R} (hσ : ∀ l < v.t.levels.val.length, σ (l + 1) = Slots.next C.toField (σ l) v.x
    (Slots.blocks v.t l) (v.t.split && l == 0) (C.values (keptAt v.P v.x (nats v.t.levels.val)[l]!)) (v.z l)) (h0 : v.t.levels.val ≠ []) (s : ℕ) :
    Slots.left C.toField (σ v.t.levels.val.length) v.x s = (σ v.t.levels.val.length)[s]?.elim 0 fun p => (p v.x.points).xw.getD 0 0 := by
  obtain ⟨l, e⟩ : ∃ l, v.t.levels.val.length = l + 1 := Nat.exists_eq_succ_of_ne_zero (by simpa using h0)
  have ap : (v.t.split && l == 0) = false := by
    cases sp : v.t.split
    · rfl
    · have := (ht.counts.2.2.2 sp).2.1; have := ht.levels.1; simp; omega
  rw [Slots.left, e, hσ l (by omega), ap, Slots.next, List.getElem?_mapIdx]
  cases (σ l)[s]? with
  | none => rfl
  | some p => exact (first_entry _ (by simp [Parts.next])).1
/-- The blinds and parts give the terms. -/
theorem term_true (h : Honestly C I v len o log) {i : ℕ} (hi : i < tested v.t) (ex : ¬ (v.t.levels.val = [] ∧ v.t.rows.val ≠ [] ∧ i = 0)) :
    termOf C v ((List.range v.P.terms.slots.val).map (C.weight v.P.terms (preparers v.P) o.me)) (onStart C v o) i = o.replay.terms.getD i 0 := by
  have ht := h.test.test.2.1
  obtain ⟨σ, -, hσ, e⟩ := h.faithful.replay
  let g (b : Blind) : R := if b.tested = i ∧ b.part ≠ none then C.weight v.P.terms (preparers v.P) o.me b.slot * (blindAt C v b.wire *
    (partFor v o b - v.t.lasts.val[i]?.elim 0 (Slots.opened C.toField v.P v.x))) else 0
  have all : termOf C v ((List.range v.P.terms.slots.val).map (C.weight v.P.terms (preparers v.P) o.me)) (onStart C v o) i = ((blinds v.t).map g).sum := by
    rw [termOf, sum_filter_ite]
    refine congrArg _ (List.map_congr_left fun b m => ?_)
    obtain ⟨c1, c2⟩ := start_claims' h m
    cases p : b.part with
    | none => simp [g, p]
    | some k => by_cases c : b.tested = i <;> simp [g, p, c, -List.getD_eq_getElem?_getD, c1, c2 k p, getD_range_map, (blinds_ok ht m).2.2.2.1, mul_assoc]
  have on : ∀ (l : List (Option Wire)) (j first : ℕ) (parts : Prop), ((onBlinds l j first parts).map g).sum = if j = i ∧ parts then (l.mapIdx fun s b => b.elim 0 fun a =>
      g ⟨a.val, j, s, 0, some 0⟩).sum else 0 := fun l j first parts => by
    rw [← show _ = (l.mapIdx fun s b => b.elim 0 fun a => g ⟨a.val, j, s, 0, some 0⟩).sum from sum_cells l fun a => g ⟨a.1, j, a.2, 0, some 0⟩, onBlinds, List.mapIdx_eq_zipIdx_map, List.map_map]
    by_cases c : j = i ∧ parts
    · rw [if_pos c]
      conv_rhs => rw [← List.zipIdx_map_fst 0 (cellsOf l), List.map_map]
      exact congrArg _ (List.map_congr_left fun a _ => by simp [c.2, g, partFor])
    · rw [if_neg c]
      refine List.sum_eq_zero fun y m => ?_
      obtain ⟨a, -, rfl⟩ := List.mem_map.1 m
      by_cases p : parts <;> simp_all [g]
  have no : v.t.levels.val = [] → v.t.lasts.val = [] := fun c => ht.lasts.2.1 (List.eq_nil_of_length_eq_zero (by rw [← ht.levels.1, c]; rfl))
  have each : ∀ (f : ℕ → R) s, s < v.P.terms.slots.val → ((List.range v.P.terms.slots.val).map f).getD s 0 = f s := fun f s k => by
    rw [getD_range_map, if_pos k]
  have blind : ∀ (l : List (Option Wire)) (part : ℕ → R), l.length ≤ v.P.terms.slots.val → v.t.lasts.val.length ≤ i →
      (∀ s < v.P.terms.slots.val, ∀ w, partFor v o ⟨w, i, s, 0, some 0⟩ = part s) →
      (l.mapIdx fun s b => b.elim 0 fun a => g ⟨a.val, i, s, 0, some 0⟩).sum = Slots.blinded C.toField v.P v.x o.me l part := fun l part k n p => by
    rw [Slots.blinded, Slots.sum_mapIdx, Slots.sum_mapIdx]
    refine Finset.sum_congr rfl fun s hs => ?_
    cases l[s]? with
    | none => rfl
    | some b => cases b <;> simp [g, p s (by have := Finset.mem_range.1 hs; omega), List.getElem?_eq_none n, blindAt, Slots.head]
  obtain ⟨l1, l2, -⟩ := lists_le ht
  have tm : o.replay.terms = Slots.terms C.toField v.P v.t (σ v.t.levels.val.length) v.x o.me o.gap := by rw [e]; rfl
  rw [all, blinds_eq, List.map_append, List.map_append, List.sum_append, List.sum_append, on, on, lastBlinds, map_mapIdx',
    Slots.sum_mapIdx, Finset.sum_eq_single i (fun k _ ne => by cases v.t.lasts.val[k]? <;> simp [g, ne]) fun c => by
      rw [List.getElem?_eq_none (by simpa using c)]; rfl, tm, Slots.terms]
  have tst : tested v.t = v.t.lasts.val.length + (if v.t.rows.val = [] then 0 else 1) + if v.t.gap.val = [] then 0 else 1 := rfl
  have none' : ∀ (l : List (Option Wire)) (j : ℕ) (p : Prop), (l ≠ [] → j ≠ i) → (if j = i ∧ p then (l.mapIdx fun s b => b.elim 0 fun a =>
      g ⟨a.val, j, s, 0, some 0⟩).sum else 0) = 0 := fun l j p k => by
    by_cases z : l = []
    · simp [z]
    · exact if_neg fun q => k z q.1
  by_cases c : i < v.t.lasts.val.length
  · have s := (ht.lasts.2.2.2 _ (List.getElem_mem c)).1
    have nl : v.t.levels.val ≠ [] := fun k => by simp [no k] at c
    rw [none' _ _ _ fun _ => by omega, none' _ _ _ fun k => by rw [if_neg k] at tst; omega, List.getD_append _ _ _ _ (by simpa using c),
      List.getD_eq_getElem _ _ (by simpa using c), List.getElem_map, left_eq ht hσ nl, List.getElem?_eq_getElem c]
    simp only [g, partFor, if_pos c, e, Slots.replay, each _ _ s, List.getElem?_eq_getElem c, Option.elim_some, add_zero, ne_eq, reduceCtorEq,
      not_false_eq_true, and_self, if_true]
    rfl
  rw [List.getElem?_eq_none (not_lt.1 c), Option.elim_none, zero_add, List.getD_append_right _ _ _ _ (by simpa using c), List.length_map]
  by_cases q : v.t.rows.val ≠ [] ∧ i = v.t.lasts.val.length
  · obtain ⟨r, rfl⟩ := q
    have nl : v.t.levels.val ≠ [] := fun q => ex ⟨q, r, by simp [no q]⟩
    rw [if_neg r] at tst
    rw [if_pos ⟨rfl, nl⟩, none' _ _ _ fun k => by rw [if_neg k] at tst; omega, if_neg r, Nat.sub_self, add_zero,
      blind _ (Slots.rowsAt C.toField v.P v.t (σ v.t.levels.val.length) v.x) l1 le_rfl fun s hs w => by
        rw [partFor, if_neg c, if_pos ⟨r, rfl⟩, e]; exact each _ _ hs]
    rfl
  have k : v.t.gap.val ≠ [] := fun k => by
    rw [if_pos k] at tst
    exact q ⟨fun r => by rw [if_pos r] at tst; omega, by split at tst <;> omega⟩
  rw [if_neg k] at tst
  have ei : tested v.t - 1 = i := by
    by_cases r : v.t.rows.val = []
    · rw [if_pos r] at tst; omega
    · rw [if_neg r] at tst; have := mt (And.intro r) q; omega
  rw [none' _ _ _ fun r e => q ⟨r, e.symm⟩, if_pos ⟨ei, trivial⟩, ei, zero_add, if_neg k,
    blind _ (o.gap.getD · 0) l2 (not_lt.1 c) fun s _ w => by rw [partFor, if_neg c, if_neg q]]
  by_cases r : v.t.rows.val = []
  · rw [if_pos r] at tst ⊢; rw [show i - v.t.lasts.val.length = 0 by omega]; rfl
  · rw [if_neg r] at tst ⊢; rw [show i - v.t.lasts.val.length = 1 by omega]; rfl

theorem start_spared (h : Honestly C I v len o log) (ok : W.Ok C v) (tr : Truthful C v o log W) (hw : W.wait = .start) {y} (hy : Among C v o W y) {E} :
    Spares C v o log E (start C v W (revealed C v log) y) := by
  have ht := h.test.test.2.1
  have w := ok.wait
  simp only [Truthful, hw] at tr w
  obtain ⟨k0, hf⟩ := tr
  have me : o.me ∈ members W.asked := w ▸ h.faithful.keys.1
  have ix : (listed W.asked).idxOf o.me = place v o := w ▸ place_idx h
  have ea := hy.2 me
  simp only [answer, k0, Option.some.injEq] at ea
  have lt := terms_length h
  have no : v.t.levels.val = [] → v.t.lasts.val = [] := fun c => ht.lasts.2.1 (List.eq_nil_of_length_eq_zero (by rw [← ht.levels.1, c]; rfl))
  refine spares_reading (c := onStart C v o) hy.1 (fun _ => by
    have := takeAll_whole h (onStart C v o)
    rwa [start_length h, claimsOf, ea] at this)
    fun c lc hc => ?_
  replace hc := ix ▸ hc me
  have rk : ByRank v.P c := lc.trans (w ▸ hy.1)
  have pl := rk.place h
  have col : ∀ k, ByRank v.P (column c k) ∧ (column c k).getD (place v o) 0 = (onStart C v o).getD k 0 := fun k =>
    ⟨(column_length c k).trans rk, by rw [← hc]; simp [column, List.getElem?_eq_getElem pl]⟩
  have cl : ∀ k, cell c (place v o) k = (onStart C v o).getD k 0 := fun k => by rw [cell, hc]
  have tm : ∀ i < tested v.t, (onStart C v o).getD (1 + i) 0 = o.replay.terms.getD i 0 := fun i hi => by
    rw [onStart_eq, List.getD_append _ _ _ _ (by simp; omega), add_comm, List.getD_cons_succ]
  refine spares_naming (fun b => absurd ?_ (names_bit b).2) fun _ => ?_
  · rw [place_idx h, hc, hf, h.faithful.entry]
    refine ⟨by rw [onStart_eq, List.take_left' (by simp [lt]; omega), List.sum_cons], fun i hi => or_iff_not_imp_left.2 fun ex => ?_⟩
    rw [cl, tm i hi, term_true h hi ex]
  split
  · exact spares_accounts ((col 0).2.trans (by rw [onStart_eq]; rfl))
  cases ei : firstOf (tested v.t) fun i => (column c (1 + i)).sum ≠ 0 with
  | none => exact spares_order
  | some i =>
  have hi := (firstOf_some.1 ei).1
  simp only [Option.elim_some]
  split
  · next b e =>
    have m := List.mem_of_find?_eq_some e
    have ok := (blinds_ok ht m).2.2.2.2
    have th : (v.x.points b.wire).There := by
      obtain ⟨t1, t2⟩ := h.faithful.points.1.2.2
      rcases blind_of m with ⟨k, e, -⟩ | ⟨-, -, k, -⟩ | ⟨-, -, k, -⟩
      · exact e ▸ (t1 _ (List.getElem_mem k)).2
      all_goals obtain ⟨-, a, ma, e⟩ := mem_cells k; exact (show a.val = b.wire from e) ▸ t2 a (by simp [ma])
    refine spares_descend h (col _).1 (congrArg some ?_)
    rw [(col _).2, (start_claims' h m).1, point, ok.2.1]
    split <;> simp [th, Dead.lane, h.laws.shape.2.2.2.2.2.2.2.1, blindAt]
  have found : ∀ j s, (∀ b ∈ (blinds v.t).find? fun b => b.tested = j ∧ b.slot = s, b ∈ blinds v.t ∧ b.tested = j ∧ b.slot = s) := fun j s b e =>
    ⟨List.mem_of_find?_eq_some e, by simpa using List.find?_some e⟩
  have slotted : ∀ j s, s < v.P.terms.slots.val → cell (bySlot v c j) s (place v o) =
      (((blinds v.t).find? fun b => b.tested = j ∧ b.slot = s).bind (·.part)).elim 0 ((onStart C v o).getD · 0) := fun j s hs => by
    rw [cell, bySlot, getD_range_map', if_pos hs]
    cases ((blinds v.t).find? fun b => b.tested = j ∧ b.slot = s).bind (·.part) with
    | none => simp [List.getElem?_eq_getElem pl]
    | some k => exact (col k).2
  have there : ∀ {l j first parts s a}, (∀ b ∈ onBlinds l j first parts, b ∈ blinds v.t) → l.getD s none = some a →
      ∃ b, ((blinds v.t).find? fun b => b.tested = j ∧ b.slot = s) = some b := fun sub e => by
    obtain ⟨b, m, e1, e2⟩ := on_mem (mem_cells_iff.2 ⟨_, e, rfl⟩)
    exact Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨b, sub b m, by simpa using And.intro e1 e2⟩)
  have tst : tested v.t = v.t.lasts.val.length + (if v.t.rows.val = [] then 0 else 1) + if v.t.gap.val = [] then 0 else 1 := rfl
  split
  · next g =>
    refine spares_put ⟨rfl, fun s hs => ?_⟩
    rw [slotted _ _ hs]
    cases e : (blinds v.t).find? fun b => b.tested = i ∧ b.slot = s with
    | none =>
      refine (h.faithful.idle s hs ?_).symm
      by_contra k
      obtain ⟨a, ea⟩ := Option.ne_none_iff_exists'.1 k
      obtain ⟨b, eb⟩ := there (fun b m => by rw [blinds_eq]; exact List.mem_append_right _ m) ea
      rw [← g.2, e] at eb; cases eb
    | some b =>
      obtain ⟨m, e1, rfl⟩ := found _ _ b e
      rw [if_neg g.1] at tst
      obtain ⟨p, ep⟩ : ∃ p, b.part = some p := Option.ne_none_iff_exists'.1 (by
        rcases blind_of m with ⟨-, -, -, k⟩ | ⟨r, k, -⟩ | ⟨-, -, -, k⟩
        exacts [k, by rw [if_neg r] at tst; omega, k])
      rw [Option.bind_some, ep, Option.elim_some, (start_claims' h m).2 p ep, partFor, if_neg (by omega),
        if_neg (by rintro ⟨r, k⟩; rw [if_neg r] at tst; omega)]
  next g =>
  split
  · next nl =>
    refine spares_put ⟨rfl, hf.trans (by simp [factors, nl]), fun a m => ?_, fun s hs k => ?_⟩
    · obtain ⟨k, e⟩ := List.mem_zipIdx' m
      have := (start_claims' h (b := ⟨_, a.2, _, _, _⟩) (by
        rw [blinds_eq]; exact List.mem_append_left _ (List.mem_append_left _ (List.mem_mapIdx.2 ⟨a.2, k, rfl⟩)))).2 _ rfl
      rw [cell, getD_range_map', if_pos k, (col _).2, this, partFor, if_pos k, e]
    · obtain ⟨a, ea⟩ := Option.ne_none_iff_exists'.1 k
      obtain ⟨b, eb⟩ := there (fun b m => by rw [blinds_eq]; exact List.mem_append_left _ (List.mem_append_right _ m)) ea
      obtain ⟨m, e1, rfl⟩ := found _ _ b eb
      have r : v.t.rows.val ≠ [] := fun r => by simp [r] at ea
      obtain ⟨p, ep⟩ : ∃ p, b.part = some p := Option.ne_none_iff_exists'.1 (by
        rcases blind_of m with ⟨-, -, -, k⟩ | ⟨-, -, -, k⟩ | ⟨-, -, -, k⟩
        exacts [k, mt k.1 nl, k])
      rw [slotted _ _ hs, eb, Option.bind_some, ep, Option.elim_some, (start_claims' h m).2 p ep, partFor, if_neg (by omega), if_pos ⟨r, e1⟩]
  next nl =>
  replace nl := not_not.1 nl
  have n0 : v.t.lasts.val.length = 0 := by rw [no nl]; rfl
  have r : v.t.rows.val ≠ [] := fun r => by
    rw [if_pos r] at tst
    exact g ⟨fun k => by rw [if_pos k] at tst; omega, by split at tst <;> omega⟩
  obtain rfl : i = 0 := by
    rw [if_neg r] at tst
    by_contra k
    exact g ⟨fun z => by rw [if_pos z] at tst; omega, by split at tst <;> omega⟩
  refine spares_rows h ?_ ?_ le_rfl (by rw [(col _).2, tm 0 hi, rows_term h nl r])
  · have lf : place v o < W.factors.length := ok.factors.1.place h
    rw [List.getD_eq_getElem _ _ lf] at hf
    rw [List.getD_eq_getElem _ _ (by simpa using lf), List.getElem_mapIdx, hf, factors]
    refine List.ext_getElem (by simp) fun s _ _ => ?_
    simp only [List.getElem_mapIdx, List.getElem_map, List.getElem_range, nl, if_true]
    cases e : (blinds v.t).find? fun b => b.tested = 0 ∧ b.slot = s with
    | none =>
      cases k : v.t.rows.val.getD s none with
      | none => simp
      | some a =>
        obtain ⟨b, eb⟩ := there (fun b m => by rw [blinds_eq]; exact List.mem_append_left _ (List.mem_append_right _ m)) k
        rw [n0, e] at eb; cases eb
    | some b =>
      obtain ⟨m, e1, rfl⟩ := found _ _ b e
      rw [if_neg r] at tst
      rcases blind_of m with ⟨k, -⟩ | ⟨-, -, k, -⟩ | ⟨z, k, -⟩
      · omega
      · obtain ⟨a, ea, ew⟩ := mem_cells_iff.1 k
        rw [Option.elim_some, cl, (start_claims' h m).1, ea, ← ew]; rfl
      · rw [if_neg z] at tst; omega
  · obtain ⟨k, t, e⟩ := List.exists_cons_of_ne_nil (h.test.parts.1 r)
    have := (ht.lines k (by simp [e])).1
    simp [rows, e]; omega

end Refine.SeedEngineFirm.Dispute
