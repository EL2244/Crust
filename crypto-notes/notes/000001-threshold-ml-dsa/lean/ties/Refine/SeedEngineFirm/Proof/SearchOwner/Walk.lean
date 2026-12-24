import Refine.SeedEngineFirm.Proof.SearchOwner.Curve
import Refine.SeedEngineFirm.Proof.HonestSearch.GapSums
/-! # What a search keeps: factors are weights times blinds, and terms at a row do not cancel -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute.Owner
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
open seed_engine.firm.dispute
open Common (Bytes)
open Refine.SeedEngineFirm.Proof.Fit (mem_listed')
variable {R T : Type} [CommRing R] {C : Dead R T} {I : field.Whole T} {v : View R} {len A : ℕ} {x : ℕ → Mem} {o : ℕ → Own R}
  {log : ℕ → ℕ → Bytes} {setup : Bytes} {W : Walk R} {board : Board}

variable (C v) in
/-- The factors are weights times points of blinds that fit, with one value. -/
def Scaled (W : Walk R) : Prop := ∃ β, ∀ s < v.P.terms.slots.val, ∃ b : ℕ → R,
  Batch.OnCurve C.point (C.slot v.P.terms s) (preparers v.P) (if v.t.levels.val = [] then v.P.terms.f.val else 0) b
    (if v.t.levels.val = [] ∧ v.t.rows.val.getD s none = none then 0 else β) ∧
  ∀ j ∈ members (preparers v.P), cell W.factors ((listed (preparers v.P)).idxOf j) s = C.weight v.P.terms (preparers v.P) j s * b j
variable (C v) in
def Lasting (W : Walk R) : Prop := match W.wait with
  | .start => ∀ s < v.P.terms.slots.val, ∀ j ∈ members (preparers v.P),
      cell W.factors ((listed (preparers v.P)).idxOf j) s = C.weight v.P.terms (preparers v.P) j s
  | .levels .. => Scaled C v W
  | .sum _ => W.ask.kind = 3 → Scaled C v W
  | .term y => Scaled C v W ∧ y.sum ≠ 0
  | .part _ => (placeOf v.P W.ask.n[0]!).isSome
  | _ => True
theorem last_stop {y} : Lasting C v (stop W y).2 := trivial
theorem last_naming {U k} (hk : U = 0 → Lasting C v k.2) : Lasting C v (naming W U k).2 := by
  unfold naming; split; exacts [hk ‹_›, trivial]
theorem last_elim {α : Type} {a : Option α} {k : α → Out R} (hk : ∀ b, a = some b → Lasting C v (k b).2) :
    Lasting C v (a.elim (stop W .order) k).2 := by
  cases a; exacts [trivial, hk _ rfl]
theorem last_cut {k a b y} : Lasting C v (cut C v W k a b y).2 := last_elim fun S _ => by
  dsimp only; split; exacts [trivial, nofun]
theorem last_descend {a y} : Lasting C v (descend C v W a y).2 := by
  unfold descend
  split
  · trivial
  dsimp only
  split
  · trivial
  split; exacts [trivial, last_cut]
theorem last_rows {a b y} (h : Scaled C v W) : Lasting C v (onRows v W a b y).2 := by
  unfold onRows
  split
  · trivial
  split; exacts [fun _ => h, ⟨h, ‹_›⟩]
theorem last_key {p i B two a b} : Lasting C v (toKey v W p i B two a b).2 := last_elim fun _ _ => trivial
theorem last_levels {l p y} (h : Scaled C v W) : Lasting C v (onLevelsOf C v W l p y).2 := last_naming fun _ => last_naming fun _ => by
  dsimp only
  split
  · exact last_cut
  split
  · trivial
  split
  · exact last_rows h
  split; exacts [trivial, last_descend]
theorem last_ite {p : Prop} [Decidable p] {a b : Out R} (ha : p → Lasting C v a.2) (hb : Lasting C v b.2) : Lasting C v (if p then a else b).2 := by
  split; exacts [ha ‹_›, hb]
theorem last_parts {b y} (h : W.ask.kind = 3 → Scaled C v W) : Lasting C v (onParts C v W b y).2 := last_naming fun _ => last_naming fun _ =>
  last_ite (fun k => last_elim fun _ _ => last_rows (h k)) <| last_ite (fun _ => last_elim fun _ _ => last_ite (fun _ => last_key) nofun) <|
    last_ite (fun _ => last_elim fun _ _ => last_descend) (last_elim fun _ _ => nofun)
theorem last_row {t b y} : Lasting C v (onRow C v W t b y).2 := last_naming fun _ => last_naming fun _ => by
  split
  · exact last_descend
  refine last_naming fun _ => ?_
  split
  · split <;> trivial
  · trivial
theorem last_pads {t y} : Lasting C v (onPadsOf C v W log t y).2 := last_elim fun _ _ => last_naming fun _ => by
  dsimp only
  split
  · refine last_elim fun k e => ?_
    have := (List.mem_filter.1 (List.mem_of_getLast? e)).2
    simp only [decide_eq_true_eq] at this
    simp [Lasting, put, this]
  · exact last_elim fun _ _ => last_key
theorem last_ties {g y} : Lasting C v (onTiesOf C v W log g y).2 := last_naming fun _ => by
  dsimp only
  split
  · exact last_cut
  split; exacts [nofun, last_naming fun _ => trivial]

/-- The step on all answers. -/
def onAll (C : Dead R T) (v : View R) (W : Walk R) (log : ℕ → ℕ → Bytes) (board : Board) (setup : Bytes) (all : List Bytes) : Out R := match W.wait with
  | .start => start C v W (revealed C v log) all
  | .levels left sums => onLevelsOf C v W left sums all
  | .sum before => onParts C v W before all
  | .term before => onRow C v W True before all
  | .part before => onRow C v W False before all
  | .pads terms => onPadsOf C v W log terms all
  | .ties gap => onTiesOf C v W log gap all
  | .claim s a b => onSworn W board setup s a b all
  | _ => stop W .order
theorem take_cases {U : ℕ} {answers : List (Option Bytes)} (nk : ∀ q a b, W.wait ≠ .key q a b) : let y := take C v W log board setup U answers
    (∃ z, y = stop W z ∧ ∀ V, z ≠ .named V) ∨ U = W.asked ∧ answers = answers.reduceOption.map some ∧
      answers.reduceOption.length = #(members U) ∧ y = onAll C v W log board setup answers.reduceOption := by
  unfold take
  dsimp only
  split
  · exact .inl ⟨_, rfl, nofun⟩
  next k =>
  have lu : answers.length = (members U).card := by by_contra c; exact k (.inl c)
  split
  · next e => exact absurd e (nk _ _ _)
  split
  · exact .inl ⟨_, rfl, nofun⟩
  next eU =>
  split
  · exact .inl ⟨_, rfl, nofun⟩
  next nn =>
  have e : answers = answers.reduceOption.map some := by
    clear lu k
    induction answers with
    | nil => rfl
    | cons a l ih => cases a with
      | none => exact absurd (.head _) nn
      | some a => rw [List.reduceOption_cons_of_some, List.map_cons, ← ih fun m => nn (.tail _ m)]
  exact .inr ⟨not_not.1 eU, e, by rw [← lu]; conv_rhs => rw [e, List.length_map], by unfold onAll; cases W.wait <;> rfl⟩
theorem among_of {answers : List (Option Bytes)} (tr : Truly C v A x o board W W.asked answers) (e : answers = answers.reduceOption.map some)
    (l : answers.reduceOption.length = #(members W.asked)) (nc : ∀ q a b, W.wait ≠ .claim q a b) {j} (hj : j ∈ members A) (me : (o j).me = j) :
    Among C (v.of x j) (o j) W answers.reduceOption := ⟨l, fun m => by
  rw [me] at m ⊢
  obtain ⟨b, eb, t⟩ := tr.2 j (mem_inter.2 ⟨hj, m⟩)
  rw [e, List.getElem?_map] at eb
  obtain ⟨_, eb, ⟨⟩⟩ := Option.map_eq_some_iff.1 eb
  rw [List.getElem!_eq_getElem?_getD, eb]
  unfold TrueAnswer at t
  split at t
  exacts [absurd ‹_› (nc _ _ _), t]⟩
theorem read_at {y : List Bytes} {forms j c} (lt : j < y.length) (e : C.takeAll forms y[j]! = some c) :
    (y.map fun b => (C.takeAll forms b).getD []).getD j [] = c := by
  rw [getElem!_pos y _ lt] at e
  simp [List.getElem?_eq_getElem lt, e]
theorem ok_other (ok : W.Ok C v) (m : Mem) : W.Ok C (other v m) := ⟨ok.factors, ok.ask, by
  have := ok.wait
  dsimp only at this ⊢
  rw [sumOf_other]
  exact this⟩

variable (h : Jointly C I v len A x o log) (t : TestFacts C v len)
include h t
theorem last_start (G : FirmOk v.P) (even : ∃ β, ∀ s a, v.t.rows.val[s]? = some (some a) → worth C v A x a.val 0 s = β) (ok : W.Ok C v)
    (hw : W.wait = .start) (L : Lasting C v W) (k0 : W.ask.kind = 0) {y} (hy : ∀ j ∈ members A, Among C (v.of x j) (o j) W y) {entry} :
    Lasting C v (start C v W entry y).2 := by
  have ht := t.test.2.1
  have w := ok.wait
  simp only [Lasting, hw] at L w
  refine last_naming fun _ => last_naming fun _ => ?_
  split
  · trivial
  refine last_elim fun i ei => ?_
  have hi := (firstOf_some.1 ei).1
  split
  · exact last_descend
  next fit =>
  split
  · trivial
  next g =>
  split
  · next nl => exact ⟨1, fun s hs => ⟨fun _ => 1, by simpa only [nl, if_false, false_and] using .const .., fun j hj => by rw [mul_one]; exact L s hs j hj⟩⟩
  next nl =>
  replace nl := not_not.1 nl
  have n0 : v.t.lasts.val.length = 0 := by rw [ht.lasts.2.1 (List.eq_nil_of_length_eq_zero (by rw [← ht.levels.1, nl]; rfl))]; rfl
  have tst : tested v.t = v.t.lasts.val.length + (if v.t.rows.val = [] then 0 else 1) + if v.t.gap.val = [] then 0 else 1 := rfl
  have r : v.t.rows.val ≠ [] := fun r => by
    rw [if_pos r] at tst
    exact g ⟨fun k => by rw [if_pos k] at tst; omega, by split at tst <;> omega⟩
  rw [if_neg r] at tst
  obtain rfl : i = 0 := by
    by_contra k
    exact g ⟨fun z => by rw [if_pos z] at tst; omega, by split at tst <;> omega⟩
  obtain ⟨β, hβ⟩ := even
  refine last_rows ⟨β, fun s hs => ?_⟩
  generalize hc : y.map (fun b => (C.takeAll _ b).getD []) = c at fit ⊢
  have at' {j} (hj : j ∈ members (preparers v.P)) (F : ℕ → ℕ → R → R) : cell (W.factors.mapIdx fun j f => f.mapIdx (F j)) ((listed (preparers v.P)).idxOf j) s =
      F ((listed (preparers v.P)).idxOf j) s (C.weight v.P.terms (preparers v.P) j s) := by
    have lt : (listed (preparers v.P)).idxOf j < W.factors.length :=
      (List.idxOf_lt_length_of_mem (mem_listed'.2 hj)).trans_eq ((listed_length _).trans ok.factors.1.symm)
    have l2 := ok.factors.2 _ (List.getElem_mem lt)
    rw [← L s hs j hj]
    have l3 : s < W.factors[(listed (preparers v.P)).idxOf j].length := l2 ▸ hs
    simp [cell, List.getElem?_eq_getElem lt, List.getElem?_eq_getElem l3]
  simp only [nl, if_true, true_and]
  cases e : (blinds v.t).find? fun b => b.tested = 0 ∧ b.slot = s with
  | none =>
    refine ⟨fun _ => 0, ?_, fun j hj => by rw [at' hj, e, mul_zero]; rfl⟩
    rw [if_pos]; exact .zero ..
    by_contra k
    obtain ⟨a, ea⟩ := Option.ne_none_iff_exists'.1 k
    obtain ⟨b, m, e1, e2⟩ := on_mem (i := v.t.lasts.val.length) (first := rowsFrom v.t) (parts := v.t.levels.val ≠ []) (mem_cells_iff.2 ⟨_, ea, rfl⟩)
    simpa [e1, e2, n0] using List.find?_eq_none.1 e b (by rw [blinds_eq]; exact List.mem_append_left _ (List.mem_append_right _ m))
  | some b =>
    have m := List.mem_of_find?_eq_some e
    obtain ⟨e1, rfl⟩ : b.tested = 0 ∧ b.slot = s := by simpa using List.find?_some e
    obtain ⟨a, ea, ew⟩ : ∃ a, v.t.rows.val.getD b.slot none = some a ∧ a.val = b.wire := by
      rcases blind_of m with ⟨k, -⟩ | ⟨-, -, k, -⟩ | ⟨z, k, -⟩
      exacts [by omega, mem_cells_iff.1 k, by rw [if_neg z] at tst; omega]
    have ea' : v.t.rows.val[b.slot]? = some (some a) := by
      rw [List.getD_eq_getElem?_getD] at ea; cases k : v.t.rows.val[b.slot]? <;> simp_all
    refine ⟨fun j => (column c b.place).getD ((listed (preparers v.P)).idxOf j) 0, ?_, fun j hj => by rw [at' hj, e]; dsimp only; rw [column_at]; rfl⟩
    rw [if_neg (by simp [ea']), ← hβ _ a ea']
    refine h.fits (by simpa [e1] using List.find?_eq_none.1 fit b m) (fun j hj => ?_) _
    have one := h.one t hj
    have an := (hy j hj).2 (w ▸ one.faithful.keys.1)
    simp only [answer, k0, Option.some.injEq, w, (h.each j hj).2.1] at an
    have rd := takeAll_whole one (onStart C (v.of x j) (o j))
    rw [start_length one, claimsOf, an] at rd
    have lt : (listed (preparers v.P)).idxOf j < y.length :=
      (List.idxOf_lt_length_of_mem (mem_listed'.2 (h.most.1 hj))).trans_eq ((listed_length _).trans (w ▸ (hy j hj).1.symm))
    have rd' : c.getD ((listed (preparers v.P)).idxOf j) [] = onStart C (v.of x j) (o j) := by rw [← hc]; exact read_at lt rd
    rw [column_at, rd', (start_claims' one m).1, ← ew,
      point_kept (one.faithful.points.1.2.2.2 a (List.mem_append_left _ (List.mem_of_getElem? ea'))), ew,
      show (node (v.of x j).P b.wire).ring = C.whole from (blinds_ok ht m).2.2.2.2.2.1]
    simp [Dead.lane, h.laws.shape.2.2.2.2.2.2.2.1, blindAt]

/-- In each state the claims of the members of A are true. -/
theorem walks (G : FirmOk v.P) (even : ∃ β, ∀ s a, v.t.rows.val[s]? = some (some a) → worth C v A x a.val 0 s = β)
    (hs : ∀ j ∈ members A, (o j).setup = setup) (w : Walks C v A x o log board setup W) :
    (∀ j ∈ members A, Truthful C (v.of x j) (o j) log W) ∧ Lasting C v W := by
  induction w with
  | begin =>
    refine ⟨fun j hj => ⟨rfl, ?_⟩, fun s hs j hj => ?_⟩
    · have one := h.one t hj
      show ((listed (preparers v.P)).map _).getD (place (v.of x j) (o j)) [] = _
      have lt : place (v.of x j) (o j) < (listed (preparers v.P)).length := place_lt one
      rw [List.getD_eq_getElem _ _ (by simpa using lt), List.getElem_map, ← getElem!_pos (listed (preparers v.P)) _ lt,
        show (listed (preparers v.P))[place (v.of x j) (o j)]! = (o j).me from place_at (v := v.of x j) one]
      rfl
    · have lt := List.idxOf_lt_length_of_mem (mem_listed'.2 hj)
      simp [begin, put, cell, List.getElem?_eq_getElem lt, hs]
  | take W U answers _ ok tr ih =>
    refine ⟨fun j hj => ?_, ?_⟩
    · obtain ⟨p, me, -⟩ := h.each j hj
      have := (take_spared (h.one t hj) (of_other p ▸ ok_other ok _) (ih.1 j hj) (board := board) (U := U) (answers := answers) tr.1
        fun m => by rw [me] at m ⊢; exact tr.2 j (mem_inter.2 ⟨hj, m⟩)).1
      rwa [hs j hj, show take C (v.of x j) = take C v from (SeedEngineFirm.Proof.publicSteps_holds C v _ p).2] at this
    obtain ⟨z, e, -⟩ | ⟨rfl, e, l, e'⟩ := take_cases (C := C) (v := v) (log := log) (board := board) (setup := setup) (U := U) (answers := answers) tr.1
    · rw [e]; trivial
    obtain ⟨tt, L⟩ := ih
    rw [e', onAll]
    split <;> rename_i hw
    · obtain ⟨j, hj⟩ := card_pos.1 (Nat.zero_lt_of_lt h.most.2)
      have := tt j hj
      simp only [Truthful, hw] at this
      exact last_start h t G even ok hw L this.1 fun j hj => among_of tr e l (by simp [hw]) hj (h.each j hj).2.1
    · exact last_levels (by simpa only [Lasting, hw] using L)
    · exact last_parts (by simpa only [Lasting, hw] using L)
    exacts [last_row, last_row, last_pads, last_ties, last_naming fun _ => trivial, trivial]

end Refine.SeedEngineFirm.Dispute.Owner
