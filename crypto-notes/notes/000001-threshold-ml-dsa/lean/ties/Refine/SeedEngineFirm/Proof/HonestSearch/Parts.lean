import Refine.SeedEngineFirm.Proof.HonestSearch.Base
import Refine.SeedEngineFirm.Proof.Dispute.Scans
import Refine.SeedEngineFirm.Proof.Vectors.CoverBase
/-! # A true preparer keeps the identities of cuts -/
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

/-- The sum of g on the entries a to b - 1. -/
def onRange {α : Type} (l : List α) (g : α → R) (r : ℕ × ℕ) : R := ((range' l r.1 r.2).map g).sum
theorem onRange_add {α : Type} (l : List α) (g : α → R) {a b c : ℕ} (h1 : a ≤ b) (h2 : b ≤ c) : onRange l g (a, b) + onRange l g (b, c) = onRange l g (a, c) := by
  simp only [onRange, range', ← List.sum_append, ← List.map_append]
  rw [show c - a = (b - a) + (c - b) by omega, List.take_add, List.drop_drop, show a + (b - a) = b by omega]
theorem sum_between {α : Type} (l : List α) (g : α → R) : ∀ (e : List ℕ) (a : ℕ), (a :: e).Pairwise (· < ·) →
    ((between (a :: e)).map (onRange l g)).sum = onRange l g (a, (a :: e).getLast (by simp))
  | [], a, _ => by simp [between, onRange, range']
  | b :: e, a, h => by
    have k := List.pairwise_cons.1 h
    have := sum_between l g e b k.2
    have le : b ≤ (b :: e).getLast (by simp) := by
      rcases List.mem_cons.1 (List.getLast_mem (l := b :: e) (by simp)) with c | c
      exacts [c.ge, ((List.pairwise_cons.1 k.2).1 _ c).le]
    rw [List.getLast_cons (by simp), ← onRange_add l g (k.1 b (.head _)).le le, ← this]; rfl
/-- The parts between the cuts of a range. -/
theorem range_parts {α : Type} (l : List α) (g : α → R) {a b : ℕ} (h : a < b) : let c := (between (cuts a b)).map (onRange l g)
    c.length = (cuts a b).length - 1 ∧ dot (.replicate ((cuts a b).length - 1) 1) c = onRange l g (a, b) ∧ ∀ k < (cuts a b).length - 1,
      c.getD k 0 = onRange l g ((cuts a b)[k]!, (cuts a b)[k + 1]!) ∧ (cuts a b)[k]! < (cuts a b)[k + 1]! ∧ (cuts a b)[k + 1]! ≤ b := by
  obtain ⟨f1, f2, f3, f4, -⟩ := cuts_facts h
  have ln : ((between (cuts a b)).map (onRange l g)).length = (cuts a b).length - 1 := by simp [between]
  refine ⟨ln, ?_, fun k hk => ?_⟩
  · rw [← ln, show ∀ c : List R, dot (.replicate c.length 1) c = c.sum from fun c => by induction c <;> simp_all [dot, List.replicate_succ]]
    obtain ⟨x, e, ee⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos (f2 ▸ Nat.succ_pos _ : 0 < (cuts a b).length))
    rw [ee] at f1 f2 f3 f4 ⊢
    rw [getElem!_pos (x :: e) _ (by omega)] at f4
    rw [sum_between l g e x f1, List.getLast_eq_getElem]
    simp only [f2, Nat.add_sub_cancel, f4]
    rw [show x = a from f3]
  · have p := List.pairwise_iff_getElem.1 f1
    rw [getElem!_pos (cuts a b) k (by omega), getElem!_pos (cuts a b) (k + 1) (by omega)]
    refine ⟨by rw [List.getD_eq_getElem _ _ (by omega)]; simp [between], p _ _ _ _ (by omega), ?_⟩
    rw [getElem!_pos (cuts a b) _ (by omega)] at f4
    refine le_of_le_of_eq ?_ f4
    rcases Nat.lt_or_eq_of_le (show k + 1 ≤ min 81 (b - a) by omega) with c | c
    exacts [(p _ _ _ _ c).le, by simp only [c, le_refl]]
theorem dot_map {α : Type} (l : List α) (f g : α → R) : dot (l.map f) (l.map g) = (l.map fun a => f a * g a).sum := by
  simp [dot, List.zipWith_map, List.zipWith_self]
theorem column_at {c : List (List R)} {j : ℕ} (k : ℕ) : (column c k).getD j 0 = (c.getD j []).getD k 0 := by
  by_cases h : j < c.length <;> simp [column, h]
/-- A pad of a sum place is a residue, and its bytes are those of the spot. -/
theorem pad_facts (h : Honestly C I v len o log) (hF : C.whole = .F) {B l : ℕ} {a} (m : a ∈ shared v.P B) : Small C (pad C v o l a) ∧
    ∀ c ∈ carrier v.P (summed v.P)[a.1]!.place.val, pack 23 (C.coords (pad C v o l a)) =
      spotValue o.setup (o.pairs l) (siteOf v.P v.rid v.views (summed v.P)[a.1]!.place.val c a.2 (2 ^ o.me + 2 ^ l)) := by
  have lt : a.1 < (summed v.P).length := by
    obtain ⟨u, mu, m⟩ := List.mem_flatMap.1 m
    split at m
    · obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; exact (List.mem_zipIdx' mu).1
    · cases m
  have mem : (summed v.P)[a.1]! ∈ summed v.P := by rw [getElem!_pos (summed v.P) _ lt]; exact List.getElem_mem _
  obtain ⟨c, hc, np, ring⟩ := sum_carrier h.facts mem
  have er := (carrier_facts h.facts (h.facts.sums.2 _ mem).2.1 hc).2.2.1.trans ring
  have cls : C.cls = 1 := by rw [Dead.cls, hF]; rfl
  have top : C.top = SeedEngine.q := by rw [h.laws.sizes.2.1, cls]; rfl
  have one : C.parts = 1 := by rw [h.laws.sizes.2.2.1, if_neg (by rw [Dead.Wide, cls]; omega)]
  obtain ⟨x, hx, e⟩ : ∃ x < SeedEngine.q, spotValue o.setup (o.pairs l) (siteOf v.P v.rid v.views (summed v.P)[a.1]!.place.val c a.2 (2 ^ o.me + 2 ^ l)) =
      pack 23 [x] := ⟨_, (SeedEngineFirm.Proof.Vectors.padValue_lt _ _ .Long _).1 rfl, by
    simp [spotValue, siteOf, offsets, er, np, classOf, classAt, valueBits, classNo]; rfl⟩
  have n : pad C v o l a = small C x := by
    have : SeedEngine.q < 256 ^ 3 := by norm_num [SeedEngine.q]
    simp only [pad, hc, Option.elim_some, e, pack, List.length_singleton, Nat.ofDigits_singleton, number_le]
    rw [Nat.mod_eq_of_lt (by omega)]
  refine ⟨n ▸ small_small h (top ▸ hx), fun c' ec => ?_⟩
  obtain rfl := Option.some.inj (hc.symm.trans ec)
  rw [e, n, h.laws.coords [x] (small C x) ⟨one.symm, by simpa [top] using hx, rfl⟩]
theorem own_bit {j l : ℕ} (ne : l ≠ j) : (2 ^ j + 2 ^ l).testBit j := add_comm (2 ^ l) _ ▸ pair_bit ne.symm

theorem parts_spared (h : Honestly C I v len o log) (ok : W.Ok C v) (tr : Truthful C v o log W) {before} (hw : W.wait = .sum before)
    {y} (hy : Among C v o W y) {E} : Spares C v o log E (onParts C v W before y) := by
  have w := ok.wait
  simp only [Truthful, hw] at tr w
  have mine : ∀ {U : ℕ} {bad : ℕ → Prop}, (o.me ∈ members U → ¬ bad ((listed U).idxOf o.me)) → (names U bad).testBit o.me → E (names U bad) :=
    fun k b => absurd (names_bit b).2 (k (mem_members.2 (mem_listed.1 (names_bit b).1)))
  unfold onParts
  rcases w with ⟨k, all, -, S, eS, lt, le⟩ | ⟨k, all, -, lt, le⟩ | ⟨k, hF, eU, two, -, lt, le⟩
  · have me : o.me ∈ members W.asked := all ▸ h.faithful.keys.1
    have ix : (listed W.asked).idxOf o.me = place v o := all ▸ place_idx h
    have ea := hy.2 me
    replace eS := Option.mem_def.1 eS
    let g (t : At × R) : R := t.2 * (value C v o t.1).getD 0
    have pt : ∀ r, part C v o S r = some (onRange S.terms g r) := part_eq h eS
    rw [if_pos k] at tr
    have tb := Option.some.inj ((pt _).symm.trans (tr S eS))
    simp only [answer, k, eS, Option.bind_some, onCut, if_pos (And.intro lt le)] at ea
    simp only [k, eS, Option.elim_some, show (2 : ℕ) ≠ 3 by omega, show (2 : ℕ) ≠ 7 by omega, if_false, ne_eq, not_false_eq_true, and_true]
    by_cases raw : W.ask.n[4]! - W.ask.n[3]! ≤ 81
    · simp only [raw, if_true]
      have vals := fun t (m : t ∈ range' S.terms W.ask.n[3]! W.ask.n[4]!) =>
        h.faithful.values.1 _ _ _ S eS t (List.mem_of_mem_drop (List.mem_of_mem_take m))
      rw [if_neg (not_lt.2 raw), mapM_of_each (g := fun u => C.put (WholeAt v.P u.1) ((value C v o u.1).getD 0)) fun u m => by
        obtain ⟨z, ez, -⟩ := vals u m; simp [Option.mem_def.1 ez], Option.map_some, Option.some.injEq] at ea
      refine spares_reading (c := (range' S.terms W.ask.n[3]! W.ask.n[4]!).map fun t => (value C v o t.1).getD 0) hy.1 (fun _ => ?_) fun c lc hc => ?_
      · have := takeAll_put h (l := (range' S.terms W.ask.n[3]! W.ask.n[4]!).map fun t => (WholeAt v.P t.1, (value C v o t.1).getD 0)) fun a m => by
          obtain ⟨t, mt, rfl⟩ := List.mem_map.1 m
          obtain ⟨z, ez, k⟩ := vals t mt; simpa [Option.mem_def.1 ez, Small] using k
        simpa only [List.map_map, List.flatMap_map, List.flatMap_def, Function.comp_def, ea] using this
      replace hc := hc me
      refine spares_naming (mine fun _ => not_not.2 (by rw [hc, dot_map, ix]; exact tb)) fun _ => ?_
      cases e : (range' S.terms W.ask.n[3]! W.ask.n[4]!).zipIdx.find? _ with
      | none => exact spares_order
      | some a =>
        obtain ⟨la, ea⟩ := List.mem_zipIdx' (List.mem_of_find?_eq_some e)
        obtain ⟨z, ez, -⟩ := vals a.1 (ea ▸ List.getElem_mem la)
        refine spares_descend h ((column_length ..).trans (lc.trans (all ▸ hy.1))) ?_
        rw [column_at, ← ix, hc, List.getD_eq_getElem _ _ (by simpa using la), List.getElem_map, ← ea, Option.mem_def.1 ez]; rfl
    · simp only [raw, if_false]
      obtain ⟨c1, c2, c3⟩ := range_parts S.terms g lt
      rw [if_pos (not_le.1 raw), mapM_of_each fun r _ => pt r, Option.map_some, Option.some.injEq] at ea
      refine spares_reading hy.1 (fun _ => by rw [← ea, ← c1]; exact takeAll_whole h _) fun c lc hc => ?_
      replace hc := hc me
      refine spares_naming (mine fun _ => not_not.2 (by rw [hc, c2, ix]; exact tb)) fun _ => ?_
      cases e : firstOf _ _ with
      | none => exact spares_order
      | some j =>
        refine spares_put ?_
        simp only [Truthful, put, List.cons_append, List.getElem!_cons_zero, List.getElem!_cons_succ, if_true, eS, Option.mem_def, Option.some.injEq]
        rintro _ rfl
        rw [pt, column_at, ← ix, hc, (c3 j (firstOf_some.1 e).1).1]
  · have me : o.me ∈ members W.asked := all ▸ h.faithful.keys.1
    have ix : (listed W.asked).idxOf o.me = place v o := all ▸ place_idx h
    have ea := hy.2 me
    simp only [k, show (3 : ℕ) ≠ 2 by omega, if_false, if_true] at tr
    simp only [answer, k, if_pos (And.intro lt le), Option.some.injEq] at ea
    simp only [k, ne_eq, not_true_eq_false, and_false, if_false, if_true]
    obtain ⟨c1, c2, c3⟩ := range_parts (rows v) (fun a => (lines C v)[a.1]?.elim 0 fun l => factor C l a.2 * rowTerm C v l.2.1 a.2
      ((reads v.P l.2.1 a.2).map fun b => C.lane l.2.1.ring (v.x.points b.1) b.2) (factors C v o)) lt
    refine spares_reading hy.1 (fun _ => by rw [← ea, ← c1]; exact takeAll_whole h _) fun c lc hc => ?_
    replace hc := hc me
    refine spares_naming (mine fun _ => not_not.2 (by rw [hc, ix, tr.2]; exact c2)) fun _ => ?_
    cases e : firstOf _ _ with
    | none => exact spares_order
    | some j =>
      obtain ⟨d1, d2, d3⟩ := c3 j (firstOf_some.1 e).1
      exact spares_rows h tr.1 d2 (d3.trans le) (by rw [column_at, ← ix, hc]; exact d1)
  simp only [k, show (7 : ℕ) ≠ 2 by omega, show (7 : ℕ) ≠ 3 by omega, if_false] at tr
  simp only [k, show (7 : ℕ) ≠ 3 by omega, if_false, if_true, ne_eq, not_false_eq_true, and_true]
  have m32 := (mem_members.1 h.faithful.keys.1).1
  by_cases me : o.me ∈ members W.asked
  swap
  · refine spares_reading (c := []) hy.1 (absurd · me) fun c _ _ => spares_naming (mine (absurd · me)) fun _ => ?_
    cases firstOf _ _ with
    | none => exact spares_order
    | some j =>
      simp only [Option.elim_some]
      split
      · exact spares_key (absurd · me)
      · exact spares_put fun l ne e => absurd (mem_members.2 ⟨m32, by rw [eU, show W.ask.n[0]! = _ from e]; exact own_bit ne⟩) me
  have ea := hy.2 me
  simp only [answer, k] at ea
  split at ea
  swap; · cases ea
  next q =>
  obtain ⟨ne, eB⟩ := q.2.choose_spec
  generalize q.2.choose = l at ea ne eB
  have tb := tr l ne eB
  rw [← eU] at tb
  simp only [onPair, ← eB, if_pos (And.intro lt le), Option.some.injEq] at ea
  have wp : ∀ r, weighedPads C v o l r = onRange (shared v.P W.ask.n[0]!) (fun a => laneWeight C v a * pad C v o l a) r := fun r => by rw [eB]; rfl
  obtain ⟨c1, c2, c3⟩ := range_parts (shared v.P W.ask.n[0]!) (fun a => laneWeight C v a * pad C v o l a) lt
  by_cases raw : W.ask.n[2]! - W.ask.n[1]! ≤ 81
  · simp only [raw, if_true]
    rw [if_neg (not_lt.2 raw)] at ea
    have sub : ∀ a ∈ range' (shared v.P W.ask.n[0]!) W.ask.n[1]! W.ask.n[2]!, a ∈ shared v.P W.ask.n[0]! := fun a m =>
      List.mem_of_mem_drop (List.mem_of_mem_take m)
    have ln : (range' (shared v.P W.ask.n[0]!) W.ask.n[1]! W.ask.n[2]!).length = (cuts W.ask.n[1]! W.ask.n[2]!).length - 1 := by
      rw [(cuts_facts lt).2.1, range', List.length_take, List.length_drop]; omega
    refine spares_reading (c := (range' (shared v.P W.ask.n[0]!) W.ask.n[1]! W.ask.n[2]!).map (pad C v o l)) hy.1 (fun _ => ?_) fun c lc hc => ?_
    · have := takeAll_same h False (l := (range' (shared v.P W.ask.n[0]!) W.ask.n[1]! W.ask.n[2]!).map (pad C v o l)) fun z m => by
        obtain ⟨a, ma, rfl⟩ := List.mem_map.1 m; exact .inr (pad_facts h hF (sub a ma)).1
      rwa [List.length_map, ln, List.flatMap_map, ea] at this
    replace hc := hc me
    refine spares_naming (mine fun _ => not_not.2 (by rw [hc, dot_map, tb, wp]; rfl)) fun _ => ?_
    cases e : firstOf _ _ with
    | none => exact spares_order
    | some j =>
      have lj := ln ▸ (firstOf_some.1 e).1
      refine spares_key fun _ u eu => ⟨o.pairs l, List.mem_append_right _ (List.mem_map.2 ⟨l, ?_, by rw [eB]⟩), ?_⟩
      · have b := pair_bit (me := o.me) ne
        rw [← eB, ← eU, ← ok.ask.2.2, Nat.testBit_and, Bool.and_eq_true] at b
        refine mem_listed.2 ⟨by_contra fun c => ?_, b.2⟩
        rw [Nat.testBit_lt_two_pow ((show preparers v.P < 2 ^ 32 by unfold preparers; scalar_tac).trans_le (Nat.pow_le_pow_right (by omega) (not_lt.1 c)))] at b
        exact absurd b.2 (by simp)
      · have i2 : (listed W.asked).idxOf o.me < 2 := by
          rw [← two, ← eU, ← listed_length]; exact List.idxOf_lt_length_of_mem (mem_listed.2 (mem_members.1 me))
        rw [getElem!_pos (range' _ _ _) j lj] at eu ⊢
        have := (pad_facts (l := l) h hF (sub _ (List.getElem_mem lj))).2 u eu
        rw [← eB] at this
        rw [← this]
        have : cell c ((listed W.asked).idxOf o.me) j = pad C v o l (range' (shared v.P W.ask.n[0]!) W.ask.n[1]! W.ask.n[2]!)[j] := by
          rw [cell, hc, List.getD_eq_getElem _ _ (by simpa using lj), List.getElem_map]
        split
        · next z => rw [← this, z]
        · next z => rw [← this, show (listed W.asked).idxOf o.me = 1 by omega]
  · simp only [raw, if_false]
    rw [if_pos (not_le.1 raw), funext wp] at ea
    refine spares_reading hy.1 (fun _ => by rw [← ea, ← c1]; exact takeAll_whole h _) fun c lc hc => ?_
    replace hc := hc me
    refine spares_naming (mine fun _ => not_not.2 (by rw [hc, c2, tb, wp])) fun _ => ?_
    cases e : firstOf _ _ with
    | none => exact spares_order
    | some j =>
      refine spares_put fun l' _ e' => ?_
      obtain rfl : l' = l := Nat.pow_right_injective le_rfl (Nat.add_left_cancel ((show W.ask.n[0]! = _ from e').symm.trans eB))
      simp only [put, List.cons_append, List.getElem!_cons_zero, List.getElem!_cons_succ]
      rw [eU] at hc
      rw [column_at, hc, (c3 j (firstOf_some.1 e).1).1, wp]

end Refine.SeedEngineFirm.Dispute
