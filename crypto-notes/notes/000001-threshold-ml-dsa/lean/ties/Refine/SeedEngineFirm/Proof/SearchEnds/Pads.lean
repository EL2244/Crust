import Refine.SeedEngineFirm.Proof.SearchEnds.Bundle
import Refine.SeedEngineFirm.Proof.SearchEnds.Start
/-! # Step 4 -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute.Ends
open Aeneas Aeneas.Std Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open seed_engine.firm.dispute
open Common (Bytes)
variable {R T : Type} [CommRing R] {C : Dead R T} {I : field.Whole T} {v : View R} {len A n : ℕ} {log : ℕ → ℕ → Bytes} {W : Walk R}
open SeedEngineFirm.Proof.Vectors (IsBundle)
variable {p i : ℕ} {c : Carrier} {y : List Bytes}

theorem sum_filter_list {α : Type} (l : List α) (q : α → Bool) (f : α → R) : ((l.filter q).map f).sum = (l.map fun a => if q a then f a else 0).sum :=
  sum_filter_ite l q f
theorem agree_shift (h : Setting C I v len log A) (E : Tame C v.P) {r} (hr : r = C.whole ∨ C.narrow r) {a b : R} (m : C.narrow r → a - b ∈ E.J)
    (k : if IsWhole r then a = b else C.Agree (bitsOf r) a b) : C.shift r * a = C.shift r * b := by
  rcases hr with rfl | hr
  · rw [if_pos h.alg.shape.2.2.2.2.2.2.2.1] at k; rw [k]
  · rw [if_neg (h.alg.narrow _ hr).1] at k; exact E.agree _ hr _ _ (m hr) k
/-- The answers u of the senders give their messages. -/
structure Heard (C : Dead R T) (v : View R) (log : ℕ → ℕ → Bytes) (p i : ℕ) (c : Carrier) (t : ℕ → R) (u : ℕ → List R × List (ℕ × Bytes × R)) : Prop where
  parts : ∀ j ∈ members (step v.P p).senders.val, (u j).1.length = (entries v.P c.load (elementOf c i)).length ∧ ∀ y ∈ (u j).1, Small C y
  keys : ∀ j ∈ members (step v.P p).senders.val, (u j).2.map (·.1) = (setsOf v.P c (step v.P p).senders.val).filter (·.testBit j) ∧
    ∀ a ∈ (u j).2, keyValue C (step v.P p).ring (siteOf v.P v.rid v.views p c i a.1) a.2.1 = some a.2.2
  gives : ∀ j ∈ members (step v.P p).senders.val, let all := entries v.P c.load (elementOf c i); let ring := (step v.P p).ring
    let sum := (if c.load.Packed then (List.zipWith (factorAt C v.P c.load j · * ·) all (u j).1).sum else t j) +
      ((u j).2.map fun a => keyWeight C v c.load j a.1 * a.2.2).sum
    (∀ a ∈ all.zip (u j).1, a.1.2.2 = (p, i) → C.Agree (bitsOf ring) a.2 (t j)) ∧
      if IsWhole ring then C.lane ring (message log v.P p c j) (elementOf c i) = sum else C.Agree (bitsOf ring) (C.lane ring (message log v.P p c j) (elementOf c i)) sum
/-- What entry number k of an element gives at slot s. -/
def spilled (C : Dead R T) (v : View R) (c : Carrier) (i : ℕ) (u : ℕ → List R × List (ℕ × Bytes × R)) (s k : ℕ) : R := ∑ j ∈ members (preparers v.P),
  C.weight v.P.terms (preparers v.P) j s * factorAt C v.P c.load j (entries v.P c.load (elementOf c i))[k]! * (u j).1.getD k 0

variable (h : Setting C I v len log A) (hp : Padded v.P p i) (hc : carrier v.P p = some c) (E : Tame C v.P) (cls : classOf (step v.P p).ring = C.cls)
  {t : ℕ → R} {u : ℕ → List R × List (ℕ × Bytes × R)} (H : Heard C v log p i c t u)
include h hp hc E cls H
theorem keys_eq {V : ℕ → Bytes} (same : ∀ j ∈ members (step v.P p).senders.val, ∀ a ∈ (u j).2, a.2.1 = V a.1) {j} (hj : j ∈ members (step v.P p).senders.val) :
    ((u j).2.map fun a => keyWeight C v c.load j a.1 * a.2.2).sum = ((setsOf v.P c (step v.P p).senders.val).map fun B =>
      (if B.testBit j then keyWeight C v c.load j B else 0) * (keyValue C (step v.P p).ring (siteOf v.P v.rid v.views p c i B) (V B)).getD 0).sum := by
  simp only [ite_mul, zero_mul]
  rw [← sum_filter_list, ← (H.keys j hj).1, List.map_map]
  exact congrArg _ (List.map_congr_left fun a m => by rw [Function.comp, ← same j hj a m, (H.keys j hj).2 a m]; rfl)
theorem keys_mem (hr : C.narrow (step v.P p).ring) {j} (hj : j ∈ members (step v.P p).senders.val) :
    ((u j).2.map fun a => keyWeight C v c.load j a.1 * a.2.2).sum ∈ E.J := list_sum_mem fun x m => by
  obtain ⟨a, ma, rfl⟩ := List.mem_map.1 m
  refine mul_mem ?_ (key_mem E h.laws.known hr (carrier_facts h.facts hp.1 hc).2.2.1 ((H.keys j hj).2 a ma))
  unfold keyWeight
  split_ifs
  exacts [E.zeros_mem h.alg _ _ _ (h.alg.picks.1 j ▸ E.sites.1 j), neg_mem (one_mem _), one_mem _]
theorem plain_off (pk : (step v.P p).packed = none) (o : Off C v p i t) {V : ℕ → Bytes}
    (same : ∀ j ∈ members (step v.P p).senders.val, ∀ a ∈ (u j).2, a.2.1 = V a.1) : False := by
  have np : ¬ c.load.Packed := by simp [(carrier_facts h.facts hp.1 hc).2.2.2.2.2.1, pk]
  obtain ⟨d1, d2⟩ := desk_plain h hp hc E cls pk
  simp only [Off, pk] at o
  refine o.2 (Eq.symm (d1.trans ?_))
  have each (j) (hj : j ∈ members (step v.P p).senders.val) := agree_shift h E (h.ring (h.facts.rings p hp.1) cls) (fun hr => by
    have w := (h.alg.narrow _ hr).1
    simp only [elementOf, if_neg np]
    exact sub_mem ((d2 w).1 j hj) (add_mem ((E.small _).1 (o.1 w j hj)) (keys_mem h hp hc E cls H hr hj))) (H.gives j hj).2
  simp only [elementOf, if_neg np] at each
  rw [mul_sum, sum_congr rfl each, ← mul_sum, sum_add_distrib,
    sum_congr rfl fun j hj => keys_eq h hp hc E cls H same hj, sum_list, List.sum_eq_zero fun x m => ?_, add_zero]
  obtain ⟨B, mB, rfl⟩ := List.mem_map.1 m
  simp only [setsOf, if_neg np, List.mem_filter, List.mem_range, decide_eq_true_eq] at mB
  simp only [keyWeight, if_neg np]
  rw [← sum_mul, ← sum_filter, show (members (step v.P p).senders.val).filter (B.testBit ·) = members B from
    Subset.antisymm (fun j m => mem_members.2 ⟨(mem_members.1 (mem_filter.1 m).1).1, (mem_filter.1 m).2⟩)
      fun j m => mem_filter.2 ⟨sub_of_and mB.2.2 m, (mem_members.1 m).2⟩,
    pair_signs (mB.1.trans_le (Nat.pow_le_pow_right two_pos (by have := h.framed.n_le; omega))) mB.2.1, zero_mul]
variable {S most} (B : IsBundle v.P c.load S most) (hr : C.narrow (step v.P p).ring)
include B hr
omit hp H in
theorem bundle_slots (lt : p < v.P.steps.val.length) : 1 ≤ c.load.slots.2 ∧ c.load.slots.1 + c.load.slots.2 ≤ v.P.terms.slots.val ∧ c.load.slots.2 ≤ span v.P :=
  let ⟨r1, r2⟩ := round_facts h.facts lt
  let ⟨e, m, _⟩ := carrier_facts h.facts lt hc
  (Plans.load_slots h.firm r1 r2 (e ▸ m)).2
theorem spilled_mem (s k : ℕ) : spilled C v c i u s k ∈ E.J := sum_mem fun j hj =>
  mul_mem (mul_mem (E.weight_mem h.alg ..) (mul_mem (E.indicator_mem h.alg ..) (pow_mem E.sites.2.2 _))) (Honest.Rows.getD_mem _ (fun y m =>
    (E.small _).1 ((H.parts j (((carrier_facts h.facts hp.1 hc).2.2.2.1.symm.trans B.senders).symm ▸ hj)).2 y m)) k)
/-- Parts that lie under a number give it at their own slot and coordinate alone. -/
theorem spilled_part {s b k x} (hs : s ∈ Ico c.load.slots.1 (c.load.slots.1 + c.load.slots.2)) (hb : b < eachOf v.P (step v.P p).ring)
    (hk : k < (entries v.P c.load (elementOf c i)).length) (w : Under C v (step v.P p).ring (entries v.P c.load (elementOf c i))[k].1 (fun j => (u j).1.getD k 0) x) :
    let a := (entries v.P c.load (elementOf c i))[k]
    Tame.part C (step v.P p).ring b (spilled C v c i u s k) = if a.1 = s ∧ a.2.1 = b then C.shift (step v.P p).ring * x else 0 := by
  intro a
  obtain ⟨g, γ, on, e1, e2⟩ := w
  obtain ⟨z, mz, d, hd, -, ea⟩ := (mem_entries B).1 (List.getElem_mem hk)
  obtain ⟨-, -, -, s1, s2, -⟩ := B.places z mz
  have er := (carrier_facts h.facts hp.1 hc).2.2.1
  have sp := spill h E (bundle_slots h hc E cls B hr hp.1) hs (u := a.1) (by rw [show a = _ from ea.symm]; exact mem_Ico.2 ⟨s1, s2⟩) on
  rw [E.part_one hr (spilled_mem h hp hc E cls H B hr s k) (c := a.2.1) (a := if a.1 = s then x else 0) (by rw [show a = _ from ea.symm, ← er]; exact hd) ?_ hb]
  · by_cases c1 : a.1 = s <;> by_cases c2 : b = a.2.1 <;> simp [c1, c2, eq_comm]
  · rw [spilled, mul_sum, sum_congr rfl (g := fun j => C.shift (step v.P p).ring * (C.z ^ a.2.1 * (C.weight v.P.terms (preparers v.P) j s *
      (C.pick (indicatorAt v.P.terms c.load.slots j a.1) * g j)))) fun j hj => by
        rw [mul_left_comm, e2 j hj, getElem!_pos (entries ..) k hk, factorAt]; ring, ← mul_sum, ← mul_sum, sp]
    split
    · rw [mul_left_comm, e1, mul_left_comm]
    · simp
theorem packed_off {s} (pk : (step v.P p).packed = some s) (o : Off C v p i t) {V : ℕ → Bytes}
    (same : ∀ j ∈ members (step v.P p).senders.val, ∀ a ∈ (u j).2, a.2.1 = V a.1) {m} (hm : m < (entries v.P c.load (elementOf c i)).length)
    (em : (entries v.P c.load (elementOf c i))[m] = (s.val, (c.first + i) / c.load.count, p, i))
    (hs : s.val ∈ Ico c.load.slots.1 (c.load.slots.1 + c.load.slots.2)) (none : ∀ k < (entries v.P c.load (elementOf c i)).length, k ≠ m →
      C.coordinate (spilled C v c i u s.val k) ((c.first + i) / c.load.count) (bitsOf (step v.P p).ring) = 0) : False := by
  have pd : c.load.Packed := ⟨_, B.carry⟩
  have all : (step v.P p).senders.val = preparers v.P := (carrier_facts h.facts hp.1 hc).2.2.2.1.symm.trans B.senders
  obtain ⟨-, hb, d1, -, d2⟩ := desk_packed h hp hc E cls pk
  have w := (h.alg.narrow _ hr).1
  simp only [Off, pk, all] at o
  obtain ⟨small, x, ⟨g, γ, on, e1, e2⟩, ne⟩ := o
  have parts := H.parts
  have gives := H.gives
  simp only [all, if_pos pd, if_neg w] at parts gives
  have mem (j) (hj : j ∈ members (preparers v.P)) (k) : (u j).1.getD k 0 ∈ E.J :=
    Honest.Rows.getD_mem _ (fun y m => (E.small _).1 ((parts j hj).2 y m)) k
  have sum : C.shift (step v.P p).ring * ∑ j ∈ members (preparers v.P), C.weight v.P.terms (preparers v.P) j s.val *
      C.lane (step v.P p).ring (message log v.P p c j) ((c.first + i) % c.load.count) =
      C.shift (step v.P p).ring * ∑ k ∈ range (entries v.P c.load (elementOf c i)).length, spilled C v c i u s.val k := by
    have each (j) (hj : j ∈ members (preparers v.P)) := E.agree _ hr _ _ (by
      rw [zip_sum _ (parts j hj).1]
      exact sub_mem (by rw [elementOf, if_pos pd]; exact d1 j hj) (add_mem (sum_mem fun k _ => mul_mem (mul_mem (E.indicator_mem h.alg ..)
        (pow_mem E.sites.2.2 _)) (mem j hj k)) (keys_mem h hp hc E cls H hr (all ▸ hj)))) (gives j hj).2
    rw [mul_sum, sum_congr rfl fun j hj => by
      rw [mul_left_comm, show (c.first + i) % c.load.count = elementOf c i from (if_pos pd).symm, each j hj, mul_left_comm, zip_sum _ (parts j hj).1,
        keys_eq h hp hc E cls H same (all ▸ hj), mul_add, mul_sum, ← List.sum_map_mul_left], ← mul_sum, sum_add_distrib, sum_comm, sum_list,
      List.sum_eq_zero fun x m => ?_, add_zero]
    · simp only [spilled, mul_assoc]
    obtain ⟨D, mD, rfl⟩ := List.mem_map.1 m
    simp only [← mul_assoc, ← sum_mul, keyWeight, if_pos pd]
    rw [cover_zero h E (bundle_slots h hc E cls B hr hp.1) hs (by simpa [setsOf, pd] using mD), zero_mul]
  refine ne ?_
  rw [d2, E.part_congr hr (sum_mem fun j hj => mul_mem (E.weight_mem h.alg ..) (d1 j hj)) (sum_mem fun k _ => spilled_mem h hp hc E cls H B hr _ k) sum hb,
    ← range_sum', E.part_sum hr (fun k _ => spilled_mem h hp hc E cls H B hr _ k) hb, range_sum', sum_eq_single_of_mem m (mem_range.2 hm) fun k hk ne => by
      rw [Tame.part, none k (mem_range.1 hk) ne, Nat.cast_zero, mul_zero],
    spilled_part h hp hc E cls H B hr hs hb hm (x := x) ⟨g, γ, em ▸ on, e1, fun j hj => Eq.trans ?_ (e2 j hj)⟩, em, if_pos ⟨rfl, rfl⟩]
  have lt : m < (u j).1.length := (parts j hj).1 ▸ hm
  dsimp only
  refine E.agree _ hr _ _ (sub_mem (mem j hj m) ((E.small _).1 (small w j hj))) ((gives j hj).1
    ((entries v.P c.load (elementOf c i))[m], (u j).1.getD m 0) (List.mem_iff_getElem.2 ⟨m, by simp [hm, lt], ?_⟩) ?_)
  · rw [List.getElem_zip, List.getD_eq_getElem _ _ lt]
  · rw [em]

end Refine.SeedEngineFirm.Dispute.Ends
