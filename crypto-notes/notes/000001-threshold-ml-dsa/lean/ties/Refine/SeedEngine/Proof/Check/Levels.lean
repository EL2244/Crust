import Refine.SeedEngine.Statement.Levels
import Refine.SeedEngine.Proof.Check.Batch
import Refine.SeedEngine.Proof.Check.Facts
/-! # Layouts, weights and the end of the levels -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngine.Batch.Check.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open Finset hiding fold
open Refine.Mldsa (Gives read)
variable {R T : Type} [CommRing R] {C : Checks R} {good : T → Prop} {el : T → R}
variable {P : Plan} {f : Folds}

theorem sum_cross (a c : List R) {b s : ℕ} (h : a.length ≤ b * s) : ∑ m ∈ range b, cross a c s m m = dot a c := by
  rw [dot_getD a c (n := b * s) (by omega), SeedEngine.Proof.Check.sum_blocks]; rfl
theorem dot_blend (p : Parts R) (b : ℕ) (z : R) :
    dot (blend (basisAt C b z) (p.near C b) p.xs ++ blend (basisAt C b z) (p.far b) p.xw)
      (blend (basisAt C b z) (p.near C b) p.ys ++ blend (basisAt C b z) (p.far b) p.yw) =
    SeedEngine.inner (p.size C b) (fold C.nodes b (p.size C b) ((p.laid C b).X ()) z) (fold C.nodes b (p.size C b) ((p.laid C b).Y ()) z) := by
  rw [← map_all, ← map_all, ← List.range_eq_range', dot_range]; rfl
theorem _root_.Refine.SeedEngine.Batch.Proof.layouts_holds : Layouts := fun R _ C p b p0 b0 h => by
  refine ⟨?_, fun apart kept z => ?_⟩
  · obtain ⟨g, hg⟩ := h
    have e1 : p.xs.length ≤ b * p.near C b := by
      rw [Parts.near, hg, Nat.mul_div_cancel_left _ p0, Nat.mul_left_comm]; exact Nat.mul_le_mul_left _ (le_mul_upto g b0)
    rw [error_eq p ⟨g, hg⟩, ← sum_cross _ _ e1, ← sum_cross p.xw _ (le_mul_upto _ b0), ← sum_add_distrib]
    simp only [Triple.error, SeedEngine.inner, univ_unique, sum_singleton, SeedEngine.Proof.Check.sum_blocks]
    exact congrArg (· - p.z) (sum_congr rfl fun m _ => sum_lay ..)
  · have z' : ((p.laid C b).next C.nodes b (p.size C b) () (fun m => kept.getD (m - 1) 0) z).Z () = (p.next C b apart kept z).z := rfl
    have d : C.pack ∣ (p.next C b apart kept z).xs.length := by
      cases apart
      · simp [next_joined]
      · simp [next_apart, Parts.near]
    refine ⟨d, ?_⟩
    rw [error_eq _ d, Triple.error, univ_unique, sum_singleton, z']
    congr 1
    refine Eq.trans ?_ (dot_blend p b z)
    cases apart
    · simp [next_joined, dot]
    · rw [next_apart, dot_append (by simp)]

/-- The claim has g groups and w other entries. -/
def Shape (C : Checks R) (σ : Side R) (g w : ℕ) : Prop := ∀ now, (σ.main now).xs.length = C.pack * g ∧ (σ.main now).xw.length = w
theorem Shape.step (p0 : 0 < C.pack) {σ σ' : Side R} {g w x l t i j} (h : Shape C σ g w) (e : σ.fold C P f x l t i = some (some σ', j)) :
    if (f.split && l == 0) then Shape C σ' (upto g (blocks f l)) (upto w (blocks f l))
    else Shape C σ' 0 (C.pack * upto g (blocks f l) + upto w (blocks f l)) := by
  obtain ⟨a, -, e⟩ := Option.map_eq_some_iff.1 e
  have e := (Prod.mk.inj e).1
  split at e
  · cases e
  obtain rfl := Option.some.inj e
  split
  · next k => exact fun now => by simp [k, next_apart, Parts.near, Parts.far, h now, Nat.mul_div_cancel_left _ p0]
  · next k => exact fun now => by simp [k, next_joined, Parts.near, Parts.far, h x.points, Nat.mul_div_cancel_left _ p0]
theorem first_shape (hf : FoldsOk C P f) (ne : C.small ≠ C.whole) (hg : C.small ≠ .Large) (h1 : P.terms.slots.val = 1) (h0 : f.blocks.val ≠ []) {x : Mem} {t i σ j}
    (hx : ∀ k < f.small.val.length, ∀ a ∈ (line P (order f)[k]!).form.star,
      (C.lanes (x.points a.2.val)).length = (node P a.2.val).count.val) (e : Side.batch C P f x t i = some (σ, j)) : Shape C σ (groups C P f) (singles C P f + 1) := by
  obtain ⟨⟨w, j'⟩, -, e⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨rfl, -⟩ := Prod.mk.inj e
  have slot : ∀ k < (order f).length, inSlot 0 (weighed C P f w k) = true := fun k hk => by
    have := (hf.lines _ (order_mem hk)).2.2
    unfold RowOk at this
    simp only [inSlot, weighed]
    split at this
    · next a e => have := this.1; rw [e]; simp; omega
    · next e => rw [e]; rfl
  have last : f.last.toList.length = 1 := by
    have := hf.last
    split at this
    · exact absurd this h0
    · next e => simp [e]
  have s0 : (smalls C P f w).filter (inSlot 0) = smalls C P f w := List.filter_eq_self.2 fun l hl => by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hl
    exact slot _ (by rw [order_length]; have := List.mem_range.1 hk; omega)
  have w0 : (wholes C P f w).filter (inSlot 0) = wholes C P f w := List.filter_eq_self.2 fun l hl => by
    rw [wholes_eq] at hl
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hl
    exact slot _ (by rw [order_length]; have := List.mem_range.1 hk; omega)
  intro now
  simp only [claimIn, s0, w0, List.length_append, List.length_map, last, List.length_flatMap, lefts_length, dot_lengths, stars_length]
  rw [groups_eq hg, singles_eq hg, smalls, wholes_eq, List.map_map, List.map_map, List.map_map, List.map_map, ← List.sum_map_mul_left]
  constructor
  · refine congrArg _ (List.map_congr_left fun k hk => ?_)
    have hk := List.mem_range.1 hk
    have r := (small_at hf hk).2
    simp only [Function.comp, cost, takes, width, weighed, r, Nat.mul_assoc, if_true]
    cases c : (line P (order f)[k]!).dot with
    | none => rfl
    | some d => rw [((hf.lines _ (order_mem (by rw [order_length]; omega))).1 d c).2.2.2.2.1]; rfl
  · rw [← Nat.add_assoc, ← Nat.add_assoc, Nat.add_comm (List.sum _) (List.sum _)]
    refine congrArg (· + 1) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg _ (List.map_congr_left fun k hk => ?_))
      (congrArg _ (List.map_congr_left fun k hk => ?_))) rfl)
    · have hk := List.mem_range.1 hk
      have r : ¬ _ = C.small := fun e => ne (e.symm.trans (whole_at hf hk).2)
      have d : (line P (order f)[f.small.val.length + k]!).dot = none := Option.eq_none_iff_forall_not_mem.2 fun d m =>
        r ((hf.lines _ (order_mem (by rw [order_length]; omega))).1 d m).1
      simp only [Function.comp, cost, takes, width, weighed, if_neg r, d, Option.elim_none]
      exact congrArg (· * _) (if_neg r)
    · have := hx k (List.mem_range.1 hk)
      simp only [Function.comp, starRights, starLanes, weighed]
      cases c : (line P (order f)[k]!).form.star with
      | none => rfl
      | some a => simpa using this a c
theorem upto_upto (n : ℕ) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : upto (upto n a) b = upto n (a * b) := by
  have e : ∀ m, upto n a ≤ m * b ↔ n ≤ m * (a * b) := fun m => by
    rw [upto, Nat.div_le_iff_le_mul_add_pred ha, show a * (m * b) = m * (a * b) by ring]; omega
  have f : ∀ n c m : ℕ, 0 < c → (upto n c ≤ m ↔ n ≤ m * c) := fun n c m h => by
    rw [upto, Nat.div_le_iff_le_mul_add_pred h, Nat.mul_comm]; omega
  exact eq_of_forall_ge_iff fun m => by rw [f _ _ _ hb, e, f _ _ _ (Nat.mul_pos ha hb)]
theorem ends_from (p0 : 0 < C.pack) (hf : FoldsOk C P f) (h0 : f.blocks.val ≠ []) {x : ℕ → Mem} {t : ℕ → Tape} {i j : ℕ → ℕ} {σ : ℕ → Side R}
    (s0 : Shape C (σ 0) (groups C P f) (singles C P f + 1))
    (step : ∀ l < f.blocks.val.length, (σ l).fold C P f (x (l + 1)) l (t (l + 1)) (i (l + 1)) = some (some (σ (l + 1)), j (l + 1))) :
    ∀ now, ((σ f.blocks.val.length).main now).size C 1 = 1 := by
  have len := nats_length f.blocks.val
  have later : ∀ rest l n, (nats f.blocks.val).drop l = rest → 0 < l → l ≤ f.blocks.val.length → Later n rest → 0 < n → Shape C (σ l) 0 n →
      Shape C (σ f.blocks.val.length) 0 1 := fun rest => by
    induction rest with
    | nil =>
      intro l n e _ hl hn n0 s
      have := List.drop_eq_nil_iff.1 e
      obtain rfl : l = f.blocks.val.length := by omega
      obtain rfl : n = 1 := le_antisymm hn n0
      exact s
    | cons b rest ih =>
      intro l n e l0 hl ⟨n1, hb, hn⟩ n0 s
      have hl : l < (nats f.blocks.val).length := by
        by_contra k
        rw [List.drop_eq_nil_iff.2 (by omega)] at e; cases e
      rw [List.drop_eq_getElem_cons hl] at e
      have eb : blocks f l = b := by rw [blocks, getElem!_pos (nats f.blocks.val) l hl]; exact (List.cons.inj e).1
      have := s.step p0 (step l (by omega))
      rw [if_neg (by simp; omega), eb, upto_zero (by omega), Nat.mul_zero, Nat.zero_add] at this
      exact ih (l + 1) _ (List.cons.inj e).2 (by omega) (by omega) hn (upto_pos n0 (by omega)) this
  have b0 := (blocks_bounds hf.counts (List.length_pos_iff.2 h0)).1
  have s1 := s0.step p0 (step 0 (List.length_pos_iff.2 h0))
  have w0 := upto_pos (n := singles C P f + 1) (b := blocks f 0) (by omega) (by omega)
  suffices s : Shape C (σ f.blocks.val.length) 0 1 from fun now => by simp [Parts.size, Parts.near, Parts.far, s now, upto_one]
  have c := hf.counts.2
  split at c
  swap; · exact absurd c h0
  split at c
  · next r =>
    have sp : f.split = false := by
      cases k : f.split
      · rfl
      · have := (split_facts hf.counts k).2; omega
    have all : ∀ l ≤ f.blocks.val.length, Shape C (σ l) 0 (upto (singles C P f + 1) ((nats f.blocks.val).take l).prod) := fun l hl => by
      induction l with
      | zero => simpa [upto_one, r.2] using s0
      | succ l ih =>
        have hl' : l < (nats f.blocks.val).length := by omega
        have b2 := (blocks_bounds hf.counts (show l < _ from hl)).1
        have := (ih (by omega)).step p0 (step l hl)
        rw [if_neg (by simp [sp]), upto_zero (by omega), Nat.mul_zero, Nat.zero_add, upto_upto _ (List.prod_pos fun b m => by
          have := c.1 b (List.mem_of_mem_take m); omega) (by omega)] at this
        rwa [List.prod_take_succ _ _ hl', ← getElem!_pos (nats f.blocks.val) l hl']
    have := all _ le_rfl
    rw [← len, List.take_length] at this
    have one : upto (singles C P f + 1) (nats f.blocks.val).prod = 1 :=
      le_antisymm (by rw [upto, Nat.div_le_iff_le_mul_add_pred (by omega)]; omega) (upto_pos (by omega) (by omega))
    rwa [one, len] at this
  obtain ⟨rest, c⟩ := c
  split at c
  · next sp =>
    have e1 : blocks f 1 = 8 := by rw [blocks, c.1]; rfl
    have l2 : 2 ≤ f.blocks.val.length := by rw [← len, c.1]; simp
    rw [if_pos (by simp [sp])] at s1
    have s2 := s1.step p0 (step 1 (by omega))
    rw [if_neg (by simp), e1] at s2
    refine later rest 2 _ (by rw [c.1]; rfl) (by omega) l2 ?_ (by have := upto_pos w0 (b := 8) (by omega); omega) s2
    rw [blocks, c.1]; exact c.2
  · next sp =>
    rw [if_neg (by simp [sp])] at s1
    refine later rest 1 _ (by rw [c.1]; rfl) (by omega) (List.length_pos_iff.2 h0) ?_ (by omega) s1
    rw [blocks, c.1]; exact c.2
theorem ends_of (p0 : 0 < C.pack) (ne : C.small ≠ C.whole) (hg : C.small ≠ .Large) (hf : FoldsOk C P f) (h1 : P.parties.folds = true → P.terms.slots.val = 1)
    (h0 : f.blocks.val ≠ []) (x : ℕ → Mem) (t : ℕ → Tape) (i j : ℕ → ℕ) (σ : ℕ → Side R) (hx : ∀ k < f.small.val.length,
      ∀ a ∈ (line P (order f)[k]!).form.star, (C.lanes ((x 0).points a.2.val)).length = (node P a.2.val).count.val)
    (e0 : Side.batch C P f (x 0) (t 0) (i 0) = some (σ 0, j 0)) (step : ∀ l < f.blocks.val.length,
      (σ l).fold C P f (x (l + 1)) l (t (l + 1)) (i (l + 1)) = some (some (σ (l + 1)), j (l + 1))) :
    ∀ now, ((σ f.blocks.val.length).main now).size C 1 = 1 :=
  ends_from p0 hf h0 (first_shape hf ne hg (h1 (folds_of hf h0)) h0 hx e0) step
theorem ends_in (p0 : 0 < C.pack) (ne : C.small ≠ C.whole) (hg : C.small ≠ .Large) (hf : FoldsOk C P f)
    (h1 : P.parties.folds = true → P.terms.slots.val = 1) :
    EndsIn C P f := fun h0 x t i j σ hx => ends_of p0 ne hg hf h1 h0 x t i j σ fun k hk => hx _ (by
    have hk : k < (nats f.small.val).length := by simpa using hk
    rw [order, List.getElem!_eq_getElem?_getD, List.getElem?_append_left hk, List.getElem?_eq_getElem hk]
    exact List.getElem_mem hk)
theorem plain_grouped (pl : PlainRing C.small ∧ PlainRing C.whole) : C.small ≠ .Large := fun e => by simpa [e, PlainRing] using pl.1
/-- The lines of a check ring over a field have no stars. -/
theorem starless (pl : PlainRing C.small ∧ PlainRing C.whole) (hf : FoldsOk C P f) {i : ℕ} (hi : i ∈ order f) : (line P i).form.star = none := by
  have r : PlainRing (line P i).ring := by
    rcases List.mem_append.1 hi with h | h
    · exact (small_mem hf h).2 ▸ pl.1
    · exact (whole_mem hf h).2 ▸ pl.2
  have ok := (hf.lines i hi).2.2
  unfold RowOk at ok
  split at ok
  · exact no_star ok.2.2.1 (fun n => (r.narrow n).1) (fun e => by simp [e, PlainRing] at r) fun e => by simp [e, PlainRing] at r
  · exact ok.2.2.2.1
theorem small_starless (pl : PlainRing C.small ∧ PlainRing C.whole) (hf : FoldsOk C P f) {p : Wire × Wire → Prop} (k : ℕ)
    (hk : k < f.small.val.length) : ∀ a ∈ (line P (order f)[k]!).form.star, p a := by
  rw [starless pl hf (order_mem (by rw [order_length]; omega))]; nofun
theorem stars_nil (pl : PlainRing C.small ∧ PlainRing C.whole) (hf : FoldsOk C P f) (w : List R) (s : ℕ) (y : ℕ → Vec) :
    ((smalls C P f w).filter (inSlot s)).flatMap (starLefts C y) = [] ∧ ((smalls C P f w).filter (inSlot s)).flatMap (starRights C y) = [] := by
  constructor <;> refine List.flatMap_eq_nil_iff.2 fun l hl => ?_ <;> obtain ⟨k, hk, e⟩ := mem_smalls (List.mem_filter.1 hl).1 <;>
    simp only [starLefts, starRights, e, starless pl hf (order_mem (k := k) (by rw [order_length]; omega)), Option.toList_none, List.flatMap_nil]
/-- With no dot and no part the claim has the two sums of section 5 alone. -/
theorem simple_lines (h : Simple P) (hf : FoldsOk C P f) {w : List R} {l} (hl : l ∈ smalls C P f w) : l.1.dot = none ∧ l.1.parts.val = [] := by
  obtain ⟨k, hk, e⟩ := mem_smalls hl
  have lt := (small_at hf hk).1
  exact e ▸ h.lines _ (line_eq lt ▸ List.getElem_mem lt)
theorem dots_nil (h : Simple P) (hf : FoldsOk C P f) (w : List R) (s : ℕ) (y : ℕ → Vec) :
    ((smalls C P f w).filter (inSlot s)).flatMap (dotLefts C y) = [] ∧ ((smalls C P f w).filter (inSlot s)).flatMap (dotRights C y) = [] := by
  constructor <;> refine List.flatMap_eq_nil_iff.2 fun l hl => ?_ <;>
    simp only [dotLefts, dotRights, (simple_lines h hf (List.mem_filter.1 hl).1).1, Option.toList_none, List.flatMap_nil]
theorem smallIn_simple (h : Simple P) (hf : FoldsOk C P f) (w : List R) (x : Mem) (s : ℕ) :
    (smalls C P f w).map (smallIn C P x s) = (smalls C P f w).map (linearIn C x s) := List.map_congr_left fun l hl => by
  simp [smallIn, partsIn, simple_lines h hf hl]
/-- The rules of a fold over K or F. -/
theorem foldsK {f : Folds} (c : CheckOk P) (hf : f ∈ P.folds.val) (r : f.ring = .K) : FoldsOk checkK P f := by
  simpa only [r] using c.2 f (List.mem_append_left _ hf)
theorem foldsF {f : Folds} (c : CheckOk P) (hf : f ∈ P.folds.val) (r : f.ring = .F) : FoldsOk checkF P f := by
  simpa only [r] using c.2 f (List.mem_append_left _ hf)
/-- The entries of a star have the weighted sum of its rows as their inner product. -/
theorem dot_star (rg : Rings C) (lanes : Lanes C) {s x} (hs : Stands P s x) {l : Line × List R} (h : Small C P x l.1) :
    dot (starLefts C x.points l) (starRights C x.points l) = ∑ i ∈ range l.1.count.val, rowWeight C l i *
      l.1.form.star.elim 0 fun a => (starOf l.1.count.val (C.lanes (x.points a.1.val)) (C.lanes (x.points a.2.val))).getD i 0 := by
  unfold starLefts starRights
  cases c : l.1.form.star with
  | none => simp [dot]
  | some a =>
    obtain ⟨p, ⟨lt, r, n⟩, k⟩ := h.form.1.1 a c
    have few : l.1.count.val ≤ 256 := k.elim (fun k => k.1.elim fun n z => absurd z (rg.narrow n).1) (·.2.1)
    have v := hs.point lt
    rw [r, n] at v
    have len := (lanes _ _ _ _ _ v).2 (h.star _ (by simp [starWires, c]))
    simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil, Option.elim, entry, if_pos h.ring]
    rw [dot_getD _ _ (n := 256 * p) (by simp [len]), sum_congr rfl fun k hk => by rw [len, getD_range_map, if_pos (mem_range.1 hk)],
      sum_congr rfl (s₂ := range l.1.count.val) fun i hi => by
        rw [starOf, getD_range_map, if_pos (mem_range.1 hi), len, Nat.mul_div_cancel_left _ (by omega),
          Nat.div_eq_of_lt ((mem_range.1 hi).trans_le few), Nat.mod_eq_of_lt ((mem_range.1 hi).trans_le few)],
      Nat.mul_comm 256, SeedEngine.Proof.Check.sum_blocks]
    simp only [starAt, sum_mul, mul_sum]
    symm
    rw [sum_comm]
    refine sum_congr rfl fun l _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun b hb => sum_congr rfl fun i _ => ?_
    have hb := mem_range.1 hb
    rw [show (l * 256 + b) % 256 = b by omega, show l * 256 + b - b = 256 * (p * 0 + l) by omega, show l * 256 + b = 256 * l + b by omega]
    ring
theorem over_add (z : R) (d : Dot) (g : ℕ) (w : List R) (p q : ℕ → R) :
    overLanes z d g w (fun i => p i + q i) = overLanes z d g w p + overLanes z d g w q := by
  simp only [overLanes, mul_add, sum_add_distrib]
theorem weighs_of (p0 : 0 < C.pack) (rg : Rings C) (lanes : Lanes C) {al} (hf : All.FitsAs C P f al) {s x} (hs : Stands P s x) (ht : RowsThere P f x) :
    WeighsIn C P f x := fun w slot => by
  have ne := rg.ne
  have all := small_all (w := w) rg lanes hf hs ht
  rw [claim_error p0 all, summed, List.map_append, List.sum_append, dot_append (by simp only [List.length_flatMap, stars_length]),
    dot_flatMap _ _ _ (stars_length _), dot_flatMap _ _ _ fun l => by rw [lefts_length, rights_length], sum_filter', sum_filter',
    add_add_add_comm, ← List.sum_map_add, ← List.sum_map_add]
  congr 1 <;> refine congrArg _ (List.map_congr_left fun l hl => ?_)
  · obtain ⟨a, e⟩ := Option.ne_none_iff_exists'.1 (all l hl).1
    obtain ⟨k, hk, el⟩ := mem_smalls hl
    obtain ⟨f1, f2, -⟩ := small_facts hf rg ht hk
    rw [← el] at f1 f2
    rw [← add_assoc, add_comm]
    refine congrArg _ ?_
    cases c : l.1.dot with
    | none =>
      simp only [inSlot, slotOf, e, Option.elim_some, beq_iff_eq, own, c, if_true, Bool.not_false]
      split
      · rw [dot_star rg lanes hs f1, rowSum, ← sum_add_distrib]
        exact sum_congr rfl fun i _ => by simp only [row, productsAt, if_true]; ring
      · exact add_zero 0
    | some d =>
      simp only [inSlot, slotOf, e, Option.elim_some, beq_iff_eq, own, c, dotPlain, dotLefts, dotRights, starLefts,
        (f2.dot d c).1.alone.2.1, Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil, over_add]
      split
      · rw [Dots.joins R C.basis d C.pack l.2 fun a => C.lanes (x.points a)]
        unfold dotAt
        simp [dot, add_comm]
      · exact add_zero 0
  · rw [wholes_eq] at hl
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hl
    have r := (whole_in hf (List.mem_range.1 hk)).2
    have fit := hf.lines _ (order_mem (k := f.small.val.length + k) (by rw [order_length]; have := List.mem_range.1 hk; omega))
    generalize hl : weighed C P f w (f.small.val.length + k) = l
    have el : line P (order f)[f.small.val.length + k]! = l.1 := by rw [← hl]; rfl
    rw [el] at r fit
    have ok := fit.2.2
    simp only [linearIn, inSlot, partsIn, no_dot fit r ne, List.map_nil, List.sum_nil, zero_add]
    split at ok
    · next a e =>
      simp only [e, Option.elim, beq_iff_eq]
      split
      · rw [lefts, rights, dot_flatMap _ _ _ (by simp), List.map_congr_left (g := fun p => ∑ i ∈ range l.1.count.val,
          rowWeight C l i * (entry C l.1 (x.points p.1.val) i * entry C l.1 (x.points p.2.val) i)) fun p _ => ?_, sum_swap, ← sum_add_distrib]
        · have st := no_star ok.2.2.1 (fun n z => (rg.narrow n).2 (r.symm.trans z)) (fun z => rg.whole (r.symm.trans z))
            fun z => rg.large.1 (r.symm.trans z)
          exact sum_congr rfl fun i _ => by rw [row, st, Option.elim_none, add_zero, mul_add]
        · rw [dot_range, width, if_neg (r ▸ ne.symm)]
          exact sum_congr rfl fun i _ => mul_assoc ..
      · exact add_zero 0
    · next e => simp [e, lefts, row, ok.2.2.1, ok.2.2.2.1, dot]
theorem weighs_in (p0 : 0 < C.pack) (rg : Rings C) (hP : Plain P) (hf : FoldsOk C P f) (h1 : P.parties.folds = true → P.terms.slots.val = 1)
    {s x} (hs : Stands P s x) (ht : RowsThere P f x) (lanes : Lanes C) : WeighsIn C P f x := weighs_of p0 rg lanes (hf.fits hP rg h1) hs ht

end Refine.SeedEngine.Batch.Check.Proof
