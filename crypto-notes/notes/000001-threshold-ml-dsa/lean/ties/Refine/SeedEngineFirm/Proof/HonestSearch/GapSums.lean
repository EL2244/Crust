import Refine.SeedEngineFirm.Proof.HonestSearch.Base
/-! # The gap of the ties as the sum of its parts by owner -/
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
variable {R T : Type} [CommRing R] {C : Dead R T} {v : View R} {o : Own R} {m : ℕ}

theorem range_total (n : ℕ) (f : ℕ → R) : ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n <;> simp_all [List.range_succ, sum_range_succ]
theorem flat_total {α β : Type} (l : List α) (g : α → List β) (f : β → R) : ((l.flatMap g).map f).sum = (l.map fun a => ((g a).map f).sum).sum := by
  induction l <;> simp_all
theorem filter_sum {α : Type} (l : List α) (p : α → Bool) (f : α → R) : ((l.filter p).map f).sum = (l.map fun a => if p a then f a else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases c : p a <;> simp [List.filter_cons, c, ih]
theorem list_sum_mul {α : Type} (l : List α) (n : ℕ) (f : α → ℕ → R) (g : ℕ → R) :
    ∑ t ∈ range n, (l.map (f · t)).sum * g t = (l.map fun a => ∑ t ∈ range n, f a t * g t).sum := by
  induction l <;> simp_all [add_mul, sum_add_distrib]
theorem fiber_sum {α : Type} (l : List α) (key : α → ℕ) (f : α → R) {n : ℕ} (h : ∀ a ∈ l, key a < n) :
    ∑ j ∈ range n, ((l.filter (key · = j)).map f).sum = (l.map f).sum := by
  simp only [filter_sum, decide_eq_true_eq]
  induction l with
  | nil => simp
  | cons a l ih => simp [sum_add_distrib, ih fun b m => h b (.tail _ m), h a (.head _)]
theorem zip_sum {α : Type} [Inhabited α] (l : List α) (f : α × ℕ → R) : (l.zipIdx.map f).sum = ∑ k ∈ range l.length, f (l[k]!, k) := by
  rw [← range_total]
  exact congrArg _ (List.ext_getElem (by simp) fun k h _ => by simp [List.getElem?_eq_getElem (show k < l.length by simpa using h)])
theorem join_sum (l : List ℕ) (g : R) {n : ℕ} (h : l.length ≤ n) : (l.mapIdx fun i (x : ℕ) => (x : R) * g ^ i).sum = ∑ t ∈ range n, (l.getD t 0 : R) * g ^ t := by
  rw [Slots.sum_mapIdx l, sum_subset (range_subset_range.2 h) fun t _ ht => by rw [List.getElem?_eq_none (by simpa using ht)]; rfl]
  exact sum_congr rfl fun t _ => by rw [List.getD_eq_getElem?_getD]; cases l[t]? <;> simp
theorem dot_sum (a b : List ℕ) {n : ℕ} (h : b.length ≤ n) : dot (a.map ((↑) : ℕ → R)) (b.map (↑)) = ∑ k ∈ range n, (a.getD k 0 : R) * b.getD k 0 := by
  induction a generalizing b n with
  | nil => simp [dot]
  | cons x a ih =>
    cases b with
    | nil => simp [dot]
    | cons y b =>
      obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by simp at h; omega⟩
      have := ih b (n := n) (by simpa using h)
      simp only [dot, List.map_cons, List.zipWith_cons_cons, List.sum_cons, sum_range_succ', List.getD_cons_succ, List.getD_cons_zero] at this ⊢
      rw [this, add_comm]
theorem last_sum {α : Type} {l : List α} (h : l.length ≤ 1) (f : α → R) : l.getLast?.elim 0 f = (l.map f).sum := by
  rcases l with _ | ⟨a, _ | _⟩ <;> simp_all
theorem whole_of_lanes {S : Sum R} (h : ∀ a ∈ S.terms, ∃ w i, a.1 = .lane w i) :
    whole C v o S = (S.terms.map fun a => a.2 * (value C v o a.1).getD 0).sum := by
  rw [whole, part, range', List.drop_zero, Nat.sub_zero, List.take_length, mapM_of_each (g := fun a => a.2 * (value C v o a.1).getD 0) fun a m => by
    obtain ⟨w, i, e⟩ := h a m; simp [e, value]]
  rfl

/-- The ring tests the ties of the modulus m. -/
structure TieRing (C : Dead R T) (m : ℕ) : Prop where
  whole : C.whole = gapRing m ∧ m ≤ 1
  lane : ∀ y i, C.lane (tieRing m) y i = (residue m y i : R)
  join : ∀ l, C.join l = (l.mapIdx fun i (x : ℕ) => (x : R) * C.basis ^ i).sum
  gap : ∀ P y x n s, s < n → (C.values (linkGap P y x m n)).getD s 0 = ∑ t ∈ range (sumCount m), Batch.gapAt R P y x m s t * C.basis ^ t
theorem TieRing.ring (h : TieRing C m) {k : ℕ} (hk : k ≤ 1) : gapRing k = C.whole ↔ k = m := by
  have := h.whole.2
  rw [h.whole.1]; unfold gapRing
  interval_cases k <;> interval_cases m <;> simp
theorem gapAt_map {S : Type} [CommRing S] (φ : S →+* R) (P y x m s t) : φ (Batch.gapAt S P y x m s t) = Batch.gapAt R P y x m s t := by
  simp only [Batch.gapAt, map_sub, map_sum, apply_ite φ, map_zero, map_list_sum, List.map_map, Function.comp_def, map_add, map_natCast, dot,
    List.map_zipWith, map_mul, List.zipWith_map]
theorem tieF : TieRing deadF 0 := ⟨⟨rfl, by omega⟩, fun y i => by
    simp only [Dead.lane, tieRing, IsWhole, residue, Batch.residues, deadF, fieldF, checkF, reduceCtorEq, or_self, exists_false, if_false, if_true]
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_map]
    cases y.qs[i]? with
    | none => simp
    | some a => simpa [inF] using (map_natCast (AdjoinRoot.of _) a.val).symm.trans (congrArg _ (ZMod.natCast_zmod_val a)) |>.symm, fun _ => rfl, fun P y x n s h => by
    simp only [linkGap, if_true, deadF, fieldF, checkF, Vec.fs, getD_range_map, if_pos h, gapOf, sumCount]
    exact sum_congr rfl fun t _ => congrArg (· * _) (gapAt_map (AdjoinRoot.of _) ..)⟩
theorem tieP : TieRing deadP 1 := ⟨⟨rfl, by omega⟩, fun y i => by
    simp only [Dead.lane, tieRing, IsWhole, residue, Batch.residues, deadP, fieldP, checkP, reduceCtorEq, or_self, exists_false, if_false, one_ne_zero]
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_map]
    cases y.ss[i]? with
    | none => simp
    | some a => simpa [inP] using (map_natCast (AdjoinRoot.of _) a.val).symm.trans (congrArg _ (ZMod.natCast_zmod_val a)) |>.symm, fun _ => rfl,
  fun P y x n s h => by
    simp only [linkGap, one_ne_zero, if_false, deadP, fieldP, checkP, Vec.ts, getD_range_map, if_pos h, gapOfP, sumCount]
    exact sum_congr rfl fun t _ => congrArg (· * _) (gapAt_map (AdjoinRoot.of _) ..)⟩

/-- The weighted sides of vector i in slot s, and the points of ν with the note. -/
def tiePart (C : Dead R T) (v : View R) (i s : ℕ) : R := ∑ k ∈ range (sides v.P i).length with (node v.P (sides v.P i)[k]!).slot.val = s,
  ∑ l ∈ range (node v.P (sides v.P i)[k]!).count.val, tieWeight C v i (tiedBefore v.P i k + l) * point C v.toSeen (sides v.P i)[k]! l
def notePart (C : Dead R T) (v : View R) (m : ℕ) (u : Sums) : R :=
  ∑ t ∈ range (sumCount m), ((residue m (v.x.points u.nu.val) t : R) + noteAt v.P v.x u t) * C.basis ^ t
/-- What the gap reads is there, with its lengths, and y has the weights of the view. -/
structure GapReady (v : View R) (y : Linked) : Prop where
  link : LinkOk v.P ∧ GapNeeds v.P y v.x ∧ ∃ z ∈ v.link, z.1.weights = y.weights
  weights : ∀ i < v.P.ties.val.length, y.weights[i]!.length = sumCount (modOf v.P i)
  sides : ∀ i < v.P.ties.val.length, ∀ w ∈ sides v.P i, (residues (modOf v.P i) (v.x.points w)).length ≤ (node v.P w).count.val
  notes : ∀ d ∈ dealers v.P, ∀ u ∈ d.sums.val, (residues u.modulus.val (replyAt v.P v.x u.gaps.val)).length ≤ sumCount u.modulus.val
theorem point_kept {w} (h : (v.x.points w).There) (i) : point C v.toSeen w i = C.lane (node v.P w).ring (v.x.points w) i := by
  unfold point; split
  exacts [if_pos h, rfl]
variable (K : TieRing C m) {y : Linked} (G : GapReady v y)
include K G
theorem tie_part {i} (hi : i < v.P.ties.val.length) (e : modOf v.P i = m) (s) : ∑ t ∈ range (sumCount m),
    (∑ k ∈ range (sides v.P i).length with (node v.P (sides v.P i)[k]!).slot.val = s, dot ((((y.weights[i]!)[t]!).drop (tiedBefore v.P i k)).map (↑))
      ((residues m (v.x.points (sides v.P i)[k]!)).map (↑))) * C.basis ^ t = tiePart C v i s := by
  obtain ⟨z, hz, ez⟩ := G.link.2.2
  simp only [sum_mul]
  refine sum_comm.trans (sum_congr rfl fun k hk => ?_)
  have mw := bang_mem (mem_range.1 (mem_filter.1 hk).1)
  simp only [dot_sum _ _ (e ▸ G.sides i hi _ mw), sum_mul]
  refine sum_comm.trans (sum_congr rfl fun l _ => ?_)
  rw [point_kept (G.link.2.1.2.2 i hi _ mw), ((G.link.1.ties i hi).2 _ mw).2, e, K.lane, tieWeight, Option.mem_def.1 hz, Option.elim_some, ez, K.join,
    join_sum _ _ (n := sumCount m) (by rw [List.length_map, G.weights i hi, e]), sum_mul]
  refine sum_congr rfl fun t ht => ?_
  have lt : t < y.weights[i]!.length := by rw [G.weights i hi, e]; exact mem_range.1 ht
  rw [List.getD_eq_getElem (y.weights[i]!.map _) _ (by simpa using lt), List.getElem_map, getElem!_pos y.weights[i]! t lt, residue,
    List.getD_eq_getElem?_getD (l := List.drop _ _), List.getElem?_drop, List.getElem!_eq_getElem?_getD (i := tiedBefore v.P i k + l)]
  exact mul_right_comm ..
/-- The gap in slot s. -/
theorem gap_left (s) : ∑ t ∈ range (sumCount m), Batch.gapAt R v.P y v.x m s t * C.basis ^ t =
    (if s = 0 then ((dealers v.P).map fun d => ((d.sums.val.filter (·.modulus.val = m)).map (notePart C v m)).sum).sum else 0) -
      ∑ i ∈ range v.P.ties.val.length with modOf v.P i = m, tiePart C v i s := by
  simp only [Batch.gapAt, sub_mul, sum_sub_distrib]
  congr 1
  · split
    · rw [list_sum_mul]; exact congrArg _ (List.map_congr_left fun d _ => list_sum_mul ..)
    · simp
  · simp only [sum_mul (s := filter _ (range v.P.ties.val.length))]
    exact sum_comm.trans (sum_congr rfl fun i hi => tie_part K G (mem_range.1 (mem_filter.1 hi).1) (mem_filter.1 hi).2 s)
/-- The part of owner a. -/
theorem gap_owner (nd : ((dealers v.P).map (·.owner)).Nodup) (a s) : whole C v o (gap C v a s) + (gap C v a s).constant =
    (if s = 0 then (((dealers v.P).filter (·.owner.val = a)).map fun d => ((d.sums.val.filter (·.modulus.val = m)).map (notePart C v m)).sum).sum else 0) -
      ∑ i ∈ range v.P.ties.val.length with Direct v.P i C.whole ∧ owners v.P i = 2 ^ a, tiePart C v i s := by
  have L := G.link.1
  have mods : ∀ d ∈ dealers v.P, (d.sums.val.map (·.modulus.val)).Sublist [0, 1] := fun d hd => (L.dealers d hd).moduli ▸ List.filter_sublist
  have same : ∀ d ∈ dealers v.P, (d.sums.val.filter fun u => gapRing u.modulus.val = C.whole) = d.sums.val.filter (·.modulus.val = m) := fun d hd =>
    List.filter_congr fun u hu => by
      have := (mods d hd).subset (List.mem_map_of_mem hu)
      simp only [decide_eq_decide]; exact K.ring (by simp at this; omega)
  rw [whole_of_lanes fun b mb => by
    simp only [gap, List.mem_append, List.mem_flatMap, List.mem_map] at mb
    rcases mb with ⟨u, -, k, -, rfl⟩ | ⟨i, -, u, -, mb⟩
    · exact ⟨_, _, rfl⟩
    · split at mb
      · obtain ⟨k, -, rfl⟩ := List.mem_map.1 mb; exact ⟨_, _, rfl⟩
      · cases mb]
  simp only [gap, List.map_append, List.sum_append]
  rw [add_right_comm, sub_eq_add_neg]
  congr 1
  · split
    swap
    · simp
    rw [List.flatMap_congr fun d hd => same d (List.mem_of_mem_filter hd), last_sum, flat_total, ← List.sum_map_add, flat_total]
    · refine congrArg _ (List.map_congr_left fun d hd => congrArg _ (List.map_congr_left fun u hu => ?_))
      have hd := List.mem_of_mem_filter hd
      have e := (List.mem_filter.1 hu).2
      replace hu := List.mem_of_mem_filter hu
      obtain rfl : u.modulus.val = m := by simpa using e
      have S := ((L.dealers d hd).sums u hu).1
      rw [List.map_map, range_total, S.2.2, K.join, join_sum _ _ (G.notes d hd u hu), notePart, ← sum_add_distrib]
      refine sum_congr rfl fun t _ => ?_
      simp only [Function.comp_def, value, Option.getD_some, point_kept (G.link.2.1.2.1 d hd u hu).1, S.2.1, K.lane, noteAt, residue]
      ring
    · have n1 := nd.sublist ((List.filter_sublist (p := fun d => d.owner.val = a)).map _)
      have k : ∀ c ∈ (dealers v.P).filter (·.owner.val = a), c ∈ dealers v.P ∧ c.owner.val = a := fun c mc => by simpa using mc
      generalize (dealers v.P).filter (·.owner.val = a) = l at n1 k ⊢
      rcases l with _ | ⟨d, _ | ⟨d', l⟩⟩
      · simp
      · have := ((mods d (k d (.head _)).1).filter (· = m)).length_le
        rw [List.filter_map, List.length_map] at this
        have le := K.whole.2
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
        refine this.trans ?_
        interval_cases m <;> simp
      · simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at n1
        exact absurd (UScalar.eq_of_val_eq ((k d (by simp)).2.trans (k d' (by simp)).2.symm)) n1.1.1
  · rw [flat_total, filter_sum, range_total, ← sum_neg_distrib, sum_filter]
    refine sum_congr rfl fun i _ => if_congr decide_eq_true_iff ?_ rfl
    rw [flat_total, zip_sum, tiePart, ← sum_neg_distrib, sum_filter]
    refine sum_congr rfl fun k _ => ?_
    split
    · simp [range_total, value, Function.comp_def]
    · rfl

end Refine.SeedEngineFirm.Dispute
