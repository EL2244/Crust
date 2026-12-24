import Refine.SeedEngine.Proof.Honest.LinkSlack
import Refine.SeedEngine.Proof.Check.Math
/-! # The gap of the ties -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Joined
open Aeneas Aeneas.Std Rust seed_engine Finset Classical Function
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof hiding cell
open Refine.SeedEngine.Batch.Proof.Link
open _root_.SeedEngine (slack leaf claimed gammaWeight Stage parts indexOf hat AcceptsAt extend extendIndex)
open Common (Bytes)
variable {P : Plan} {x v : Mem} {d : Dealer} {y : Linked} {χ : ℕ → Expo} {g : Bytes}

open Refine.SeedEngine.Batch.Check.Proof (dot_getD)

instance (m : ℕ) : NeZero (modValue m) := ⟨(modValue_pos m).ne'⟩
theorem dot_flat {R : Type} [CommRing R] (f : ℕ → List R) (c : ℕ → ℕ) : ∀ (l : List ℕ) (w : List R), (∀ a ∈ l, (f a).length = c a) →
    ∑ k ∈ range l.length, dot (w.drop ((l.take k).map c).sum) (f l[k]!) = dot w (l.flatMap f)
  | [], w, _ => by simp [dot]
  | a :: l, w, h => by
    have e := h a (by simp)
    rw [List.length_cons, sum_range_succ', List.flatMap_cons]
    simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.getElem!_cons_succ, List.take_zero, List.map_nil, List.sum_nil,
      List.drop_zero, List.getElem!_cons_zero, ← List.drop_drop]
    rw [dot_flat f c l _ fun b hb => h b (by simp [hb]), dot_getD w (f a ++ _) (min_le_right _ _), List.length_append, sum_range_add,
      dot_getD w (f a) (min_le_right _ _), dot_getD _ (l.flatMap f) (min_le_right _ _), add_comm]
    congr 1
    · exact sum_congr rfl fun i hi => by rw [List.getD_append _ _ _ _ (mem_range.1 hi)]
    · refine sum_congr rfl fun i hi => ?_
      rw [List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left, List.getD_eq_getElem?_getD, List.getElem?_drop, ← e,
        List.getD_eq_getElem?_getD (l := w)]
theorem fills_length {a b m c : ℕ} {u : Vec} (h : u.Fills a b (tieRing m) c) : (residues m u).length = c := by
  unfold tieRing at h
  unfold residues
  split at h <;> rename_i e
  · rw [if_pos e, List.length_map]
    cases u <;> first | exact h.1 | simp [Vec.Fills] at h
  · cases u <;> simp [Vec.Fills] at h
theorem side_length (h : LinkOk P) (ht : Typed P v) (hs : SidesThere P v) {i : ℕ} (hi : i < P.ties.val.length) :
    ∀ w ∈ sides P i, (residues (modOf P i) (v.points w)).length = (node P w).count.val := fun w hw => by
  obtain ⟨a, b⟩ := (h.ties i hi).2 w hw
  exact fills_length (b ▸ ht.points w a (hs i hi w hw))
theorem cast_under {R : Type} [CommRing R] (m : ℕ) (f g : Sums → ℕ) :
    ((d.sums.val.filter (·.modulus.val = m)).map fun u => (f u + g u : R)).sum = (under d m f + under d m g : R) := by
  simp only [under, Nat.cast_list_sum, List.map_map, ← List.sum_map_add]; rfl
theorem gap_in {κ m : ℕ} (h1 : 1 ≤ κ) (hκ : ∀ i < P.ties.val.length, ∀ w ∈ sides P i, (node P w).slot.val < κ) (h : LinkOk P) (ht : Typed P v)
    (hs : SidesThere P v) (t : ℕ) : ∑ s ∈ range κ, gapAt (Res m) P y v m s t =
      ((dealers P).map fun d => (under d m (fun u => residue m (v.points u.nu.val) t) + under d m (noteAt P v · t) : Res m)).sum -
        ∑ ι, tieWeight P y m t ι * sideAt P v m ι := by
  simp only [gapAt, sum_sub_distrib, cast_under]
  rw [sum_ite_eq', if_pos (mem_range.2 h1), sum_comm, Fintype.sum_sigma, sum_filter, sum_range, ← sum_filter,
    sum_subtype (p := fun i : Fin P.ties.val.length => modOf P i = m) _ (by simp)]
  congr 1
  refine sum_congr rfl fun ⟨i, mi⟩ _ => ?_
  have L := side_length h ht hs i.2
  rw [mi] at L
  rw [sum_fiberwise_of_maps_to fun k hk => mem_range.2 ?_]
  · simp only [List.map_drop, tiedBefore]
    rw [dot_flat (fun w => (residues m (v.points w)).map (Nat.cast : ℕ → Res m)) _ _ _ (by simpa using L),
      dot_getD _ _ (n := tied P i) ((min_le_right _ _).trans_eq ?_), sum_range]
    · refine sum_congr rfl fun a _ => ?_
      rw [tieWeight, sideAt, ← List.map_flatMap, ← Nat.cast_zero (R := Res m), List.getD_map, List.getD_map]
    · rw [List.length_flatMap, tied, List.map_congr_left (by simpa using L)]
  · have hk := mem_range.1 hk
    rw [getElem!_pos (sides P i) k hk]
    exact hκ i i.2 _ (List.getElem_mem hk)
theorem sides_in (hp : Framed P) (h : LinkOk P) : ∀ i < P.ties.val.length, ∀ w ∈ sides P i, (node P w).slot.val < P.terms.slots.val :=
  fun i hi w hw => (hp.nodes _ ((h.ties i hi).2 w hw).1).2.2.2.1
theorem list_swap {α ι R : Type} [Fintype ι] [AddCommMonoid R] (l : List α) (f : α → ι → R) :
    ∑ i, (l.map (f · i)).sum = (l.map fun a => ∑ i, f a i).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [sum_add_distrib, ih]
/-- The sums of the dealers are the weighted numbers in the ties. -/
theorem sums_eq {m a} (hf : Factored P y m a) {t : ℕ} (t9 : t < sumCount m) :
    ((dealers P).map fun d => (sumZ P y v d m t : Res m)).sum = ∑ ι, tieWeight P y m t ι * numbersIn P v m a ι := by
  simp only [numbersIn, ← List.sum_map_mul_left, list_swap, mul_sum]
  refine congrArg _ (List.map_congr_left fun d hd => ?_)
  rw [sumZ, Nat.cast_list_sum, List.map_map]
  refine congrArg _ (List.map_congr_left fun l hl => ?_)
  rw [Function.comp, Nat.cast_sum, sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [Nat.cast_mul, hf d hd l hl i (mem_range.1 hi) t t9, SeedEngine.Proof.cast_hat, sum_mul]
  exact sum_congr rfl fun ι _ => mul_assoc ..
theorem list_three {α R : Type} [CommRing R] (l : List α) (a b c e : α → R) :
    (l.map fun d => a d + b d).sum = (l.map c).sum + (l.map fun d => a d - e d).sum - (l.map fun d => c d - b d - e d).sum := by
  induction l with
  | nil => simp
  | cons d l ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem gapError : GapError := by
  intro P y v m hp h ht hs ν e
  have left := gap_in (y := y) (m := m) hp.slots_bounds.1 (sides_in hp h) h ht hs
  refine ⟨left, fun a hf t t9 N k => ?_, fun l hl ml j a ef i hi t => ?_⟩
  · simp only [left, SeedEngine.Proof.cast_slack, mul_sub, sum_sub_distrib, ← sums_eq hf t9]
    rw [list_three _ _ _ (fun d => (sumZ P y v d m t : Res m)) fun d => (N d : Res m)]
    ring
  · have n := (numbersOk h hl).2.2.2.2.2
    rw [ef] at n
    let ι : Tie P m := ⟨⟨⟨j.val, n.1⟩, n.2.2.2.symm.trans ml⟩, ⟨i, n.2.2.1 ▸ hi⟩⟩
    rw [factor, hat, ef, sum_eq_single ι (fun b _ c => ?_) (by simp), if_pos ⟨rfl, rfl⟩, tieWeight, ← Nat.cast_mul, ZMod.val_natCast, ml]
    rw [if_neg, mul_zero]
    rintro ⟨c1, c2⟩
    obtain ⟨⟨⟨b1, b2⟩, b5⟩, b3, b4⟩ := b
    obtain rfl : b1 = j.val := c1
    obtain rfl : b3 = i := c2
    exact c rfl

/-- The residues ν and the true notes of a dealer add up to its sum. -/
theorem noted_sum {m t : ℕ} (D : DealerOk P d) (t9 : t < sumCount m)
    (hd : ∀ u ∈ d.sums.val, v.points u.nu.val = v.values u.nu.val ∧ replyAt P v u.gaps.val = noteOf P y v d u) (hm : m ≤ 1) :
    (under d m (fun u => residue m (v.points u.nu.val) t) + under d m (noteAt P v · t) : Res m) = sumZ P y v d m t := by
  have each : ∀ u ∈ d.sums.val.filter (·.modulus.val = m), (residue m (v.points u.nu.val) t + noteAt P v u t : Res m) = sumZ P y v d m t :=
    fun u hu => by
      obtain ⟨h1, h2⟩ := List.mem_filter.1 hu
      obtain rfl : u.modulus.val = m := of_decide_eq_true h2
      have p := modValue_pos u.modulus.val
      have := congrArg (Int.cast : ℤ → Res u.modulus.val) (Int.toNat_of_nonneg (Int.emod_nonneg
        ((sumZ P y v d u.modulus.val t : ℤ) - nuAt v u t) (b := modValue u.modulus.val) (by omega)))
      rw [ZMod.intCast_mod] at this
      push_cast at this
      rw [note_at (hd u h1).2 t9, (hd u h1).1, noteE, this, nuAt, add_sub_cancel]
  have count : (d.sums.val.filter (·.modulus.val = m)).length =
      if ∃ l ∈ nats d.numbers.val, (numbersAt P l).modulus.val = m then 1 else 0 := by
    have := congrArg (fun l => (l.filter (· = m)).length) D.moduli
    simp only [List.filter_map, List.length_map, List.filter_filter] at this
    refine Eq.trans (by rfl) (this.trans ?_)
    rcases two_cases hm with rfl | rfl <;> split <;> rename_i c <;> simp [c]
  rw [← cast_under, List.map_congr_left each, List.map_const', List.sum_replicate, count]
  split
  · exact one_smul ..
  · rename_i c
    rw [zero_smul, sumZ, List.filter_eq_nil_iff.2 fun l hl e => c ⟨l, hl, of_decide_eq_true e⟩]; simp
theorem gapAt_zero {κ m : ℕ} (hm : m ≤ 1) (h1 : 1 ≤ κ) (hκ : ∀ i < P.ties.val.length, ∀ w ∈ sides P i, (node P w).slot.val < κ) (h : LinkOk P)
    (ht : Typed P v) (hs : SidesThere P v) (hd : NotesTrue P y v) (H : TiesHold P y v m) {t : ℕ} (t9 : t < sumCount m) :
    ∑ s ∈ range κ, gapAt (Res m) P y v m s t = 0 := by
  obtain ⟨a, hf, hn⟩ := H
  rw [gap_in h1 hκ h ht hs, List.map_congr_left fun d c => noted_sum (h.dealers d c) t9 (hd d c) hm, sums_eq hf t9]
  simp only [hn, sub_self]
theorem gap_zero {κ : ℕ} (h1 : 1 ≤ κ) (hκ : ∀ i < P.ties.val.length, ∀ w ∈ sides P i, (node P w).slot.val < κ) (h : LinkOk P)
    (ht : Typed P v) (hs : SidesThere P v) (hd : NotesTrue P y v) :
    (TiesHold P y v 0 → ∑ s ∈ range κ, gapOf P y v s = 0) ∧ (TiesHold P y v 1 → ∑ s ∈ range κ, gapOfP P y v s = 0) := by
  refine ⟨fun H => ?_, fun H => ?_⟩
  · simp only [gapOf]
    rw [sum_comm]
    refine sum_eq_zero fun t t9 => ?_
    have e : ∑ s ∈ range κ, gapAt Fq P y v 0 s t = 0 := gapAt_zero (by omega) h1 hκ h ht hs hd H (mem_range.1 t9)
    simp only [← toF_eq]
    rw [← sum_mul, ← map_sum, e, map_zero, zero_mul]
  · simp only [gapOfP]
    rw [sum_comm]
    refine sum_eq_zero fun t t9 => ?_
    have e : ∑ s ∈ range κ, gapAt Fs P y v 1 s t = 0 := gapAt_zero le_rfl h1 hκ h ht hs hd H (mem_range.1 t9)
    simp only [inP]
    rw [← sum_mul, ← map_sum, e, map_zero, zero_mul]
theorem gapZero : GapZero := fun _ _ _ hp h => gap_zero hp.slots_bounds.1 (sides_in hp h) h

/-- The parts of Δ_t are shared if the residues of ν and of the sides are, in a ring R with the points z and the slots a. -/
theorem gapAt_shares {R : Type} [CommRing R] {z a : ℕ → R} {x : ℕ → Mem} {S f m : ℕ} (hu : ∀ j ∈ members S, (x j).publics = v.publics)
    (hn : ∀ d ∈ dealers P, ∀ w ∈ nuWires d, ∀ i, OnCurve z (a 0) S f (fun j => residue m ((x j).points w) i) (residue m (v.points w) i))
    (hw : ∀ i < P.ties.val.length, ∀ w ∈ sides P i, ∀ b, OnCurve z (a (node P w).slot.val) S f
      (fun j => residue m ((x j).points w) b) (residue m (v.points w) b)) (s t : ℕ) :
    OnCurve z (a s) S f (fun j => gapAt R P y (x j) m s t) (gapAt R P y v m s t) := by
  refine OnCurve.sub ?_ (.sum _ fun i hi => .sum _ fun k hk => ?_)
  · split
    · rename_i e; subst e
      refine .list_sum _ fun d hd => .list_sum _ fun u hu' => (hn d hd _ (List.mem_map_of_mem (List.mem_filter.1 hu').1) t).add ?_
      exact (OnCurve.const ..).congr (fun j hj => by simp only [noteAt, replyAt, hu j hj]) rfl
    · exact .zero ..
  · obtain ⟨h1, h2⟩ := mem_filter.1 hk
    have h1 := mem_range.1 h1
    simp only [dot_getD _ _ (min_le_left _ _)]
    refine .sum _ fun b _ => OnCurve.mul_left ?_ _
    have c (l : List ℕ) : (l.map (Nat.cast : ℕ → R)).getD b 0 = (l.getD b 0 : ℕ) := by rw [← Nat.cast_zero (R := R), List.getD_map]
    rw [← h2]
    simp only [c]
    exact hw i (mem_range.1 (mem_filter.1 hi).1) _ (by rw [getElem!_pos (sides P i) k h1]; exact List.getElem_mem h1) b
theorem residue_q (u : Vec) (i : ℕ) : (residue 0 u i : Fq) = u.qs.getD i 0 := by
  rw [residue, residues, if_pos rfl, ← ZMod.val_zero (n := q), List.getD_map, ZMod.natCast_zmod_val]
theorem residue_p (u : Vec) (i : ℕ) : (residue 1 u i : Fs) = u.ss.getD i 0 := by
  rw [residue, residues, if_neg one_ne_zero, ← ZMod.val_zero (n := 1021), List.getD_map, ZMod.natCast_zmod_val]
theorem gapShares {x : ℕ → Mem} {S f : ℕ} (hu : ∀ j ∈ members S, (x j).publics = v.publics)
    (hn : ∀ d ∈ dealers P, ∀ w ∈ nuWires d, ∀ i, OnCurve pointQ (slotQ 0) S f (fun j => ((x j).points w).qs.getD i 0) ((v.points w).qs.getD i 0))
    (hw : ∀ i < P.ties.val.length, ∀ w ∈ sides P i, ∀ a, OnCurve pointQ (slotQ (node P w).slot.val) S f
      (fun j => ((x j).points w).qs.getD a 0) ((v.points w).qs.getD a 0)) (s : ℕ) :
    OnCurve (fun j => inF (pointQ j)) (inF (slotQ s)) S f (fun j => gapOf P y (x j) s) (gapOf P y v s) :=
  .sum _ fun t _ => OnCurve.mul_right (OnCurve.map toF (gapAt_shares (a := slotQ) hu (by simpa only [residue_q] using hn)
    (by simpa only [residue_q] using hw) s t)) _
theorem gapSharesP {x : ℕ → Mem} {S f : ℕ} (hu : ∀ j ∈ members S, (x j).publics = v.publics)
    (hn : ∀ d ∈ dealers P, ∀ w ∈ nuWires d, ∀ i, OnCurve pointS (-((0 : ℕ) : Fs)) S f (fun j => ((x j).points w).ss.getD i 0)
      ((v.points w).ss.getD i 0))
    (hw : ∀ i < P.ties.val.length, ∀ w ∈ sides P i, ∀ a, OnCurve pointS (-((node P w).slot.val : Fs)) S f
      (fun j => ((x j).points w).ss.getD a 0) ((v.points w).ss.getD a 0)) (s : ℕ) :
    OnCurve (fun j => inP (pointS j)) (inP (-s)) S f (fun j => gapOfP P y (x j) s) (gapOfP P y v s) :=
  .sum _ fun t _ => OnCurve.mul_right (OnCurve.map (AdjoinRoot.of _) (gapAt_shares (a := fun s => -(s : Fs)) hu
    (by simpa only [residue_p] using hn) (by simpa only [residue_p] using hw) s t)) _
theorem shares_tens {c s S f : ℕ} {r : Ring} {z : ℕ → Vec} {u : Vec} (h : Shares P r c s S f z u) (i : ℕ) :
    OnCurve pointS (-(s : Fs)) S f (fun j => (z j).ss.getD i 0) (u.ss.getD i 0) :=
  have z {a b w} (f : Vec.Fills a b r c w) : w.ss.getD i 0 = 0 := by cases w <;> first | rfl | exact f.elim
  (OnCurve.zero ..).congr (fun j hj => (z (h.2.1 j hj)).symm) (z h.1).symm

theorem linkShares : LinkShares := fun _ _ _ _ _ _ _ _ ha hu =>
  ⟨fun _ hd hl hw => rowShares ha hu hd (fun i => (hl.2.2 i).1) fun w c i => ((hw w c).2.2 i).1, fun hn hw s =>
    ⟨gapShares hu (fun d c w e i => ((hn d c w e).2.2 i).2.2) (fun i hi w c a => ((hw i hi w c).2.2 a).2.2) s,
      gapSharesP hu (fun d c w e => shares_tens (hn d c w e)) (fun i hi w c => shares_tens (hw i hi w c)) s⟩⟩

end Refine.SeedEngine.Batch.Proof.Joined
