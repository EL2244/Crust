import Refine.SeedEngineFirm.Statement.HonestGap
import Refine.SeedEngine.Proof.Honest.LinkRunBase
/-! # The rows and the gap of the link on values, in slots and under both moduli -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest.Gap
open Aeneas Aeneas.Std Rust seed_engine Finset Classical Function
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof hiding cell
open Refine.SeedEngine.Batch.Proof.Link Refine.SeedEngine.Batch.Proof.Joined
open Refine.SeedEngine.Batch.Check.Proof (dot_getD)
open _root_.SeedEngine (slack leaf claimed Stage parts hat AcceptsAt)
open Common (Bytes)
variable {P : Plan} {v : Mem} {d : Dealer} {y : Linked} {χ : ℕ → Expo} {g : Bytes}

/-! ## Rows -/
theorem sumZ_congr {a b : Mem} (h : ∀ w ∈ numberWires P d, a.values w = b.values w) (m t : ℕ) : sumZ P y a d m t = sumZ P y b d m t :=
  congrArg List.sum (List.map_congr_left fun l hl => sum_congr rfl fun i _ => congrArg _ (congrArg List.sum (List.map_congr_left fun w hw => by
    rw [h w.1.val (List.mem_flatMap.2 ⟨l, (List.mem_filter.1 hl).1, List.mem_map_of_mem hw⟩)])))
theorem true_product (h : LinkOk P) (hs : Shaped P y) (hd : d ∈ dealers P)
    (hb : ∀ w ∈ leafWires P d, (v.values w).Fills (deg P) 1 .Bit (node P w).count.val) (H : DealsTruly P y g χ v d) :
    ∏ b : List.Vector Bool d.depth.val, leaves P y χ v d b.toList = claimOf χ d (noteAt P v) := by
  let u : Mem := ⟨fun _ => .none, fun w => if w ∈ leafWires P d then v.values w else .none, fun _ => .none, fun _ => .none, []⟩
  have e (w) (hw : w ∈ leafWires P d) : u.values w = v.values w := if_pos hw
  have ht : Typed P u := ⟨fun _ _ t => absurd rfl t, fun w _ t => by
    have hw : w ∈ leafWires P d := by_contra fun c => t (if_neg c)
    obtain ⟨c, i⟩ := leaf_is h (h.dealers d hd) hw
    rw [e w hw, i.2.1]; exact hb w hw, fun _ _ t => absurd rfl t, fun _ _ t => absurd rfl t⟩
  rw [← LinkRun.leaves_congr e]
  refine (productSlack P u y χ _ h ht d hd).2 (List.sum_eq_zero fun z hz => ?_)
  obtain ⟨s, hu, rfl⟩ := List.mem_map.1 hz
  refine sum_eq_zero fun t t9 => ?_
  have t9 := mem_range.1 t9
  obtain ⟨e1, e2, e3⟩ := H.sums s hu
  obtain ⟨k1, k2⟩ := slacks P y v h hs d hd s hu t
  have mem {w} (c : w ∈ [s.nu_bits.val, s.quotients.val]) : w ∈ leafWires P d := List.mem_append_right _ (List.mem_flatMap.2 ⟨s, hu, c⟩)
  have n1 : numberN u s t = nuAt v s t := by
    simp only [numberN, e _ (mem List.mem_cons_self), e1, bitsOfN, lanes_at t9]
    exact preimage_sum (sums_modulus (h.dealers d hd) hu).1 (residue_lt ..)
  have n2 : numberK u s t = quotientK P y v d s t := by
    simp only [numberK, e _ (mem (List.mem_cons_of_mem _ List.mem_cons_self)), e2, bitsOfK, lanes_at t9]
    exact (SeedEngine.Proof.sum_testBit _ (quotientK P y v d s t)).trans (Nat.mod_eq_of_lt k1)
  rw [n1, n2, note_at e3 t9, sumZ_congr fun w hw => e w (List.mem_append_left _ hw), k2, Int.cast_zero, mul_zero]
/-- An honest dealer meets its rows. -/
theorem true_rows (hp : Framed P) (h : LinkOk P) (ha : RowsApart P) (hs : Shaped P y) (hd : d ∈ dealers P) (e : v.points = v.values)
    (hb : ∀ w ∈ leafWires P d, (v.values w).Fills (deg P) 1 .Bit (node P w).count.val) (H : DealsTruly P y g χ v d) :
    Batch.RowsHold (Batch.rowsOf P y g χ v).points d := by
  have acc : AcceptsAt first (leaves P y χ v d) d.depth.val (claimOf χ d (noteAt P v)) (partOf P v d)
      (linkCoin g d.owner.val (pair (replyAt P v d.list.val).ks)) := by
    obtain ⟨a, -, b⟩ := honestParts g d.owner.val (leaves P y χ v d) d.depth.val (v.values (listMask P d)).ks 0
    have e1 := H.list
    simp only [enterList, update_self] at e1
    have m := H.mask
    have e2 := H.reply
    rw [← true_product h hs hd hb H]
    generalize v.values (listMask P d) = u at *
    cases u with
    | k l => rw [partOf, e2, e1, pair_sub (a.trans m.1.symm)]; exact b
    | _ => simp [Vec.Fills] at m
  obtain ⟨e1, e2, e3, e4⟩ := rows_at (y := y) (g := g) (χ := χ) ha hd v
  rw [AcceptsAt, ends_iff] at acc
  rw [Batch.RowsHold, e1, e2, e3, e4]
  refine ⟨?_, ?_⟩
  · simp only [Joined.rowOf, Vec.mul, Vec.k.injEq, List.zipWith_map, List.zipWith_self, List.map_inj_left, List.mem_range]
    exact acc.1
  · rw [Vec.ks, list_range, last_total hp h hd]
    have hu := (SeedEngine.Proof.TreeAt.after_lengths first (claimOf χ d (noteAt P v)) (partOf P v d)
      (linkCoin g d.owner.val (pair (replyAt P v d.list.val).ks)) (Nat.zero_le d.depth.val)).1
    rw [Nat.add_zero] at hu
    have := acc.2
    rw [extend_leaves h hd (fun _ _ => e ▸ rfl) hu] at this
    rw [add_assoc]
    exact CharTwo.add_eq_zero.2 this
/-- The last row has no part in a slot that holds no leaf. -/
theorem last_off {s : ℕ} (h0 : s ≠ 0) (h : ∀ w ∈ leafWires P d, (node P w).slot.val ≠ s) : lastPart P y g χ v d s = 0 := by
  simp only [lastPart, if_neg h0, zero_add]
  refine List.sum_eq_zero fun z hz => ?_
  obtain ⟨n, hn, rfl⟩ := List.mem_mapIdx.1 hz
  exact if_neg (h _ (cell_wire (List.getElem_mem hn)))

/-! ## The gap -/
theorem sum_flat {α β M : Type} [AddCommMonoid M] (l : List α) (f : α → List β) (g : β → M) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by induction l <;> simp [*]
theorem sum_kept {α M : Type} [AddCommMonoid M] (l : List α) (p : α → Bool) (g : α → M) :
    ((l.filter p).map g).sum = (l.map fun a => if p a then g a else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => cases c : p a <;> simp [c, ih]
theorem ties_hold (h : LinkOk P) (hf : P.factors.val = []) (H : TiesTrue P v) (m : ℕ) : TiesHold P y v m := by
  have direct (d) (hd : d ∈ dealers P) (l) (hl : l ∈ nats d.numbers.val) : ∃ j a, (numbersAt P l).factors = .Direct j a ∧ j.val < P.ties.val.length ∧
      (numbersAt P l).count.val = tied P j.val ∧ (numbersAt P l).modulus.val = modOf P j.val := by
    have n := (numbersOk h (nats_lt (h.dealers d hd) hl)).2.2.2.2.2
    cases e : (numbersAt P l).factors <;> rw [e] at n
    exacts [⟨_, _, rfl, n.1, n.2.2⟩, by simp [hf] at n]
  refine ⟨fun l i ι => match (numbersAt P l).factors with
    | .Direct j a => if ι.1.1.val = j.val ∧ ι.2.val = i then a.val else 0
    | _ => 0, fun d hd l hl i hi t _ => ?_, fun ι => ?_⟩
  · obtain ⟨hl, ml⟩ := List.mem_filter.1 hl
    replace ml := of_decide_eq_true ml
    obtain ⟨j, a, ef, n1, n2, n3⟩ := direct d hd l hl
    let ι : Tie P m := ⟨⟨⟨j.val, n1⟩, n3.symm.trans ml⟩, ⟨i, n2 ▸ hi⟩⟩
    simp only [ef]
    rw [factor, hat, ef, sum_eq_single ι (fun b _ c => ?_) (by simp), if_pos ⟨rfl, rfl⟩, tieWeight, ← Nat.cast_mul, ZMod.val_natCast, ml]
    rw [if_neg, mul_zero]
    rintro ⟨c1, c2⟩
    obtain ⟨⟨⟨b1, b2⟩, b5⟩, b3, b4⟩ := b
    obtain rfl : b1 = j.val := c1
    obtain rfl : b3 = i := c2
    exact c rfl
  · obtain ⟨⟨⟨i, hi⟩, rfl⟩, n, hn⟩ := ι
    have := (ZMod.natCast_eq_natCast_iff ..).2 (H i hi n hn)
    refine Eq.trans ?_ this
    rw [numbersIn, Nat.cast_list_sum, List.map_map, sum_flat]
    refine congrArg _ (List.map_congr_left fun d hd => ?_)
    rw [numbersUnder, sum_kept]
    refine congrArg _ (List.map_congr_left fun l hl => ?_)
    obtain ⟨j, a, ef, n1, n2, n3⟩ := direct d hd l hl
    simp only [ef, Function.comp]
    by_cases c : j.val = i
    · subst c
      rw [if_pos (decide_eq_true n3), if_pos rfl, sum_eq_single n (fun b _ e => by rw [if_neg fun q => e q.2.symm, zero_mul])
        fun e => absurd (mem_range.2 (n2 ▸ hn)) e, if_pos ⟨rfl, rfl⟩, Nat.cast_mul]
    · rw [if_neg c, Nat.cast_zero]
      split
      exacts [sum_eq_zero fun b _ => by rw [if_neg fun q => c q.1.symm, zero_mul], rfl]
theorem gap_sum {κ m : ℕ} (h1 : 1 ≤ κ) (hκ : ∀ i < P.ties.val.length, ∀ w ∈ sides P i, (node P w).slot.val < κ)
    (hL : ∀ i < P.ties.val.length, ∀ w ∈ sides P i, (residues (modOf P i) (v.points w)).length = (node P w).count.val) (t : ℕ) :
    ∑ s ∈ range κ, gapAt (Res m) P y v m s t =
      ((dealers P).map fun d => (Batch.under d m (fun u => residue m (v.points u.nu.val) t) + Batch.under d m (noteAt P v · t) : Res m)).sum -
        ∑ ι, tieWeight P y m t ι * sideAt P v m ι := by
  simp only [gapAt, sum_sub_distrib, cast_under]
  rw [sum_ite_eq', if_pos (mem_range.2 h1), sum_comm, Fintype.sum_sigma, sum_filter, sum_range, ← sum_filter,
    sum_subtype (p := fun i : Fin P.ties.val.length => modOf P i = m) _ (by simp)]
  congr 1
  refine sum_congr rfl fun ⟨i, mi⟩ _ => ?_
  have L := hL i i.2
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
theorem gap_zero (hp : Framed P) (h : LinkOk P) (hf : P.factors.val = [])
    (hL : ∀ i < P.ties.val.length, ∀ w ∈ sides P i, (residues (modOf P i) (v.points w)).length = (node P w).count.val)
    (hd : NotesTrue P y v) (H : TiesTrue P v) :
    ∑ s ∈ range P.terms.slots.val, gapOf P y v s = 0 ∧ ∑ s ∈ range P.terms.slots.val, gapOfP P y v s = 0 := by
  have one {m t : ℕ} (hm : m ≤ 1) (t9 : t < sumCount m) : ∑ s ∈ range P.terms.slots.val, gapAt (Res m) P y v m s t = 0 := by
    obtain ⟨a, hf, hn⟩ := ties_hold (y := y) h hf H m
    rw [gap_sum hp.slots_bounds.1 (sides_in hp h) hL, List.map_congr_left fun d c => noted_sum (h.dealers d c) t9 (hd d c) hm, sums_eq hf t9]
    simp only [hn, sub_self]
  constructor
  · simp only [gapOf]
    rw [sum_comm]
    refine sum_eq_zero fun t t9 => ?_
    have e : ∑ s ∈ range P.terms.slots.val, gapAt Fq P y v 0 s t = 0 := one (by omega) (mem_range.1 t9)
    simp only [← toF_eq]
    rw [← sum_mul, ← map_sum, e, map_zero, zero_mul]
  · simp only [gapOfP]
    rw [sum_comm]
    refine sum_eq_zero fun t t9 => ?_
    have e : ∑ s ∈ range P.terms.slots.val, gapAt Fs P y v 1 s t = 0 := one le_rfl (mem_range.1 t9)
    simp only [inP]
    rw [← sum_mul, ← map_sum, e, map_zero, zero_mul]
/-- The gap has no part in a slot that holds no side. -/
theorem gap_off {R : Type} [CommRing R] {m s : ℕ} (h0 : s ≠ 0)
    (h : ∀ i < P.ties.val.length, modOf P i = m → ∀ w ∈ sides P i, (node P w).slot.val ≠ s) (t : ℕ) : gapAt R P y v m s t = 0 := by
  rw [gapAt, if_neg h0, sum_eq_zero, sub_zero]
  refine fun i hi => sum_eq_zero fun k hk => ?_
  obtain ⟨a, b⟩ := mem_filter.1 hi
  obtain ⟨c, e⟩ := mem_filter.1 hk
  have c := mem_range.1 c
  exact absurd e (h i (mem_range.1 a) b _ (by rw [getElem!_pos (sides P i) k c]; exact List.getElem_mem c))
/-- The parts of the gap are shared if the residues of their modulus are. -/
theorem gap_shared {R : Type} [CommRing R] {z a : ℕ → R} {x : ℕ → Mem} {S f m : ℕ} (hu : ∀ j, (x j).publics = v.publics)
    (hn : ∀ d ∈ dealers P, ∀ u ∈ d.sums.val, u.modulus.val = m → ∀ i,
      Batch.OnCurve z (a 0) S f (fun j => residue m ((x j).points u.nu.val) i) (residue m (v.points u.nu.val) i))
    (hw : ∀ i < P.ties.val.length, modOf P i = m → ∀ w ∈ sides P i, ∀ b, Batch.OnCurve z (a (node P w).slot.val) S f
      (fun j => residue m ((x j).points w) b) (residue m (v.points w) b)) (s t : ℕ) :
    Batch.OnCurve z (a s) S f (fun j => gapAt R P y (x j) m s t) (gapAt R P y v m s t) := by
  refine OnCurve.sub ?_ (.sum _ fun i hi => .sum _ fun k hk => ?_)
  · split
    · rename_i e; subst e
      refine .list_sum _ fun d hd => .list_sum _ fun u hu' =>
        (hn d hd u (List.mem_filter.1 hu').1 (of_decide_eq_true (List.mem_filter.1 hu').2) t).add ?_
      exact (OnCurve.const ..).congr (fun j _ => by simp only [noteAt, replyAt, hu j]) rfl
    · exact .zero ..
  · obtain ⟨h1, h2⟩ := mem_filter.1 hk
    have h1 := mem_range.1 h1
    simp only [dot_getD _ _ (min_le_left _ _)]
    refine .sum _ fun b _ => OnCurve.mul_left ?_ _
    have c (l : List ℕ) : (l.map (Nat.cast : ℕ → R)).getD b 0 = (l.getD b 0 : ℕ) := by rw [← Nat.cast_zero (R := R), List.getD_map]
    rw [← h2]
    simp only [c]
    exact hw i (mem_range.1 (mem_filter.1 hi).1) (mem_filter.1 hi).2 _ (by rw [getElem!_pos (sides P i) k h1]; exact List.getElem_mem h1) b

end Refine.SeedEngineFirm.Honest.Gap
