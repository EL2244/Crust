import Refine.SeedEngineFirm.Proof.SearchOwner.Row
import Refine.SeedEngineFirm.Proof.HonestSearch.Gap
import Refine.SeedEngine.Proof.Honest.LinkGap
/-! # The parts of the gap of a true owner, on the values -/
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
open Refine.SeedEngineFirm.Proof.Safe (batch_of link_ok)
variable {R T : Type} [CommRing R] {C : Dead R T} {I : field.Whole T} {v : View R} {len A : ℕ} {x : ℕ → Mem} {o : ℕ → Own R}
  {log : ℕ → ℕ → Bytes} {setup : Bytes} {W : Walk R} {board : Board}
variable {P : Plan} {m j : ℕ} {V : Mem}

/-- Lanes with the values g, and a part of the gap on them. -/
def valued (g : ℕ → ℕ → R) : At → R
  | .lane w i => g w i
  | _ => 0
def gapOn (C : Dead R T) (v : View R) (g : ℕ → ℕ → R) (a s : ℕ) : R :=
  ((gap C v a s).terms.map fun b => b.2 * valued g b.1).sum + (gap C v a s).constant
def sideOn (C : Dead R T) (v : View R) (g : ℕ → ℕ → R) (i k : ℕ) : R :=
  ∑ l ∈ range (node v.P (sides v.P i)[k]!).count.val, tieWeight C v i (tiedBefore v.P i k + l) * g (sides v.P i)[k]! l
theorem gap_lanes (a s) : ∀ b ∈ (gap C v a s).terms, ∃ w i, b.1 = .lane w i := fun b mb => by
  simp only [gap, List.mem_append, List.mem_flatMap, List.mem_map] at mb
  rcases mb with ⟨u, -, k, -, rfl⟩ | ⟨i, -, u, -, mb⟩
  · exact ⟨_, _, rfl⟩
  · split at mb
    · obtain ⟨k, -, rfl⟩ := List.mem_map.1 mb; exact ⟨_, _, rfl⟩
    · cases mb
theorem gap_on (K : TieRing C m) (L : LinkOk v.P) (nd : ((dealers v.P).map (·.owner)).Nodup) (g : ℕ → ℕ → R) (a s : ℕ)
    (notes : ∀ d ∈ dealers v.P, d.owner.val = a → ∀ u ∈ d.sums.val,
      (residues u.modulus.val (replyAt v.P v.x u.gaps.val)).length ≤ sumCount u.modulus.val) : gapOn C v g a s =
    (if s = 0 then (((dealers v.P).filter (·.owner.val = a)).map fun d => ((d.sums.val.filter (·.modulus.val = m)).map fun u =>
      ∑ t ∈ range (sumCount m), (g u.nu.val t + noteAt v.P v.x u t) * C.basis ^ t).sum).sum else 0) -
      ∑ i ∈ range v.P.ties.val.length with Direct v.P i C.whole ∧ owners v.P i = 2 ^ a,
        ∑ k ∈ range (sides v.P i).length with (node v.P (sides v.P i)[k]!).slot.val = s, sideOn C v g i k := by
  have mods : ∀ d ∈ dealers v.P, (d.sums.val.map (·.modulus.val)).Sublist [0, 1] := fun d hd => (L.dealers d hd).moduli ▸ List.filter_sublist
  have same : ∀ d ∈ dealers v.P, (d.sums.val.filter fun u => gapRing u.modulus.val = C.whole) = d.sums.val.filter (·.modulus.val = m) := fun d hd =>
    List.filter_congr fun u hu => by
      have := (mods d hd).subset (List.mem_map_of_mem hu)
      simp only [decide_eq_decide]; exact K.ring (by simp at this; omega)
  simp only [gapOn, gap, List.map_append, List.sum_append]
  rw [add_right_comm, sub_eq_add_neg]
  congr 1
  · split
    swap
    · simp
    rw [List.flatMap_congr fun d hd => same d (List.mem_of_mem_filter hd), last_sum, flat_total, ← List.sum_map_add, flat_total]
    · refine congrArg _ (List.map_congr_left fun d hd => congrArg _ (List.map_congr_left fun u hu => ?_))
      obtain ⟨hd, ow⟩ := List.mem_filter.1 hd
      have e := (List.mem_filter.1 hu).2
      replace hu := List.mem_of_mem_filter hu
      obtain rfl : u.modulus.val = m := by simpa using e
      have S := ((L.dealers d hd).sums u hu).1
      rw [List.map_map, range_total, S.2.2, K.join, join_sum _ _ (notes d hd (by simpa using ow) u hu), ← sum_add_distrib]
      refine sum_congr rfl fun t _ => ?_
      simp only [Function.comp_def, valued, noteAt, residue]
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
    rw [flat_total, zip_sum, ← sum_neg_distrib, sum_filter]
    refine sum_congr rfl fun k _ => ?_
    split
    · simp [range_total, valued, Function.comp_def, sideOn]
    · rfl
/-- All parts of owner a, each on the values in its slot. -/
theorem gaps_on (K : TieRing C m) (G : FirmOk v.P) (B : BatchOk v.P) (L : LinkOk v.P) (g : ℕ → ℕ → ℕ → R) {a : ℕ} (ha : a < v.P.terms.n.val)
    (notes : ∀ d ∈ dealers v.P, d.owner.val = a → ∀ u ∈ d.sums.val,
      (residues u.modulus.val (replyAt v.P v.x u.gaps.val)).length ≤ sumCount u.modulus.val) :
    (((gaps v.P C.whole).filter (·.1 = a)).map fun b => gapOn C v (g b.2) b.1 b.2).sum =
      (((dealers v.P).filter (·.owner.val = a)).map fun d => ((d.sums.val.filter (·.modulus.val = m)).map fun u =>
        ∑ t ∈ range (sumCount m), (g 0 u.nu.val t + noteAt v.P v.x u t) * C.basis ^ t).sum).sum -
      ∑ i ∈ range v.P.ties.val.length with Direct v.P i C.whole ∧ owners v.P i = 2 ^ a,
        ∑ k ∈ range (sides v.P i).length, sideOn C v (g (node v.P (sides v.P i)[k]!).slot.val) i k := by
  rw [filter_sum, gaps, filter_sum, show (List.range _ ×ˢ List.range _ : List (ℕ × ℕ)) = (List.range _).flatMap fun a => (List.range _).map (a, ·) from rfl,
    flat_total, range_total, sum_eq_single a (fun b _ ne => by simp [ne, Function.comp_def]) (fun n => absurd (mem_range.2 ha) n), List.map_map, range_total,
    sum_congr rfl (g := fun s => gapOn C v (g s) a s) fun s _ => ?_]
  · simp only [gap_on K L B.dealers.1 _ a _ notes, sum_sub_distrib]
    refine congrArg₂ _ ((sum_eq_single 0 (fun _ _ ne => if_neg ne) fun n => absurd (mem_range.2 G.toFramed.slots_bounds.1) n).trans (if_pos rfl))
      (sum_comm.trans (sum_congr rfl fun i hi => ?_))
    rw [← sum_fiberwise_of_maps_to (t := range v.P.terms.slots.val) (g := fun k => (node v.P (sides v.P i)[k]!).slot.val) fun k hk =>
      mem_range.2 (Joined.sides_in G.toFramed L i (mem_range.1 (mem_filter.1 hi).1) _ (bang_mem (mem_range.1 hk)))]
    exact sum_congr rfl fun s _ => sum_congr rfl fun k hk => by rw [(mem_filter.1 hk).2]
  simp only [Function.comp_def, decide_true, if_true]
  split
  · rfl
  next no =>
  simp only [decide_eq_true_eq, not_or] at no
  rw [gap_on K L B.dealers.1 _ a _ notes, sum_eq_zero fun i hi => sum_eq_zero fun k hk => absurd ⟨i, mem_range.1 (mem_filter.1 hi).1,
    (mem_filter.1 hi).2.1, (mem_filter.1 hi).2.2, _, bang_mem (mem_range.1 (mem_filter.1 hk).1), (mem_filter.1 hk).2⟩ no.2, sub_zero]
  split
  swap
  · rfl
  refine (List.sum_eq_zero fun z hz => ?_).symm
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hz
  obtain ⟨hc, ec⟩ := List.mem_filter.1 hc
  rw [List.filter_eq_nil_iff.2 fun u hu e => no.1 ⟨‹_›, ?_⟩]
  · rfl
  obtain ⟨-, l, hl, el⟩ := Link.sums_modulus (L.dealers c hc) hu
  obtain ⟨lt, ow⟩ := (B.dealers.2.2 c hc l).1 hl
  exact ⟨_, bang_mem lt, (congrArg (·.val) ow).trans (of_decide_eq_true ec), (congrArg gapRing (el.trans (of_decide_eq_true e))).trans K.whole.1.symm⟩

/-! ## Numbers -/
theorem swap_list {ι : Type} (S : Finset ℕ) (l : List ι) (f : ℕ → ι → R) : ∑ j ∈ S, (l.map (f j)).sum = (l.map fun a => ∑ j ∈ S, f j a).sum := by
  induction l <;> simp [sum_add_distrib, *]
theorem direct (L : LinkOk P) (hf : P.factors.val = []) {d} (hd : d ∈ dealers P) {l} (hl : l ∈ nats d.numbers.val) :
    l < P.numbers.val.length ∧ ∃ i a, (numbersAt P l).factors = .Direct i a ∧ i.val < P.ties.val.length ∧
      (numbersAt P l).count.val = tied P i.val ∧ (numbersAt P l).modulus.val = modOf P i.val := by
  obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hl
  have lt := (L.dealers d hd).numbers.2.2.1 z hz
  have := (L.numbers _ (bang_mem lt)).2.2.2.2.2
  refine ⟨lt, ?_⟩
  unfold numbersAt
  split at this
  · exact ⟨_, _, ‹_›, this.1, this.2.2⟩
  · simp [hf] at this
theorem weight_sum (K : TieRing C m) {y} (hy : v.link = some y) {i} (w : y.1.weights[i]!.length = sumCount m) (n : ℕ) :
    tieWeight C v i n = ∑ t ∈ range (sumCount m), ((((y.1.weights[i]!)[t]!).getD n 0 : ℕ) : R) * C.basis ^ t := by
  rw [tieWeight, hy, Option.elim_some, K.join, join_sum _ _ (n := sumCount m) (by rw [List.length_map, w])]
  refine sum_congr rfl fun t ht => ?_
  have lt : t < y.1.weights[i]!.length := w ▸ mem_range.1 ht
  rw [List.getD_eq_getElem (y.1.weights[i]!.map _) _ (by simpa using lt), List.getElem_map, getElem!_pos y.1.weights[i]! t lt,
    List.getElem!_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  rfl
/-- The sums of the dealer are its weighted numbers in the ties. -/
theorem sums_total (K : TieRing C m) (φ : Res m →+* R) (L : LinkOk v.P) (hf : v.P.factors.val = []) {y} (hy : v.link = some y)
    (w : ∀ i < v.P.ties.val.length, y.1.weights[i]!.length = sumCount (modOf v.P i)) :
    (((dealers v.P).filter (·.owner.val = j)).map fun d => ∑ t ∈ range (sumCount m), (sumZ v.P y.1 V d m t : R) * C.basis ^ t).sum =
      ∑ i ∈ range v.P.ties.val.length with modOf v.P i = m, ∑ n ∈ range (tied v.P i), tieWeight C v i n * ownSum v.P V j i n := by
  simp only [ownSum, Nat.cast_list_sum, List.map_map, flat_total, ← List.sum_map_mul_left, swap_list]
  refine congrArg _ (List.map_congr_left fun d hd => ?_)
  simp only [sumZ, Nat.cast_list_sum, List.map_map, list_sum_mul, filter_sum]
  refine congrArg _ (List.map_congr_left fun l hl => ?_)
  obtain ⟨-, i, a, e, lt, ec, em⟩ := direct L hf (List.mem_of_mem_filter hd) hl
  simp only [Function.comp_def, e, decide_eq_true_eq, em, ec, sum_filter]
  rw [sum_eq_single i.val (fun b _ ne => by simp [ne.symm]) fun n => absurd (mem_range.2 lt) n]
  split
  swap
  · simp
  next k =>
  simp only [Nat.cast_sum, sum_mul, if_true]
  refine sum_comm.trans (sum_congr rfl fun n _ => ?_)
  rw [weight_sum K hy (k ▸ w _ lt), sum_mul]
  refine sum_congr rfl fun t _ => ?_
  rw [Batch.factor, e, em, k, Nat.cast_mul, ← map_natCast φ (_ % _), ZMod.natCast_mod, map_natCast]
  push_cast; ring
theorem pieces_sum (c : ℕ → ℕ) (f : ℕ → R) : ∀ l : List ℕ,
    ∑ n ∈ range (l.map c).sum, f n = ∑ k ∈ range l.length, ∑ r ∈ range (c l[k]!), f (((l.take k).map c).sum + r) := fun l => by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih =>
    rw [List.map_append, List.sum_append, sum_range_add, ih, List.length_append, List.length_singleton, sum_range_succ]
    congr 1
    · exact sum_congr rfl fun k hk => by simp [List.take_append_of_le_length (mem_range.1 hk).le, List.getElem?_append_left (mem_range.1 hk)]
    · simp
theorem owners_bit {i : ℕ} (h : OwnsTie P i j) : (owners P i).testBit j := by
  obtain ⟨z, hz, rfl, k⟩ := h
  have : ∀ (l : List Numbers) (U : ℕ), z ∈ l ∨ U.testBit z.owner.val → (l.foldl (fun U n => U ||| 2 ^ n.owner.val) U).testBit z.owner.val := fun l => by
    induction l with
    | nil => simp
    | cons b l ih => exact fun U k => ih _ (by rcases k with k | k; rcases List.mem_cons.1 k with rfl | k; all_goals simp [*])
  exact this _ _ (.inl (List.mem_filter.2 ⟨hz, decide_eq_true k⟩))
theorem own_zero (B : BatchOk P) (L : LinkOk P) {i} (h : ¬ OwnsTie P i j) (n : ℕ) : ownSum P V j i n = 0 := List.sum_eq_zero fun z hz => by
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hz
  obtain ⟨d, hd, hl⟩ := List.mem_flatMap.1 hl
  obtain ⟨hd, ow⟩ := List.mem_filter.1 hd
  obtain ⟨lt, e⟩ := (B.dealers.2.2 d hd l).1 hl
  split
  · next t a k => exact if_neg fun c => h ⟨_, bang_mem lt, (congrArg (·.val) e).trans (of_decide_eq_true ow), t, a, k, c⟩
  · rfl

end Refine.SeedEngineFirm.Dispute.Owner
