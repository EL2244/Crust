import Gyre.Async.Proof.Model.HidingMul
import Gyre.Async.Proof.Model.HidingRow

set_option linter.unusedSectionVars false

namespace Gyre.Async.Whole

open Gyre.Async.Hiding

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]

section Wire

variable (c : Ctx K A P) (F : Faults) (s : Sid P A) (ys : List Shape) (Ds : List (Counted P A))

def Yields : Wire → Prop
  | .a b r g => 1 ≤ b ∧ r < c.circ.rows s (ys.take (b - 1)) ∧ g < yieldOf F s (Ds.getD (b - 1) [])
  | .key k => k < s.chunks
  | .pk _ ps => ∀ p ∈ ps, 1 ≤ p.1 ∧ p.1 ≤ Ds.length

def refill (n : ℕ) (x : Wire → A) : Wire → A
  | .pk k ps => if ∀ p ∈ ps, 1 ≤ p.1 ∧ p.1 ≤ n then c.fill x (.pk k ps) else 0
  | w => x w

theorem refill_wire (pt : ℕ → Header P A → Val → A) :
    refill c Ds.length (c.wire F s ys Ds pt) = c.wire F s ys Ds pt := by
  funext w
  cases w with
  | pk k ps => exact (Values.wire_pk ..).symm
  | a b r g => rfl
  | key k => rfl

theorem eq_of_refill {n : ℕ} {x y : Wire → A} (hx : refill c n x = x) (hy : refill c n y = y)
    (ha : ∀ b r g, x (.a b r g) = y (.a b r g)) (hk : ∀ k, x (.key k) = y (.key k)) : x = y := by
  funext w
  cases w with
  | pk k ps => rw [← hx, ← hy]; simp only [refill, fill_pk_congr c ha]
  | a b r g => exact ha ..
  | key k => exact hk k

theorem refill_add (n : ℕ) (x y : Wire → A) : refill c n (x + y) = refill c n x + refill c n y := by
  funext w
  cases w <;> simp only [refill, Pi.add_apply, fill_add]
  split_ifs <;> simp

theorem refill_smul (n : ℕ) (k : K) (x : Wire → A) : refill c n (k • x) = k • refill c n x := by
  funext w
  cases w <;> simp only [refill, Pi.smul_apply, fill_smul]
  split_ifs <;> simp

theorem wire_off (pt : ℕ → Header P A → Val → A) {w : Wire} (h : ¬ Yields c F s ys Ds w) :
    c.wire F s ys Ds pt w = 0 := by
  cases w <;> simp only [Ctx.wire] <;> exact if_neg h

theorem wire_add (pt pt' : ℕ → Header P A → Val → A) :
    c.wire F s ys Ds (pt + pt') = c.wire F s ys Ds pt + c.wire F s ys Ds pt' := by
  refine eq_of_refill c (refill_wire ..) (by rw [refill_add, refill_wire, refill_wire]) (fun b r g => ?_) fun k => ?_ <;>
    simp only [Ctx.wire, Pi.add_apply] <;> generalize (if F .keyFew = true then s.d else s.d + 1) = n <;> split_ifs
  · simp only [mul_add, List.sum_map_add]
  · rw [add_zero]
  · rw [← interp_add]
    refine congrFun (interp_congr c.I fun i _ => ?_) 0
    cases (Ds.getD 0 []).lookup i <;> simp
  · rw [add_zero]

theorem wire_smul (k : K) (pt : ℕ → Header P A → Val → A) :
    c.wire F s ys Ds (k • pt) = k • c.wire F s ys Ds pt := by
  refine eq_of_refill c (refill_wire ..) (by rw [refill_smul, refill_wire]) (fun b r g => ?_) fun k' => ?_ <;>
    simp only [Ctx.wire, Pi.smul_apply] <;> generalize (if F .keyFew = true then s.d else s.d + 1) = n <;> split_ifs
  · simp only [List.smul_sum, List.map_map, Function.comp_def, mul_smul_comm]
  · rw [smul_zero]
  · rw [← interp_smul]
    refine congrFun (interp_congr c.I fun i _ => ?_) 0
    cases (Ds.getD 0 []).lookup i <;> simp
  · rw [smul_zero]

end Wire

theorem outside_length {ks C : List ℕ} (hk : ks.Nodup) :
    ks.length - C.length ≤ (ks.filter fun x => x ∉ C).length := by
  have h1 := List.length_eq_length_filter_add (l := ks) (fun x => decide (x ∈ C))
  have h2 : (ks.filter fun x => decide (x ∈ C)).length ≤ C.length :=
    List.Nodup.length_le_of_subset (hk.filter _) fun x hx => by simpa using (List.mem_filter.1 hx).2
  have h4 : (ks.filter fun x => !decide (x ∈ C)).length = (ks.filter fun x => x ∉ C).length := by
    congr 1
    exact List.filter_congr fun x _ => by simp
  omega

structure Dealers (N : ℕ) (Ds : List (Counted P A)) : Prop where
  positions : ∀ b, Positions N ((Ds.getD b []).map (·.1))
  num : ∀ b, ∀ d ∈ Ds.getD b [], d.2.b = b + 1

theorem row_onto (I : Nodes K) {s : Sid P A} {D : Counted P A} (hD : Positions I.N (D.map (·.1))) {C : List ℕ}
    (hC : C.length ≤ s.f) (Δ : ℕ → A) :
    ∃ G : ℕ → A, (∀ i ∈ C, G i = 0) ∧ ∀ g < eta s D, (D.map fun d => (d.1 : A) ^ g * G d.1).sum = Δ g := by
  let ks := D.map (·.1)
  let hs := (ks.filter fun x => x ∉ C).take (eta s D)
  have hks : ∀ x ∈ hs, x ∈ ks := fun x hx => (List.mem_filter.1 (List.mem_of_mem_take hx)).1
  have hhC : ∀ x ∈ hs, x ∉ C := fun x hx => by simpa using (List.mem_filter.1 (List.mem_of_mem_take hx)).2
  have hnd : hs.Nodup := (hD.nodup.filter _).sublist (List.take_sublist _ _)
  have hlen : hs.length = eta s D := by
    have h1 := outside_length (C := C) hD.nodup
    have h3 : ks.length = D.length := List.length_map _
    have he : eta s D = D.length - s.f := by unfold eta; rfl
    simp only [hs, List.length_take]
    change ks.length - C.length ≤ (ks.filter fun x => x ∉ C).length at h1
    omega
  obtain ⟨G, hG0, hG⟩ := vandermonde_solve I hnd (fun x hx => hD.le x (hks x hx)) Δ
  refine ⟨G, fun i hi => hG0 i fun h => hhC i h hi, fun g hg => ?_⟩
  rw [← hG g (by omega), ← sum_support hnd hD.nodup hks _ fun x hx => by rw [hG0 x hx, smul_zero]]
  simp only [List.map_map, Function.comp_def, natPow_mul (K := K)]

theorem rows_onto (c : Ctx K A P) {F : Faults} (hF : F .yieldMore = false) (s : Sid P A) (ys : List Shape)
    {Ds : List (Counted P A)} (hD : Dealers c.I.N Ds) {C : List ℕ} (hC : C.length ≤ s.f) (Δ : Wire → A)
    (hΔ : ∀ w, ¬ Yields c F s ys Ds w → Δ w = 0) :
    ∃ R : ℕ → ℕ → ℕ → A, (∀ b r, ∀ i ∈ C, R b r i = 0) ∧ ∀ g : ℕ → Header P A → Val → A,
      (∀ i H r, g i H (.a r) = R H.b r i) → ∀ b r e, c.wire F s ys Ds g (.a b r e) = Δ (.a b r e) := by
  choose R hR0 hR using fun b r => row_onto c.I (s := s) (hD.positions (b - 1)) hC fun g => Δ (.a b r g)
  refine ⟨R, hR0, fun g hg b r e => ?_⟩
  by_cases hw : Yields c F s ys Ds (.a b r e)
  · obtain ⟨h1, h2, h3⟩ := hw
    have h3 : e < eta s (Ds.getD (b - 1) []) := by simpa [yieldOf, hF] using h3
    simp only [Ctx.wire, yieldOf, hF, Bool.false_eq_true, if_false, if_pos (And.intro h1 (And.intro h2 h3))]
    rw [← hR b r e h3]
    refine congrArg List.sum (List.map_congr_left fun d hd => ?_)
    rw [hg, hD.num _ d hd, Nat.sub_add_cancel h1]
  · rw [wire_off c F s ys Ds _ hw, hΔ _ hw]

theorem countedAll_getD (F : Faults) (s : Sid P A) (ds : List (Stmts P A)) (b : ℕ) :
    (Ctx.countedAll F s ds).getD b [] = (ds[b]?.map (Ctx.counted F s (b + 1))).getD [] := by
  simp only [Ctx.countedAll, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_zipIdx, Option.map_map]
  cases ds[b]? <;> simp

theorem counted_sublist (F : Faults) (s : Sid P A) (b : ℕ) (sts : Stmts P A) :
    ((Ctx.counted F s b sts).map (·.1)).Sublist s.positions := by
  have hm : s.members.Sublist s.positions := List.filter_sublist
  refine List.Sublist.trans ?_ hm
  clear hm
  unfold Ctx.counted
  induction s.members with
  | nil => simp
  | cons i l ih =>
    cases h : Ctx.countedAt F s b sts i with
    | none => simpa [List.filterMap_cons, h] using ih.cons i
    | some H => simpa [List.filterMap_cons, h] using ih

theorem positions_positions (s : Sid P A) : Positions s.n s.positions :=
  ⟨List.nodup_range', fun j hj => (List.mem_range'_1.1 hj).1, fun j hj => by
    have := (List.mem_range'_1.1 hj).2
    omega⟩

theorem dealers_countedAll {F : Faults} (hF : F .stmtAnyDealing = false) (s : Sid P A) (ds : List (Stmts P A)) {N : ℕ}
    (hn : s.n ≤ N) :
    Dealers N (Ctx.countedAll F s ds) := by
  refine ⟨fun b => ?_, fun b d hd => ?_⟩
  · rw [countedAll_getD]
    cases ds[b]? with
    | none => exact ⟨by simp, by simp, by simp⟩
    | some D => exact ((positions_positions s).mono hn).sublist (counted_sublist F s _ D)
  · rw [countedAll_getD] at hd
    cases h : ds[b]? with
    | none => simp [h] at hd
    | some D =>
      simp only [h, Option.map_some, Option.getD_some] at hd
      obtain ⟨i, -, hm⟩ := List.mem_filterMap.1 hd
      obtain ⟨H, hH, rfl⟩ := Option.map_eq_some_iff.1 hm
      have := List.find?_some hH
      simp only [Bool.and_eq_true, hF, Bool.false_or, decide_eq_true_eq] at this
      exact this.1

theorem yields_of_inRows (c : Ctx K A P) (F : Faults) (s : Sid P A) (ds : List (Stmts P A)) {b : ℕ} {w : Wire}
    (h : c.InRows s (c.shapes F s ds) b w) : Yields c F s (c.shapes F s ds) (Ctx.countedAll F s ds) w := by
  obtain ⟨r, g, y, rfl, hb, hy, hr, hg⟩ := h
  refine ⟨hb, hr, ?_⟩
  rw [countedAll_getD]
  simp only [Ctx.shapes, List.getElem?_map, List.getElem?_zipIdx, Option.map_map] at hy
  obtain ⟨D, hD, rfl⟩ := Option.map_eq_some_iff.1 hy
  simpa [hD, Ctx.shape] using hg

end Gyre.Async.Whole
