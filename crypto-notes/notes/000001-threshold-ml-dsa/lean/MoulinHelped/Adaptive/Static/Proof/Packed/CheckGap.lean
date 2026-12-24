-- Counterpart under static corruption: `MoulinHelped.Proof.Packed.CheckGap`.
import MoulinHelped.Adaptive.Static.Proof.Check.Roots
import MoulinHelped.Adaptive.Static.Proof.Packed.CheckMix
open Moulin MoulinMajority.Check
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Packed.Check
open MoulinHelped.Packed MoulinHelped.Packed.Check
open Classical Finset Shared.Games Moulin.Proof
variable {G : Setup} (t : Task G)

theorem zipIdx_map' {α β : Type} (f : α → β) (l : List α) (n : ℕ) :
    (l.map f).zipIdx n = (l.zipIdx n).map fun y => (f y.1, y.2) := by
  induction l generalizing n with
  | nil => rfl
  | cons a l ih => simp [List.zipIdx_cons, ih]
theorem sum_zipIdx_range {α M : Type} [AddCommMonoid M] (F : α → ℕ → M) (l : List α) :
    (l.zipIdx.map fun y => F y.1 y.2).sum = ∑ j ∈ range l.length, l[j]?.elim 0 (F · j) := by
  rw [sum_zipIdx_fin F l 0, ← Fin.sum_univ_eq_sum_range (fun j => l[j]?.elim 0 (F · j))]
  refine sum_congr rfl fun k _ => ?_
  rw [List.getElem?_eq_getElem k.2, zero_add]
  rfl
theorem weighed_gap (a : Affine → Fp) (r : Kp) (l : List OpenedRelation) {N : ℕ} (hN : products l ≤ N) :
    (combined a r l).z - ∑ i ∈ Ico 0 N, (combined a r l).x i * (combined a r l).y i =
      (l.zipIdx.map fun y => (y.1.2 - onPoints a y.1.1) • r ^ (y.2 + 1)).sum := by
  have e : ∑ i ∈ Ico 0 N, (combined a r l).x i * (combined a r l).y i =
      ((prods l).map fun z => (a z.2.1 * a z.2.2) • r ^ (z.1 + 1)).sum := by
    rw [← Chk.sum_getElem? _ _ ((length_prods l).le.trans hN)]
    refine sum_congr rfl fun i _ => ?_
    simp only [combined]
    change (prods l)[i]?.elim 0 _ * (prods l)[i]?.elim 0 _ = _
    cases (prods l)[i]? with
    | none => simp
    | some z => simp only [Option.elim_some, Algebra.smul_def, map_mul]; ring
  have ez : (combined a r l).z = (l.zipIdx.map fun y => (y.1.2 - a y.1.1.2) • r ^ (y.2 + 1)).sum := rfl
  rw [e, prods, sum_flatMap_map, ez, sub_eq_iff_eq_add, ← List.sum_map_add]
  refine congrArg List.sum (List.map_congr_left fun y _ => ?_)
  simp only [List.map_map, Function.comp_def]
  have h : (y.1.1.1.map fun x => (a x.1 * a x.2) • r ^ (y.2 + 1)).sum =
      (y.1.1.1.map fun x => a x.1 * a x.2).sum • r ^ (y.2 + 1) := by
    rw [List.sum_smul, List.map_map]; rfl
  rw [h, ← add_smul, onPoints]
  congr 1
  ring

theorem first_sum (a : Affine → Fp) (x : ℕ) (r σ : Kp) (l : List SlotRelation) {N : ℕ}
    (hN : (l.map (·.pairs.length)).sum + polysPerUnit t + 1 ≤ N) :
    ∑ e ∈ Ico 0 N, (packedPart t a x r σ l).x e * (packedPart t a x r σ l).y e =
      ∑ j ∈ range l.length, l[j]?.elim 0 (fun z => onPoints a (z.pairs, z.l) • r ^ (j + 1)) -
      ∑ i ∈ range (polysPerUnit t), (∑ u ∈ range (11 * t.attempts), a (mixed t (polysPerUnit t * u + i)) • r ^ (2 * roots t + zeroed t 4 + polysPerUnit t * u + 1)) *
        mixWeight t r σ i x := by
  set n := (l.map (·.pairs.length)).sum with hn
  set w := combined a r (l.map fun z => ((z.pairs, z.l), 0)) with hw
  have hp : products (l.map fun z => ((z.pairs, z.l), (0 : Fp))) = n := by
    simp only [products, List.map_map, hn]; rfl
  have hg := weighed_gap a r (l.map fun z => ((z.pairs, z.l), (0 : Fp))) (N := n) hp.le
  rw [zipIdx_map', List.map_map, ← hw] at hg
  have hg' : (∑ e ∈ range n, w.x e * w.y e) - w.z =
      ∑ j ∈ range l.length, l[j]?.elim 0 (fun z => onPoints a (z.pairs, z.l) • r ^ (j + 1)) := by
    have hg2 : w.z - ∑ i ∈ range n, w.x i * w.y i =
        (l.zipIdx.map fun y => (0 - onPoints a (y.1.pairs, y.1.l)) • r ^ (y.2 + 1)).sum := by
      rw [range_eq_Ico, hg]; rfl
    rw [← neg_sub, hg2, sum_zipIdx_range (fun (z : SlotRelation) (j : ℕ) => (0 - onPoints a (z.pairs, z.l)) • r ^ (j + 1)) l,
      ← sum_neg_distrib]
    refine sum_congr rfl fun j _ => ?_
    cases l[j]? with
    | none => simp
    | some z => simp only [Option.elim_some, zero_sub, neg_smul, neg_neg]
  have fx (j : ℕ) : (packedPart t a x r σ l).x j = if j < n then w.x j else if j = n then -w.z else if j ≤ n + polysPerUnit t then
      -∑ u ∈ range (11 * t.attempts), a (mixed t (polysPerUnit t * u + j - n - 1)) • r ^ (2 * roots t + zeroed t 4 + polysPerUnit t * u + 1) else 0 := rfl
  have fy (j : ℕ) : (packedPart t a x r σ l).y j =
      if j < n then w.y j else if j = n then 1 else if j ≤ n + polysPerUnit t then mixWeight t r σ (j - n - 1) x else 0 := rfl
  rw [← range_eq_Ico, ← sum_range_add_sum_Ico _ (show n + (polysPerUnit t + 1) ≤ N by omega), sum_range_add, sum_range_succ']
  have z0 : ∑ e ∈ Ico (n + (polysPerUnit t + 1)) N, (packedPart t a x r σ l).x e * (packedPart t a x r σ l).y e = 0 :=
    sum_eq_zero fun e he => by
      have := (mem_Ico.1 he).1
      rw [fx, if_neg (by omega), if_neg (by omega), if_neg (by omega), zero_mul]
  have e1 : ∑ e ∈ range n, (packedPart t a x r σ l).x e * (packedPart t a x r σ l).y e = ∑ e ∈ range n, w.x e * w.y e :=
    sum_congr rfl fun e he => by
      rw [fx, fy, if_pos (mem_range.1 he), if_pos (mem_range.1 he)]
  have e2 : (packedPart t a x r σ l).x (n + 0) * (packedPart t a x r σ l).y (n + 0) = -w.z := by
    rw [fx, fy, if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega), mul_one]
  have e3 : ∑ i ∈ range (polysPerUnit t), (packedPart t a x r σ l).x (n + (i + 1)) * (packedPart t a x r σ l).y (n + (i + 1)) =
      ∑ i ∈ range (polysPerUnit t), (-∑ u ∈ range (11 * t.attempts), a (mixed t (polysPerUnit t * u + i)) • r ^ (2 * roots t + zeroed t 4 + polysPerUnit t * u + 1)) *
        mixWeight t r σ i x :=
    sum_congr rfl fun i hi => by
      have hi := mem_range.1 hi
      have hu (u : ℕ) : polysPerUnit t * u + (n + (i + 1)) - n - 1 = polysPerUnit t * u + i := by omega
      rw [fx, fy, if_neg (by omega), if_neg (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega),
        if_pos (by omega), show n + (i + 1) - n - 1 = i by omega]
      simp only [hu]
  rw [z0, add_zero, e1, e2, e3, ← hg']
  simp only [neg_mul, sum_neg_distrib]
  ring

def errAt (V : Dealt) (x : SlotRelation) (j s : ℕ) : Fp := x.z s V + rightOf t V j s - onPoints (read (atSlot t V s)) (x.pairs, x.l)
def errU (V : Dealt) (x : OpenedRelation) : Fp := x.2 - onPoints (read V) x.1
def coef (y : Course) (V : Dealt) (σ : Kp) (e : ℕ) : Kp :=
  if e < y.l.length then y.l[e]?.elim 0 fun x => ∑ s ∈ range t.slots, errAt t V x e s • σ ^ (s + 1)
  else y.l'[e - y.l.length]?.elim 0 fun x => algebraMap Fp Kp (errU V x)
variable (y : Course) (V : Dealt)
theorem second_gap (hN : products y.l' ≤ (plan t).k1 * (plan t).k2) : (plan t).second.gap (c₁' t y V) =
    y.r₀.1 ^ y.l.length * ∑ j ∈ range y.l'.length, y.l'[j]?.elim 0 (fun x => errU V x • y.r₀.1 ^ (j + 1)) +
    ∑ j ∈ range y.l.length, y.l[j]?.elim 0 (fun x => ∑ s ∈ range t.slots, x.z s V • (y.r₀.1 ^ (j + 1) * y.σ ^ (s + 1))) := by
  have e0 : (plan t).second.gap (c₁' t y V) = (c₁' t y V).gap 0 ((plan t).k1 * (plan t).k2) := by
    show (c₁' t y V).gap (0 * (plan t).k2) ((plan t).k1 * (plan t).k2) = _
    rw [zero_mul]
  have hw := weighed_gap (read V) y.r₀.1 y.l' hN
  have e1 : (c₁' t y V).gap 0 ((plan t).k1 * (plan t).k2) = y.r₀.1 ^ y.l.length *
      ((combined (read V) y.r₀.1 y.l').z - ∑ i ∈ Ico 0 ((plan t).k1 * (plan t).k2),
        (combined (read V) y.r₀.1 y.l').x i * (combined (read V) y.r₀.1 y.l').y i) +
      (y.l.zipIdx.map fun z => ∑ s ∈ range t.slots, read V (z.1.z s) • (y.r₀.1 ^ (z.2 + 1) * y.σ ^ (s + 1))).sum := by
    show (plainPart t (read V) y.r₀.1 y.σ y.l y.l').z - ∑ i ∈ Ico 0 ((plan t).k1 * (plan t).k2),
      (plainPart t (read V) y.r₀.1 y.σ y.l y.l').x i * (plainPart t (read V) y.r₀.1 y.σ y.l y.l').y i = _
    simp only [plainPart, mul_sub, mul_sum, mul_assoc]
    ring
  rw [e0, e1, hw, sum_zipIdx_range (fun (x : OpenedRelation) (j : ℕ) => (x.2 - onPoints (read V) x.1) • y.r₀.1 ^ (j + 1)) y.l',
    sum_zipIdx_range (fun (x : SlotRelation) (j : ℕ) => ∑ s ∈ range t.slots, read V (x.z s) • (y.r₀.1 ^ (j + 1) * y.σ ^ (s + 1))) y.l]
  rfl
theorem slot_sum (hs : Sized t) (hy : Lists t y) {s : ℕ} (hsk : s < t.slots) :
    ∑ e ∈ Ico ((plan t).second.first * (plan t).second.size) ((plan t).second.len * (plan t).second.size),
      (c₁ t y (atSlot t V s) (slotAt s)).x e * (c₁ t y (atSlot t V s) (slotAt s)).y e =
    ∑ j ∈ range y.l.length, y.l[j]?.elim 0 (fun z => onPoints (read (atSlot t V s)) (z.pairs, z.l) • y.r₀.1 ^ (j + 1)) -
    (∑ i ∈ range (polysPerUnit t), (∑ u ∈ range (11 * t.attempts),
      (mixed t (polysPerUnit t * u + i)) (atSlot t V s) • y.r₀.1 ^ (2 * roots t + zeroed t 4 + polysPerUnit t * u + 1)) *
      unmix (fun p => y.r₀.1 ^ (p % polysPerUnit t) * y.σ ^ (p / polysPerUnit t + 1)) (polysPerUnit t * s + i)) * (y.σ ^ (s + 1))⁻¹ := by
  have hN : (y.l.map (·.pairs.length)).sum + polysPerUnit t + 1 ≤ (plan t).k1 * (plan t).k2 := hy.sizes.1.trans hs.check.1
  show ∑ e ∈ Ico (0 * (plan t).k2) ((plan t).k1 * (plan t).k2), _ = _
  rw [zero_mul, c₁, first_sum t _ _ _ _ _ hN, sum_mul]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [omega_slot t hs.sizes.2.2.1 _ _ _ hsk, mul_assoc]
  rfl
theorem gap1_eq (hs : Sized t) (hy : Lists t y) (hσ : y.σ ≠ 0) :
    gap1 t y V = ∑ e ∈ range (y.l.length + y.l'.length), coef t y V y.σ e * y.r₀.1 ^ (e + 1) := by
  have hN : products y.l' ≤ (plan t).k1 * (plan t).k2 := hy.sizes.2.1.trans hs.check.1
  have hslots : ∑ s ∈ range t.slots, y.σ ^ (s + 1) *
      ∑ e ∈ Ico ((plan t).second.first * (plan t).second.size) ((plan t).second.len * (plan t).second.size),
        (c₁ t y (atSlot t V s) (slotAt s)).x e * (c₁ t y (atSlot t V s) (slotAt s)).y e =
      ∑ s ∈ range t.slots, y.σ ^ (s + 1) *
        ∑ j ∈ range y.l.length, y.l[j]?.elim 0 (fun z => onPoints (read (atSlot t V s)) (z.pairs, z.l) • y.r₀.1 ^ (j + 1)) -
      ∑ j ∈ range y.l.length, ∑ s ∈ range t.slots, rightOf t V j s • (y.r₀.1 ^ (j + 1) * y.σ ^ (s + 1)) := by
    rw [← mix_sum t hs V y.r₀.1 y.σ hy.sizes.2.2, ← sum_sub_distrib]
    refine sum_congr rfl fun s hs' => ?_
    rw [slot_sum t y V hs hy (mem_range.1 hs'), mul_sub, mul_comm _ (y.σ ^ (s + 1))⁻¹, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ hσ), one_mul]
  rw [gap1, gapOf, second_gap t y V hN, hslots, sum_range_add]
  have e2 : ∑ j ∈ range y.l'.length, coef t y V y.σ (y.l.length + j) * y.r₀.1 ^ (y.l.length + j + 1) =
      y.r₀.1 ^ y.l.length * ∑ j ∈ range y.l'.length, y.l'[j]?.elim 0 (fun x => errU V x • y.r₀.1 ^ (j + 1)) := by
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [coef, if_neg (by omega), Nat.add_sub_cancel_left]
    cases y.l'[j]? with
    | none => simp
    | some x => simp only [Option.elim_some, Algebra.smul_def, pow_add]; ring
  have e1 : ∑ j ∈ range y.l.length, coef t y V y.σ j * y.r₀.1 ^ (j + 1) =
      ∑ j ∈ range y.l.length, y.l[j]?.elim 0 (fun x => ∑ s ∈ range t.slots, x.z s V • (y.r₀.1 ^ (j + 1) * y.σ ^ (s + 1))) -
      ∑ s ∈ range t.slots, y.σ ^ (s + 1) *
        ∑ j ∈ range y.l.length, y.l[j]?.elim 0 (fun z => onPoints (read (atSlot t V s)) (z.pairs, z.l) • y.r₀.1 ^ (j + 1)) +
      ∑ j ∈ range y.l.length, ∑ s ∈ range t.slots, rightOf t V j s • (y.r₀.1 ^ (j + 1) * y.σ ^ (s + 1)) := by
    simp only [mul_sum]
    rw [sum_comm (s := range t.slots), ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    rw [coef, if_pos (mem_range.1 hj), List.getElem?_eq_getElem (mem_range.1 hj)]
    simp only [Option.elim_some, sum_mul, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun s _ => ?_
    simp only [errAt, Algebra.smul_def, map_add, map_sub]
    ring
  rw [e1, e2]
  ring
end MoulinHelped.Adaptive.Packed.Check
