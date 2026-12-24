-- Counterpart under static corruption: `MoulinHelped.Proof.Packed.CheckSumReads`.
import MoulinHelped.Adaptive.Static.Proof.Check.Affine
import MoulinHelped.Adaptive.Static.Proof.Check.Alike
import MoulinHelped.Adaptive.Static.Proof.Packed.Plan
open Moulin MoulinMajority.Check MoulinMajority.Check.Aff
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Packed.Check
open Classical Finset Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Check (Affine)
open MoulinMajority.Check.Aff
variable {G : Setup} (t : Task G) (y : Course)

theorem weighed_congr' {a a' : Affine → Fp} (r : Kp) {l : List OpenedRelation}
    (h : ∀ z ∈ l, a' z.1.2 = a z.1.2 ∧ ∀ p ∈ z.1.1, a' p.1 = a p.1 ∧ a' p.2 = a p.2) : combined a' r l = combined a r l := by
  have hp {n : ℕ} {z : ℕ × (Affine × Affine)} (e : (prods l)[n]? = some z) : a' z.2.1 = a z.2.1 ∧ a' z.2.2 = a z.2.2 := by
    obtain ⟨w, hw, hq⟩ := mem_prods (List.mem_of_getElem? e)
    exact (h w hw).2 _ hq
  simp only [combined, InnerProduct.mk.injEq]
  refine ⟨funext fun n => ?_, funext fun n => ?_, ?_⟩
  · change (prods l)[n]?.elim 0 _ = (prods l)[n]?.elim 0 _
    cases e : (prods l)[n]? with
    | none => rfl
    | some z => simp only [Option.elim, (hp e).1]
  · change (prods l)[n]?.elim 0 _ = (prods l)[n]?.elim 0 _
    cases e : (prods l)[n]? with
    | none => rfl
    | some z => simp only [Option.elim, (hp e).2]
  · refine congrArg List.sum (List.map_congr_left fun w hw => ?_)
    rw [(h w.1 (List.fst_mem_of_mem_zipIdx hw)).1]
theorem read_mixed (v : Dealt) (q : ℕ) : read v (mixed t q) = v false (mixAt t q) + v false (place t false 5 + q) := rfl
theorem first_congr {a a' : Affine → Fp} (x : ℕ) (r σ : Kp) {l : List SlotRelation}
    (hl : ∀ z ∈ l, a' z.l = a z.l ∧ ∀ p ∈ z.pairs, a' p.1 = a p.1 ∧ a' p.2 = a p.2)
    (hm : ∀ q, a' (mixed t q) = a (mixed t q)) : packedPart t a' x r σ l = packedPart t a x r σ l := by
  have hw : combined a' r (l.map fun z => ((z.pairs, z.l), 0)) = combined a r (l.map fun z => ((z.pairs, z.l), 0)) :=
    weighed_congr' r fun z hz => by
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hz
      exact hl w hw
  simp only [packedPart, hw, hm]
theorem second_congr {a a' : Affine → Fp} (r σ : Kp) {l : List SlotRelation} {l' : List OpenedRelation}
    (hl' : ∀ z ∈ l', a' z.1.2 = a z.1.2 ∧ ∀ p ∈ z.1.1, a' p.1 = a p.1 ∧ a' p.2 = a p.2)
    (hz : ∀ z ∈ l, ∀ s < t.slots, a' (z.z s) = a (z.z s)) : plainPart t a' r σ l l' = plainPart t a r σ l l' := by
  have hw := weighed_congr' r hl'
  simp only [plainPart, hw, InnerProduct.mk.injEq, true_and]
  congr 1
  refine congrArg List.sum (List.map_congr_left fun w hw => sum_congr rfl fun s hs => ?_)
  rw [hz w.1 (List.fst_mem_of_mem_zipIdx hw) s (mem_range.1 hs)]
variable {t y}
theorem plain_read {n : ℕ} {h : Affine} (hP : Plain t n h) {v v' : Dealt} (hv : v' false = v false) : read v' h = read v h :=
  hP v v' fun e _ _ => congrFun hv e
theorem kept_read {n : ℕ} {h : Affine} (hP : KeptOnly t n h) {v v' : Dealt} (hv : v' true = v true) : read v' h = read v h :=
  hP v v' fun e _ _ => congrFun hv e
theorem c₁_plain (hy : Lists t y) {v v' : Dealt} (hv : v' false = v false) (x : ℕ) : c₁ t y v' x = c₁ t y v x :=
  first_congr t x _ _ (fun z hz => ⟨plain_read (hy.reads.1 z hz).1 hv, fun p hp =>
    ⟨plain_read ((hy.reads.1 z hz).2.2 p hp).1 hv, plain_read ((hy.reads.1 z hz).2.2 p hp).2 hv⟩⟩)
    fun q => by rw [read_mixed, read_mixed, hv]
theorem c₁'_kept (hy : Lists t y) {v v' : Dealt} (hv : v' true = v true) : c₁' t y v' = c₁' t y v :=
  second_congr t _ _ (fun z hz => ⟨kept_read (hy.reads.2 z hz).1 hv, fun p hp =>
    ⟨kept_read ((hy.reads.2 z hz).2 p hp).1 hv, kept_read ((hy.reads.2 z hz).2 p hp).2 hv⟩⟩)
    fun z hz s hs => kept_read ((hy.reads.1 z hz).2.1 s hs) hv
theorem ch_congr {b : Bool} {v v' : Dealt} (hv : v' b = v b) (n : ℕ) : ch t v' b n = ch t v b n := by
  simp only [ch, hv]
theorem c₃_plain (hy : Lists t y) {v v' : Dealt} (hv : v' false = v false) (x : ℕ) : c₃ t y v' x = c₃ t y v x := by
  simp only [c₃, c₁_plain hy hv x, ch_congr hv]
theorem mask2_congr {v v' : Dealt} (hv : v' true = v true) : mask2 t v' = mask2 t v := funext fun _ => ch_congr hv _
theorem c₃'_kept (hy : Lists t y) {v v' : Dealt} (hv : v' true = v true) : c₃' t y v' = c₃' t y v := by
  simp only [c₃', c₁'_kept hy hv, mask2_congr hv, ch_congr hv]

theorem aff_neg {M : Type} [AddCommGroup M] [Module Fp M] {f : M → Kp} (h : MoulinMajority.Check.Affine f) : MoulinMajority.Check.Affine fun a => -f a := by
  obtain ⟨L, c, h⟩ := h
  exact ⟨-L, -c, fun a => by show -f a = _; rw [h, LinearMap.neg_apply, neg_add]⟩
theorem aff_ite {M : Type} [AddCommGroup M] [Module Fp M] {p : Prop} {_ : Decidable p} {f g : M → Kp} (hf : MoulinMajority.Check.Affine f)
    (hg : MoulinMajority.Check.Affine g) : MoulinMajority.Check.Affine fun a => if p then f a else g a := by
  by_cases hp : p
  · simpa only [if_pos hp] using hf
  · simpa only [if_neg hp] using hg
variable (t y)
theorem first_x (a : Affine → Fp) (x : ℕ) (r σ : Kp) (l : List SlotRelation) (j : ℕ) : (packedPart t a x r σ l).x j =
    if j < (l.map (·.pairs.length)).sum then (combined a r (l.map fun z => ((z.pairs, z.l), 0))).x j
    else if j = (l.map (·.pairs.length)).sum then -(combined a r (l.map fun z => ((z.pairs, z.l), 0))).z
    else if j ≤ (l.map (·.pairs.length)).sum + polysPerUnit t then -∑ u ∈ range (11 * t.attempts),
      a (mixed t (polysPerUnit t * u + j - (l.map (·.pairs.length)).sum - 1)) • r ^ (2 * roots t + zeroed t 4 + polysPerUnit t * u + 1)
    else 0 := rfl
theorem first_y (a : Affine → Fp) (x : ℕ) (r σ : Kp) (l : List SlotRelation) (j : ℕ) : (packedPart t a x r σ l).y j =
    if j < (l.map (·.pairs.length)).sum then (combined a r (l.map fun z => ((z.pairs, z.l), 0))).y j
    else if j = (l.map (·.pairs.length)).sum then 1
    else if j ≤ (l.map (·.pairs.length)).sum + polysPerUnit t then mixWeight t r σ (j - (l.map (·.pairs.length)).sum - 1) x
    else 0 := rfl
theorem ch_affine (b : Bool) (n : ℕ) : MoulinMajority.Check.Affine fun v : Dealt => ch t v b n :=
  ⟨ofCoords.toLinearMap ∘ₗ LinearMap.pi (fun c : Fin 8 => LinearMap.proj (top t b + n + c) ∘ₗ LinearMap.proj b), 0,
    fun v => by rw [add_zero]; rfl⟩
theorem c₁'_affine : ClaimAffine fun v => c₁' t y v :=
  ⟨fun j => mul _ ((claim1_affine y.l' y.r₀.1).1 j), fun j => (claim1_affine y.l' y.r₀.1).2.1 j,
    add (mul _ (claim1_affine y.l' y.r₀.1).2.2) (list_sum _ fun _ => sum _ fun _ _ =>
      Aff.map (read_affine _) (LinearMap.toSpanSingleton Fp Kp _))⟩
theorem c₃'_affine : ClaimAffine fun v => c₃' t y v :=
  cons_affine (folded_affine _ (c₁'_affine t y) (fun _ => ch_affine t _ _) _ _) (ch_affine t _ _) (ch_affine t _ _)
theorem aff_read_smul (h : Affine) (w : Kp) : MoulinMajority.Check.Affine fun v : Dealt => read v h • w :=
  Aff.map (read_affine h) (LinearMap.toSpanSingleton Fp Kp w)
theorem c₁x_affine (j : ℕ) : MoulinMajority.Check.Affine fun v => (c₁ t y v 0).x j := by
  have hw := claim1_affine (y.l.map fun z => ((z.pairs, z.l), 0)) y.r₀.1
  have e : (fun v => (c₁ t y v 0).x j) = fun v => (packedPart t (read v) 0 y.r₀.1 y.σ y.l).x j := rfl
  rw [e]
  simp only [first_x]
  exact aff_ite (hw.1 j) (aff_ite (aff_neg hw.2.2) (aff_ite (aff_neg (sum _ fun _ _ => aff_read_smul _ _)) (const 0)))
end MoulinHelped.Adaptive.Packed.Check
