-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.TagPassHandLaw`.
import MoulinHelped.Adaptive.Static.Proof.Fast.TagPassAim
import MoulinHelped.Adaptive.Static.Proof.Fast.TagPassRows
import MoulinHelped.Adaptive.Static.Proof.Simulation.Lin
open MoulinMajority MoulinHelped.Adaptive.Fast
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Tags
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Adaptive.Hand MoulinHelped.Adaptive.Fast.First
open Moulin.Engine (nth)
open scoped ENNReal
attribute [local irreducible] Check.instFintypeF4 instFintypeF8
variable {G : Setup} {w : World G} {a : PrepRun G} {κ : PrepResult G} {S : Finset (Party G)} {key : KeyInfo} {ρ : ℕ}

def handP : Vals →+ Vals := .mk' (fun v => cat (5912, 2608) v (testMasks (skip (5912, 2608) v))) fun _ _ => by
  simp only [skip_plus, testMasks_add, cat_add]
def handE : Loc →+ Vals := .mk' (fun x => cat (5912, 2608) 0 (free x (x 4) (x 5))) fun x x' => by
  simp only [Pi.add_apply, free_add, cat_plus]
theorem handP_at (v : Vals) : handP v = cat (5912, 2608) v (testMasks (skip (5912, 2608) v)) := rfl
theorem handE_at (x : Loc) : handE x = cat (5912, 2608) 0 (free x (x 4) (x 5)) := rfl
theorem cut_tail (v y : Vals) (h : cut (64, 128) y = y) : cut (5976, 2736) (cat (5912, 2608) v y) = cat (5912, 2608) v y := by
  rw [cut_over (m := (64, 128)) (by decide), h]
theorem hand_into (v x) (_ : cut (5976, 2736) v = v) : cut (5976, 2736) (handP v + handE x) = handP v + handE x := by
  rw [cut_plus, handP_at, handE_at, masks_eq, cut_tail _ _ (cut_row _), free, rowOf, cut_tail _ _ (cut_row _)]
theorem cat_skip (n : ℕ × ℕ) (v : Vals) : cat n v (skip n v) = v := (First.cat_cut ..).symm.trans (cat_cut_skip ..)
theorem cat_cat (n : ℕ × ℕ) (x y z : Vals) : cat n (cat n x y) z = cat n x z := by rw [← First.cat_cut, cut_cat, First.cat_cut]
theorem hand_onto (v) (h : cut (5976, 2736) v = v) : ∃ x, handP v + handE x = v := by
  have e : cut (64, 128) (skip (5912, 2608) v) = skip (5912, 2608) v :=
    (First.skip_cut (5912, 2608) (64, 128) _).symm.trans (congrArg _ h)
  have c := cat_skip (5912, 2608) v
  rw [handP_at]
  generalize skip (5912, 2608) v = y at e c
  refine ⟨![element y 0, element y 1, element y 3, element y 4, 0, 0, 0, 0], ?_⟩
  rw [handE_at, ← cat_add, add_zero]
  exact (congrArg _ (masks_free y (row_of_cut e le_rfl le_rfl) 0 0)).trans c
theorem hand_un (v : Vals) : (Task.reshare S key ρ).untagged (Pi.single .keyMask v) = Pi.single .keyMask (handP v) := by
  funext x; cases x <;> simp [Task.untagged, handP_at]
theorem hand_mean (ht : a.transcript.task = .reshare S key ρ) (F : OutputShares → ℝ≥0∞) : avg (w.ideal a κ) F = avg (unif (Fin 5976 → Twin)) fun u =>
    F (Pi.single .keyMask (if w.Doomed a.transcript then w.secrets a κ .keyMask else cutA 5976 (5976, 2736) u)) := by
  have : w.ideal a κ = w.handed a κ := by unfold World.ideal World.idealOn; rw [ht]
  rw [this, World.handed, Up.mean_map]
  exact Up.mean_congr _ fun u _ => congrArg F (funext fun x => by cases x <;> simp <;> rfl)
def handRow (r₁ r₂ : Elt → Elt → Elt) (x : Loc) : Vals := rowOf [x 0, x 1, r₁ (x 0) (x 1), x 2, x 3, r₂ (x 2) (x 3), x 4]
def spare (y : OutputShares) : Vals := skip (5912, 2608) (y .keyMask) - testMasks (skip (5912, 2608) (y .keyMask))
theorem hand_gain (r₁ r₂ : Elt → Elt → Elt) (R v : Vals) (x : Loc) :
    handP (v + cat (5912, 2608) R (rowOf [0, 0, r₁ (x 0) (x 1), 0, 0, r₂ (x 2) (x 3)])) + handE x =
      handP v + cat (5912, 2608) 0 (row (Pi.single 7 (x 5))) + cat (5912, 2608) R (handRow r₁ r₂ x) := by
  rw [map_add, add_assoc, add_assoc, handP_at (cat _ _ _), handE_at, skip_cat, cat_cat, ← cat_add, ← cat_add,
    add_zero, zero_add, rowOf, masks_row, free, handRow, rowOf, rowOf, ← row_add, ← row_add]
  exact congrArg (fun y => handP v + cat _ R y) (row_congr fun k hk => by interval_cases k <;> simp)
theorem hand_real (ht : a.transcript.task = .reshare S key ρ) (nd : ¬ w.Doomed a.transcript) (r₁ r₂ : Elt → Elt → Elt) (R : Vals) (F : OutputShares → ℝ≥0∞) :
    avg (w.ideal a κ) F = avg (unif Loc) fun x => avg (w.ideal a κ) fun y => F (a.transcript.task.untagged y +
      coinAim a.transcript.task (row (Pi.single 7 (x 5))) + Pi.single .keyMask (cat (5912, 2608) R (handRow r₁ r₂ x))) := by
  simp only [hand_mean ht, if_neg nd]
  simp only [ht, hand_un, coinAim, ← Pi.single_add, ← hand_gain]
  exact mean_trade _ handP handE (cutA_range (by decide) (by decide)) hand_into hand_onto _ (fun x => cut_tail _ _ (cut_row _))
    fun v => F (Pi.single .keyMask v)
theorem hand_shift (ht : a.transcript.task = .reshare S key ρ) (nd : ¬ w.Doomed a.transcript) {v : Vals} (h : cut (5976, 2736) v = v) (F : OutputShares → ℝ≥0∞) :
    avg (w.ideal a κ) F = avg (w.ideal a κ) fun y => F (y + Pi.single .keyMask v) := by
  obtain ⟨u₀, rfl⟩ := (cutA_range (m := 5976) (by decide) (by decide) v).1 h
  simp only [hand_mean ht, if_neg nd, ← Pi.single_add, ← map_add]
  exact (Up.mean_unif_add u₀ fun u => F (Pi.single .keyMask (cutA 5976 (5976, 2736) u))).symm
theorem untagged_add (y : OutputShares) (v : Vals) : (Task.reshare S key ρ).untagged (y + Pi.single .keyMask v) =
    (Task.reshare S key ρ).untagged y + Pi.single .keyMask (handP v) := by
  funext x; cases x <;> simp [Task.untagged, handP_at, skip_plus, testMasks_add, cat_add]
theorem hand_ideal (ht : a.transcript.task = .reshare S key ρ) (nd : ¬ w.Doomed a.transcript) (e : Elt) (F : OutputShares → ℝ≥0∞) :
    avg (w.ideal a κ) (fun y => F (a.transcript.task.untagged y)) = avg (w.ideal a κ) fun y => F (a.transcript.task.untagged y + coinAim a.transcript.task (row (Pi.single 7 e))) := by
  have p : handP (cat (5912, 2608) 0 (row (Pi.single 7 e))) = cat (5912, 2608) 0 (row (Pi.single 7 e)) := by
    rw [handP_at, skip_cat, cat_cat, masks_row]
    exact congrArg _ (row_congr fun k hk => by interval_cases k <;> simp)
  rw [hand_shift ht nd (cut_tail 0 _ (cut_row (Pi.single 7 e)))]
  simp only [ht, untagged_add, p, coinAim]
theorem spare_gain (y : OutputShares) (R : Vals) : (Task.reshare S key ρ).untagged y + Pi.single .keyMask (cat (5912, 2608) R (spare y)) =
    y + Pi.single .keyMask (cat (5912, 2608) R 0) := by
  funext x
  cases x <;> simp only [Task.untagged, Pi.add_apply, update_self, update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, Pi.single_eq_same,
    Pi.single_eq_of_ne]
  conv_rhs => rw [← cat_skip (5912, 2608) (y .keyMask)]
  rw [← cat_add, ← cat_add, spare, add_sub_cancel, add_zero]
theorem spare_coin (y : OutputShares) : element (spare y) 7 = 0 := by
  rw [spare, element_sub, masks_eq, element_row _ (by decide), if_pos (by decide), sub_self]

theorem total_map (L : Vals →ₗ[Twin] Vals) {s : Finset (Party G)} {f : ℕ} {E E' : Party G → OutputShares} {x x' : Output}
    (h : ∀ j ∈ s \ G.corrupt, E j x = L (E' j x')) : secretOf s f E x = L (secretOf s f E' x') := by
  rw [total_apply, total_apply, through, through, map_sum]
  exact sum_congr rfl fun j hj => by rw [h j (least_subset _ _ hj), map_smul]
theorem total_on (hG : G.Ok) (ne : (G.members ρ).Nonempty) {E : Party G → OutputShares} {x : Output} {c : ℕ → Vals}
    (h : ∀ j ∈ G.members ρ \ G.corrupt, E j x = curve (G.f ρ) c (G.point j)) : secretOf (G.members ρ) (G.f ρ) E x = c 0 := by
  rw [total_apply, ← curve_at_zero (G.f ρ) c, ← through_curve ((point_injOn hG ρ).mono fun _ h => (mem_sdiff.1 (least_subset _ _ h)).1)
    (fun j _ => (point_le hG j).2) (card_least (honest_on hG ne)).ge c 0]
  exact sum_congr rfl fun j hj => congrArg _ (h j (least_subset _ _ hj))
theorem weights_Z (hG : G.Ok) {D : Finset (Party G)} (hD : D ⊆ G.members ρ) (hf : G.f ρ + 1 ≤ #D) : ∑ j ∈ G.members ρ \ G.corrupt, weightIn D j * vanishing ρ j = 1 := by
  rw [sum_subset sdiff_subset fun j hj hc => by rw [Z_corrupt hG (mem_inter.2 ⟨hj, by simpa [hj] using hc⟩), mul_zero],
    ← sum_subset hD fun j _ hj => by rw [weightIn, if_neg hj, zero_mul], ← sum_weight_Z hG hD hf]
  exact sum_congr rfl fun j hj => by rw [weightIn, if_pos hj]
def prodGap (α : ℕ → Elt) (z : Twin) (k l : ℕ) (a b : Elt) : Elt := (α k + up z * a) * (α l + up z * b) - α k * α l
def pairGap (α : ℕ → Elt) (z : Twin) (τ : Vals) : Vals := let e := element τ
  cat (8, 16) (narrow (prodGap α z 0 1 (e 0) (e 1) - up z * e 2)) (narrow (prodGap α z 3 4 (e 3) (e 4) - up z * e 5))
theorem triples_gap {o γ : OutputShares} {α : ℕ → Elt} {z : Twin} {τ : Vals} (h : ∀ k ∈ [0, 1, 3, 4], element (o .tagTest) k = α k) (hγ : γ .tagTest = z • τ) :
    triples (o + γ) = triples o + pairGap α z τ := by
  simp only [triples, pairGap, test_add hγ, ← cat_add, ← narrow_add, h 0 (by simp), h 1 (by simp), h 3 (by simp), h 4 (by simp), prodGap]
  exact congrArg₂ _ (congrArg narrow (by ring)) (congrArg narrow (by ring))
def maskGap (D : Finset (Party G)) (ρ : ℕ) (α : Party G → ℕ → Elt) (k l : ℕ) (a b : Elt) : Elt :=
  ∑ j ∈ G.members ρ \ G.corrupt, up (weightIn D j) * prodGap (α j) (vanishing ρ j) k l a b
theorem sum_pairGap (D : Finset (Party G)) (α : Party G → ℕ → Elt) (τ : Vals) : let e := element τ; let z := ∑ j ∈ G.members ρ \ G.corrupt, weightIn D j * vanishing ρ j
    ∑ j ∈ G.members ρ \ G.corrupt, weightIn D j • pairGap (α j) (vanishing ρ j) τ =
      cat (8, 16) (narrow (maskGap D ρ α 0 1 (e 0) (e 1) - up z * e 2)) (narrow (maskGap D ρ α 3 4 (e 3) (e 4) - up z * e 5)) := by
  have c (x y : Party G → Vals) (s : Finset (Party G)) : ∑ j ∈ s, cat (8, 16) (x j) (y j) = cat (8, 16) (∑ j ∈ s, x j) (∑ j ∈ s, y j) := by
    have := map_sum (catA (8, 16)) (fun j => (x j, y j)) s
    rw [← prod_mk_sum] at this; exact this.symm
  simp only [pairGap, ← cat_smul, ← narrow_up, maskGap, map_sum, map_mul, sum_mul, ← sum_sub_distrib, narrow_sum, mul_sub, mul_assoc, c]
end MoulinHelped.Adaptive.Tags
