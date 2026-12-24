import MoulinHelped.Adaptive.Proof.Sane
import MoulinHelped.Adaptive.Static.Proof.Findings.Deal
/-! # Two families of states with one view have points that differ by a polynomial -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Wrap
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open MoulinMajority.Check (ceilDiv)
variable [Bad] {G : Setup} {t : Task G} {o o' : Party G → PartyState G}

/-- The parties that count as honest hold equal streams with each other. -/
def Paired (t : Task G) (o : Party G → PartyState G) : Prop :=
  ∀ i ∈ t.parties \ G.corrupt, ∀ j ∈ t.parties \ G.corrupt, i ≠ j → (o j).streams i = ((o i).streams j).swap
/-- They got the same private parts and share the same streams with corrupt parties. -/
def Alike (t : Task G) (o o' : Party G → PartyState G) : Prop :=
  ∀ i ∈ t.parties \ G.corrupt, (o' i).received = (o i).received ∧ ∀ j ∈ G.corrupt, (o' i).streams j = (o i).streams j
omit [Bad] in
theorem curve_lin {V W : Type} [AddCommGroup V] [Module Twin V] [AddCommGroup W] [Module Twin W] (L : V →ₗ[Twin] W) (f : ℕ) (c : ℕ → V) (e : ℕ) :
    L (curve f c e) = curve f (fun k => L (c k)) e := by simp [curve, map_sum, map_smul]
omit [Bad] in
theorem curve_plus {V : Type} [AddCommGroup V] [Module Twin V] (f : ℕ) (c c' : ℕ → V) (e : ℕ) :
    curve f (c + c') e = curve f c e + curve f c' e := by simp [curve, sum_add_distrib]
omit [Bad] in
theorem curve_minus {V : Type} [AddCommGroup V] [Module Twin V] (f : ℕ) (c c' : ℕ → V) (e : ℕ) :
    curve f (c - c') e = curve f c e - curve f c' e := by simp [curve, smul_sub, sum_sub_distrib]

theorem points_differ (hG : G.Ok) (ht : t.Ok) (hn : t.receivers = ∅) (k : Paired t o) (k' : Paired t o') (same : Alike t o o') (b : Bool)
    (told : ∀ j ∈ t.parties \ G.corrupt, t.plan.entry t j (o' j) b = t.plan.entry t j (o j) b) :
    ∃ c : ℕ → Vals, ∀ i ∈ t.dealtTo b, i ∉ G.corrupt → t.plan.points t i (o i) b = t.plan.points t i (o' i) b + curve t.f c (G.point i) := by
  have hdeg := degree_of ht b (.inr hn)
  have hw : 0 < t.width := by have := (width_eq hG ht).2.1; omega
  have cc (o : Party G → PartyState G) (j : Party G) : ∃ c : ℕ → Vals, ∀ e, (o j).curve t j b e = curve t.f c e :=
    Find.through_is_curve _ _ (((List.toFinset_card_le _).trans (List.length_take_le _ _)).trans_eq (by rw [hdeg]))
  choose c hc using cc
  refine ⟨fun n => Find.outputsL t b t.dealers fun j => if j ∈ G.corrupt then 0 else c o j n - c o' j n, fun i hi hiC => ?_⟩
  have hio : i ∈ t.parties \ G.corrupt := mem_sdiff.2 ⟨seats_subset_old hn b (List.mem_toFinset.2 hi), hiC⟩
  rw [← curve_lin, Plan.points, Plan.points, if_pos hi, if_pos hi]
  refine Eq.trans ?_ ((Find.outputsL t b t.dealers).map_add _ _)
  refine Find.outputs_congr t b t.dealers hw fun j hj n => ?_
  have e : curve t.f (fun n j => if j ∈ G.corrupt then 0 else c o j n - c o' j n) (G.point i) j =
      if j ∈ G.corrupt then 0 else (o j).curve t j b (G.point i) - (o' j).curve t j b (G.point i) := by
    rw [hc, hc, ← curve_minus]
    split_ifs with h <;> simp [curve, Finset.sum_apply, h]
  rw [Pi.add_apply, e]
  by_cases hC : j ∈ G.corrupt
  · have ne : j ≠ i := fun e => hiC (e ▸ hC)
    simp only [if_pos hC, if_neg ne, add_zero, (same i hio).1, (same i hio).2 j hC, implies_true, and_self]
  have hjo : j ∈ t.parties \ G.corrupt := mem_sdiff.2 ⟨dealers_subset t (List.mem_toFinset.2 hj), hC⟩
  rw [if_neg hC]
  by_cases hij : j = i
  · subst hij; simp
  rw [if_neg hij, if_neg hij, k j hjo i hio hij, k' j hjo i hio hij, Prod.snd_swap, Prod.snd_swap, (same i hio).1]
  by_cases hu : t.Unseeded b j i
  · have h := congrFun (congrFun (told j hjo) i) n
    simp only [Plan.entry, if_pos hu, cut, Pi.add_apply] at h
    rw [if_pos hu, if_pos hu]
    constructor <;> intro hk
    · have h1 := congrArg Prod.fst h
      simp only [if_pos hk, Prod.fst_add] at h1
      simp only [Pi.add_apply, Pi.sub_apply, Prod.fst_add, Prod.fst_sub]
      linear_combination h1
    · have h1 := congrArg Prod.snd h
      simp only [if_pos hk, Prod.snd_add] at h1
      simp only [Pi.add_apply, Pi.sub_apply, Prod.snd_add, Prod.snd_sub]
      linear_combination h1
  · have hs : i ∈ t.seeded b j := ((seats_cases hj b hi).resolve_left (Ne.symm hij)).resolve_right hu
    have nodes : Find.Nodes (t.seeded b j).toFinset := ⟨(point_injOn hG t.committee).mono (coe_subset.2
      ((seeded_subset hG ht b hj).trans ((seats_subset_old hn b).trans (old_subset ht)))), fun i _ => point_le hG i⟩
    have node (o : PartyState G) : o.curve t j b (G.point i) = nth ((o.streams i).1 (.point b)) :=
      Find.through_node nodes (fun x => nth ((o.streams x).1 (.point b))) (List.mem_toFinset.2 hs)
    rw [if_neg hu, if_neg hu, node, node]
    simp

def packedL (t : Task G) : (Party G → Vals) →ₗ[Twin] Vals where
  toFun := Packed.outputs t
  map_add' x y := by funext n; simp only [Packed.outputs, Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' a x := by funext n; simp only [Packed.outputs, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum, mul_left_comm]
omit [Bad] in
theorem div_lt_ceil {w c n : ℕ} (hw : 0 < w) (hn : n < c) : n / w < ceilDiv c w := by
  unfold ceilDiv
  have h1 : n / w * w ≤ n := Nat.div_mul_le_self n w
  have h2 : (n / w + 1) * w ≤ c + w - 1 := by rw [add_mul, one_mul]; omega
  exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) ((Nat.le_div_iff_mul_le hw).2 h2)
omit [Bad] in
theorem packed_congr {N : ℕ × ℕ} (hw : 0 < Packed.width t) {x x' : Party G → Vals}
    (h : ∀ j ∈ t.parties, ∀ k, (k < ceilDiv N.1 (Packed.width t) → (x j k).1 = (x' j k).1) ∧ (k < ceilDiv N.2 (Packed.width t) → (x j k).2 = (x' j k).2)) :
    cut N (Packed.outputs t x) = cut N (Packed.outputs t x') := by
  funext n
  refine Prod.ext ?_ ?_
  · by_cases hn : n < N.1
    · simp only [cut, hn, if_true, Packed.outputs, Prod.fst_sum, Prod.fst_mul]
      exact sum_congr rfl fun j hj => by rw [(h j hj _).1 (div_lt_ceil hw hn)]
    · simp [cut, hn]
  · by_cases hn : n < N.2
    · simp only [cut, hn, if_true, Packed.outputs, Prod.snd_sum, Prod.snd_mul]
      exact sum_congr rfl fun j hj => by rw [(h j hj _).2 (div_lt_ceil hw hn)]
    · simp [cut, hn]

theorem pointsK_differ (ht : Packed.Ok t) (k : Paired t o) (k' : Paired t o') (same : Alike t o o') (b : Bool)
    (told : ∀ j ∈ t.parties \ G.corrupt, Packed.entry t j (o' j) b = Packed.entry t j (o j) b) :
    ∃ c : ℕ → Vals, ∀ i ∈ Packed.dealtTo t b, i ∉ G.corrupt →
      Packed.points t i (o i) b = Packed.points t i (o' i) b + curve (Packed.degree t b) c (G.point i) := by
  have hw : 0 < Packed.width t := by have := Packed.seat_counts ht; simp only [Packed.deg] at this; unfold Packed.width; omega
  have cc (o : Party G → PartyState G) (j : Party G) (g : ℕ) : ∃ c : ℕ → Twin, ∀ e, Packed.poly t j (o j) b e g = curve (Packed.degree t b) c e :=
    Find.through_is_curve _ _ (Packed.fixers ht b j g).2.le
  choose c hc using cc
  let L := cutL (Packed.place t b 11, (Packed.count t b).2) ∘ₗ cutL (Packed.count t b) ∘ₗ packedL t
  refine ⟨fun n => L fun j g => if j ∈ G.corrupt then 0 else c o j g n - c o' j g n, fun i hi hiC => ?_⟩
  have hio : i ∈ t.parties \ G.corrupt := mem_sdiff.2 ⟨Packed.seats_sub b (List.mem_toFinset.2 hi), hiC⟩
  rw [← curve_lin, Packed.points, Packed.points, if_pos hi, if_pos hi, (same i hio).1]
  refine Eq.trans ?_ ((cutL _).map_add _ _)
  refine congrArg _ ?_
  rw [add_assoc]
  refine congrArg _ (Eq.trans ?_ ((cutL _).map_add _ _))
  refine Eq.trans ?_ (congrArg _ ((packedL t).map_add _ _))
  refine packed_congr hw fun j hj n => ?_
  have e : curve (Packed.degree t b) (fun m j g => if j ∈ G.corrupt then 0 else c o j g m - c o' j g m) (G.point i) j n =
      if j ∈ G.corrupt then 0 else Packed.poly t j (o j) b (G.point i) n - Packed.poly t j (o' j) b (G.point i) n := by
    rw [hc, hc, ← curve_minus]
    split_ifs with h <;> simp [curve, Finset.sum_apply, h]
  rw [Pi.add_apply, Pi.add_apply, e]
  by_cases hC : j ∈ G.corrupt
  · have ne : j ≠ i := fun e => hiC (e ▸ hC)
    simp only [if_pos hC, if_neg ne, add_zero, (same i hio).2 j hC, implies_true, and_self]
  have hjo : j ∈ t.parties \ G.corrupt := mem_sdiff.2 ⟨hj, hC⟩
  rw [if_neg hC]
  by_cases hij : j = i
  · subst hij; simp
  rw [if_neg hij, if_neg hij, k j hjo i hio hij, k' j hjo i hio hij, Prod.snd_swap, Prod.snd_swap]
  by_cases hu : i ∈ Packed.toldParties t b j n
  · have h := congrFun (congrFun (told j hjo) i) n
    simp only [Packed.entry, if_pos hu, cut] at h
    constructor <;> intro hk
    · have h1 := congrArg Prod.fst h
      simp only [if_pos hk, Prod.fst_sub] at h1
      simp only [Prod.fst_add, Prod.fst_sub]
      linear_combination h1
    · have h1 := congrArg Prod.snd h
      simp only [if_pos hk, Prod.snd_sub] at h1
      simp only [Prod.snd_add, Prod.snd_sub]
      linear_combination h1
  · have nodes : Find.Nodes ((Packed.dealtTo t b).toFinset.erase j \ (Packed.toldParties t b j n).toFinset) :=
      ⟨(Packed.point_injOn_old ht).mono (coe_subset.2 (sdiff_subset.trans ((erase_subset _ _).trans (Packed.seats_sub b)))),
        fun i _ => point_le ht.setup i⟩
    have node (o : PartyState G) : Packed.poly t j o b (G.point i) n = nth ((o.streams i).1 (.point b)) n :=
      Find.through_node nodes (fun x => nth ((o.streams x).1 (.point b)) n)
        (mem_sdiff.2 ⟨mem_erase.2 ⟨Ne.symm hij, List.mem_toFinset.2 hi⟩, fun h => hu (List.mem_toFinset.1 h)⟩)
    rw [node, node]
    simp
end MoulinHelped.Adaptive.Wrap
