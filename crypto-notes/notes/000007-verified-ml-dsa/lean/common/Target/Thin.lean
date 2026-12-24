import Target.ShuffleDef
import Target.Rare
import Target.ThinA
import Orc.PointTools
import Target.Mass
/-! Draws without replacement from an urn with binomial sizes are near independent draws. -/
namespace MlDsa.Target
open Skel Classical
open Problems (unifT)
open FinSum (FinT univ card)
variable {T C : Type} [FinT T] [FinT C] [Nonempty C]

namespace Th
open Skel.Dist
theorem local_all {V : Type} (f : (T → V) → Rat) : Local (univ T) f := fun _ _ h => congrArg f (funext fun x => h x (FinSum.mem_univ x))
theorem push {J : Type} [FinT J] [Nonempty J] (w₀ : C × J) (g : (T → C) → Rat) :
    (unifT (T → C × J)).E (fun F => g fun x => (F x).1) = (unifT (T → C)).E g := by
  rw [Orc.unifT_fun w₀, Orc.unifT_fun w₀.1]
  refine ((marks_map (unifT (C × J)) (·.1) w₀ (univ T) g).symm.trans (marks_congr (fun G => ?_) ..))
  rw [E_map, Cover.unifT_prod]
  exact E_congr _ fun c => (E_const (unifT J) (G c)).trans (by rw [mass_one, Rat.one_mul])
theorem link {J : Type} [FinT J] (d : Dist Bool) (Φ : (C → Nat) → Rat) :
    (marks ((iid d (card J)).map (·.count true)) 0 (univ C)).E Φ =
      (marks d false (FinSum.pairs (univ C) (univ J))).E fun z => Φ fun c => ((univ J).map fun j => z (c, j)).count true := by
  rw [marks_pairs d false _ FinSum.mem_univ]
  have a := marks_map (marks d false (univ J)) (fun y => ((univ J).map y).count true) (fun _ => false) (univ C) Φ
  rw [show ((univ J).map fun _ => false).count true = 0 by simp [List.map_const', List.count_replicate]] at a
  refine (marks_congr (fun G => ?_) ..).trans a
  rw [E_map, E_map]
  exact (Orc.prodF_iid d (fun _ => false) FinSum.nodup_univ fun l => G (l.count true)).symm
theorem ar {u x m y z e : Rat} (h1 : u ≤ x + e) (h2 : y = m * x) (x1 : x ≤ 1) (m1 : m ≤ 1) (h3 : y + (1 - m) ≤ z) : u ≤ z + e := by
  have := Rat.mul_le_mul_of_nonneg_left x1 (show 0 ≤ 1 - m by grind)
  grind
theorem ar2 {k n : Rat} (k0 : 0 ≤ k) (n0 : 0 < n) : 1 * (k * (k - 1) / 2 / n) ≤ k * k / (2 * n) := by
  have i : 0 ≤ n⁻¹ := inv_nonneg' (Rat.le_of_lt n0)
  have e : (2 * n)⁻¹ = n⁻¹ / 2 := Rat.inv_eq_of_mul_eq_one (by
    have := Rat.mul_inv_cancel n (by grind)
    grind)
  have := Rat.mul_nonneg k0 i
  rw [Rat.div_def _ n, Rat.div_def _ (2 * n), e]
  grind
theorem main {J : Type} [FinT J] [Nonempty J] {d : Dist Bool} (hd : d.mass = 1) (c₀ : C) (hT : card T ≤ card C * card J)
    (cl : (C → Nat) → List C) (good : (C → Nat) → Prop)
    (hcl : ∀ size, good size → (∀ c, (cl size).count c = size c) ∧ card T ≤ (cl size).length) {g : (T → C) → Rat} (hg : Test g) :
    (unifT (T → C)).E g ≤ (marks ((iid d (card J)).map (·.count true)) 0 (univ C)).E (fun size =>
      (if good size then (inj c₀ (univ T) (cl size)).E g else 0) + ind (decide (¬ good size))) +
      (card T : Rat) * card T / (2 * (card C * card J : Nat)) := by
  let w₀ : C × J := (c₀, Classical.ofNonempty)
  have hf : Test fun F : T → C × J => g fun x => (F x).1 := fun _ => hg _
  have s := switchC w₀ (FinSum.card_prod C J ▸ hT) (tree_all w₀ (univ T) hf (local_all _))
  rw [push w₀, FinSum.card_prod] at s
  have n0 : (0 : Rat) < (card C * card J : Nat) := Rat.natCast_pos.2 (Nat.mul_pos FinSum.card_pos FinSum.card_pos)
  have s' := Rat.le_trans s (Rat.add_le_add_left.2 (ar2 Rat.natCast_nonneg n0))
  have u : univ (C × J) = FinSum.pairs (univ C) (univ J) := rfl
  refine ar s' (mixed d w₀ FinSum.nodup_univ FinSum.nodup_univ FinSum.mem_univ (local_all _)) (E_test_le_one _ hf)
    (E_le_const _ (by decide) fun _ _ => mass_le_one _) ?_
  rw [link, ← u, ← marks_mass hd false (univ (C × J)), Dist.mass, ← E_sub, ← E_add]
  refine E_mono _ fun z => ?_
  by_cases h : good fun c => ((univ J).map fun j => z (c, j)).count true
  · have p : (((univ (C × J)).filter z).map (·.1)).Perm (cl fun c => ((univ J).map fun j => z (c, j)).count true) :=
      List.perm_iff_count.2 fun c => by rw [(hcl _ h).1, u, count_rows z c FinSum.nodup_univ, if_pos (FinSum.mem_univ c)]
    have len := p.length_eq
    rw [List.length_map] at len
    rw [if_pos h, decide_eq_false (not_not_intro h), ind_false, inj_map (·.1) w₀ _ _ g, inj_perm _ _ p,
      inj_mass w₀ _ _ (len ▸ (hcl _ h).2)]
    exact le_of_eq' (by grind)
  · rw [if_neg h, decide_eq_true h, ind_true]
    have := E_mono (inj w₀ (univ T) ((univ (C × J)).filter z)) fun F => (hf F).2
    unfold Dist.mass
    grind
end Th

theorem thin (c₀ : C) {L a : Nat} (hL : 0 < L) (hT : card T ≤ card C * L) (cl : (C → Nat) → List C) (good : (C → Nat) → Prop)
    (hcl : ∀ size, good size → (∀ c, (cl size).count c = size c) ∧ card T ≤ (cl size).length) {g : (T → C) → Rat} (hg : Test g) :
    (unifT (T → C)).E g ≤ (sizes C L a).E (fun size => if good size then (inj c₀ (univ T) (cl size)).E g else 0) +
      (sizes C L a).Pr (fun size => decide (¬ good size)) + (card T : Rat) * card T / (2 * (card C * L : Nat)) := by
  haveI : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
  have hd : ((Dist.unif (List.range L)).map fun x => decide (x < a)).mass = 1 := by
    rw [Dist.mass, Dist.E_map]
    exact Dist.mass_unif fun e => by have := congrArg List.length e; simp at this; omega
  have m := Th.main (J := Fin L) hd c₀ (by rw [FinSum.card_fin]; exact hT) cl good hcl hg
  rw [FinSum.card_fin, Dist.E_add] at m
  exact m
end MlDsa.Target
