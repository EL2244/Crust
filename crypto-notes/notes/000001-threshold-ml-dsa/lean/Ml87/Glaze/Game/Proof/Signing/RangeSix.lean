import Ml87.Glaze.Game.Proof.Signing.SplitTails
import Ml87.Glaze.Common.Tools.Rounding
-- A copy of `Glaze.Game.Proof.Signing.RangeSix` at the constants of ML-DSA-87.
/-! # The places that may move lie near an edge -/
noncomputable section
namespace Glaze.Game.Signing.Range
open Common hiding Vec
open Common.KeyOnly JointTest Classical
open Finset hiding image
open scoped ENNReal

/-- Two of each 128 cells put the value near an edge. -/
theorem edge_of_cell (v : ZMod (2 ^ 11)) (b : Fq) (h : (v + (b.val / 4092 : ℕ)).val % 128 = 63 ∨ (v + (b.val / 4092 : ℕ)).val % 128 = 64) :
    257794 ≤ |(decompose (4092 * v.val + b)).2| := by
  have hv : v.val < 2048 := ZMod.val_lt v
  have hb : b.val < 8380417 := ZMod.val_lt b
  rw [ZMod.val_add, ZMod.val_natCast] at h
  have a := val_add_int b (4092 * v.val)
  rw [show (4092 * v.val + b : Fq) = b + ((4092 * v.val : ℤ) : Fq) by push_cast; ring]
  have c := decompose_cases (b + ((4092 * v.val : ℤ) : Fq))
  have a' : ((b + ((4092 * v.val : ℤ) : Fq)).val : ℤ) = b.val + 4092 * v.val ∨
      ((b + ((4092 * v.val : ℤ) : Fq)).val : ℤ) = b.val + 4092 * v.val - 8380417 := by omega
  obtain ⟨k, r, r0, r1, e⟩ : ∃ k r : ℤ, 257796 ≤ r ∧ r < 265980 ∧ (b.val : ℤ) + 4092 * v.val = 523776 * k + r :=
    ⟨(v.val + b.val / 4092) / 128, 4092 * ((v.val + b.val / 4092) % 128) + b.val % 4092, by omega, by omega, by omega⟩
  rw [e] at a'
  have l := ZMod.val_lt (b + ((4092 * v.val : ℤ) : Fq))
  clear a h e
  generalize (b + ((4092 * v.val : ℤ) : Fq)) = s at *
  simp only [q] at l
  rw [le_abs]
  omega
theorem far_le (b : Fq) : mean (Common.unif (ZMod (2 ^ 11))) (fun v => ind ¬ 257794 ≤ |(decompose (4092 * v.val + b)).2|) ≤ .ofReal (63 / 64) := by
  have c : #{a : ZMod (2 ^ 11) | ¬ (a.val % 128 = 63 ∨ a.val % 128 = 64)} = 2016 := by decide +kernel
  refine (mean_ind_mono _ fun v _ h => mt (edge_of_cell v b) h).trans ?_
  refine (mean_unif_equiv (Equiv.addRight ((b.val / 4092 : ℕ) : ZMod (2 ^ 11))) fun a => ind ¬ (a.val % 128 = 63 ∨ a.val % 128 = 64)).trans_le ?_
  rw [mean_ind, Proof.unif_event _ {a : ZMod (2 ^ 11) | ¬ (a.val % 128 = 63 ∨ a.val % 128 = 64)} fun a => by simp only [mem_filter, mem_univ, true_and], c,
    ZMod.card, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos (by norm_num), ← ENNReal.ofReal_mul (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)
set_option exponentiation.threshold 2100 in
theorem few_le (b : Common.Vec 8 Fq) : mean (Common.unif (Pad 11))
    (fun x => ind ¬ 6 ≤ #{i | 257794 ≤ |(decompose (4092 * (x i).val + b i)).2|}) ≤ .ofReal 1.8e-8 := by
  have h := Apart.count_tail (fun _ => Common.unif (ZMod (2 ^ 11))) (fun i v => ¬ 257794 ≤ |(decompose (4092 * v.val + b i)).2|) univ
    (fun i => far_le (b i)) (.ofReal 6) 2043
  rw [unif_pi]
  refine (mean_ind_mono _ (E' := fun x => 2043 ≤ #{i | ¬ 257794 ≤ |(decompose (4092 * (x i).val + b i)).2|}) fun x _ hx => ?_).trans ?_
  · have := card_filter_add_card_filter_not (s := univ) fun i => 257794 ≤ |(decompose (4092 * (x i).val + b i)).2|
    rw [card_univ, Fintype.card_fin] at this
    omega
  · rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_pow (by norm_num),
      card_univ, Fintype.card_fin] at h
    refine (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top).1 (h.trans ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)

theorem sorted_ge {α : Type} [Fintype α] {l : List α} {f : α → ℤ} (s : l.Pairwise fun i j => f j ≤ f i) (all : ∀ a, a ∈ l) {θ : ℤ} {n : ℕ}
    (hn : n < l.length) (h : n < #{i | θ ≤ f i}) : θ ≤ f l[n] := by
  by_contra lt
  refine h.not_ge ((card_le_card (t := (l.take n).toFinset) fun i hi => ?_).trans ((List.toFinset_card_le _).trans (List.length_take_le ..)))
  obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.1 (all i)
  have hi := (mem_filter.1 hi).2
  refine List.mem_toFinset.2 (List.mem_take_iff_getElem.2 ⟨m, lt_min (not_le.1 fun c => lt ?_) hm, rfl⟩)
  rcases c.eq_or_lt with rfl | c
  · exact hi
  · exact hi.trans (List.pairwise_iff_getElem.1 s n m hn hm c)
theorem largest_ge (v : Common.Vec 8 ℤ) {θ : ℤ} (h : 6 ≤ #{i | θ ≤ |v i|}) (n : Fin 6) : θ ≤ |v (largest v n)| := by
  haveI : Std.Total fun i j => |v j| ≤ |v i| := ⟨fun _ _ => le_total _ _⟩
  haveI : IsTrans _ fun i j => |v j| ≤ |v i| := ⟨fun _ _ _ a b => b.trans a⟩
  have s : (bySize v).Pairwise fun i j => |v j| ≤ |v i| := by unfold bySize; exact List.pairwise_insertionSort ..
  have a (i) : i ∈ bySize v := by unfold bySize; exact (List.mem_insertionSort _).2 (List.mem_finRange i)
  simp only [largest, Function.Embedding.coeFn_mk]
  generalize_proofs hn
  generalize bySize v = l at *
  exact sorted_ge s a (hn n) (n.2.trans_le h)

/-- Each place that may move lies within 4,094 of an edge. -/
def Edged (R : Rules) (k : Public) (x : Pad 11) : Prop := ∀ n, 257794 ≤ |lowBits (R.point k x) (R.near k x n)|
theorem spec_near (T dev k x) : (Rules.spec T dev).near k x = largest (lowBits ((Rules.spec T dev).point k x)) := by
  simp only [Rules.spec, Rules.point]
theorem spec_signers (T dev) : (Rules.spec T dev).signers = T := by simp only [Rules.spec]
theorem few_any {O : Type} [Fintype O] (b : O → Common.Vec 8 Fq) (o : Pad 11 → O) : mean (Common.unif (Pad 11))
    (fun x => ind ¬ 6 ≤ #{i | 257794 ≤ |(decompose (4092 * (x i).val + b (o x) i)).2|}) ≤ Fintype.card O * .ofReal 1.8e-8 :=
  (mean_ind_mono _ fun x _ hx => ⟨o x, mem_univ _, hx⟩).trans ((mean_ind_exists_le univ _ fun o (x : Pad 11) =>
    ¬ 6 ≤ #{i | 257794 ≤ |(decompose (4092 * (x i).val + b o i)).2|}).trans ((sum_le_card_nsmul _ _ _ fun o _ => few_le (b o)).trans_eq (nsmul_eq_mul ..)))
theorem edged_mostly (T dev : ℕ) (k : Public) : mean (Common.unif (Pad 11)) (fun x => ind ¬ Edged (.spec T dev) k x) ≤ .ofReal 0.0001 := by
  have near := spec_near T dev k
  generalize Rules.spec T dev = R at near
  have few := few_any (fun o i => 2046 * R.signers + k.1.2.app (modq (offsetVec o)) i) (R.offset k)
  rw [Fintype.card_prod, ZMod.card, Fintype.card_fin, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)] at few
  refine (mean_ind_mono _ fun x _ => mt fun h n => ?_).trans (few.trans (ENNReal.ofReal_le_ofReal (by norm_num)))
  rw [near]
  refine largest_ge _ ?_ n
  have e (i) : 4092 * (x i).val + (2046 * R.signers + k.1.2.app (modq (offsetVec (R.offset k x))) i) = R.point k x i := (add_assoc ..).symm
  refine h.trans (card_le_card fun i hi => mem_filter.2 ⟨mem_univ _, ?_⟩)
  rw [lowBits_form, ← e]
  exact (mem_filter.1 hi).2

end Glaze.Game.Signing.Range
