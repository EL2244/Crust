import Refine.MoulinMajorityFull.Proof.Game.Run.CopyDeal
namespace MoulinMajority
open Finset Moulin.Proof Shared.Games
open Moulin.Engine (nth)
variable {G : Setup} {ι : Type}

theorem foldl_add_eq' {α M : Type} [AddMonoid M] (f : α → M) (l : List α) (a : M) :
    l.foldl (fun s y => s + f y) a = a + (l.map f).sum := by
  induction l generalizing a with
  | nil => simp
  | cons y l ih => simp [ih, add_assoc]
theorem lin_vals (n : ℕ × ℕ) (l : List (Twin × Vals)) : (lin n l).vals = cut n (l.map fun y => y.1 • y.2).sum := by
  have h (k : ℕ) : (l.map fun y => y.1 • y.2).sum k =
      ((l.map fun y => y.1.1 * (y.2 k).1).sum, (l.map fun y => y.1.2 * (y.2 k).2).sum) := by
    induction l with
    | nil => rfl
    | cons y l ih => simp only [List.map_cons, List.sum_cons, Pi.add_apply, ih]; rfl
  rw [← Tw.vals_of]; unfold lin; simp only [foldl_add_eq', zero_add, h]
theorem sum_sort {n : ℕ} {M : Type} [AddCommMonoid M] (s : Finset (Fin n)) (f : Fin n → M) :
    ((s.sort (· ≤ ·)).map f).sum = ∑ j ∈ s, f j := by
  rw [← List.sum_toFinset f (Finset.sort_nodup _ _), Finset.sort_toFinset]

theorem weightD_eq [DecidableEq ι] (x : ι → ℕ) (s : Finset ι) (a : ι) (e : ℕ) : weightD x s a e = weight x s a e := by
  unfold weightD weight
  refine Finset.prod_congr (by ext; simp) fun b _ => congrArg _ ?_
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_inv, Prod.fst_sub, Prod.fst_natCast, Prod.fst_natCast]; rfl
  · rw [Prod.snd_inv, Prod.snd_sub, Prod.snd_natCast, Prod.snd_natCast]; rfl
theorem weightInC_eq (s : Finset (Party G)) (i : Party G) : weightInC s i = weightIn s i := by
  unfold weightInC weightIn; rw [weightD_eq]

variable (t : Task G)

variable (i : Party G) (o : PartyState G)

theorem padTerms_sum (s : Finset (Party G)) (keys : Party G → PairStreams × PairStreams) (u : Use) :
    ((padTerms i s keys u).map fun y => y.1 • y.2).sum = padOver i s keys u := by
  unfold padTerms padOver
  split_ifs
  · simp only [List.map_map, Function.comp_def, sum_sort]
    exact sum_congr rfl fun j _ => by split_ifs <;> simp
  · rfl
theorem paddedC_vals (flight n : ℕ) (x : ℕ → Moulin.Fp) : (paddedC t i o flight n x).vals = o.padded t i flight n x := by
  simp only [paddedC, lin_vals, List.map_cons, List.sum_cons, padTerms_sum, weightInC_eq, PartyState.padded]
end MoulinMajority
