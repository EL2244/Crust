import MoulinHelped.Sealed.OnBytes.Proof.VeilBase
/-! # From pads to strings: sums of streams -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Veil
open Classical Finset Function Common Common.Hop MoulinMajority MoulinMajority.Linking.Guess MoulinHelped.Sessions
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {i j : Party G} {S : Finset (Party G)}

def sgn (i j : Party G) (y : Lane) : Vals := if i < j then nth y else -nth y
theorem nth_zero' : nth (0 : Lane) = 0 := by funext c; unfold nth; split_ifs <;> rfl
theorem sgn_zero : sgn i j 0 = 0 := by unfold sgn; split_ifs <;> simp [nth_zero']
theorem nth_at (y : Lane) (c : Fin (2 ^ 21)) : nth y c = y c := dif_pos c.2
theorem known_padOf {Z : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {T : Tab V} {lane : Party G → Prog Z V Lane} {f : Party G → Lane}
    (h : ∀ j ∈ S.erase i, Known ν T (lane j) (f j)) : Known ν T (padOf i S lane) (∑ j ∈ S.erase i, sgn i j (f j)) := by
  have := (Known.mapM (ν := ν) (T := T) (l := others S i) (f := fun j => (fun y => if i < j then nth y else -nth y) <$> lane j) (g := fun j => sgn i j (f j))
    fun j m => (h j ((mem_sort _).1 m)).map _).map List.sum
  rwa [show ((others S i).map fun j => sgn i j (f j)).sum = ∑ j ∈ S.erase i, sgn i j (f j) by
    rw [others, ← List.sum_toFinset _ (sort_nodup ..), sort_toFinset]] at this
theorem split_pad (κ π : Party G → Lane) : ∑ j ∈ S.erase i, sgn i j (if j ∈ G.corrupt then κ j else π j) =
    ∑ j ∈ S.erase i, sgn i j (if j ∈ G.corrupt then κ j else 0) + ∑ j ∈ rest S i, sgn i j (π j) := by
  have e : rest S i = (S.erase i).filter (· ∉ G.corrupt) := by ext j; simp [rest]; tauto
  rw [e, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases c : j ∈ G.corrupt <;> simp [c, sgn_zero]
theorem pair_swap' (a b : Party G) : pairOf a b = pairOf b a := by rw [pairOf, pairOf, min_comm, max_comm]
theorem pair_inj (i : Party G) : Injective (pairOf i) := fun a b e => by
  have h₁ := congrArg Prod.fst e; have h₂ := congrArg Prod.snd e
  simp only [pairOf, min_def, max_def] at h₁ h₂
  split_ifs at h₁ h₂ <;> simp_all
theorem pair_eq {a b : Party G} (e : pairOf a b = pairOf i j) : a = i ∧ b = j ∨ a = j ∧ b = i := by
  have h₁ := congrArg Prod.fst e; have h₂ := congrArg Prod.snd e
  simp only [pairOf, min_def, max_def] at h₁ h₂
  split_ifs at h₁ h₂ <;> simp_all
/-- The pads of a set sum to zero. -/
theorem sum_pads (H : Finset (Party G)) (π : Party G × Party G → Lane) : ∑ i ∈ H, ∑ j ∈ H.erase i, sgn i j (π (pairOf i j)) = 0 := by
  have (i : Party G) : ∑ j ∈ H.erase i, sgn i j (π (pairOf i j)) =
      ∑ j ∈ H, ((if i < j then nth (π (pairOf i j)) else 0) - if j < i then nth (π (pairOf j i)) else 0) := by
    rw [← sum_erase (a := i) H (f := fun j => (if i < j then nth (π (pairOf i j)) else 0) - if j < i then nth (π (pairOf j i)) else 0) (by simp)]
    refine sum_congr rfl fun j hj => ?_
    rcases lt_or_gt_of_ne (ne_of_mem_erase hj) with h | h
    · rw [sgn, if_neg h.not_gt, if_neg h.not_gt, if_pos h, zero_sub, pair_swap']
    · rw [sgn, if_pos h, if_pos h, if_neg h.not_gt, sub_zero]
  simp only [this, sum_sub_distrib]
  rw [sum_comm, sub_self]
/-- The first 2^21 values. -/
def tr (x : Vals) : Lane := fun c => x c
theorem avg_equiv {α : Type} [Fintype α] [Nonempty α] (e : α ≃ α) (g : α → ℝ≥0∞) : avg (unif α) (fun a => g (e a)) = avg (unif α) g :=
  Common.mean_unif_equiv e g
theorem avg_prod {α β : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (g : α × β → ℝ≥0∞) :
    avg (unif (α × β)) g = avg (unif α) fun a => avg (unif β) fun b => g (a, b) := Common.mean_unif_prod g
instance : Fintype (Party G → Lane) := Pi.instFintype
/-- One new stream makes the padded message uniform. -/
theorem avg_padded {U : Finset (Party G)} {z : Party G} (hz : z ∈ U) (b : Vals) (Ψ : Lane → ℝ≥0∞) :
    avg (unif (Party G → Lane)) (fun r => Ψ (tr (b + ∑ j ∈ U, sgn i j (r j)))) = avg (unif Lane) Ψ := by
  rw [avg_unif_set (X := Party G → Lane) (Y := Lane) (· z) (fun r y => update r z y) (fun _ _ => update_self ..) (fun _ _ => by simp)]
  refine (congrArg _ (funext fun r => ?_)).trans (avg_const _ _)
  let a := tr (b + ∑ j ∈ U.erase z, sgn i j (r j))
  have e (y : Lane) : tr (b + ∑ j ∈ U, sgn i j (update r z y j)) = a + if i < z then y else -y := by
    rw [← add_sum_erase _ _ hz, update_self, sum_congr rfl fun j m => by rw [update_of_ne (ne_of_mem_erase m)]]
    funext c
    simp only [tr, a, sgn, Pi.add_apply]
    split_ifs
    · rw [nth_at]; abel
    · rw [Pi.neg_apply, nth_at, Pi.neg_apply]; abel
  simp only [e]
  split_ifs
  · exact avg_equiv (Equiv.addLeft a) Ψ
  · exact avg_equiv ((Equiv.neg _).trans (Equiv.addLeft a)) Ψ
/-- The values at the places p, modulo q, change sides. -/
def trade (p : ℕ → Prop) (x : Lane × Lane) : Lane × Lane :=
  (fun c => ((x.1 c).1, if p c then (x.2 c).2 else (x.1 c).2), fun c => ((x.2 c).1, if p c then (x.1 c).2 else (x.2 c).2))
theorem avg_swapped (p : ℕ → Prop) (Φ : Lane × Lane → ℝ≥0∞) :
    avg (unif Lane) (fun t => avg (unif Lane) fun e => Φ (trade p (t, e))) = avg (unif Lane) fun u => avg (unif Lane) fun h => Φ (u, h) := by
  rw [← avg_prod fun x => Φ (trade p x), ← avg_prod]
  refine avg_equiv (Involutive.toPerm (trade p) fun x => ?_) Φ
  refine Prod.ext ?_ ?_ <;> funext c <;> by_cases h : p c <;> simp [trade, h]
theorem leaves_congr {n : ℕ × ℕ} {own : Bool} {x x' : Vals} (h₁ : n.1 ≤ 2 ^ 21) (h₂ : n.2 ≤ 2 ^ 21)
    (h : ∀ c < 2 ^ 21, (x c).1 = (x' c).1 ∧ (¬ (own ∧ Owns S n i c) → (x c).2 = (x' c).2)) : leaves S n own i x = leaves S n own i x' := by
  funext c
  simp only [leaves, cut]
  refine Prod.ext ?_ ?_ <;> dsimp only <;> split_ifs with a b
  exacts [(h c (by omega)).1, rfl, rfl, (h c (by omega)).2 b, rfl]
end MoulinHelped.Sealed.OnBytes.Veil
