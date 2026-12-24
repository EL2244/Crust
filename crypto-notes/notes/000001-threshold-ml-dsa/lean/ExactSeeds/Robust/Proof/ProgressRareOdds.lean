import ExactSeeds.Robust.Proof.ProgressRareGood
import ExactSeeds.Robust.Proof.BoxForms
/-! Progress: the chance that one call of the oracle or one offer spoils a calm table. -/
noncomputable section
namespace ExactSeeds.Robust.Proof.Progress.Rare
open Classical Finset Function Common Engine Setup
open RobustTools (Checks)
open SeedEngine (Meets)
open Shares (Rg)
open scoped ENNReal
variable {X : Setup} {known : X.G.Streams} {D : List (X.G.Dg × Plan X)} {T : X.Tb} {Q : ℕ}

theorem meets_le (c : Rg) : mean (unif (X.G.K c)) (fun z => ind (Meets (X.G.node c) z)) ≤ 15 / (Fintype.card (X.G.K c) : ℝ≥0∞) := by
  refine le_trans (mean_ind_mono _ (E' := fun z => z ∈ (((range 15).image (X.G.node c) : Finset _) : Set (X.G.K c)))
    fun z _ ⟨i, hi, n⟩ => ?_) (mean_unif_set _ 15 ?_)
  · rw [isUnit_iff_ne_zero, not_not, sub_eq_zero] at n
    exact mem_coe.2 (mem_image.2 ⟨i, mem_range.2 hi, n.symm⟩)
  · rw [Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast card_image_le.trans (card_range 15).le
/-- Uniform coins meet a node with chance at most 15 over the size of each field. -/
theorem coins_le {W : Rg → Type} [∀ c, Fintype (W c)] [∀ c, Nonempty (W c)] [Fintype ((c : Rg) → W c × X.G.K c)] :
    mean (unif ((c : Rg) → W c × X.G.K c)) (fun y => ind (∃ c, Meets (X.G.node c) (y c).2)) ≤ ∑ c, 15 / (Fintype.card (X.G.K c) : ℝ≥0∞) := by
  refine le_trans (mean_ind_mono _ (E' := fun y => ∃ c ∈ univ, Meets (X.G.node c) (y c).2) fun y _ ⟨c, k⟩ => ⟨c, mem_univ _, k⟩)
    ((mean_ind_exists_le ..).trans (sum_le_sum fun c _ => le_trans (le_of_eq ?_) (meets_le c)))
  rw [← mean_unif_congr (Equiv.piSplitAt c fun c => W c × X.G.K c).symm, mean_unif_prod]
  simp [Equiv.piSplitAt, mean_unif_prod]
theorem mean_snd {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] [Fintype (A × B)] (F : B → ℝ≥0∞) :
    mean (unif (A × B)) (fun y => F y.2) = mean (unif B) F := by
  convert (mean_unif_prod fun y : A × B => F y.2).trans (mean_const _ (mean (unif B) F))
theorem mean_fst {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] [Fintype (A × B)] (F : A → ℝ≥0∞) :
    mean (unif (A × B)) (fun y => F y.1) = mean (unif A) F := by
  convert (mean_unif_prod fun y : A × B => F y.1).trans (congrArg (mean (unif A)) (funext fun a => mean_const (unif B) (F a)))
theorem node_le (z : X.G.Hash) : mean (X.G.uniform z) (fun y => ind (Node z y)) ≤ ∑ c, 15 / (Fintype.card (X.G.K c) : ℝ≥0∞) := by
  cases z
  case chain => exact (mean_snd fun y : X.G.Coins => ind (∃ c, Meets (X.G.node c) (y c).2)).le.trans coins_le
  case fold => exact (mean_snd fun y : X.G.accounts.Coins => ind (∃ c, Meets (X.G.node c) (y c).2)).le.trans coins_le
  all_goals exact mean_le _ fun _ _ => (ind_neg id).le.trans zero_le
theorem digest_mean (z : X.G.Hash) (F : X.G.Dg → ℝ≥0∞) : mean (X.G.uniform z) (fun y => F (digestOf z y)) = mean (unif X.G.Dg) F := by
  cases z
  case audit => exact mean_fst F
  case chain => exact mean_fst F
  case fold => exact mean_fst F
  all_goals rfl
theorem freed_le (C : Checks) {Dg : Type} [Fintype Dg] [Nonempty Dg] [Fintype (Dg × C.Coins)] [Nonempty (Dg × C.Coins)] {S : C.Statement}
    {t : C.Talk} {h : C.Hand} (ok : C.Ok) (v : Checks.Valid S) (k : Checks.Caught S t h) (e : C.Part) :
    mean (unif (Dg × C.Coins)) (fun y => ind (¬ Checks.Caught S (t ++ [(e, y.2)]) h)) ≤ C.perCall :=
  (mean_snd fun a : C.Coins => ind (¬ Checks.Caught S (t ++ [(e, a)]) h)).le.trans ((RobustTools.Proof.accountRounds C S t h ok v k).2 e)
theorem frees_le (h : Good known D T) (z : X.G.Hash) :
    mean (X.G.uniform z) (fun y => ind (Frees known D T z y)) ≤ ∑ c, 14 / (Fintype.card (X.G.K c) : ℝ≥0∞) := by
  cases z
  case fold r g e =>
    by_cases k : ∃ j S st s t, Open D T j S st s t g ∧ r = t.length + 1
    · obtain ⟨j, S, st, s, t, o, l⟩ := k
      obtain ⟨-, -, -, -, -, -, -, -, v, -⟩ := id o
      refine le_trans (mean_ind_mono _ (E' := fun y => ¬ Checks.Caught S (t ++ [(e, y.2)]) (hand known s j st S)) ?_)
        ((freed_le X.G.accounts.toChecks (Acc.fine X).1 v (h.caught _ _ _ _ _ _ o) e).trans ?_)
      · rintro y - ⟨j', S', st', s', t', o', l', n⟩
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h.unique o o' (by omega)
        exact n
      · exact sum_le_sum fun c _ => le_of_eq (congrArg (fun n : ℕ => 14 / (n : ℝ≥0∞)) (Box.residues_field (X.G.K c)))
    · exact mean_le _ fun _ _ => (ind_neg fun ⟨j, S, st, s, t, o, l, _⟩ => k ⟨j, S, st, s, t, o, l⟩).le.trans zero_le
  all_goals exact mean_le _ fun _ _ => (ind_neg id).le.trans zero_le
/-- A set with one value at most for each member of another set is no larger. -/
theorem encard_pick {A B : Type} (S : Set A) (f : A → Option B) : {d | ∃ z ∈ S, f z = some d}.encard ≤ S.encard := by
  rw [← (Option.some_injective B).encard_image]
  refine (Set.encard_le_encard ?_).trans (Set.encard_image_le f S)
  rintro _ ⟨d, ⟨z, hz, e⟩, rfl⟩
  exact ⟨z, hz, e⟩
theorem taken_le (s : Tab.size T + 1 ≤ Q) (z : X.G.Hash) : (taken T z).encard ≤ (2 * Q : ℕ) := by
  have e : taken T z ⊆ {d | ∃ z' ∈ Tab.dom T, (T z').map (digestOf z') = some d} ∪ {d | ∃ z' ∈ insert z (Tab.dom T), names z' = some d} := by
    rintro d (⟨z', y', a, rfl⟩ | ⟨z', a, b⟩)
    · exact .inl ⟨z', by simp [Tab.dom, a], by simp [a]⟩
    · exact .inr ⟨z', a.symm, b⟩
  refine (Set.encard_le_encard e).trans ((Set.encard_union_le ..).trans ?_)
  rw [two_mul, Nat.cast_add]
  exact add_le_add ((encard_pick ..).trans (le_self_add.trans s)) ((encard_pick ..).trans ((Set.encard_insert_le ..).trans s))
theorem used_le (s : Tab.size T ≤ Q) (l : D.length ≤ Q) : (used D T).encard ≤ (2 * Q : ℕ) := by
  let f : X.G.Hash → Option X.G.Dg := fun | .name x => x.attempts.head?.map (·.1) | _ => none
  have e : used D T ⊆ ((D.map (·.1)).toFinset : Set X.G.Dg) ∪ {d | ∃ z' ∈ Tab.dom T, f z' = some d} := by
    rintro d (a | ⟨x, a, b⟩)
    · exact .inl (mem_coe.2 (List.mem_toFinset.2 a))
    · exact .inr ⟨.name x, a, b⟩
  refine (Set.encard_le_encard e).trans ((Set.encard_union_le ..).trans ?_)
  rw [two_mul, Nat.cast_add]
  refine add_le_add ?_ ((encard_pick ..).trans s)
  rw [Set.encard_coe_eq_coe_finsetCard]
  exact_mod_cast (List.toFinset_card_le _).trans (by simpa using l)

variable (X) in
/-- The cost of one call of the oracle, and of one offer, among at most `Q` of each. -/
def perCall (Q : ℕ) : ℝ≥0∞ := ∑ c, 29 / (Fintype.card (X.G.K c) : ℝ≥0∞) + (2 * Q : ℕ) / Fintype.card X.G.Dg
variable (X) in
def perOffer (Q : ℕ) : ℝ≥0∞ := (2 * Q : ℕ) / Fintype.card X.G.Dg
theorem call_le (h : Good known D T) (s : Tab.size T + 1 ≤ Q) (z : X.G.Hash) :
    mean (ro X.G.uniform z T) (fun r => ind (¬ Good known D r.2)) ≤ perCall X Q := by
  rcases e : T z with _ | y
  swap
  · rw [ro_some _ e, mean_pure, ind_neg (not_not.2 h)]
    exact zero_le
  rw [ro_none _ e, mean_map]
  refine le_trans (mean_mono _ (g' := fun y => ind (Node z y) + ind (Frees known D T z y) + ind (digestOf z y ∈ taken T z)) fun y _ => ?_) ?_
  · refine le_trans (ind_mono fun n => ?_) ((ind_or_le _ _).trans (add_le_add (ind_or_le _ _) le_rfl))
    by_contra k
    simp only [not_or] at k
    exact n (h.put k.2 k.1.1 k.1.2)
  · rw [mean_add, mean_add, digest_mean z fun d => ind (d ∈ taken T z)]
    refine add_le_add ((add_le_add (node_le z) (frees_le h z)).trans (le_of_eq ?_)) (mean_unif_set _ _ (taken_le s z))
    rw [← sum_add_distrib]
    exact sum_congr rfl fun c _ => by rw [← ENNReal.add_div]; norm_num
theorem offer_le (h : Good known D T) (s : Tab.size T ≤ Q) (l : D.length ≤ Q) (p : Plan X) :
    mean (unif X.G.Dg) (fun g => ind (¬ Good known ((g, p) :: D) T)) ≤ perOffer X Q :=
  (mean_ind_mono _ fun _ _ n => by_contra fun k => n (h.offer k)).trans (mean_unif_set _ _ (used_le s l))
/-- A program with `n` calls. -/
theorem calls_le {α : Type} {p : Prog X.G.Hash Hash.Ans α} {n : ℕ} (c : p.Calls (fun _ => true) n) (h : Good known D T)
    (s : Tab.size T + n ≤ Q) : mean (lawWith (ro X.G.uniform) p T) (fun r => ind (¬ Good known D r.2)) ≤ n * perCall X Q := by
  have := mean_lawWith_le_calls (h := ro X.G.uniform) (Ψ := fun T => ind (¬ Good known D T)) (δ := perCall X Q) (o := fun _ => true)
    (Inv := fun m (T : X.Tb) => Tab.size T + m ≤ Q) (c := fun _ => true) (fun x T m l i r hr => ?_) (fun x T m l i => ?_) c.law c.law s
  · rwa [ind_neg (not_not.2 h), zero_add] at this
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ m from l)
    refine le_trans ?_ i
    simp only [Bool.toNat_true, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    rw [add_comm (m : ℕ∞), ← add_assoc]
    exact add_le_add (ro_size _ hr) le_rfl
  · simp only [Bool.toNat_true, Nat.cast_one, one_mul]
    by_cases g : Good known D T
    · refine (call_le g (le_trans (add_le_add le_rfl ?_) i) x).trans le_add_self
      exact_mod_cast l
    · rw [ind_pos g]
      exact mean_le _ fun _ _ => le_trans (ind_le_one _) le_self_add
end ExactSeeds.Robust.Proof.Progress.Rare
