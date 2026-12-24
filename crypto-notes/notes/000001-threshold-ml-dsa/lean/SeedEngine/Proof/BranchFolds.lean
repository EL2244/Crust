import SeedEngine.Proof.BranchRun
import SeedEngine.Proof.Rows
import SeedEngine.Proof.CheckLevel
import SeedEngine.Proof.LinkTree
import SeedEngine.Proof.ChainFolds
import SeedEngine.Proof.ChainTree
import SeedEngine.Proof.CheckTools

/-! # The coins of a whole batch: one round of the check in all rings, and one step of a tree

The state of a view is the error after the levels so far, with a mark that a row or a kept value was false. A round frees such a
state in a ring with chance at most `14 / k`, or `2 / k` with no fold, and the chances add over the rings. -/
noncomputable section
namespace SeedEngine.Proof
open Finset Function Classical Common
open scoped ENNReal

namespace Branch

theorem rarely_mono {E C : Type} [Fintype C] [Nonempty C] {Wins : List (E × C) → Prop} {ε ε' : ℝ≥0∞} (h : Rarely Wins ε)
    (le : ε ≤ ε') : Rarely Wins ε' := ⟨h.1, fun t e k => (h.2 t e k).trans le⟩

/-! ## Levels -/
section Values
variable {σ Λ : Type} [CommRing Λ] [Fintype σ] (ν : ℕ → Λ) (s₀ : σ)

/-- The mark `bad` holds or a kept value of the first `j` levels is false, and the error after these levels is zero. -/
def Slips : (bs : List ℕ) → Triple σ Λ → (ℕ → (ℕ → Λ) × Λ) → ℕ → Prop → Prop
  | [], c, _, _, bad => bad ∧ c.error 1 = 0
  | b :: bs, c, _, 0, bad => bad ∧ c.error (b * bs.prod) = 0
  | b :: bs, c, st, j + 1, bad => Slips bs (c.next ν b bs.prod s₀ (st 0).1 (st 0).2) (fun i => st (i + 1)) j
      (bad ∨ ∃ m ∈ Ico 1 (2 * b - 1), (st 0).1 m ≠ ∑ s, c.part ν b bs.prod (ν m) s)

theorem slips_zero (bs : List ℕ) (c : Triple σ Λ) (st) (bad : Prop) : Slips ν s₀ bs c st 0 bad ↔ bad ∧ c.error bs.prod = 0 := by
  cases bs <;> simp [Slips]

theorem slips_all (bs : List ℕ) (c : Triple σ Λ) (st) {j : ℕ} {bad : Prop} (h : bs.length ≤ j)
    (false : bad ∨ ¬ c.Kept ν s₀ bs st) (zero : (Triple.levels ν s₀ bs c st).error 1 = 0) : Slips ν s₀ bs c st j bad := by
  induction bs generalizing c st j bad with
  | nil => exact ⟨false.resolve_right fun k => k trivial, zero⟩
  | cons b bs ih =>
    obtain ⟨j, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by simp at h; omega⟩
    refine ih _ _ (by simpa using h) ?_ zero
    by_contra n
    simp only [not_or, not_exists, not_and, not_not] at n
    exact false.elim n.1.1 fun k => k ⟨n.1.2, n.2⟩

/-- One more level frees a state but for a chance of `14 / k`. -/
theorem slips_step [IsLocalRing Λ] [Fintype Λ] (hL : LevelSound) (hν : Nodes ν) (bs : List ℕ) (hb : ∀ b ∈ bs, 1 ≤ b ∧ b ≤ 8)
    (c : Triple σ Λ) (st : ℕ → (ℕ → Λ) × Λ) (st' : Λ → ℕ → (ℕ → Λ) × Λ) (g : ℕ → Λ) (j : ℕ) (bad : Prop)
    (old : ∀ z, ∀ i < j, st' z i = st i) (new : ∀ z, st' z j = (g, z)) (h : ¬ Slips ν s₀ bs c st j bad) :
    mean (unif Λ) (fun z => ind (Slips ν s₀ bs c (st' z) (j + 1) bad)) ≤ 14 / residues Λ := by
  induction bs generalizing c st st' j bad with
  | nil => exact mean_le _ fun z _ => (ind_neg h).le.trans zero_le
  | cons b bs ih =>
    cases j with
    | zero =>
      simp only [Slips, new, slips_zero] at h ⊢
      by_cases k : c.error (b * bs.prod) ≠ 0 ∨ ∃ m ∈ Ico 1 (2 * b - 1), g m ≠ ∑ s, c.part ν b bs.prod (ν m) s
      · exact (mean_ind_mono _ fun z _ e => e.2).trans (hL σ Λ ν hν b bs.prod (hb b (by simp)).1 (hb b (by simp)).2 c s₀ g k)
      · rw [not_or, not_not] at k
        exact mean_le _ fun z _ => (ind_neg fun e => e.1.elim (fun a => h ⟨a, k.1⟩) k.2).le.trans zero_le
    | succ j =>
      simp only [Slips, fun z => old z 0 (by omega)]
      exact ih (fun b h => hb b (by simp [h])) _ _ (fun z i => st' z (i + 1)) j _ (fun z i h => old z _ (by omega)) new h
end Values

/-! ## All rings -/
section Rings
variable {G : Rings} {Name Dg Str : Type} (F : Checking G Name Dg Str) (x : Name) (g : Dg)

/-- The kept values and coins of the levels of a ring. -/
def steps (c : G.Rg) (rest : List (Str × G.Coins)) : ℕ → (ℕ → G.Λ c) × G.Λ c :=
  fun l => (rest[l]?.map fun r => (fun m => F.mask x g c l m + F.kept x c r.1 m, (r.2 c).2)).getD 0

/-- The state of one ring after the weights `α` and the rounds `rest`. -/
def FreeAt (before : List (Str × G.Coins)) (e : Str) (c : G.Rg) (α : (G.A → G.Λ c) × (G.B → G.Λ c))
    (rest : List (Str × G.Coins)) : Prop :=
  if F.folds x c then Slips (G.node c) G.base (F.blocks x c) (F.start x g before e c (weigh (F.group x c) (F.scale x c) α))
    (steps F x g c rest) rest.length (F.rows x g before e c ≠ 0)
  else F.rows x g before e c ≠ 0 ∧ ∑ p, weigh (F.group x c) (F.scale x c) α p * F.rows x g before e c p = 0

/-- Some ring is free. -/
def Free (t : List (Str × G.Coins)) : Prop :=
  ∃ before e α rest c, t = before ++ (e, α) :: rest ∧ before.length = F.earlier x ∧ FreeAt F x g before e c (α c).1 rest

variable {F x g}

theorem free_of_fooled (ok : F.Ok) {t} (h : F.Fooled x g t) : Free F x g t := by
  obtain ⟨before, e, α, rest, c, ht, len, h⟩ := h
  refine ⟨before, e, α, rest, c, ht, len, ?_⟩
  unfold FreeAt
  split_ifs at h ⊢ with folds
  · obtain ⟨last, hl, false, zero⟩ := h
    have lt : F.height x < rest.length := (List.getElem?_eq_some_iff.1 hl).1
    refine slips_all _ _ _ _ _ ((ok.2 x c).2.1.trans lt.le) ?_ (Chain.error_of_tested _ _ zero)
    refine false.imp_right fun k => k.resolve_right fun k => k (funext fun s => ?_)
    have := zero (some s)
    simp only [Triple.tested, sum_ite_eq', mem_univ, if_true, sub_eq_zero] at this
    exact this.symm
  · exact h

theorem mean_weights (c : G.Rg) (f : (G.A → G.Λ c) × (G.B → G.Λ c) → ℝ≥0∞) :
    mean (unif G.Coins) (fun a => f (a c).1) = mean (unif _) f := by
  rw [← Check.unif_map_onto ((AddMonoidHom.fst _ (G.Λ c)).comp (Pi.evalAddMonoidHom
    (fun c => ((G.A → G.Λ c) × (G.B → G.Λ c)) × G.Λ c) c)) fun y => ⟨Pi.single c (y, 0), by simp⟩, mean_map]
  rfl

theorem mean_coin (c : G.Rg) (f : G.Λ c → ℝ≥0∞) : mean (unif G.Coins) (fun a => f (a c).2) = mean (unif _) f := by
  rw [← Check.unif_map_onto ((AddMonoidHom.snd ((G.A → G.Λ c) × (G.B → G.Λ c)) _).comp (Pi.evalAddMonoidHom
    (fun c => ((G.A → G.Λ c) × (G.B → G.Λ c)) × G.Λ c) c)) fun y => ⟨Pi.single c (0, y), by simp⟩, mean_map]
  rfl

theorem two_le_roots : (2 : ℝ≥0∞) ≤ F.roots := by
  unfold Checking.roots; split_ifs <;> norm_num

/-- The weights free a ring with chance at most `2 / k`. -/
theorem first_round (hG : Groups) (ok : F.Ok) (t e) (c : G.Rg) :
    mean (unif G.Coins) (fun a => ind (FreeAt F x g t e c (a c).1 [])) ≤ F.roots / residues (G.Λ c) := by
  rw [mean_weights c fun α => ind (FreeAt F x g t e c α [])]
  by_cases row : F.rows x g t e c = 0
  · refine mean_le _ fun α _ => (ind_neg fun k => ?_).le.trans zero_le
    unfold FreeAt at k
    split_ifs at k
    · exact ((slips_zero ..).1 k).1 row
    · exact k.1 row
  · refine le_trans (mean_ind_mono _ fun α _ k => ?_)
      ((hG _ _ _ _ _ _ _ row ((ok.2 x c).2.2 g t e).1).1.trans (by gcongr; exact two_le_roots))
    unfold FreeAt at k
    split_ifs at k with folds
    · rw [← ((ok.2 x c).2.2 g t e).2 folds]
      exact ((slips_zero ..).1 k).2
    · exact k.2

/-- A later round frees a ring with chance at most `14 / k`, and never if the ring does not fold. -/
theorem later_round (hL : LevelSound) (ok : F.Ok) (before e₀) (c : G.Rg) (α rest e) (h : ¬ FreeAt F x g before e₀ c α rest) :
    mean (unif G.Coins) (fun a => ind (FreeAt F x g before e₀ c α (rest ++ [(e, a)]))) ≤ F.roots / residues (G.Λ c) := by
  unfold FreeAt at h ⊢
  split_ifs at h ⊢ with folds
  · let st' (z : G.Λ c) : ℕ → (ℕ → G.Λ c) × G.Λ c :=
      update (steps F x g c rest) rest.length (fun m => F.mask x g c rest.length m + F.kept x c e m, z)
    have same (a : G.Coins) : steps F x g c (rest ++ [(e, a)]) = st' (a c).2 := funext fun l => by
      rcases lt_trichotomy l rest.length with lt | rfl | gt
      · simp only [st', update_of_ne lt.ne, steps, List.getElem?_append_left lt]
      · simp [st', steps]
      · simp only [st', update_of_ne gt.ne', steps]
        rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none gt.le]
    simp only [same, List.length_append, List.length_singleton]
    rw [mean_coin c fun z => ind (Slips _ _ _ _ (st' z) _ _), Checking.roots, if_pos ⟨x, c, folds⟩]
    exact slips_step _ _ hL (ok.1 c) _ (ok.2 x c).1 _ _ st' _ _ _ (fun z i hi => update_of_ne hi.ne _ _)
      (fun z => update_self ..) h
  · exact mean_le _ fun a _ => (ind_neg h).le.trans zero_le

theorem union {C ι : Type} [Fintype ι] (μ : PMF C) {E : C → Prop} (E' : ι → C → Prop) {b : ι → ℝ≥0∞}
    (h : ∀ a, E a → ∃ c, E' c a) (hb : ∀ c, mean μ (fun a => ind (E' c a)) ≤ b c) : mean μ (fun a => ind (E a)) ≤ ∑ c, b c :=
  (mean_ind_mono _ fun a _ k => (h a k).imp fun _ k => ⟨mem_univ _, k⟩).trans
    ((mean_ind_exists_le univ μ E').trans (sum_le_sum fun c _ => hb c))

/-- A round frees some ring with chance at most the sum over the rings. -/
theorem rarely_free (hG : Groups) (hL : LevelSound) (ok : F.Ok) (x : Name) (g : Dg) :
    Rarely (Free F x g) (∑ c, (F.roots : ℝ≥0∞) / residues (G.Λ c)) := by
  refine ⟨fun ⟨_, _, _, _, _, h, _⟩ => by simp at h, fun t e h => ?_⟩
  rcases lt_trichotomy t.length (F.earlier x) with lt | eq | gt
  · refine mean_le _ fun a _ => (ind_neg ?_).le.trans zero_le
    rintro ⟨before, e', α, rest, c, k, len, -⟩
    have := congrArg List.length k
    simp at this
    omega
  · refine union _ (fun c a => FreeAt F x g t e c (a c).1 []) ?_ fun c => by exact first_round (x := x) (g := g) hG ok t e c
    rintro a ⟨before, e', α, rest, c, k, len, free⟩
    obtain ⟨rfl, k'⟩ := List.append_inj k (eq.trans len.symm)
    cases k'
    exact ⟨c, free⟩
  · obtain ⟨before, ⟨e₀, α⟩, rest, rfl, len⟩ : ∃ before r rest, t = before ++ r :: rest ∧ before.length = F.earlier x :=
      ⟨t.take (F.earlier x), t[F.earlier x], t.drop (F.earlier x + 1), by simp, by simp; omega⟩
    refine union _ (fun c a => FreeAt F x g before e₀ c (α c).1 (rest ++ [(e, a)])) ?_ fun c =>
      later_round hL ok before e₀ c _ rest e fun k => h ⟨before, e₀, α, rest, c, rfl, len, k⟩
    rintro a ⟨before', e', α', rest', c, k, len', free⟩
    rw [List.append_assoc, List.cons_append] at k
    obtain ⟨rfl, k'⟩ := List.append_inj k (len.trans len'.symm)
    cases k'
    exact ⟨c, free⟩
end Rings

/-! ## Trees -/
section Trees
variable {Name Dg View D K : Type} (L : Proving Name Dg View D K) (x : Name) (g : Dg) (t : View) (p : D)

/-- The list of one dealer under one name and view. -/
def listing : Listing Unit Unit (K × K) K :=
  ⟨L.depth x p, fun _ _ => L.leaves x g t p, fun _ _ => L.first x g t p, fun _ _ => L.mask x g p, id⟩

variable [Field K] [CharP K 2]

theorem freeTree_of_fooled (hS : TreeShape) {l} (h : L.Fooled x g t p l) : Chain.FreeTree (listing L x g t p) () () l :=
  Chain.freeTree_of_fooled _ _ _ hS h

theorem rarely_freeTree [Fintype K] (hS : TreeShape) (hT : TreeSound) :
    Rarely (Chain.FreeTree (listing L x g t p) () ()) (2 / Fintype.card K) :=
  ⟨Chain.not_freeTree_nil _ _ _ hS, fun l a h => by simpa only [not_not] using Chain.rounds_freeTree _ hS hT () () l a h⟩
end Trees
end Branch

theorem batchHashed : BatchHashed := fun _ _ _ _ _ _ F ok L P Q hQ => Branch.branched_of_le (Wins := Branch.Free F)
  (Proves := fun x g t p => Chain.FreeTree (Branch.listing L x g t p) () ())
  (fun x g => Branch.rarely_mono (Branch.rarely_free groups levelSound ok x g) (le_max_left _ _))
  (fun x g t p => Branch.rarely_mono (Branch.rarely_freeTree L x g t p treeShape treeSound) (le_max_right _ _))
  (fun _ _ _ => Branch.free_of_fooled ok) (fun x g t p _ => Branch.freeTree_of_fooled L x g t p treeShape) P Q hQ

end SeedEngine.Proof
