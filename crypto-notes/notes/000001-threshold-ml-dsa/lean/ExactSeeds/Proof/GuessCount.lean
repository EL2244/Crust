import ExactSeeds.Proof.GuessPlan
/-! # The count of views with few places in doubt -/
noncomputable section
namespace ExactSeeds.Proof.Guess
open Classical ExactSeeds.Online
open Common hiding law
open Finset hiding image
open LowerBounds.Exact (law fixedHash Plain)
open scoped BigOperators ENNReal

/-- If a shown value and a guess come from at most one draw, a guess is right with chance at most the number of shown
values over the number of draws. -/
theorem guess_le {α Y Z : Type} [Fintype α] [Nonempty α] (y : α → Y) (z : α → Option Z) (S : Finset Y)
    (inj : ∀ a b σ, z a = some σ → z b = some σ → y a = y b → a = b) (hS : ∀ a σ, z a = some σ → y a ∈ S)
    (g : Y → Z → ℝ≥0∞) (hg : ∀ x, ∑' σ, g x σ ≤ 1) :
    mean (unif α) (fun a => (z a).elim 0 (g (y a))) ≤ #S / Nat.card α := by
  rw [mean_unif, Nat.card_eq_fintype_card]
  refine ENNReal.div_le_div_right ?_ _
  have e : ∑ a, (z a).elim 0 (g (y a)) = ∑ a with (z a).isSome, (z a).elim 0 (g (y a)) :=
    (sum_filter_of_ne fun a _ h => by cases hz : z a <;> simp_all).symm
  have sel (a) (ha : a ∈ ({a | (z a).isSome} : Finset α)) : ∃ σ, z a = some σ := Option.isSome_iff_exists.1 (mem_filter.1 ha).2
  rw [e, ← sum_fiberwise_of_maps_to (g := y) (t := S) fun a ha => (sel a ha).elim (hS a)]
  refine (sum_le_card_nsmul _ _ 1 fun x _ => ?_).trans_eq (by simp)
  rw [sum_congr rfl fun a ha => show (z a).elim 0 (g (y a)) = (z a).elim 0 (g x) by rw [(mem_filter.1 ha).2],
    ← sum_image (f := fun o : Option Z => o.elim 0 (g x)) fun a ha b hb h => by
      obtain ⟨σ, hσ⟩ := sel a (mem_filter.1 ha).1
      exact inj a b σ hσ (h ▸ hσ) ((mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm)]
  refine (ENNReal.sum_le_tsum _).trans (le_trans (le_of_eq ?_) (hg x))
  rw [← (Equiv.optionEquivSumPUnit.{0} Z).symm.tsum_eq, Summable.tsum_sum ENNReal.summable ENNReal.summable]
  simp

/-- The values that masks on the places `I` can show. -/
def onPlaces {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β] (I : Finset ι) : Finset (ι → Option β) :=
  Fintype.piFinset fun i => if i ∈ I then univ.map ⟨some, Option.some_injective β⟩ else {none}
theorem card_onPlaces {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β] (I : Finset ι) :
    #(onPlaces (β := β) I) = Fintype.card β ^ #I := by
  simp only [onPlaces, Fintype.card_piFinset, apply_ite card, card_map, card_univ, card_singleton, prod_ite_mem, univ_inter,
    prod_const]
theorem mem_onPlaces {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β] (I : Finset ι) (m : ι → β) :
    (fun i => if i ∈ I then some (m i) else none) ∈ onPlaces I :=
  Fintype.mem_piFinset.2 fun i => by split_ifs <;> simp
/-- The vectors with each entry among `n` integers from a given one. -/
def windows {ι : Type} [Fintype ι] [DecidableEq ι] (lo : ι → ℤ) (n : ℕ) : Finset (ι → ℤ) :=
  Fintype.piFinset fun i => Ico (lo i) (lo i + n)
theorem card_windows {ι : Type} [Fintype ι] [DecidableEq ι] (lo : ι → ℤ) (n : ℕ) : #(windows lo n) = n ^ Fintype.card ι := by
  simp [windows, Fintype.card_piFinset]
theorem mem_windows {ι : Type} [Fintype ι] [DecidableEq ι] {lo v : ι → ℤ} {n : ℕ} (h : ∀ i, lo i ≤ v i ∧ v i < lo i + n) :
    v ∈ windows lo n := Fintype.mem_piFinset.2 fun i => mem_Ico.2 (h i)
/-- Pairs of a first value and one of its second values. -/
def pairs {α β : Type} (s : Finset α) (t : α → Finset β) : Finset (α × β) := (s.sigma t).image fun p => (p.1, p.2)
theorem mem_pairs {α β : Type} {s : Finset α} {t : α → Finset β} {a : α} {b : β} (ha : a ∈ s) (h : b ∈ t a) :
    (a, b) ∈ pairs s t := mem_image.2 ⟨⟨a, b⟩, mem_sigma.2 ⟨ha, h⟩, rfl⟩
theorem card_pairs {α β : Type} (s : Finset α) (t : α → Finset β) {n : ℕ} (h : ∀ a, #(t a) ≤ n) : #(pairs s t) ≤ #s * n := by
  refine card_image_le.trans ?_
  rw [card_sigma]
  exact (sum_le_card_nsmul _ _ n fun a _ => h a).trans_eq (smul_eq_mul _ _)
attribute [local irreducible] onPlaces windows pairs doubt

section Views
variable (R : ℤ) (w1 : Tops) (e' : Vec 6 ℤ)
/-- What the band shows under the opened value `V`. -/
def bandOf (V : Vec 6 ℤ) (m : Gate) : Option Band :=
  if Banded R w1 e' V then some fun k => if k ∈ doubt R w1 e' V then some (m k) else none else none
/-- The band opens on more than 200 places. -/
def Many (V : Vec 6 ℤ) : Prop := Banded R w1 e' V ∧ 200 < #(doubt R w1 e' V)
/-- What a band of at most 200 places can show. -/
def bands (V : Vec 6 ℤ) : Finset (Option Band) :=
  if Banded R w1 e' V then (if #(doubt R w1 e' V) ≤ 200 then (onPlaces (doubt R w1 e' V)).map ⟨some, Option.some_injective _⟩
    else ∅) else {none}
theorem card_bands (V : Vec 6 ℤ) : #(bands R w1 e' V) ≤ 1024 ^ 200 := by
  unfold bands
  split_ifs with h1 h2
  · rw [card_map, card_onPlaces, Fintype.card_fin]
    exact Nat.pow_le_pow_right (by norm_num) h2
  · exact Nat.zero_le _
  · exact Nat.one_le_pow _ _ (by norm_num)
theorem mem_bands {V : Vec 6 ℤ} (h : ¬ Many R w1 e' V) (m : Gate) : bandOf R w1 e' V m ∈ bands R w1 e' V := by
  unfold bandOf bands
  split_ifs with h1 h2
  · exact mem_map_of_mem _ (mem_onPlaces _ m)
  · exact absurd ⟨h1, not_le.1 h2⟩ h
  · exact mem_singleton_self _
attribute [local irreducible] bands
/-- All that the opening can show under the named summands `n`, with at most 200 places in doubt. -/
def views (n : Vec 6 ℤ) : Finset (Vec 6 ℤ × Option Band) := pairs (windows n 524800) (bands R w1 e')
theorem card_views (n : Vec 6 ℤ) : #(views R w1 e' n) ≤ 524800 ^ (6 * 256) * 1024 ^ 200 := by
  have h := card_pairs (windows n 524800) _ (card_bands R w1 e')
  rwa [card_windows, Fintype.card_fin] at h
theorem mem_views {n V : Vec 6 ℤ} (hV : ∀ k, n k ≤ V k ∧ V k < n k + 524800) (h : ¬ Many R w1 e' V) (m : Gate) :
    (V, bandOf R w1 e' V m) ∈ views R w1 e' n := mem_pairs (mem_windows hV) (mem_bands R w1 e' h m)
end Views

/-- The opening on a plan whose marks are all 0. -/
theorem law_opening (S : Setting) (t : Vec 6 Fq) (w1 : Tops) (c : Chal) (u n : Vec 6 ℤ) :
    law (opening S t w1 c u true n) = (unif Gate).map fun m =>
      (fun k => u k + (m k).val + n k, bandOf S.B w1 (scale c (low t)) (fun k => u k + (m k).val + n k) m) := by
  simp only [opening, LowerBounds.Exact.law_sample_bind, LowerBounds.Exact.law_pure, true_and, bandOf]
  exact LowerBounds.Exact.bind_pure' _ _

/-- The nonce and the hidden summand of the gate, as indices. -/
abbrev Draw := Vec 5 (Fin (1048575 + 1)) × Gate
theorem card_two (α β : Type) [Fintype α] [Fintype β] (a b : ℕ) :
    Nat.card ((Fin a → α) × (Fin b → β)) = Fintype.card α ^ a * Fintype.card β ^ b := by
  simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
theorem card_Draw : Nat.card Draw = (1048575 + 1) ^ (5 * 256) * 1024 ^ (6 * 256) := by
  have h := card_two (Fin (1048575 + 1)) (Fin 1024) (5 * 256) (6 * 256)
  rwa [Fintype.card_fin, Fintype.card_fin] at h
theorem card_Tops : Fintype.card Tops = 16 ^ (6 * 256) := by
  have h (a : ℕ) : Fintype.card (Fin a → ZMod 16) = 16 ^ a := by rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  exact h _
theorem entropy_left : 16 ^ (6 * 256) * (524800 ^ (6 * 256) * 1024 ^ 200) * 2 ^ 3600 ≤
    (1048575 + 1) ^ (5 * 256) * 1024 ^ (6 * 256) := by decide +kernel
theorem share_le {T V D k : ℕ} (h2 : T * V * 2 ^ k ≤ D) : (T : ℝ≥0∞) * (V / D) ≤ 2⁻¹ ^ k := by
  have h : (T : ℝ≥0∞) * V * 2 ^ k ≤ D := by exact_mod_cast h2
  rw [← mul_div_assoc]
  refine ENNReal.div_le_of_le_mul ?_
  rw [← ENNReal.inv_pow, ← ENNReal.div_eq_inv_mul]
  exact (ENNReal.le_div_iff_mul_le (.inl (by simp)) (.inl (by simp))).2 h
/-- The share of one value of the high bits. -/
def share : ℝ≥0∞ := ((524800 ^ (6 * 256) * 1024 ^ 200 : ℕ) : ℝ≥0∞) / Nat.card Draw
theorem views_le_share (R : ℤ) (w1 : Tops) (e' n : Vec 6 ℤ) : (#(views R w1 e' n) : ℝ≥0∞) / Nat.card Draw ≤ share :=
  ENNReal.div_le_div_right (Nat.cast_le.2 (card_views R w1 e' n)) _
theorem sum_share : ∑ _w1 : Tops, share ≤ 2⁻¹ ^ 3600 := by
  rw [sum_const, card_univ, nsmul_eq_mul, card_Tops, share, card_Draw]
  exact share_le entropy_left
end ExactSeeds.Proof.Guess
