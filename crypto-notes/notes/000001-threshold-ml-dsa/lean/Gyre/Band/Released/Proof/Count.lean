import Gyre.Band.Released.Statement
import Gyre.Band.Proof.LawClear
import Gyre.Band.Proof.Coordinates
/-! # A guess of a shut mask, by counting -/
noncomputable section
namespace Gyre.Band.Released
open Classical
open Finset hiding image
open Common hiding law
open Gyre.Online (View cOf ctOf viewOf scaled rounded)
open LowerBounds.Exact (law fixedHash)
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

attribute [local irreducible] onPlaces bandZ bandR
variable (d : Vec 6 Fq) (e : Vec 6 (ZMod 16) → Vec 6 ℤ)
/-- What the band of a view can show. -/
def bands (v : View) : Finset Opened :=
  if #(bandZ v) + #(bandR d (e v.1) v) ≤ 120 then onPlaces (bandZ v) ×ˢ onPlaces (bandR d (e v.1) v) else ∅
theorem card_bands (v : View) : #(bands d e v) ≤ 32768 ^ 120 := by
  unfold bands
  split_ifs with h
  · rw [card_product, card_onPlaces, card_onPlaces, Fintype.card_fin, Fintype.card_fin]
    generalize #(bandZ v) = a at *
    generalize #(bandR d (e v.1) v) = b at *
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by norm_num : 8192 ≤ 32768) b)).trans
      ((pow_add _ a b).ge.trans (Nat.pow_le_pow_right (by norm_num) h))
  · exact Nat.zero_le _
theorem mem_bands {v : View} {m : Masks} {o : Opened} (h : opened d (e v.1) v m = some o) : o ∈ bands d e v := by
  unfold opened at h
  unfold bands
  split_ifs at h ⊢
  obtain rfl := Option.some.inj h
  exact mem_product.2 ⟨mem_onPlaces _ _, mem_onPlaces _ _⟩
attribute [local irreducible] bands
def pairs {α β : Type} [Fintype α] (t : α → Finset β) : Finset (α × Option β) := (univ.sigma t).image fun p => (p.1, some p.2)
theorem mem_pairs {α β : Type} [Fintype α] {t : α → Finset β} {a : α} {b : β} (h : b ∈ t a) : (a, some b) ∈ pairs t :=
  mem_image.2 ⟨⟨a, b⟩, mem_sigma.2 ⟨mem_univ _, h⟩, rfl⟩
theorem card_pairs {α β : Type} [Fintype α] (t : α → Finset β) {n : ℕ} (h : ∀ a, #(t a) ≤ n) : #(pairs t) ≤ Nat.card α * n := by
  refine card_image_le.trans ?_
  rw [card_sigma, Nat.card_eq_fintype_card]
  exact (sum_le_card_nsmul _ _ n fun a _ => h a).trans_eq (by rw [card_univ, smul_eq_mul])
attribute [local irreducible] pairs
/-- All that an attempt with an opened band can show early. -/
def reach : Finset Early := pairs (bands d e)
theorem mem_reach {v : View} {m : Masks} {o : Opened} (h : opened d (e v.1) v m = some o) :
    (v, opened d (e v.1) v m) ∈ reach d e := by
  rw [h]; exact mem_pairs (mem_bands d e h)
theorem card_reach : #(reach d e) ≤ Nat.card View * 32768 ^ 120 := by
  have h := card_pairs (bands d e) (card_bands d e)
  generalize 32768 ^ 120 = n at h ⊢
  exact h

abbrev Draw := Masks × Vec 5 Fq × Vec 6 (ZMod 16)
theorem card_three (α β γ : Type) [Fintype α] [Fintype β] [Fintype γ] (a b c : ℕ) :
    Fintype.card ((Fin a → α) × (Fin b → β) × (Fin c → γ)) = Fintype.card α ^ a * (Fintype.card β ^ b * Fintype.card γ ^ c) := by
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
theorem card_four (α β γ δ : Type) [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] (a b c n : ℕ) :
    Fintype.card (((Fin a → α) × (Fin b → β)) × (Fin c → γ) × (Fin n → δ)) =
      Fintype.card α ^ a * Fintype.card β ^ b * (Fintype.card γ ^ c * Fintype.card δ ^ n) := by
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
theorem entropy_left : q ^ (6 * 256) * 32768 ^ 120 * 2 ^ 2000 ≤ 32768 ^ (5 * 256) * 8192 ^ (6 * 256) := by decide +kernel
theorem cancel {V D a b c x y z : ℕ} (h1 : V = c * (b * a)) (h2 : D = x * (b * c)) (h3 : a * y * z ≤ x) : V * y * z ≤ D := by
  rw [h1, h2]
  exact le_of_eq_of_le (by ring) (Nat.mul_le_mul_right (b * c) h3)
theorem ratio_of (a b : ℕ) {y z : ℕ} (h : q ^ b * y * z ≤ 32768 ^ a * 8192 ^ b) :
    Nat.card ((Fin b → ZMod 16) × (Fin a → Fq) × (Fin b → Fq)) * y * z ≤
      Nat.card (((Fin a → Fin 32768) × (Fin b → Fin 8192)) × (Fin a → Fq) × (Fin b → ZMod 16)) := by
  have h1 := card_three (ZMod 16) Fq Fq b a b
  have h2 := card_four (Fin 32768) (Fin 8192) Fq (ZMod 16) a b a b
  rw [ZMod.card, ZMod.card] at h1
  rw [ZMod.card, ZMod.card, Fintype.card_fin, Fintype.card_fin] at h2
  exact cancel (Nat.card_eq_fintype_card.trans h1) (Nat.card_eq_fintype_card.trans h2) h
theorem transfer {α α' β β' : Type} {y z : ℕ} (ea : α = α') (eb : β = β') (h : Nat.card α' * y * z ≤ Nat.card β') :
    Nat.card α * y * z ≤ Nat.card β := by
  rwa [ea, eb]
theorem card_ratio {y z : ℕ} (h : q ^ (6 * 256) * y * z ≤ 32768 ^ (5 * 256) * 8192 ^ (6 * 256)) :
    Nat.card View * y * z ≤ Nat.card Draw :=
  transfer rfl rfl (ratio_of (5 * 256) (6 * 256) h)
theorem share_le {n V D y k : ℕ} (h1 : n ≤ V * y) (h2 : V * y * 2 ^ k ≤ D) : (n : ℝ≥0∞) / D ≤ 2⁻¹ ^ k := by
  have h : (n : ℝ≥0∞) * 2 ^ k ≤ D := by exact_mod_cast (Nat.mul_le_mul_right _ h1).trans h2
  refine ENNReal.div_le_of_le_mul ?_
  rw [← ENNReal.inv_pow, ← ENNReal.div_eq_inv_mul]
  exact (ENNReal.le_div_iff_mul_le (.inl (by simp)) (.inl (by simp))).2 h
theorem share {n y k : ℕ} (h : q ^ (6 * 256) * y * 2 ^ k ≤ 32768 ^ (5 * 256) * 8192 ^ (6 * 256)) (hn : n ≤ Nat.card View * y) :
    (n : ℝ≥0∞) / Nat.card Draw ≤ 2⁻¹ ^ k := share_le hn (card_ratio h)
theorem share_reach : (#(reach d e) : ℝ≥0∞) / Nat.card Draw ≤ 2⁻¹ ^ 2000 :=
  share (y := 32768 ^ 120) (k := 2000) entropy_left (card_reach d e)

variable (H : Bytes → Out) (A : Mat) (s : Pair) (mu : Bytes)
/-- The view and `m` fix the draw, since `u + 16 m'` lies below `q`. -/
theorem draw_eq {c : Fin 256 → ℤ} {a b : Draw} (hv : cover (viewOf A s 0 d a.2.1 a.2.2 c) a.1 = cover (viewOf A s 0 d b.2.1 b.2.2 c) b.1)
    (hm : a.1.1 = b.1.1) : a = b := by
  obtain ⟨⟨m, m'⟩, xi, u⟩ := a
  obtain ⟨⟨n, n'⟩, xi', u'⟩ := b
  obtain rfl : m = n := hm
  have h1 := congrArg (·.2.1) hv
  have h2 := congrArg (·.2.2) hv
  obtain rfl : xi = xi' := funext fun i => by
    have h := congrFun h1 i
    simp only [cover, viewOf, Pi.add_apply] at h
    exact add_right_cancel (add_right_cancel h)
  have key (k) : (u k).val + 16 * (m' k).val = (u' k).val + 16 * (n' k).val := by
    have h := congrFun h2 k
    simp only [cover, viewOf, scaled, Pi.sub_apply] at h
    have h' : (((u k).val + 16 * (m' k).val : ℕ) : Fq) = (((u' k).val + 16 * (n' k).val : ℕ) : Fq) := by
      push_cast; linear_combination h
    have := ZMod.val_lt (u k); have := ZMod.val_lt (u' k); have := (m' k).isLt; have := (n' k).isLt
    rwa [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by simp only [q]; omega), Nat.mod_eq_of_lt (by simp only [q]; omega)] at h'
  obtain rfl : m' = n' := funext fun k => Fin.ext (by
    have := key k; have := ZMod.val_lt (u k); have := ZMod.val_lt (u' k); omega)
  obtain rfl : u = u' := funext fun k => ZMod.val_injective 16 (by have := key k; omega)
  rfl

theorem mask_eq {x : Fq} {a b : Fin 32768} (h : nonceOf (x - 8 * (a.val : Fq)) = nonceOf (x - 8 * (b.val : Fq))) : a = b :=
  nonceOf_inj x h
/-- An accepted outcome holds its mask, an opened band, and the response that the mask gives. -/
theorem signed {t : Vec 6 Fq} {ct : Bytes} {c : Fin 256 → ℤ} {v : View} {m : Masks} {σ : Sig}
    (h : signature A t ct c (shown t c d v m) = some σ) :
    (∃ o, opened d (scale c (low t)) v m = some o) ∧ ∀ i, σ.z i = nonceOf (v.2.1 i - 8 * ((m.1 i).val : Fq)) := by
  unfold signature shown at h
  dsimp only at h
  split_ifs at h with ok
  · obtain ⟨o, ho, _⟩ := ok
    obtain rfl := Option.some.inj h
    exact ⟨⟨o, ho⟩, fun i => by simp [Online.signature, nonceOf]⟩
  · cases h

attribute [local irreducible] opened reach cOf ctOf scaled rounded in
/-- After what an attempt shows early, a guess of its signature is right with chance at most `2^-2000`. -/
theorem guess (g : Early → Sig → ℝ≥0∞) (hg : ∀ x, ∑' σ, g x σ ≤ 1) :
    mean (law (attempt (fixedHash H) A s d mu)) (fun r => r.2.elim 0 (g (early r.1))) ≤ 2⁻¹ ^ 2000 := by
  let e (w : Vec 6 (ZMod 16)) : Vec 6 ℤ := scale (cOf H mu w) (low (image A s))
  have h := guess_le (α := Draw) (fun a => early (tryOut H A s d mu a.1 a.2.1 a.2.2).1)
    (fun a => (tryOut H A s d mu a.1 a.2.1 a.2.2).2) (reach d e) (fun a b σ ha hb hy => ?_) (fun a σ ha => ?_) g hg
  · rw [law_attempt]
    simp only [mean_bind, mean_pure]
    rw [mean_unif_prod] at h
    simp only [mean_unif_prod (α := Vec 5 Fq)] at h
    exact h.trans (share_reach d e)
  · have hv := congrArg Prod.fst hy
    have hw : rounded d (scaled A a.2.1 0 a.2.2) a.2.2 = rounded d (scaled A b.2.1 0 b.2.2) b.2.2 := congrArg Prod.fst hv
    have za := (signed d A ha).2
    have zb := (signed d A hb).2
    simp only [early, tryOut, shown] at hv
    rw [hv] at za
    rw [hw] at hv
    exact draw_eq d A s hv (funext fun i => mask_eq ((za i).symm.trans (zb i)))
  · obtain ⟨o, ho⟩ := (signed d A ha).1
    exact mem_reach d e (v := (tryOut H A s d mu a.1 a.2.1 a.2.2).1.1) (m := a.1) ho
end Gyre.Band.Released
