import Nunatak.Engine.Proof.Facts.Lanes
import Nunatak.Engine.Proof.Check.HidesTop
import Common.Tools.Mean
/-! # The sizes of a batch's proofs -/
noncomputable section
namespace Nunatak.Engine.Facts
open Classical Finset Function Common Nunatak Nunatak.Protocol Nunatak.Engine
open Nunatak.Adder (Bit Local bit)

theorem shape_ok (s : Side) : s.shape.Ok := by
  cases s <;> simp [Side.shape, Nunatak.Adder.Shape.Ok, Side.b, Side.n]

theorem families_shaped (L : (s : Side) → Fin cap → Fin s.coords → Local s.n) (ε : Fin 2)
    (r e t : (s : Side) → Fin cap → Fin s.coords → ℕ → Bit) :
    Family.Shaped (fun s k c => Engine.Adder.dealerRel₁ s.shape (L s k c)) dealerShape ∧
    Family.Shaped (fun s k c => Engine.Adder.dealerRel₂ s.shape (L s k c)) dealerShape ∧
    Family.Shaped (fun s k c => Engine.Adder.signerRel₁ s.shape ε (L s k c)) signerShape ∧
    Family.Shaped (fun s k c => Engine.Adder.signerRel₂ s.shape ε (r s k c) (e s k c) (t s k c)) signerShape := by
  refine ⟨fun s k c => ?_, fun s k c => ?_, fun s k c => ?_, fun s k c => ?_⟩
  · exact (Engine.Adder.shapes s.shape (L s k c) ε (r s k c) (e s k c) (t s k c) (shape_ok s)).1
  · exact (Engine.Adder.shapes s.shape (L s k c) ε (r s k c) (e s k c) (t s k c) (shape_ok s)).2.1
  · exact (Engine.Adder.shapes s.shape (L s k c) ε (r s k c) (e s k c) (t s k c) (shape_ok s)).2.2.1
  · exact (Engine.Adder.shapes s.shape (L s k c) ε (r s k c) (e s k c) (t s k c) (shape_ok s)).2.2.2

theorem laneShape_sum (f K : ℕ) (sh : Side → List ℕ) :
    (laneShape f K sh).sum = 80 * f * (sh .nonce).sum + 96 * K * (sh .commit).sum := by
  simp [laneShape, List.sum_flatten, List.map_replicate, List.sum_replicate, mul_comm, mul_left_comm, mul_assoc]

theorem dealerShape_sums : (dealerShape .nonce).sum = 70 ∧ (dealerShape .commit).sum = 64 := by
  constructor <;> rfl

theorem signerShape_sums : (signerShape .nonce).sum = 40 ∧ (signerShape .commit).sum = 39 := by
  constructor <;> rfl

theorem least_le_of (e m L : ℕ) (h1 : 1 ≤ L) (h2 : m ≤ L ^ (e + 1)) : Check.least e m ≤ L := Nat.sInf_le ⟨h1, h2⟩

theorem ceil_div_le (b W c : ℕ) (hW : 1 ≤ W) (hb : b ≤ W * c) : (b + W - 1) / W ≤ c := by
  have h2 : b + W - 1 < (c + 1) * W := by
    have e : (c + 1) * W = W * c + W := by ring
    rw [e]; omega
  have : (b + W - 1) / W < c + 1 := (Nat.div_lt_iff_lt_mul (by omega)).2 h2
  omega

theorem widths_le (ns : ℕ) (h : ns ≤ maxSlots) :
    Check.width ns 1 ≤ 30 ∧ Check.width ns 2 ≤ 30 ∧ Check.width ns 3 ≤ 30 ∧ Check.width ns 4 ≤ 30 := by
  have b1 : Check.before ns 1 ≤ 30 ^ 4 := by
    show max ns 1 ≤ _
    simp only [maxSlots] at h; norm_num; omega
  have s1 : 1 ≤ Check.width ns 1 ∧ Check.before ns 1 ≤ Check.width ns 1 ^ 4 := Check.least_spec 3 _
  have w1 : Check.width ns 1 ≤ 30 := least_le_of 3 _ 30 (by norm_num) b1
  have b2 : Check.before ns 2 ≤ 30 ^ 3 := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, Check.before_succ _ _ (by norm_num)]
    exact (ceil_div_le _ _ _ s1.1 (by rw [← pow_succ']; exact s1.2)).trans (Nat.pow_le_pow_left w1 3)
  have s2 : 1 ≤ Check.width ns 2 ∧ Check.before ns 2 ≤ Check.width ns 2 ^ 3 := Check.least_spec 2 _
  have w2 : Check.width ns 2 ≤ 30 := least_le_of 2 _ 30 (by norm_num) b2
  have b3 : Check.before ns 3 ≤ 30 ^ 2 := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, Check.before_succ _ _ (by norm_num)]
    exact (ceil_div_le _ _ _ s2.1 (by rw [← pow_succ']; exact s2.2)).trans (Nat.pow_le_pow_left w2 2)
  have s3 : 1 ≤ Check.width ns 3 ∧ Check.before ns 3 ≤ Check.width ns 3 ^ 2 := Check.least_spec 1 _
  have w3 : Check.width ns 3 ≤ 30 := least_le_of 1 _ 30 (by norm_num) b3
  have b4 : Check.before ns 4 ≤ 30 ^ 1 := by
    rw [show (4 : ℕ) = 3 + 1 from rfl, Check.before_succ _ _ (by norm_num)]
    exact (ceil_div_le _ _ _ s3.1 (by rw [← pow_succ']; exact s3.2)).trans (Nat.pow_le_pow_left w3 1)
  have w4 : Check.width ns 4 ≤ 30 := least_le_of 0 _ 30 (by norm_num) b4
  exact ⟨w1, w2, w3, w4⟩

theorem sizes_counts (ns : ℕ) (h : ns ≤ maxSlots) : (∀ k ∈ Icc 1 4, Check.width ns k ≤ 30) ∧ Check.Fits ns ∧
    (∀ k < 5, Check.count ns k ≤ 60) ∧ Check.draws ns ≤ 250 := by
  obtain ⟨w1, w2, w3, w4⟩ := widths_le ns h
  have p1 := Check.width_pos ns 1; have p2 := Check.width_pos ns 2
  have p3 := Check.width_pos ns 3; have p4 := Check.width_pos ns 4
  have hw : ∀ k ∈ Icc 1 4, Check.width ns k ≤ 30 := by
    intro k hk; simp only [mem_Icc] at hk
    have : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> assumption
  refine ⟨hw, fun k hk => by have := hw k hk; norm_num; omega, ?_, ?_⟩
  · intro k hk
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> simp [Check.count] <;> omega
  · simp only [Check.draws, Check.offset, Check.count]
    norm_num
    omega

/-! ## The check over the engine's field -/

theorem idx_lt_draws (ns : ℕ) (i : Fin 5) (p : ℕ) (hp : p < Check.count ns i) :
    Check.offset ns i + (if (i : ℕ) = 4 then 1 else 0) + p < Check.draws ns := by
  fin_cases i <;> simp [Check.offset, Check.draws] at hp ⊢ <;> omega

theorem offset4_lt_draws (ns : ℕ) : Check.offset ns 4 < Check.draws ns := by
  simp only [Check.draws]; omega

section Congr
variable {E K : Type} [Field E] [CommRing K]

theorem value_congr (φ : K →+* E) (nd : ℕ → E) (pr : List ℕ) (u v : ℕ → K) (w st st' : ℕ → E) (pv : E)
    (pts : Fin 5 → E) (k : ℕ) (y : E) (h : st (Check.offset pr.sum 4) = st' (Check.offset pr.sum 4)) :
    Check.value φ nd pr u v w st pv pts k y = Check.value φ nd pr u v w st' pv pts k y := by
  simp only [Check.value, h]

theorem level_congr (φ : K →+* E) (nd : ℕ → E) (pr : List ℕ) (u v l₁ l₂ : ℕ → K) (w st st' : ℕ → E) (pv : E)
    (pts : Fin 5 → E) (i : Fin 5) (h : ∀ j < Check.draws pr.sum, st j = st' j) :
    Check.level φ nd pr u v l₁ l₂ w st pv pts i = Check.level φ nd pr u v l₁ l₂ w st' pv pts i := by
  funext p
  unfold Check.level
  by_cases hp : p < Check.count pr.sum i
  · rw [if_pos hp, if_pos hp, value_congr φ nd pr u v w st st' pv pts i _ (h _ (offset4_lt_draws _)),
      h _ (idx_lt_draws _ i p hp)]
  · rw [if_neg hp, if_neg hp]

theorem pair₁_congr (φ : K →+* E) (nd : ℕ → E) (pr : List ℕ) (u l₁ : ℕ → K) (w st st' : ℕ → E) (pts : Fin 5 → E)
    (h : ∀ j < Check.draws pr.sum, st j = st' j) :
    Check.pair₁ φ nd pr u l₁ w st pts = Check.pair₁ φ nd pr u l₁ w st' pts := by
  have hg : ∀ k < 5, ∀ y, Check.Sent pr.sum k y → Check.given₁ pr.sum st k y = Check.given₁ pr.sum st' k y := by
    intro k hk y hy
    unfold Check.given₁
    exact h _ (idx_lt_draws pr.sum ⟨k, hk⟩ _ (Check.posOf_sent _ _ _ hy).1)
  simp only [Check.pair₁, Check.pairOf]
  rw [h _ (offset4_lt_draws _), Check.claimAt_congr_sent φ nd pr l₁ w pts 4 (fun k hk y hy => hg k (by omega) y hy)]
  have hL := Check.width_pos pr.sum 4
  congr 1
  refine Check.takeAt_sharesL_congr nd _ 0 _ (by norm_num) (by omega) _ (fun y hy hyL => hg 4 (by norm_num) y ?_) _
  simp only [mem_Icc] at hy
  show y ≤ 2 * Check.width pr.sum 4 ∧ y ≠ Check.width pr.sum 4
  exact ⟨hy.2, hyL⟩
end Congr

theorem stream_eq_firstDraws (F : Field₂) (n : ℕ) (st : Stream F) (j : ℕ) (hj : j < n) :
    Check.Field.stream F st j = Check.streamOf (firstDraws F n st) j := by
  simp [Check.streamOf, firstDraws, hj]

theorem field_level (F : Field₂) (pr : List ℕ) (u v l₁ l₂ : ℕ → Bit) (w : ℕ → F.E) (st₁ : Stream F) (pv : F.E)
    (pts : Fin 5 → F.E) (hpr : pr.sum ≤ maxSlots) (i : Fin 5) :
    Check.Field.vals F (Check.Field.level F pr u v l₁ l₂ w st₁ pv pts i) =
      Check.level (Check.Field.ofBit F) (Check.Field.nodes F) pr u v l₁ l₂ w
        (Check.streamOf (firstDraws F (Check.draws pr.sum) st₁)) pv pts i := by
  obtain ⟨-, -, hc, -⟩ := sizes_counts pr.sum hpr
  rw [← level_congr _ _ pr u v l₁ l₂ w (Check.Field.stream F st₁) _ pv pts i
    (fun j hj => stream_eq_firstDraws F _ st₁ j hj)]
  funext p
  unfold Check.Field.vals Check.Field.level
  split_ifs with hp
  · rfl
  · have := hc i i.isLt
    unfold Check.level
    rw [if_neg (by omega)]

theorem field_pair₁ (F : Field₂) (pr : List ℕ) (u l₁ : ℕ → Bit) (w : ℕ → F.E) (st₁ : Stream F) (pts : Fin 5 → F.E) :
    Check.Field.pair₁ F pr u l₁ w st₁ pts =
      Check.pair₁ (Check.Field.ofBit F) (Check.Field.nodes F) pr u l₁ w
        (Check.streamOf (firstDraws F (Check.draws pr.sum) st₁)) pts :=
  pair₁_congr _ _ pr u l₁ w _ _ pts fun j hj => stream_eq_firstDraws F _ st₁ j hj

theorem unif_firstDraws (F : Field₂) (n : ℕ) (hn : n ≤ 512) :
    (unif (Stream F)).map (firstDraws F n) = unif (Fin n → F.E) := by
  let e : (Fin n → F.E) × (Fin (512 - n) → F.E) ≃ Stream F :=
    (Fin.appendEquiv n (512 - n)).trans (Equiv.arrowCongr (finCongr (by omega)) (Equiv.refl _))
  have he : ∀ x, firstDraws F n (e x) = x.1 := by
    intro x; funext j
    have hj : (j : ℕ) < 512 := by omega
    simp only [firstDraws, Check.Field.stream, dif_pos hj, e, Equiv.trans_apply, Equiv.arrowCongr_apply,
      Equiv.refl_apply, Function.comp_apply]
    have : (finCongr (by omega : n + (512 - n) = 512)).symm ⟨j, hj⟩ = Fin.castAdd (512 - n) j := Fin.ext rfl
    simp only [Fin.appendEquiv, Equiv.coe_fn_mk, this]
    exact Fin.append_left x.1 x.2 j
  rw [← unif_map_equiv e, PMF.map_comp]
  have : firstDraws F n ∘ e = Prod.fst := funext he
  rw [this, unif_prod, PMF.map_bind]
  simp only [PMF.map_comp, Function.comp_def]
  have hc : (fun a : Fin n → F.E => PMF.map (fun _ => a) (unif (Fin (512 - n) → F.E))) = PMF.pure := by
    funext a; exact PMF.map_const _ _
  rw [hc]; exact PMF.bind_pure _

theorem sizes : Sizes := by
  refine ⟨fun L ε r e t => families_shaped L ε r e t, fun f K hf hK => ?_, sizes_counts,
    fun F pr u v l₁ l₂ w st₁ pv pts hpr => ⟨field_level F pr u v l₁ l₂ w st₁ pv pts hpr, field_pair₁ F pr u l₁ w st₁ pts⟩,
    fun F ns hns => unif_firstDraws F _ (by have := (sizes_counts ns hns).2.2.2; omega),
    fun F x => ?_, fun F => ?_⟩
  · rw [laneShape_sum, laneShape_sum, dealerShape_sums.1, dealerShape_sums.2, signerShape_sums.1, signerShape_sums.2]
    simp only [maxSlots, cap] at hf hK ⊢
    constructor <;> nlinarith
  · rintro ⟨k, hk, hkx⟩
    apply x.2 ⟨k, hk⟩
    rw [← hkx]
    unfold Check.Field.nodes
    rw [dif_pos hk]
  · intro a ha b hb hab
    simp only [Set.mem_Iio] at ha hb
    simp only [Check.Field.nodes, dif_pos ha, dif_pos hb] at hab
    exact congrArg Fin.val (F.nd_inj hab)
end Nunatak.Engine.Facts
