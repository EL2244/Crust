import Rime.Mldsa87.Proof.Figures.SampBits
import Rime.Proof.Lemmas.Sampler.Joint

open scoped BigOperators
open Finset

namespace Rime.Mldsa87.Samp
open Rime.Lemmas.Sampler Rime.Mldsa87.Samp.Pool

variable (b1 b2 : Blk)

def Bg (g : Fin 60) : Blk := if (g : ℕ) < 28 then b1 else b2

abbrev Own (g : Fin 60) := (Fin 8 → Bool) × Bool × (Fin 36 → Bool) × (Fin (Bg b1 b2 g).m.sum → Bool)

def split {N : ℕ} (ω : Fin N → Bool) : (∀ g : Fin 60, Own b1 b2 g) × (Fin 357 → Bool) :=
  (fun g => (fun t => extB ω (60 * t + g), extB ω (480 + g), fun t => extB ω (540 + 60 * t + g),
      fun r => ladBit (extB ω) b1.m.sum g r),
    fun j => extB ω (2700 + j))

def fval (g : Fin 60) (a : Own b1 b2 g) (ℓ : Fin 60 → Bool) : ℤ :=
  val1 (Bg b1 b2 g) (numL 8 (extB a.1)) a.2.1 (numL 36 (extB a.2.2.1) * 2 ^ 60 + numL 60 (extB ℓ))
    (extB a.2.2.2)

def tieF (g : Fin 60) (a : Own b1 b2 g) : Bool :=
  decide ((numL 36 (extB a.2.2.1) : ℤ) = Int.fdiv ((Bg b1 b2 g).thr.getD (numL 8 (extB a.1)) 0) (2 ^ 60))

theorem bg_sum (g : Fin 60) : (Bg b1 b2 g).m.sum = if (g : ℕ) < 28 then b1.m.sum else b2.m.sum := by
  unfold Bg; split_ifs <;> rfl

theorem value_split {N : ℕ} (ω : Fin N → Bool) (g : Fin 60) :
    (value (extB ω) b1 b2 g).1 = fval b1 b2 g ((split b1 b2 ω).1 g) (loV g (split b1 b2 ω).2) := by
  rw [value_eq]
  unfold fval
  have hB : (if (g : ℕ) < 28 then b1 else b2) = Bg b1 b2 g := rfl
  rw [hB]
  have hidx : idxOf (extB ω) g = numL 8 (extB ((split b1 b2 ω).1 g).1) :=
    numL_congr fun t ht => by rw [extB_lt _ t ht]; rfl
  have hhi : hiOf (extB ω) g = numL 36 (extB ((split b1 b2 ω).1 g).2.2.1) :=
    numL_congr fun t ht => by rw [extB_lt _ t ht]; rfl
  have hlo : loOf (extB ω) g = numL 60 (extB (loV g (split b1 b2 ω).2)) := by
    refine numL_congr fun t ht => ?_
    rw [extB_lt _ t ht]
    show xor (xor (extB ω (2700 + t)) (extB ω (2760 + g + t))) (extB ω (2879 + 2 * g + t)) =
      xor (xor (extB ω (2700 + t)) (extB ω (2700 + (60 + g + t)))) (extB ω (2700 + (179 + 2 * g + t)))
    rw [show 2700 + (60 + (g : ℕ) + t) = 2760 + g + t by omega,
      show 2700 + (179 + 2 * (g : ℕ) + t) = 2879 + 2 * g + t by omega]
  have hlad : ladSum (Bg b1 b2 g).m (ladBit (extB ω) b1.m.sum g) =
      ladSum (Bg b1 b2 g).m (extB ((split b1 b2 ω).1 g).2.2.2) :=
    ladSum_congr _ fun r hr => by rw [extB_lt _ r hr]; rfl
  rw [hidx, hhi, hlo]
  unfold val1
  rw [hlad]
  rfl

theorem tie_split {N : ℕ} (ω : Fin N → Bool) (g : Fin 60) :
    (value (extB ω) b1 b2 g).2 = tieF b1 b2 g ((split b1 b2 ω).1 g) := by
  have hidx : idxOf (extB ω) g = numL 8 (extB ((split b1 b2 ω).1 g).1) :=
    numL_congr fun t ht => by rw [extB_lt _ t ht]; rfl
  have hhi : hiOf (extB ω) g = numL 36 (extB ((split b1 b2 ω).1 g).2.2.1) :=
    numL_congr fun t ht => by rw [extB_lt _ t ht]; rfl
  simp only [value, tieF]
  rw [← hidx, ← hhi]
  rfl

theorem split_injective : Function.Injective (split b1 b2 (N := strBits b1 b2)) := by
  intro ω ω' h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  funext i
  rw [← extB_fin ω i, ← extB_fin ω' i]
  have hi : (i : ℕ) < 3057 + 28 * b1.m.sum + 32 * b2.m.sum := i.isLt
  by_cases c1 : (i : ℕ) < 480
  · have := congrFun (congrArg Prod.fst (congrFun h1 ⟨i % 60, by omega⟩)) ⟨i / 60, by omega⟩
    simp only [split] at this
    rwa [show 60 * ((i : ℕ) / 60) + (i : ℕ) % 60 = i from Nat.div_add_mod _ _] at this
  by_cases c2 : (i : ℕ) < 540
  · have := congrArg (fun x => x.2.1) (congrFun h1 ⟨i - 480, by omega⟩)
    simp only [split] at this
    rwa [show 480 + ((i : ℕ) - 480) = i by omega] at this
  by_cases c3 : (i : ℕ) < 2700
  · have := congrFun (congrArg (fun x => x.2.2.1) (congrFun h1 ⟨(i - 540) % 60, by omega⟩))
      ⟨(i - 540) / 60, by omega⟩
    simp only [split] at this
    rwa [show 540 + 60 * (((i : ℕ) - 540) / 60) + ((i : ℕ) - 540) % 60 = i by
      have := Nat.div_add_mod ((i : ℕ) - 540) 60; omega] at this
  by_cases c4 : (i : ℕ) < 3057
  · have := congrFun h2 ⟨i - 2700, by omega⟩
    simp only [split] at this
    rwa [show 2700 + ((i : ℕ) - 2700) = i by omega] at this
  by_cases c5 : (i : ℕ) < 3057 + 28 * b1.m.sum
  · let g : Fin 60 := ⟨(i - 3057) % 28, by omega⟩
    have hg : (g : ℕ) < 28 := by show ((i : ℕ) - 3057) % 28 < 28; omega
    have hr : ((i : ℕ) - 3057) / 28 < (Bg b1 b2 g).m.sum := by
      rw [bg_sum, if_pos hg]
      have := Nat.div_add_mod ((i : ℕ) - 3057) 28
      omega
    have := congrFun (congrArg (fun x => x.2.2.2) (congrFun h1 g)) ⟨_, hr⟩
    simp only [split, ladBit, if_pos hg] at this
    rwa [show 3057 + 28 * (((i : ℕ) - 3057) / 28) + ((i : ℕ) - 3057) % 28 = i by
      have := Nat.div_add_mod ((i : ℕ) - 3057) 28; omega] at this
  · let g : Fin 60 := ⟨28 + (i - 3057 - 28 * b1.m.sum) % 32, by omega⟩
    have hg : ¬ (g : ℕ) < 28 := by show ¬ (28 + ((i : ℕ) - 3057 - 28 * b1.m.sum) % 32 < 28); omega
    have hr : ((i : ℕ) - 3057 - 28 * b1.m.sum) / 32 < (Bg b1 b2 g).m.sum := by
      rw [bg_sum, if_neg hg]
      have := Nat.div_add_mod ((i : ℕ) - 3057 - 28 * b1.m.sum) 32
      omega
    have := congrFun (congrArg (fun x => x.2.2.2) (congrFun h1 g)) ⟨_, hr⟩
    simp only [split, ladBit, if_neg hg] at this
    rwa [show 3057 + 28 * b1.m.sum + 32 * (((i : ℕ) - 3057 - 28 * b1.m.sum) / 32)
        + (28 + ((i : ℕ) - 3057 - 28 * b1.m.sum) % 32) - 28 = i by
      have := Nat.div_add_mod ((i : ℕ) - 3057 - 28 * b1.m.sum) 32; omega] at this

theorem sum_bg : ∑ g : Fin 60, (Bg b1 b2 g).m.sum = 28 * b1.m.sum + 32 * b2.m.sum := by
  simp only [bg_sum]
  rw [Fin.sum_univ_eq_sum_range (fun n => if n < 28 then b1.m.sum else b2.m.sum) 60,
    show 60 = 28 + 32 from rfl, Finset.sum_range_add]
  rw [Finset.sum_congr rfl (fun k hk => if_pos (Finset.mem_range.1 hk)),
    Finset.sum_congr rfl (fun k _ => if_neg (show ¬ (28 + k < 28) by omega))]
  simp [Finset.sum_const, Finset.card_range, mul_comm]

theorem card_own (g : Fin 60) : Fintype.card (Own b1 b2 g) = 2 ^ (45 + (Bg b1 b2 g).m.sum) := by
  simp only [Own, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [pow_add, show (45 : ℕ) = 8 + 1 + 36 by rfl, pow_add, pow_add]
  ring

theorem card_allOwn : Fintype.card (∀ g : Fin 60, Own b1 b2 g) = 2 ^ (2700 + 28 * b1.m.sum + 32 * b2.m.sum) := by
  rw [Fintype.card_pi]
  simp only [card_own]
  rw [Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib, sum_bg]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring_nf

theorem split_bijective : Function.Bijective (split b1 b2 (N := strBits b1 b2)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨split_injective b1 b2, ?_⟩
  rw [Fintype.card_prod, card_allOwn, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, Fintype.card_fin, ← pow_add, strBits]
  congr 1
  ring

noncomputable def splitEquiv : (Fin (strBits b1 b2) → Bool) ≃ (∀ g : Fin 60, Own b1 b2 g) × (Fin 357 → Bool) :=
  Equiv.ofBijective _ (split_bijective b1 b2)

def tset (a : ∀ g : Fin 60, Own b1 b2 g) : Finset (Fin 60) := univ.filter fun g => tieF b1 b2 g (a g) = true

theorem ties_split {N : ℕ} (ω : Fin N → Bool) : ties (extB ω) b1 b2 = (tset b1 b2 (split b1 b2 ω).1).card := by
  unfold ties tset
  rw [list_filter_len, Finset.card_filter, ← Fin.sum_univ_eq_sum_range (fun i => if (value (extB ω) b1 b2 i).2 then 1 else 0) 60]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [tie_split]

end Rime.Mldsa87.Samp
