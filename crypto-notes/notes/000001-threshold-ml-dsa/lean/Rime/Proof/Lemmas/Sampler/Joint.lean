import Rime.Proof.Lemmas.Sampler.Pool

open scoped BigOperators
open Finset

namespace Rime.Lemmas.Sampler
open Rime.Lemmas.Sampler.Pool

def numL (k : ℕ) (f : ℕ → Bool) : ℕ := ((List.range k).map fun t => if f t then 2 ^ t else 0).sum

theorem numL_congr {k : ℕ} {f f' : ℕ → Bool} (h : ∀ t < k, f t = f' t) : numL k f = numL k f' := by
  unfold numL
  congr 1
  refine List.map_congr_left fun t ht => ?_
  rw [h t (List.mem_range.1 ht)]

theorem numL_lt (k : ℕ) (f : ℕ → Bool) : numL k f < 2 ^ k := bitsum_lt f k

theorem list_range_sum_j {M : Type*} [AddCommMonoid M] (k : ℕ) (f : ℕ → M) :
    ((List.range k).map f).sum = ∑ i ∈ Finset.range k, f i := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]; simp

theorem numL_extB (k : ℕ) (v : Fin k → Bool) :
    numL k (extB v) = (finFunctionFinEquiv (fun i => finTwoEquiv.symm (v i)) : ℕ) := by
  rw [numL, list_range_sum_j, finFunctionFinEquiv_apply, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [extB, dif_pos i.isLt]
  cases v i <;> simp [finTwoEquiv]

theorem numL_extB_inj (k : ℕ) : Function.Injective fun v : Fin k → Bool => numL k (extB v) := by
  intro v w h
  simp only [numL_extB] at h
  have := finFunctionFinEquiv.injective (Fin.ext h)
  funext i
  have := congrFun this i
  exact finTwoEquiv.symm.injective this

theorem extB_lt {M : ℕ} (v : Fin M → Bool) (t : ℕ) (h : t < M) : extB v t = v ⟨t, h⟩ := by
  simp [extB, h]

theorem take_sum_add_lt (m : List ℕ) (l i : ℕ) (hl : l < m.length) (hi : i < m.getD l 0) :
    (m.take l).sum + i < m.sum := by
  have h1 : (m.take l).sum + (m.drop l).sum = m.sum := List.sum_take_add_sum_drop m l
  have h2 : m.getD l 0 ≤ (m.drop l).sum := by
    rw [List.getD_eq_getElem _ _ hl]
    rw [List.drop_eq_getElem_cons hl, List.sum_cons]
    omega
  omega

theorem ladSum_congr (m : List ℕ) {f f' : ℕ → Bool} (h : ∀ r < m.sum, f r = f' r) :
    ladSum m f = ladSum m f' := by
  unfold ladSum
  congr 1
  refine List.map_congr_left fun l hl => ?_
  congr 2
  refine List.map_congr_left fun i hi => ?_
  rw [h _ (take_sum_add_lt m l i (List.mem_range.1 hl) (List.mem_range.1 hi))]

variable (b1 b2 : Blk)

def Bg (g : Fin 44) : Blk := if (g : ℕ) < 20 then b1 else b2

abbrev Own (g : Fin 44) := (Fin 8 → Bool) × Bool × (Fin 36 → Bool) × (Fin (Bg b1 b2 g).m.sum → Bool)

def split {N : ℕ} (ω : Fin N → Bool) : (∀ g : Fin 44, Own b1 b2 g) × (Fin 309 → Bool) :=
  (fun g => (fun t => extB ω (44 * t + g), extB ω (352 + g), fun t => extB ω (396 + 44 * t + g),
      fun r => ladBit (extB ω) b1.m.sum g r),
    fun j => extB ω (1980 + j))

def fval (g : Fin 44) (a : Own b1 b2 g) (ℓ : Fin 60 → Bool) : ℤ :=
  val1 (Bg b1 b2 g) (numL 8 (extB a.1)) a.2.1 (numL 36 (extB a.2.2.1) * 2 ^ 60 + numL 60 (extB ℓ))
    (extB a.2.2.2)

def tieF (g : Fin 44) (a : Own b1 b2 g) : Bool :=
  decide ((numL 36 (extB a.2.2.1) : ℤ) = Int.fdiv ((Bg b1 b2 g).thr.getD (numL 8 (extB a.1)) 0) (2 ^ 60))

theorem bg_sum (g : Fin 44) : (Bg b1 b2 g).m.sum = if (g : ℕ) < 20 then b1.m.sum else b2.m.sum := by
  unfold Bg; split_ifs <;> rfl

theorem value_split {N : ℕ} (ω : Fin N → Bool) (g : Fin 44) :
    (value (extB ω) b1 b2 g).1 = fval b1 b2 g ((split b1 b2 ω).1 g) (loV g (split b1 b2 ω).2) := by
  rw [value_eq]
  unfold fval
  have hB : (if (g : ℕ) < 20 then b1 else b2) = Bg b1 b2 g := rfl
  rw [hB]
  have hidx : idxOf (extB ω) g = numL 8 (extB ((split b1 b2 ω).1 g).1) :=
    numL_congr fun t ht => by rw [extB_lt _ t ht]; rfl
  have hhi : hiOf (extB ω) g = numL 36 (extB ((split b1 b2 ω).1 g).2.2.1) :=
    numL_congr fun t ht => by rw [extB_lt _ t ht]; rfl
  have hlo : loOf (extB ω) g = numL 60 (extB (loV g (split b1 b2 ω).2)) := by
    refine numL_congr fun t ht => ?_
    rw [extB_lt _ t ht]
    show xor (xor (extB ω (1980 + t)) (extB ω (2040 + g + t))) (extB ω (2143 + 2 * g + t)) =
      xor (xor (extB ω (1980 + t)) (extB ω (1980 + (60 + g + t)))) (extB ω (1980 + (163 + 2 * g + t)))
    rw [show 1980 + (60 + (g : ℕ) + t) = 2040 + g + t by omega,
      show 1980 + (163 + 2 * (g : ℕ) + t) = 2143 + 2 * g + t by omega]
  have hlad : ladSum (Bg b1 b2 g).m (ladBit (extB ω) b1.m.sum g) =
      ladSum (Bg b1 b2 g).m (extB ((split b1 b2 ω).1 g).2.2.2) :=
    ladSum_congr _ fun r hr => by rw [extB_lt _ r hr]; rfl
  rw [hidx, hhi, hlo]
  unfold val1
  rw [hlad]
  rfl

theorem tie_split {N : ℕ} (ω : Fin N → Bool) (g : Fin 44) :
    (value (extB ω) b1 b2 g).2 = tieF b1 b2 g ((split b1 b2 ω).1 g) := by
  have hidx : idxOf (extB ω) g = numL 8 (extB ((split b1 b2 ω).1 g).1) :=
    numL_congr fun t ht => by rw [extB_lt _ t ht]; rfl
  have hhi : hiOf (extB ω) g = numL 36 (extB ((split b1 b2 ω).1 g).2.2.1) :=
    numL_congr fun t ht => by rw [extB_lt _ t ht]; rfl
  simp only [value, tieF]
  rw [← hidx, ← hhi]
  rfl

theorem extB_fin {N : ℕ} (ω : Fin N → Bool) (i : Fin N) : extB ω i = ω i := by simp [extB]

theorem split_injective : Function.Injective (split b1 b2 (N := strBits b1 b2)) := by
  intro ω ω' h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  funext i
  rw [← extB_fin ω i, ← extB_fin ω' i]
  have hi : (i : ℕ) < 2289 + 20 * b1.m.sum + 24 * b2.m.sum := i.isLt
  by_cases c1 : (i : ℕ) < 352
  · have := congrFun (congrArg Prod.fst (congrFun h1 ⟨i % 44, by omega⟩)) ⟨i / 44, by omega⟩
    simp only [split] at this
    rwa [show 44 * ((i : ℕ) / 44) + (i : ℕ) % 44 = i from Nat.div_add_mod _ _] at this
  by_cases c2 : (i : ℕ) < 396
  · have := congrArg (fun x => x.2.1) (congrFun h1 ⟨i - 352, by omega⟩)
    simp only [split] at this
    rwa [show 352 + ((i : ℕ) - 352) = i by omega] at this
  by_cases c3 : (i : ℕ) < 1980
  · have := congrFun (congrArg (fun x => x.2.2.1) (congrFun h1 ⟨(i - 396) % 44, by omega⟩))
      ⟨(i - 396) / 44, by omega⟩
    simp only [split] at this
    rwa [show 396 + 44 * (((i : ℕ) - 396) / 44) + ((i : ℕ) - 396) % 44 = i by
      have := Nat.div_add_mod ((i : ℕ) - 396) 44; omega] at this
  by_cases c4 : (i : ℕ) < 2289
  · have := congrFun h2 ⟨i - 1980, by omega⟩
    simp only [split] at this
    rwa [show 1980 + ((i : ℕ) - 1980) = i by omega] at this
  by_cases c5 : (i : ℕ) < 2289 + 20 * b1.m.sum
  · let g : Fin 44 := ⟨(i - 2289) % 20, by omega⟩
    have hg : (g : ℕ) < 20 := by show ((i : ℕ) - 2289) % 20 < 20; omega
    have hr : ((i : ℕ) - 2289) / 20 < (Bg b1 b2 g).m.sum := by
      rw [bg_sum, if_pos hg]
      have := Nat.div_add_mod ((i : ℕ) - 2289) 20
      omega
    have := congrFun (congrArg (fun x => x.2.2.2) (congrFun h1 g)) ⟨_, hr⟩
    simp only [split, ladBit, if_pos hg] at this
    rwa [show 2289 + 20 * (((i : ℕ) - 2289) / 20) + ((i : ℕ) - 2289) % 20 = i by
      have := Nat.div_add_mod ((i : ℕ) - 2289) 20; omega] at this
  · let g : Fin 44 := ⟨20 + (i - 2289 - 20 * b1.m.sum) % 24, by omega⟩
    have hg : ¬ (g : ℕ) < 20 := by show ¬ (20 + ((i : ℕ) - 2289 - 20 * b1.m.sum) % 24 < 20); omega
    have hr : ((i : ℕ) - 2289 - 20 * b1.m.sum) / 24 < (Bg b1 b2 g).m.sum := by
      rw [bg_sum, if_neg hg]
      have := Nat.div_add_mod ((i : ℕ) - 2289 - 20 * b1.m.sum) 24
      omega
    have := congrFun (congrArg (fun x => x.2.2.2) (congrFun h1 g)) ⟨_, hr⟩
    simp only [split, ladBit, if_neg hg] at this
    rwa [show 2289 + 20 * b1.m.sum + 24 * (((i : ℕ) - 2289 - 20 * b1.m.sum) / 24)
        + (20 + ((i : ℕ) - 2289 - 20 * b1.m.sum) % 24) - 20 = i by
      have := Nat.div_add_mod ((i : ℕ) - 2289 - 20 * b1.m.sum) 24; omega] at this

theorem sum_bg : ∑ g : Fin 44, (Bg b1 b2 g).m.sum = 20 * b1.m.sum + 24 * b2.m.sum := by
  simp only [bg_sum]
  rw [Fin.sum_univ_eq_sum_range (fun n => if n < 20 then b1.m.sum else b2.m.sum) 44,
    show 44 = 20 + 24 from rfl, Finset.sum_range_add]
  rw [Finset.sum_congr rfl (fun k hk => if_pos (Finset.mem_range.1 hk)),
    Finset.sum_congr rfl (fun k _ => if_neg (show ¬ (20 + k < 20) by omega))]
  simp [Finset.sum_const, Finset.card_range, mul_comm]

theorem card_own (g : Fin 44) : Fintype.card (Own b1 b2 g) = 2 ^ (45 + (Bg b1 b2 g).m.sum) := by
  simp only [Own, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [pow_add, show (45 : ℕ) = 8 + 1 + 36 by rfl, pow_add, pow_add]
  ring

theorem card_allOwn : Fintype.card (∀ g : Fin 44, Own b1 b2 g) = 2 ^ (1980 + 20 * b1.m.sum + 24 * b2.m.sum) := by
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

noncomputable def splitEquiv : (Fin (strBits b1 b2) → Bool) ≃ (∀ g : Fin 44, Own b1 b2 g) × (Fin 309 → Bool) :=
  Equiv.ofBijective _ (split_bijective b1 b2)

def tset (a : ∀ g : Fin 44, Own b1 b2 g) : Finset (Fin 44) := univ.filter fun g => tieF b1 b2 g (a g) = true

theorem list_filter_len (p : ℕ → Bool) (n : ℕ) :
    ((List.range n).filter p).length = ∑ i ∈ Finset.range n, if p i then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, List.length_append, ih, Finset.sum_range_succ]
    cases h : p n <;> simp [h]

theorem ties_split {N : ℕ} (ω : Fin N → Bool) : ties (extB ω) b1 b2 = (tset b1 b2 (split b1 b2 ω).1).card := by
  unfold ties tset
  rw [list_filter_len, Finset.card_filter, ← Fin.sum_univ_eq_sum_range (fun i => if (value (extB ω) b1 b2 i).2 then 1 else 0) 44]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [tie_split]

theorem cond_indep {hi lo lo' : ℕ} (thr : ℤ) (hlo : lo < 2 ^ 60) (hlo' : lo' < 2 ^ 60)
    (h : (hi : ℤ) ≠ Int.fdiv thr (2 ^ 60)) :
    (((hi * 2 ^ 60 + lo : ℕ) : ℤ) < thr ↔ ((hi * 2 ^ 60 + lo' : ℕ) : ℤ) < thr) := by
  rw [Int.fdiv_eq_ediv_of_nonneg _ (by positivity)] at h
  have h1 := Int.mul_ediv_add_emod thr (2 ^ 60)
  have h2 := Int.emod_nonneg thr (by norm_num : (2 : ℤ) ^ 60 ≠ 0)
  have h3 := Int.emod_lt_of_pos thr (by norm_num : (0 : ℤ) < 2 ^ 60)
  push_cast
  have e : (2 : ℤ) ^ 60 = 1152921504606846976 := by norm_num
  have e' : (2 : ℕ) ^ 60 = 1152921504606846976 := by norm_num
  rw [e'] at hlo hlo'
  rw [e] at h h1 h2 h3
  omega

theorem fval_const (g : Fin 44) (a : Own b1 b2 g) (h : tieF b1 b2 g a = false) (ℓ ℓ' : Fin 60 → Bool) :
    fval b1 b2 g a ℓ = fval b1 b2 g a ℓ' := by
  have hl := numL_lt 60 (extB ℓ)
  have hl' := numL_lt 60 (extB ℓ')
  have hne : ((numL 36 (extB a.2.2.1) : ℕ) : ℤ) ≠
      Int.fdiv ((Bg b1 b2 g).thr.getD (numL 8 (extB a.1)) 0) (2 ^ 60) := by
    intro e
    unfold tieF at h
    rw [decide_eq_false_iff_not] at h
    exact h e
  have hm : magOf (Bg b1 b2 g) (numL 8 (extB a.1)) (numL 36 (extB a.2.2.1)) (numL 60 (extB ℓ)) =
      magOf (Bg b1 b2 g) (numL 8 (extB a.1)) (numL 36 (extB a.2.2.1)) (numL 60 (extB ℓ')) := by
    unfold magOf
    by_cases hc : (((numL 36 (extB a.2.2.1)) * 2 ^ 60 + numL 60 (extB ℓ) : ℕ) : ℤ) <
        (Bg b1 b2 g).thr.getD (numL 8 (extB a.1)) 0
    · rw [if_pos hc, if_pos ((cond_indep _ hl hl' hne).1 hc)]
    · rw [if_neg hc, if_neg (fun h' => hc ((cond_indep _ hl hl' hne).2 h'))]
  unfold fval val1
  rw [div_split hl, mod_split hl, div_split hl', mod_split hl', hm]

def cnt (g : Fin 44) (a : Own b1 b2 g) (y : ℤ) : ℕ := (univ.filter fun ℓ : Fin 60 → Bool => fval b1 b2 g a ℓ = y).card

theorem per_a (x : ℕ → ℤ) (a : ∀ g : Fin 44, Own b1 b2 g) (hT : (tset b1 b2 a).card ≤ 3) :
    (univ.filter fun p : Fin 309 → Bool => ∀ g : Fin 44, fval b1 b2 g (a g) (loV g p) = x g).card * 2 ^ 2640 ≤
      2 ^ 309 * ∏ g : Fin 44, cnt b1 b2 g (a g) (x g) := by
  classical
  set T := tset b1 b2 a with hTdef
  let ℓ0 : Fin 60 → Bool := fun _ => false
  by_cases hA : ∃ g, g ∉ T ∧ fval b1 b2 g (a g) ℓ0 ≠ x g
  · obtain ⟨g, hgT, hne⟩ := hA
    have hz : (univ.filter fun p : Fin 309 → Bool => ∀ g : Fin 44, fval b1 b2 g (a g) (loV g p) = x g) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro p _ hp
      apply hne
      have htie : tieF b1 b2 g (a g) = false := by
        simpa [T, tset] using hgT
      rw [fval_const b1 b2 g (a g) htie ℓ0 (loV g p)]
      exact hp g
    rw [hz, Finset.card_empty, zero_mul]
    exact Nat.zero_le _
  · push_neg at hA
    let S : Fin 44 → Finset (Fin 60 → Bool) := fun g => univ.filter fun ℓ => fval b1 b2 g (a g) ℓ = x g
    have hset : (univ.filter fun p : Fin 309 → Bool => ∀ g : Fin 44, fval b1 b2 g (a g) (loV g p) = x g) =
        univ.filter fun p => ∀ g ∈ T, loV g p ∈ S g := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S]
      constructor
      · intro h g _; exact h g
      · intro h g
        by_cases hg : g ∈ T
        · exact h g hg
        · have htie : tieF b1 b2 g (a g) = false := by simpa [T, tset] using hg
          rw [fval_const b1 b2 g (a g) htie _ ℓ0]
          exact hA g hg
    have hout : ∀ g ∉ T, cnt b1 b2 g (a g) (x g) = 2 ^ 60 := by
      intro g hg
      have htie : tieF b1 b2 g (a g) = false := by simpa [T, tset] using hg
      unfold cnt
      rw [Finset.filter_true_of_mem (fun ℓ _ => (fval_const b1 b2 g (a g) htie ℓ ℓ0).trans (hA g hg)),
        Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    rw [hset, pool_sets T hT S]
    rw [← Finset.prod_filter_mul_prod_filter_not univ (fun g => g ∈ T)]
    have hin : (univ.filter fun g => g ∈ T) = T := by ext g; simp
    rw [hin, Finset.prod_congr rfl (fun g hg => hout g (Finset.mem_filter.1 hg).2), Finset.prod_const]
    have hcard : (univ.filter fun g => g ∉ T).card = 44 - T.card := by
      have := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin 44))) (fun g => g ∈ T)
      rw [hin, Finset.card_univ, Fintype.card_fin] at this
      omega
    rw [hcard]
    have hS : ∏ g ∈ T, (S g).card = ∏ g ∈ T, cnt b1 b2 g (a g) (x g) := rfl
    rw [hS]
    have e : 2 ^ (309 - 60 * T.card) * 2 ^ 2640 = 2 ^ 309 * (2 ^ 60) ^ (44 - T.card) := by
      rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
    have key : ∀ A B C D P : ℕ, A * B = C * D → A * P * B ≤ C * (P * D) := by
      intro A B C D P h
      calc A * P * B = (A * B) * P := by ring
        _ = (C * D) * P := by rw [h]
        _ = C * (P * D) := by ring
        _ ≤ C * (P * D) := le_rfl
    exact key _ _ _ _ _ e

theorem u_lt (hi lo : ℕ) (hh : hi < 2 ^ 36) (hl : lo < 2 ^ 60) : hi * 2 ^ 60 + lo < 2 ^ 96 := by
  have e1 : (2 : ℕ) ^ 96 = 2 ^ 36 * 2 ^ 60 := by rw [← pow_add]
  rw [e1]
  calc hi * 2 ^ 60 + lo < hi * 2 ^ 60 + 2 ^ 60 := by omega
    _ = (hi + 1) * 2 ^ 60 := by ring
    _ ≤ 2 ^ 36 * 2 ^ 60 := Nat.mul_le_mul_right _ (by omega)

def toInput (g : Fin 44) (z : Own b1 b2 g × (Fin 60 → Bool)) :
    Fin 256 × Bool × Fin (2 ^ 96) × (Fin (Bg b1 b2 g).m.sum → Bool) :=
  (⟨numL 8 (extB z.1.1), numL_lt 8 _⟩, z.1.2.1,
    ⟨numL 36 (extB z.1.2.2.1) * 2 ^ 60 + numL 60 (extB z.2), u_lt _ _ (numL_lt 36 _) (numL_lt 60 _)⟩, z.1.2.2.2)

set_option maxRecDepth 20000 in
theorem toInput_bijective (g : Fin 44) : Function.Bijective (toInput b1 b2 g) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · rintro ⟨⟨ib, s, hb, lb⟩, ℓ⟩ ⟨⟨ib', s', hb', lb'⟩, ℓ'⟩ h
    simp only [toInput, Prod.mk.injEq, Fin.mk.injEq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    have hl := numL_lt 60 (extB ℓ)
    have hl' := numL_lt 60 (extB ℓ')
    have e1 : numL 36 (extB hb) = numL 36 (extB hb') := by
      rw [← div_split (hi := numL 36 (extB hb)) hl, ← div_split (hi := numL 36 (extB hb')) hl', h3]
    have e2 : numL 60 (extB ℓ) = numL 60 (extB ℓ') := by
      rw [← mod_split (hi := numL 36 (extB hb)) hl, ← mod_split (hi := numL 36 (extB hb')) hl', h3]
    rw [numL_extB_inj 8 h1, h2, numL_extB_inj 36 e1, h4, numL_extB_inj 60 e2]
  · simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Own]
    rw [show (2 : ℕ) ^ 96 = 2 ^ 36 * 2 ^ 60 by rw [← pow_add], show (256 : ℕ) = 2 ^ 8 by norm_num]
    ring

omit b1 b2 in
theorem sum_card_filter {α β : Type*} [Fintype α] [Fintype β] (P : α → β → Prop) [∀ a b, Decidable (P a b)] :
    ∑ a, (univ.filter fun b => P a b).card = (univ.filter fun z : α × β => P z.1 z.2).card := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.card_filter]

set_option maxRecDepth 40000 in
theorem sum_cnt (g : Fin 44) (y : ℤ) : ∑ a : Own b1 b2 g, cnt b1 b2 g a y = valCount (Bg b1 b2 g) y := by
  have h1 : ∑ a : Own b1 b2 g, cnt b1 b2 g a y =
      (univ.filter fun z : Own b1 b2 g × (Fin 60 → Bool) => fval b1 b2 g z.1 z.2 = y).card :=
    sum_card_filter (fun a ℓ => fval b1 b2 g a ℓ = y)
  rw [h1, valCount]
  apply Finset.card_equiv (Equiv.ofBijective _ (toInput_bijective b1 b2 g))
  intro z
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

theorem joint_count (x : ℕ → ℤ) :
    (univ.filter fun ω : Fin (strBits b1 b2) → Bool =>
        (∀ g ∈ Finset.range 44, (value (extB ω) b1 b2 g).1 = x g) ∧ ties (extB ω) b1 b2 ≤ 3).card * 2 ^ 2640
      ≤ 2 ^ 309 * ∏ g : Fin 44, valCount (Bg b1 b2 g) (x g) := by
  let Q : (∀ g : Fin 44, Own b1 b2 g) × (Fin 309 → Bool) → Prop := fun z =>
    (∀ g : Fin 44, fval b1 b2 g (z.1 g) (loV g z.2) = x g) ∧ (tset b1 b2 z.1).card ≤ 3
  have hQ : (univ.filter fun ω : Fin (strBits b1 b2) → Bool =>
        (∀ g ∈ Finset.range 44, (value (extB ω) b1 b2 g).1 = x g) ∧ ties (extB ω) b1 b2 ≤ 3).card =
      (univ.filter Q).card := by
    apply Finset.card_equiv (splitEquiv b1 b2)
    intro ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Q, splitEquiv, Equiv.ofBijective_apply,
      ← ties_split, ← value_split]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun g => h1 g (Finset.mem_range.2 g.isLt), h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun g hg => h1 ⟨g, Finset.mem_range.1 hg⟩, h2⟩
  have hsum : (univ.filter Q).card = ∑ a : ∀ g : Fin 44, Own b1 b2 g,
      (univ.filter fun p : Fin 309 → Bool => Q (a, p)).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.card_filter]
  have hper : ∀ a : ∀ g : Fin 44, Own b1 b2 g,
      (univ.filter fun p : Fin 309 → Bool => Q (a, p)).card * 2 ^ 2640 ≤
        2 ^ 309 * ∏ g : Fin 44, cnt b1 b2 g (a g) (x g) := by
    intro a
    by_cases hT : (tset b1 b2 a).card ≤ 3
    · have : (univ.filter fun p : Fin 309 → Bool => Q (a, p)) =
          univ.filter fun p : Fin 309 → Bool => ∀ g : Fin 44, fval b1 b2 g (a g) (loV g p) = x g := by
        ext p; simp [Q, hT]
      rw [this]
      exact per_a b1 b2 x a hT
    · have : (univ.filter fun p : Fin 309 → Bool => Q (a, p)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro p _ h; exact hT h.2
      rw [this, Finset.card_empty, zero_mul]; exact Nat.zero_le _
  rw [hQ, hsum, Finset.sum_mul]
  calc ∑ a : ∀ g : Fin 44, Own b1 b2 g, (univ.filter fun p : Fin 309 → Bool => Q (a, p)).card * 2 ^ 2640
      ≤ ∑ a : ∀ g : Fin 44, Own b1 b2 g, 2 ^ 309 * ∏ g : Fin 44, cnt b1 b2 g (a g) (x g) :=
        Finset.sum_le_sum fun a _ => hper a
    _ = 2 ^ 309 * ∏ g : Fin 44, ∑ a : Own b1 b2 g, cnt b1 b2 g a (x g) := by
        rw [← Finset.mul_sum, Finset.prod_univ_sum (fun _ => univ), Fintype.piFinset_univ]
    _ = 2 ^ 309 * ∏ g : Fin 44, valCount (Bg b1 b2 g) (x g) := by
        simp only [sum_cnt]

set_option maxRecDepth 40000 in
theorem joint_le : JointLe b1 b2 := by
  intro x
  have hc := joint_count b1 b2 x
  have hden : ∏ g : Fin 44, (2 : ℝ) ^ (105 + (Bg b1 b2 g).m.sum) =
      2 ^ (4620 + 20 * b1.m.sum + 24 * b2.m.sum) := by
    rw [Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib, sum_bg]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    congr 1
    omega
  have hprod : ∏ g ∈ Finset.range 44, PV (if g < 20 then b1 else b2) (x g) =
      (∏ g : Fin 44, (valCount (Bg b1 b2 g) (x g) : ℝ)) / 2 ^ (4620 + 20 * b1.m.sum + 24 * b2.m.sum) := by
    rw [← Fin.prod_univ_eq_prod_range (fun g => PV (if g < 20 then b1 else b2) (x g)) 44, ← hden,
      ← Finset.prod_div_distrib]
    rfl
  rw [hprod, div_le_div_iff₀ (by positivity) (by positivity), ← Nat.cast_prod]
  generalize (univ.filter fun ω : Fin (strBits b1 b2) → Bool =>
    (∀ g ∈ Finset.range 44, (value (extB ω) b1 b2 g).1 = x g) ∧ ties (extB ω) b1 b2 ≤ 3).card = q at hc ⊢
  generalize (∏ g : Fin 44, valCount (Bg b1 b2 g) (x g)) = V at hc ⊢
  have key : q * 2 ^ (4620 + 20 * b1.m.sum + 24 * b2.m.sum) ≤ V * 2 ^ strBits b1 b2 := by
    calc q * 2 ^ (4620 + 20 * b1.m.sum + 24 * b2.m.sum)
        = (q * 2 ^ 2640) * 2 ^ (1980 + 20 * b1.m.sum + 24 * b2.m.sum) := by
          rw [mul_assoc, ← pow_add]; congr 2; omega
      _ ≤ (2 ^ 309 * V) * 2 ^ (1980 + 20 * b1.m.sum + 24 * b2.m.sum) := Nat.mul_le_mul_right _ hc
      _ = V * 2 ^ strBits b1 b2 := by
          rw [mul_comm (2 ^ 309) V, mul_assoc, ← pow_add, strBits]; congr 2; omega
  exact_mod_cast key

end Rime.Lemmas.Sampler
