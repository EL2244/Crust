import Rime.Mldsa87.Proof.Figures.SampPool
import Rime.Mldsa87.Proof.SampDefs
import Rime.Proof.Lemmas.Sampler.WAllMain

open scoped BigOperators
open Finset

namespace Rime.Mldsa87.Samp.Pool
open Rime.Lemmas.Sampler.Pool (bz boolZ bz_xor bz_inj)

def loV (g : Fin 60) (p : Fin 357 → Bool) : Fin 60 → Bool :=
  fun t => xor (xor (p (iA t)) (p (iS g t))) (p (iT g t))

theorem bz_loV (g : Fin 60) (p : Fin 357 → Bool) (t : Fin 60) :
    bz (loV g p t) = L g (fun j => bz (p j)) t := by
  simp only [loV, bz_xor, L, LinearMap.coe_mk, AddHom.coe_mk]

theorem pool_uniform (T : Finset (Fin 60)) (hT : T.card ≤ 3) (y : Fin 60 → Fin 60 → Bool) :
    (univ.filter fun p : Fin 357 → Bool => ∀ g ∈ T, loV g p = y g).card = 2 ^ (357 - 60 * T.card) := by
  classical
  let e : (Fin 357 → Bool) ≃ (Fin 357 → ZMod 2) := Equiv.arrowCongr (Equiv.refl _) boolZ
  let yz : T → Fin 60 → ZMod 2 := fun g t => bz (y g.1 t)
  rw [← LT_fiber T hT yz]
  apply Finset.card_equiv e
  intro p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    funext g t
    simp only [LT, LinearMap.pi_apply, yz]
    rw [← h g.1 g.2]
    exact (bz_loV g.1 p t).symm
  · intro h g hg
    funext t
    apply bz_inj
    have := congrFun (congrFun h ⟨g, hg⟩) t
    simp only [LT, LinearMap.pi_apply, yz] at this
    rw [bz_loV]
    exact this

set_option maxRecDepth 20000 in
theorem pool_sets (T : Finset (Fin 60)) (hT : T.card ≤ 3) (S : Fin 60 → Finset (Fin 60 → Bool)) :
    (univ.filter fun p : Fin 357 → Bool => ∀ g ∈ T, loV g p ∈ S g).card =
      2 ^ (357 - 60 * T.card) * ∏ g ∈ T, (S g).card := by
  classical
  let F : (Fin 357 → Bool) → (T → Fin 60 → Bool) := fun p g => loV g.1 p
  let PF : Finset (T → Fin 60 → Bool) := Fintype.piFinset fun g : T => S g.1
  have hset : (univ.filter fun p : Fin 357 → Bool => ∀ g ∈ T, loV g p ∈ S g) = univ.filter fun p => F p ∈ PF := by
    ext p; simp [F, PF, Fintype.mem_piFinset]
  rw [hset, Finset.card_eq_sum_card_fiberwise (s := univ.filter fun p => F p ∈ PF) (f := F) (t := PF)
    (fun p hp => Finset.mem_coe.2 (Finset.mem_filter.1 hp).2)]
  have hfib : ∀ yv ∈ PF, ((univ.filter fun p => F p ∈ PF).filter fun p => F p = yv).card = 2 ^ (357 - 60 * T.card) := by
    intro yv hyv
    let y : Fin 60 → Fin 60 → Bool := fun g => if h : g ∈ T then yv ⟨g, h⟩ else fun _ => false
    rw [← pool_uniform T hT y]
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨-, h⟩ g hg
      show loV g p = (if h : g ∈ T then yv ⟨g, h⟩ else fun _ => false)
      rw [dif_pos hg, ← h]
    · intro h
      have hF : F p = yv := by
        funext g t
        have := congrFun (h g.1 g.2) t
        simpa [y, g.2, F] using this
      exact ⟨hF ▸ hyv, hF⟩
  rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, Fintype.card_piFinset, mul_comm]
  congr 1
  exact Finset.prod_coe_sort T fun g => (S g).card

end Rime.Mldsa87.Samp.Pool

namespace Rime.Mldsa87.Samp
open Rime.Lemmas.Sampler

def strBits (b1 b2 : Blk) : ℕ := 3057 + 28 * b1.m.sum + 32 * b2.m.sum

theorem value_eq (X : ℕ → Bool) (b1 b2 : Blk) (g : ℕ) : (value X b1 b2 g).1 =
    val1 (if g < 28 then b1 else b2) (idxOf X g) (X (480 + g)) (hiOf X g * 2 ^ 60 + loOf X g) (ladBit X b1.m.sum g) := by
  have hlo : loOf X g < 2 ^ 60 :=
    bitsum_lt (fun t => xor (xor (X (2700 + t)) (X (2760 + g + t))) (X (2879 + 2 * g + t))) 60
  simp only [value, val1, div_split hlo, mod_split hlo]

theorem bound_holds (num den : ℕ) (hden : 0 < den) (hlo : den ≤ 4 * num) (hhi : num ≤ 496 * 4 ^ 12 * den)
    (X : ℕ → Bool) (b1 b2 : Blk) (g : ℕ) (hB : (if g < 28 then b1 else b2) = blk num den) :
    |(value X b1 b2 g).1| ≤ bound num den := by
  obtain ⟨thr, al, ht, _, _, hrange, _, hpos⟩ := (WAll.exact_all num den hden hlo hhi).1
  have hblk : blk num den = ⟨ladder num den, thr, al⟩ := by unfold blk; rw [ht]; rfl
  unfold value
  dsimp only
  rw [hB, hblk]
  dsimp only
  set m := ladder num den with hm
  set top := min 255 (Nat.sqrt (144 * num / (4 ^ m.length * den)))
  have hidx : idxOf X g < 256 := bitsNat_lt X _ 8
  have hmag : magOf ⟨m, thr, al⟩ (idxOf X g) (hiOf X g) (loOf X g) ≤ top := by
    unfold magOf
    dsimp only
    split_ifs with hlt
    · have h0 : 0 < thr.getD (idxOf X g) 0 := lt_of_le_of_lt (Nat.cast_nonneg _) hlt
      exact le_cut_of_pos num den _ hden hidx ((hpos _ hidx).1 h0)
    · exact le_cut_of_pos num den _ hden (hrange _ hidx).2.2
        ((hpos _ hidx).2 (hrange _ hidx).2.1)
  have hL0 := ladSum_nonneg m (ladBit X b1.m.sum g)
  have hL1 := ladSum_le m (ladBit X b1.m.sum g)
  have hh := half_eq m (ladder_even num den)
  have hsgn : |(1 : ℤ) - 2 * (if X (480 + g) then 1 else 0)| = 1 := by split_ifs <;> norm_num
  unfold bound
  rw [← hm]
  have hmagZ : ((magOf ⟨m, thr, al⟩ (idxOf X g) (hiOf X g) (loOf X g) : ℕ) : ℤ) ≤ (top : ℤ) := by
    exact_mod_cast hmag
  have h2 : (0 : ℤ) < 2 ^ m.length := by positivity
  calc |2 ^ m.length * ((magOf ⟨m, thr, al⟩ (idxOf X g) (hiOf X g) (loOf X g) : ℕ) : ℤ) *
          (1 - 2 * (if X (480 + g) then 1 else 0)) + ladSum m (ladBit X b1.m.sum g) - half m|
      ≤ |2 ^ m.length * ((magOf ⟨m, thr, al⟩ (idxOf X g) (hiOf X g) (loOf X g) : ℕ) : ℤ) *
          (1 - 2 * (if X (480 + g) then 1 else 0))| + |ladSum m (ladBit X b1.m.sum g) - half m| := by
        rw [add_sub_assoc]; exact abs_add_le _ _
    _ ≤ 2 ^ m.length * (top : ℤ) + half m := by
        rw [abs_mul, hsgn, mul_one, abs_mul, abs_of_pos h2, abs_of_nonneg (Nat.cast_nonneg _)]
        refine add_le_add (mul_le_mul_of_nonneg_left hmagZ h2.le) ?_
        rw [abs_le]; constructor <;> linarith

end Rime.Mldsa87.Samp
