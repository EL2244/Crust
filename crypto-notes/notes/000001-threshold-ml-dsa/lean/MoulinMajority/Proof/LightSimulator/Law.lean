import MoulinMajority.Model.LightSimulator
noncomputable section
namespace MoulinMajority.LightSimulator
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup} {A B : Type}

local instance arcGroup : AddCommGroup PairStreams := Pi.addCommGroup
local instance rowGroup {ι : Type} : AddCommGroup (ι → PairStreams) := Pi.addCommGroup
local instance tableGroup {ι : Type} : AddCommGroup (ι → ι → PairStreams) := Pi.addCommGroup
local instance bothGroup {ι : Type} : AddCommGroup (ι → PairStreams × PairStreams) := Pi.addCommGroup
theorem unif_pair [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] :
    unif (A × B) = (unif A).bind fun a => (unif B).map (a, ·) := by
  ext ⟨a, b⟩
  have e (a' : A) : ((unif B).map (a', ·)) (a, b) = if a' = a then unif B b else 0 := by
    rw [PMF.map_apply, tsum_eq_single b fun b' h => by exact if_neg fun e : (a, b) = (a', b') => h (congrArg Prod.snd e).symm]
    by_cases h : a' = a
    · rw [if_pos h, if_pos (by rw [h])]
    · rw [if_neg h, if_neg fun e => h (congrArg Prod.fst e).symm]
  rw [PMF.bind_apply, tsum_eq_single a fun a' h => by rw [e, if_neg h, mul_zero], e, if_pos rfl]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_prod, Nat.cast_mul]
  exact ENNReal.mul_inv (.inl (by simp)) (.inl (by simp))
theorem unif_hom [AddCommGroup A] [AddCommGroup B] [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] (f : A → B)
    (h : ∀ x y, f (x + y) = f x + f y) (hf : Surjective f) : (unif A).map f = unif B := by
  have sub (x y) : f (x - y) = f x - f y := eq_sub_of_add_eq (by rw [← h, sub_add_cancel])
  have fib (b : B) : #{a | f a = b} = #{a | f a = 0} := by
    obtain ⟨x, rfl⟩ := hf b
    refine card_bij (fun a _ => a - x) (fun a m => ?_) (fun a _ a' _ e => sub_left_injective e) fun a m => ⟨a + x, ?_, add_sub_cancel_right ..⟩
    · rw [mem_filter] at m ⊢; exact ⟨mem_univ _, by rw [sub, m.2, sub_self]⟩
    · rw [mem_filter] at m ⊢; exact ⟨mem_univ _, by rw [h, m.2, zero_add]⟩
  have all : Fintype.card A = Fintype.card B * #{a | f a = 0} := by
    rw [← card_univ, card_eq_sum_card_fiberwise (f := f) (t := univ) fun _ _ => mem_coe.2 (mem_univ _)]
    simp only [fib, sum_const, card_univ, smul_eq_mul]
  have pos : #{a | f a = 0} ≠ 0 := fun e => Fintype.card_ne_zero (all.trans (by rw [e, mul_zero]))
  ext b
  have at' : ((unif A).map f) b = #{a | f a = b} * (Fintype.card A : ENNReal)⁻¹ := by
    rw [PMF.map_apply, tsum_fintype]
    simp only [PMF.uniformOfFintype_apply]
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    congr 3
    ext a
    simp [eq_comm]
  rw [at', fib, PMF.uniformOfFintype_apply, all, Nat.cast_mul, ENNReal.mul_inv (.inl (by simp)) (.inl (by simp)), mul_comm (_ : ENNReal)⁻¹,
    ← mul_assoc, ENNReal.mul_inv_cancel (by exact_mod_cast pos) (by simp), one_mul]
def pick (c : Party G → Party G → Prop) (T U : Table G) : Table G := fun i j => if c i j then T i j else U i j
theorem pick_law (c : Party G → Party G → Prop) :
    ((unif (Table G)).bind fun T => (unif (Table G)).map (pick c T)) = unif (Table G) := by
  have := unif_hom (A := Table G × Table G) (B := Table G)
    (fun x => pick c x.1 x.2) (fun x y => by
      funext i j
      show (if c i j then x.1 i j + y.1 i j else x.2 i j + y.2 i j) = (if c i j then x.1 i j else x.2 i j) + if c i j then y.1 i j else y.2 i j
      split_ifs <;> rfl)
    fun T => ⟨(T, T), by funext i j; exact ite_self _⟩
  rw [unif_pair, PMF.map_bind] at this
  simp only [PMF.map_comp] at this
  exact this
def Both (s : Finset (Party G)) (i j : Party G) : Prop := i ∈ s ∧ j ∈ s
theorem pairs_eq (s : Finset (Party G)) : pairStreams s = (unif (Table G)).map (pick (Both s) · 0) := by
  have := unif_hom (A := Table G) (B := s → s → PairStreams)
    (fun T i j => T i j) (fun _ _ => rfl)
    fun u => ⟨fun i j => if h : i ∈ s ∧ j ∈ s then u ⟨i, h.1⟩ ⟨j, h.2⟩ else 0, by
      funext i j; exact dif_pos (And.intro i.2 j.2)⟩
  rw [pairStreams, ← this, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun T => funext fun i => funext fun j => ?_)
  by_cases h : i ∈ s ∧ j ∈ s
  · exact (dif_pos h).trans (if_pos h).symm
  · exact (dif_neg h).trans (if_neg h).symm
theorem join_law (s : Finset (Party G)) : ((pairStreams s).bind fun T => (unif (Table G)).map (pick (Both s) T)) = unif (Table G) := by
  rw [pairs_eq, PMF.bind_map]
  refine Eq.trans (congrArg _ (funext fun T => congrArg (PMF.map · _) (funext fun U => ?_))) (pick_law (Both s))
  funext i j; simp only [pick, comp]; split_ifs <;> rfl
def Row (s : Finset (Party G)) (a i j : Party G) : Prop := i = a ∧ j ∉ s ∨ j = a ∧ i ∉ s
def row (s : Finset (Party G)) (a : Party G) (U : Table G) (j : {j // j ∉ s}) : PairStreams × PairStreams := (U a j, U j a)
theorem row_law {s : Finset (Party G)} {a : Party G} (h : a ∈ s) : (unif (Table G)).map (row s a) = unif _ :=
  unif_hom (A := Table G) (B := {j // j ∉ s} → PairStreams × PairStreams) (row s a) (fun _ _ => rfl)
    fun v => ⟨fun i j => if e : j ∉ s then (v ⟨j, e⟩).1 else if e : i ∉ s then (v ⟨i, e⟩).2 else 0, by
      funext j
      simp only [row, dif_pos j.2, dif_neg (not_not.2 h)]⟩
end MoulinMajority.LightSimulator
