import Aggregate.Inner.Proof.Opening.Alg
import Aggregate.Outer.Proof.Opening.Complete

open Finset Polynomial Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Iop.Front
open scoped Classical

namespace Aggregate.Iop.Inner.Open.Live

variable {K E : Type} [Field K] [Algebra (ZMod 2) K] [Field E] [Algebra K E] [CharP E 2]

def foldAll (low m : ℕ) (pt T : ℕ → E) : ℕ → E :=
  fun u => if u < 2 ^ low then ∑ j ∈ range (2 ^ m), eqv m (drop low pt) j * T (u + 2 ^ low * j)
    else 0

def Sized (n : ℕ) (T : ℕ → E) : Prop := ∀ u, 2 ^ n ≤ u → T u = 0

theorem sized_foldT (k : ℕ) (y : E) (T : ℕ → E) : Sized k (foldT k y T) := fun u hu => by
  simp [foldT, not_lt.2 hu]

theorem sized_foldAll (low m : ℕ) (pt T : ℕ → E) : Sized low (foldAll low m pt T) := fun u hu => by
  simp [foldAll, not_lt.2 hu]

theorem foldAll_zero {low : ℕ} (pt : ℕ → E) {T : ℕ → E} (hT : Sized low T) :
    foldAll low 0 pt T = T := by
  funext u
  by_cases hu : u < 2 ^ low
  · simp [foldAll, hu, eqv]
  · simp [foldAll, hu, hT u (not_lt.1 hu)]

theorem foldAll_succ (low m : ℕ) (pt T : ℕ → E) :
    foldAll low m pt (foldT (low + m) (pt (low + m)) T) = foldAll low (m + 1) pt T := by
  funext u
  by_cases hu : u < 2 ^ low
  · simp only [foldAll, if_pos hu]
    rw [sum_pow_succ]
    refine sum_congr rfl fun j hj => ?_
    have hj' := mem_range.1 hj
    have hlt : u + 2 ^ low * j < 2 ^ (low + m) := by
      calc u + 2 ^ low * j < 2 ^ low + 2 ^ low * j := by omega
        _ = 2 ^ low * (j + 1) := by ring
        _ ≤ 2 ^ low * 2 ^ m := Nat.mul_le_mul_left _ hj'
        _ = 2 ^ (low + m) := (pow_add _ _ _).symm
    rw [foldT, if_pos hlt, eqv_low hj', eqv_high hj',
      show u + 2 ^ low * (2 ^ m + j) = u + 2 ^ low * j + 2 ^ (low + m) by rw [pow_add]; ring]
    simp only [drop]
    ring
  · simp [foldAll, hu]

theorem fold_zero_subsingleton {k : ℕ} {T : ℕ → E} (hT : Sized (k + 1) T) (h0 : T ≠ 0) :
    {y : E | foldT k y T = 0}.Subsingleton := by
  intro y hy y' hy'
  by_contra hne
  apply h0
  have key : ∀ u < 2 ^ k, T u = 0 ∧ T (u + 2 ^ k) = 0 := fun u hu => by
    have a := congrFun (show foldT k y T = 0 from hy) u
    have b := congrFun (show foldT k y' T = 0 from hy') u
    simp only [foldT, if_pos hu, Pi.zero_apply] at a b
    have c : (y - y') * (T u + T (u + 2 ^ k)) = 0 := by linear_combination a - b
    have d : T u + T (u + 2 ^ k) = 0 := (mul_eq_zero.1 c).resolve_left (sub_ne_zero.2 hne)
    have e : T u = 0 := by linear_combination a - y * d
    exact ⟨e, by linear_combination d - e⟩
  funext u
  by_cases h1 : u < 2 ^ k
  · exact (key u h1).1
  · by_cases h2 : u < 2 ^ (k + 1)
    · have := (key (u - 2 ^ k) (by rw [pow_succ] at h2; omega)).2
      rwa [Nat.sub_add_cancel (not_lt.1 h1)] at this
    · exact hT u (not_lt.1 h2)

theorem plain_honest {p : E[X]} (hp : p.natDegree ≤ 2) (y : E) :
    p.coeff 0 + y * (p.eval 0 + p.eval 1 + p.coeff 2 + y * p.coeff 2) = p.eval y := by
  have h : ∀ x, p.eval x = p.coeff 0 + p.coeff 1 * x + p.coeff 2 * x ^ 2 := fun x => by
    rw [eval_eq_sum_range' (n := 3) (by omega)]
    simp [sum_range_succ]
  have h2 : (2 : E) = 0 := CharTwo.two_eq_zero
  rw [h y, h 0, h 1]
  linear_combination (y * p.coeff 0 + y * p.coeff 2) * h2

variable [Fintype E]

theorem chance_fair {k : ℕ} {T : ℕ → E} (hT : Sized (k + 1) T) :
    1 - 3 / (Fintype.card E : ℚ) ≤
      Compressed.chance {d : E × E | d.1 ≠ 0 ∧ d.1 ≠ 1 ∧ (T ≠ 0 → foldT k d.1 T ≠ 0)} := by
  set B : Set E := {y | ¬ (y ≠ 0 ∧ y ≠ 1 ∧ (T ≠ 0 → foldT k y T ≠ 0))} with hB
  have hcard : B.ncard ≤ 3 := by
    have hsub : B ⊆ ({0, 1} : Set E) ∪ {y | T ≠ 0 ∧ foldT k y T = 0} := fun y hy => by
      simp only [hB, Set.mem_ofPred_eq, Set.mem_union, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hy ⊢
      tauto
    have h1 : ({y | T ≠ 0 ∧ foldT k y T = 0} : Set E).ncard ≤ 1 := by
      rw [Set.ncard_le_one_iff (Set.toFinite _)]
      intro a b ha hb
      exact fold_zero_subsingleton hT ha.1 ha.2 hb.2
    have h2 : ({0, 1} : Set E).ncard ≤ 2 := (Set.ncard_insert_le _ _).trans (by simp)
    exact (Set.ncard_le_ncard hsub).trans ((Set.ncard_union_le _ _).trans (by omega))
  have e : {d : E × E | d.1 ≠ 0 ∧ d.1 ≠ 1 ∧ (T ≠ 0 → foldT k d.1 T ≠ 0)} =
      {d : E × E | d.1 ∈ B}ᶜ := by
    ext d; simp only [hB, Set.mem_ofPred_eq, Set.mem_compl_iff, not_not]
  rw [e, Complete.chance_compl, chance_fst]
  have := Front.chance_of_ncard B hcard
  push_cast at this
  linarith

theorem rounds_live {S : Type} {R : S → Prop} {δ : ℚ} (hδ : 0 ≤ δ)
    (hQ : δ < 1 - 3 / (Fintype.card E : ℚ)) (low : ℕ) {s : Set ℕ} {w : (ℕ → E) → E}
    (hw : AffOn s w) (k : E → (ℕ → E) → E → Prot S) :
    ∀ (m : ℕ) (pt : ℕ → E) (x : E) (T : ℕ → E), Sized (low + m) T →
      (∀ pt' x', (∀ b, low + m ≤ b → pt' b = pt b) →
        (∀ b, low ≤ b → b < low + m → pt' b ≠ 0 ∧ pt' b ≠ 1) →
        (T ≠ 0 → foldAll low m pt' T ≠ 0) →
        ¬ Doomed (ENNReal.ofReal δ) R
          (k (val low (fun r => w (mix low r pt')) (foldAll low m pt' T)) pt' x')) →
      ¬ Doomed (ENNReal.ofReal δ) R
        (rounds low m (val (low + m) (fun r => w (mix (low + m) r pt)) T) pt x k)
  | 0, pt, x, T, hT, hk => by
    have := hk pt x (fun _ _ => rfl) (fun b h1 h2 => by omega)
      (fun h => by rwa [foldAll_zero (low := low) pt hT])
    rwa [foldAll_zero (low := low) pt hT] at this
  | m + 1, pt, x, T, hT, hk => by
    obtain ⟨p, hp, hev, hsum⟩ := val_round hw (low + m) pt T
    rw [rounds]
    refine Complete.nd_send (p.coeff 0, p.coeff 2) ?_
    refine Complete.nd_draw _ hδ (lt_of_lt_of_le hQ (chance_fair (k := low + m) hT)) ?_
    rintro ⟨y, x'⟩ ⟨h0, h1, hz⟩
    have hc : p.coeff 0 + y * (val (low + (m + 1)) (fun r => w (mix (low + (m + 1)) r pt)) T +
        p.coeff 2 + y * p.coeff 2) = val (low + m)
          (fun r => w (mix (low + m) r (Function.update pt (low + m) y))) (foldT (low + m) y T) := by
      rw [← hev y, ← plain_honest hp y, hsum]
      rfl
    show ¬ Doomed _ R (rounds low m (p.coeff 0 + y * (_ + p.coeff 2 + y * p.coeff 2))
      (Function.update pt (low + m) y) x' k)
    rw [hc]
    refine rounds_live hδ hQ low hw k m _ x' _ (sized_foldT _ _ _) fun pt' x'' ha hb hn => ?_
    have hy : pt' (low + m) = y := by rw [ha _ le_rfl, Function.update_self]
    have hf : foldAll low m pt' (foldT (low + m) y T) = foldAll low (m + 1) pt' T := by
      rw [← hy, foldAll_succ]
    rw [hf] at hn ⊢
    refine hk pt' x'' (fun b hb' => ?_) (fun b h2 h3 => ?_) fun h => hn (hz h)
    · rw [ha b (by omega), Function.update_of_ne (by omega)]
    · by_cases hb' : b = low + m
      · rw [hb', hy]; exact ⟨h0, h1⟩
      · exact hb b h2 (by omega)

end Aggregate.Iop.Inner.Open.Live
