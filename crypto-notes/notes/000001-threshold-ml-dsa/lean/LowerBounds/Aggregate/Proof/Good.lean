import LowerBounds.Aggregate.Proof.Rate
/-! # Almost all keys and oracles are good -/
noncomputable section
namespace LowerBounds.Aggregate
open Classical Function Finset Common Common.Regularity
set_option linter.constructorNameAsVariable false
set_option exponentiation.threshold 7000

namespace Lens
variable {Z Z' B B' X : Type}
def fst : Lens (B × X) B := ⟨Prod.fst, fun z b => (b, z.2), by simp, by simp, by simp⟩
def snd : Lens (X × B) B := ⟨Prod.snd, fun z b => (z.1, b), by simp, by simp, by simp⟩
def ofEquiv (e : Z ≃ Z') : Lens Z Z' := ⟨e, fun _ b => e.symm b, by simp, by simp, by simp⟩
def comp (l : Lens Z B) (l' : Lens B B') : Lens Z B' :=
  ⟨fun z => l'.get (l.get z), fun z b => l.set z (l'.set (l.get z) b), by simp [l.get_set, l'.get_set],
    by simp [l.set_get, l'.set_get], by simp [l.get_set, l.set_set, l'.set_set]⟩
def beside (l : Lens Z B) : Lens (Z × X) (B × X) :=
  ⟨fun z => (l.get z.1, z.2), fun z b => (l.set z.1 b.1, b.2), by simp [l.get_set], by simp [l.set_get],
    by simp [l.set_set]⟩
end Lens

namespace MLDSA
/-- The parts of a key. -/
abbrev Parts := Mat × Vec 5 (Fin 9) × Vec 6 (Fin 9) × (Seed → Out)
def toKey (p : Parts) : Key := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩

/-- The public vector, from the parts that it depends on. -/
def tOf (A : Mat) (s1 : Vec 5 (Fin 9)) (s2 : Vec 6 (Fin 9)) : Vec 6 Fq := A.app (sval s1) + modq fun i => -4 + (s2 i).val
theorem toKey_t (p : Parts) : (toKey p).t = tOf p.1 p.2.1 p.2.2.1 := by
  simp only [toKey, Key.t, Key.s, Common.image, tOf, sval]

theorem Pr_fine : (Pr fun A : Mat => ¬ fine A ≤ 1 / 2 ^ 100) ≤ 1 / 2 ^ 295 := by
  have h := Main.meanFine.2
  rw [Fintype.expect_eq_sum_div_card] at h
  have h2 := Pr_markov Main.meanFine.1 (show (0 : ℝ) < 1 / 2 ^ 100 by positivity)
  refine (Pr_mono fun A hA => (not_le.1 hA).le).trans (h2.trans ?_)
  exact (div_le_div_of_nonneg_right (c := 1 / 2 ^ 100) h (by positivity)).trans (by norm_num)

theorem spread65_holds : Spread65 := by
  refine le_trans (Pr_mono fun A ⟨x, hx⟩ hA => ?_) Pr_fine
  have h := mass_le ⟨A, fun _ => 0, fun _ => 0, fun _ _ => 0⟩ x
  have c0 : 0 ≤ cellShare := pow_nonneg (div_nonneg (by norm_num) (Nat.cast_nonneg _)) _
  have h2 := mul_le_mul_of_nonneg_left (add_le_add_right hA 1) c0
  rw [mul_comm] at hx
  exact absurd (h.trans h2) (not_le.2 hx)

theorem card_Seed : (Fintype.card Seed : ℝ) = 2 ^ 384 := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; norm_num

theorem Pr_bad : (Pr fun p : Parts × (W1 → Seed) => ¬ Good (toKey p.1) p.2) ≤ 1 / 2 ^ 55 + 1 / 2 ^ 56 + 1 / 2 ^ 290 := by
  let lA : Lens (Parts × (W1 → Seed)) Mat := Lens.fst.comp Lens.fst
  let lS : Lens (Parts × (W1 → Seed)) (Vec 5 (Fin 9)) := Lens.fst.comp (Lens.snd.comp Lens.fst)
  let lB : Lens (Parts × (W1 → Seed)) (Seed → Out) := Lens.fst.comp (Lens.snd.comp (Lens.snd.comp Lens.snd))
  have h1 := (lA.Pr_get fun A => ¬ fine A ≤ 1 / 2 ^ 100).trans_le Pr_fine
  have h2 := (lS.Pr_get fun s => ∃ t, ZeroAt (sval s) t).trans_le Pr_zero
  have h3 : (Pr fun p : Parts × (W1 → Seed) => (¬ ∃ t, ZeroAt (sval p.1.2.1) t) ∧
      1536 * (407 / 1000) ≤ lowLen (tOf p.1.1 p.1.2.1 p.1.2.2.1)) ≤ 1 / 2 ^ 56 := lA.Pr_le fun p => by
    by_cases hz : ∃ t, ZeroAt (sval p.1.2.1) t
    · exact (Pr_mono (F := fun _ => False) fun A hA => hA.1 hz).trans (Pr_false.trans_le (by positivity))
    · exact (Pr_mono fun A hA => hA.2).trans ((Pr_image_uniform hz (modq fun i => -4 + (p.1.2.2.1 i).val)
        fun t => 1536 * (407 / 1000) ≤ lowLen t).trans_le Pr_lowLen)
  have h4 : (Pr fun p : Parts × (W1 → Seed) => Ex (load (tOf p.1.1 p.1.2.1 p.1.2.2.1)) + 1 / 1000 ≤
      Ex fun c => load (tOf p.1.1 p.1.2.1 p.1.2.2.1) (p.1.2.2.2 c)) ≤ 256 ^ 2 / (Fintype.card Seed * (1 / 1000) ^ 2) :=
    lB.Pr_le fun p => by
      simp only [lB, Lens.comp, Lens.fst, Lens.snd]
      generalize tOf p.1.1 p.1.2.1 p.1.2.2.1 = t
      exact Pr_sample (I := Seed) (load_nonneg t) (load_le t) (by norm_num)
  have h5 : (Pr fun p : Parts × (W1 → Seed) => (Ex fun c => load (tOf p.1.1 p.1.2.1 p.1.2.2.1) (p.1.2.2.2 c)) + 1 / 1000 ≤
      Ex fun x => load (tOf p.1.1 p.1.2.1 p.1.2.2.1) (p.1.2.2.2 (p.2 x))) ≤ 256 ^ 2 / (Fintype.card W1 * (1 / 1000) ^ 2) :=
    Lens.snd.Pr_le fun p => Pr_sample (f := fun c => load (tOf p.1.1 p.1.2.1 p.1.2.2.1) (p.1.2.2.2 c)) (fun _ => load_nonneg _ _)
      (fun _ => load_le _ _) (by norm_num)
  rw [card_Seed] at h4
  rw [card_W1] at h5
  refine (Pr_mono fun p hp => ?_).trans (((Pr_or _ _).trans (add_le_add h1 ((Pr_or _ _).trans (add_le_add h2
    ((Pr_or _ _).trans (add_le_add h3 ((Pr_or _ _).trans (add_le_add h4 h5)))))))).trans (by norm_num))
  by_contra hn
  simp only [not_or] at hn
  obtain ⟨a, b, c, d, e⟩ := hn
  refine hp ⟨not_not.1 a, ?_⟩
  have c' := not_le.1 fun h => c ⟨b, h⟩
  have f := Ex_load (tOf p.1.1 p.1.2.1 p.1.2.2.1)
  have d' := not_le.1 d
  have e' := not_le.1 e
  rw [toKey_t]
  show (Ex fun x => load (tOf p.1.1 p.1.2.1 p.1.2.2.1) (p.1.2.2.2 (p.2 x))) ≤ _
  generalize (Ex fun x => load (tOf p.1.1 p.1.2.1 p.1.2.2.1) (p.1.2.2.2 (p.2 x))) = u at *
  generalize (Ex fun c => load (tOf p.1.1 p.1.2.1 p.1.2.2.1) (p.1.2.2.2 c)) = v at *
  generalize Ex (load (tOf p.1.1 p.1.2.1 p.1.2.2.1)) = w at *
  generalize lowLen (tOf p.1.1 p.1.2.1 p.1.2.2.1) = l at *
  clear hp a b c d e h1 h2 h3 h4 h5
  norm_num at *
  linarith

theorem passes65_holds : Passes65 := by
  refine le_trans (Pr_mono fun p hp g => ?_) (Pr_bad.trans (by norm_num))
  rcases hp with hp | ⟨L, x, hp⟩
  · exact absurd (rate_ge_82 g) (not_le.2 hp)
  · exact absurd (returns_le g L x) (not_le.2 hp)
end MLDSA
end LowerBounds.Aggregate
