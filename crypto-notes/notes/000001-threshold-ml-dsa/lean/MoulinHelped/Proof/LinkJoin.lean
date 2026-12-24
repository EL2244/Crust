import Common.Hops.Proof.LawComp
import Common.Hops.Proof.LawVal
import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import MoulinHelped.Proof.LinkWatch
import MoulinHelped.Proof.Packed.Base
open Common.Hop
noncomputable section
namespace MoulinHelped.Linking.Join
open Classical Finset Function Shared.Games Moulin.Proof Common
open Shared.Gauss
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {α : Type} {a b c x x' e e' : ℝ}

theorem near_of_le (h : a ≤ b + e) : Near a b 0 e := by unfold Near; rw [add_zero]; exact Real.sqrt_le_sqrt h
theorem near_trans (h : Near a b x e) (h' : Near b c x' e') (le : 0 ≤ e) (lx : 0 ≤ x') (lc : 0 ≤ c + e') :
    Near a c (x + x') (e + e') := by
  unfold Near at *
  have u : √(b + e) ≤ √(c + (e + e')) + x' := by
    have s1 := Real.sq_sqrt lc; have s0 := Real.sqrt_nonneg (c + e')
    have s2 := Real.sq_sqrt (show 0 ≤ c + (e + e') by linarith); have s3 := Real.sqrt_nonneg (c + (e + e'))
    have m : √(c + e') ≤ √(c + (e + e')) := Real.sqrt_le_sqrt (by linarith)
    have hb : b ≤ (√(c + e') + x') ^ 2 := by
      rcases le_total b 0 with n | n
      · exact n.trans (sq_nonneg _)
      · rw [← Real.sq_sqrt n]; exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h' 2
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    nlinarith [mul_le_mul_of_nonneg_right m lx]
  linarith
theorem assemble {a0 a1 a2 l1 l2 l3 l4 l5 l6 l7 g K x y ex ey m n c d₁ d₂ E : ℝ} (h0 : Near a0 a1 y (ey + n)) (h1 : a1 ≤ a2 + K)
    (h2 : a2 ≤ l1) (h3 : Near l1 l2 x (ex + m)) (h4 : l2 ≤ l3) (h5 : Near l3 l4 y (ey + n)) (h6 : l4 ≤ l5 + d₁)
    (h7 : Near l5 l6 y (ey + n)) (h8 : l6 ≤ l7 + d₂) (h9 : l7 ≤ g + (c + n)) (z1 : 0 ≤ l1) (z2 : 0 ≤ l2) (z3 : 0 ≤ l3) (z4 : 0 ≤ l4)
    (z5 : 0 ≤ l5) (z6 : 0 ≤ l6) (zg : 0 ≤ g) (zK : 0 ≤ K) (zx : 0 ≤ x) (zy : 0 ≤ y) (zex : 0 ≤ ex) (zey : 0 ≤ ey) (zm : 0 ≤ m)
    (zn : 0 ≤ n) (zc : 0 ≤ c) (zd₁ : 0 ≤ d₁) (zd₂ : 0 ≤ d₂) (hE : ex + 3 * ey + c + m + (d₁ + d₂) + 4 * n ≤ E) :
    Near a0 (g + K) (x + 3 * y) E := by
  have q1 := near_trans h0 (near_of_le (h1.trans (add_le_add h2 le_rfl))) (by positivity) le_rfl (by positivity)
  have q2 := near_trans q1 h3 (by positivity) zx (by positivity)
  have q3 := near_trans q2 (near_of_le (h4.trans_eq (add_zero _).symm)) (by positivity) le_rfl (by positivity)
  have q4 := near_trans q3 h5 (by positivity) zy (by positivity)
  have q5 := near_trans q4 (near_of_le h6) (by positivity) le_rfl (by positivity)
  have q6 := near_trans q5 h7 (by positivity) zy (by positivity)
  have q7 := near_trans q6 (near_of_le (h8.trans ((add_le_add h9 le_rfl).trans_eq (add_assoc ..)))) (by positivity) le_rfl (by positivity)
  unfold Near at q7 ⊢
  exact q7.trans (add_le_add (Real.sqrt_le_sqrt (by linarith)) (le_of_eq (by ring)))
theorem sums (M : ℕ) (m : ℝ) : m ^ 2 / 2 ^ 257 + (((2 ^ 30 * (M + 2) : ℕ) : ℝ) / 2 ^ 256 + (2 ^ 30 * (M + 2) : ℕ) / 2 ^ 3000) +
    4 * ((calls M : ℝ) ^ 2 / 2 ^ 513) ≤ (m ^ 2 + calls M) / 2 ^ 256 + 3 * (calls M : ℝ) ^ 2 / 2 ^ 512 := by
  have f0 : ((2 ^ 30 * (M + 2) : ℕ) : ℝ) / 2 ^ 3000 ≤ (2 ^ 30 * (M + 2) : ℕ) / 2 ^ 256 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ one_le_two (by norm_num))
  have f1 : 2 * ((2 ^ 30 * (M + 2) : ℕ) : ℝ) ≤ calls M := by unfold calls; push_cast; nlinarith [(M.cast_nonneg : (0 : ℝ) ≤ M)]
  rw [show (2 : ℝ) ^ 257 = 2 * 2 ^ 256 from pow_succ' .., show (2 : ℝ) ^ 513 = 2 * 2 ^ 512 from pow_succ' ..]
  have p1 : (0 : ℝ) < 2 ^ 256 := by positivity
  have p2 : (0 : ℝ) < 2 ^ 512 := by positivity
  generalize (2 : ℝ) ^ 3000 = p₃ at *; generalize (2 : ℝ) ^ 512 = p₂ at *; generalize (2 : ℝ) ^ 256 = p₁ at *
  generalize ((2 ^ 30 * (M + 2) : ℕ) : ℝ) = N at *; generalize (calls M : ℝ) = n at *
  have g1 : 2 * (m ^ 2 / (2 * p₁)) = m ^ 2 / p₁ := by field_simp
  have g2 : 2 * (N / p₁) ≤ n / p₁ := by rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right f1 p1.le
  have g0 : 0 ≤ m ^ 2 / (2 * p₁) := by positivity
  have g3 : 6 * (n ^ 2 / (2 * p₂)) = 3 * n ^ 2 / p₂ := by field_simp; ring
  have g4 : 0 ≤ n ^ 2 / (2 * p₂) := by positivity
  rw [add_div]; linarith
variable (k : Kit G) (last : α → State G → X Bool)
theorem mach_split {f f₁ f₂ : Bool → Mach G → Prop} (h : ∀ b σ, f b σ → f₁ b σ ∨ f₂ b σ) (B : Above G α) :
    (mach k last f).chance B ≤ (mach k last f₁).chance B + (mach k last f₂).chance B := by
  have e (f : Bool → Mach G → Prop) : mach k last f = { mach k last f₁ with
      last := fun a σ => (fun y : Bool × Mach G => decide (f y.1 y.2)) <$> lower ((·, σ) <$> onOra (last a σ.1.1.2)) } := by
    unfold mach Game.on; congr 1; funext a σ
    rw [← lower_raise (_ <$> lower _), raise_map, raise_lower]; congr 1; exact (Law.bind_assoc (onOra (last a σ.1.1.2)) (fun x => pure (x, σ)) fun y => pure (decide (f y.1 y.2))).symm
  have := splits _ _ _ _ (mach k last f₁) B _ (fun a σ => lower ((·, σ) <$> onOra (last a σ.1.1.2)))
    (fun y => decide (f y.1 y.2)) (fun y => decide (f₁ y.1 y.2)) (fun y => decide (f₂ y.1 y.2)) (fun y hy => by simpa using h _ _ (by simpa using hy))
  rw [e f, e f₂]; nth_rewrite 2 [e f₁]; exact this
theorem lower_part (joined : Joined) (placing : Placing) (stepped : Stepped) (kept : Kept) (clash : Clash) (hit : Hit)
    (counts : Counts) (ok : k.Ok) (un : Unpadded last) {A : ByteAdversary G α} {v : Gains} {M : ℕ} (hv : v.Bounds ByteMove.isOra A) (hM : Sends ByteMove.isOra A M) :
    (shut k).chance ((above k last).run A) ≤ (game last).chance (reduced (k := k) A) +
      (max 0 (v.collide 2 (calls M) (1 / 2 ^ 512)) + (calls M : ℝ) ^ 2 / 2 ^ 513) := by
  obtain ⟨u, s1, -⟩ := counts G k α last ok A v M hv hM
  have c1 := clash G k α last ok _ _ _ (calls M - 2 ^ 3 * (M + 2)) u s1 (by unfold calls; omega)
  have c2 := hit G k α last ok _ _ s1
  have e1 : calls M - 2 ^ 3 * (M + 2) + 1 * (2 ^ 3 * (M + 2)) = calls M := by unfold calls; omega
  simp only [Gains.under, e1, mul_one] at c1
  have c3 : ((256 : ℝ) * (2 ^ 13 * (M + 2) : ℕ)) ^ 2 / 2 ^ 513 ≤ (calls M : ℝ) ^ 2 / 2 ^ 513 := by
    refine div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 2) (by positivity)
    unfold calls; push_cast; nlinarith [(M.cast_nonneg : (0 : ℝ) ≤ M)]
  let B := (wire k α).run A
  have t1 := joined G k α last ok B
  have t2 := mach_split k last (f := fun b σ => Log.verdict b σ.1.2) (f₁ := fun b σ => b ∧ ¬ σ.2.misplaced ∧ ¬ σ.2.misstep)
    (f₂ := fun _ σ => σ.1.2.2.bad ∨ (σ.2.misplaced ∨ σ.2.misstep) ∧ σ.1.2.1.cts.Nodup) (fun b σ h => by
      simp only [Log.verdict, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h; tauto) B
  have t3 := mach_split k last (f := fun _ σ => σ.1.2.2.bad ∨ (σ.2.misplaced ∨ σ.2.misstep) ∧ σ.1.2.1.cts.Nodup)
    (f₁ := fun _ σ => (σ.1.2.2.bad ∨ (σ.2.misplaced ∨ σ.2.misstep) ∧ σ.1.2.1.cts.Nodup) ∧ ¬ σ.1.2.2.Clash ∧ ¬ σ.2.hit)
    (f₂ := fun _ σ => σ.1.2.2.Clash ∨ σ.2.hit) (fun b σ h => by tauto) B
  have t4 := mach_split k last (f := fun _ σ => σ.1.2.2.Clash ∨ σ.2.hit) (fun b σ h => h) B
  have t5 := kept G k α last ok A
  have t6 := (placing G k α last ok B).trans (stepped G k α last ok un B)
  unfold above reduced; rw [composes, composes (L := wire k α)]
  generalize (2 : ℝ) ^ 513 = p at *
  linarith
end MoulinHelped.Linking.Join
