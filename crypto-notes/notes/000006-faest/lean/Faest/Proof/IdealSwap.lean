import Faest.Proof.IdealSwapB
/-! The real world against independent permutations. -/
namespace Faest.Ideal
open Prog hiding pure bind
variable {κ : Nat} {S : Sig} {α σ : Type} {H : Handler S (ChalSig κ) σ} {I : σ → Prop} {wrong isCall : S.Q → Bool}
  {ν b n p qs : Nat} {s : σ} {D : Draw} {ρ : Rat}

theorem plain_eq (D : Draw) (B : Prog (S.cipher κ 128) Bool) (s : σ) :
    pWith (fun _ => plain H D) B s = eWorld H D B s fun o _ _ => ind (o = true) := by
  unfold pWith eWorld
  rw [← cexp_nil, lazy_eq (plain H D) B s WF.nil fun r _ => ind (r.1 = true),
    Swap.world_forget D B s [] [] fun o => ind (o = true)]
  exact expect_congr_on (all_withLazy _ B s WF.nil) fun r hr => cexp_const hr.1 _

theorem perm_good_le (h : Sized H I wrong isCall ν b n) {B : Prog (S.cipher κ 128) α} (hB : B.Asks wrong 0) (hs : I s)
    {f : α → Rat} (hf : ∀ a, 0 ≤ f a) : eWorld H drawPerm B s (fun o t cs => ind (¬Bad t cs) * f o) ≤
      icm fun E => ((B.given E).simulate (real H E) s).expect fun r => f r.1 := by
  rw [← cexp_nil]
  exact Swap.world_good h B hB s [] [] [] hs ⟨WF.nil, .refl _, fun _ h => nomatch h⟩ hf

theorem real_le (h : Sized H I wrong isCall ν b n) {B : Prog (S.cipher κ 128) Bool} (hB : B.Asks wrong 0) (hs : I s) :
    pWith (real H) B s ≤ eWorld H drawPerm B s fun o t cs => ind (o = true) + ind (Bad t cs) := by
  have h1 := perm_good_le h hB hs (f := fun o => ind (o = false)) fun _ => ind_nonneg _
  have h2 : pWith (real H) B s + icm (fun E => ((B.given E).simulate (real H E) s).expect fun r => ind (r.1 = false)) = 1 := by
    unfold pWith icm
    rw [← expect_add, ← expect_const (idealCipher κ 128) 1]
    refine congrArg _ (funext fun E => ?_)
    rw [← expect_add, ← expect_const ((B.given E).simulate (real H E) s) 1]
    refine congrArg _ (funext fun r => ?_)
    cases r.1 <;> simp [ind] <;> grind
  have h3 : 1 ≤ eWorld H drawPerm B s (fun o t cs => ind (o = true) + ind (Bad t cs)) +
      eWorld H drawPerm B s (fun o t cs => ind (¬Bad t cs) * ind (o = false)) := by
    unfold eWorld
    rw [← expect_add]
    refine le_expect_on (all_of_forall (P := fun _ => True) (fun _ => trivial) _) fun r _ => ?_
    by_cases hb : Bad r.2.2.1 r.2.2.2 <;> cases r.1 <;> simp [ind, hb] <;> grind
  grind

theorem perm_le (h : Sized H I wrong isCall ν b n) {B : Prog (S.cipher κ 128) Bool} (hB : B.Asks wrong 0) (hs : I s) :
    pWith (fun _ => plain H drawPerm) B s ≤ pWith (real H) B s + eWorld H drawPerm B s fun _ t cs => ind (Bad t cs) := by
  have h1 := perm_good_le h hB hs (f := fun o => ind (o = true)) fun _ => ind_nonneg _
  rw [plain_eq]
  refine Rat.le_trans ?_ (Rat.add_le_add_right.2 h1)
  unfold eWorld
  rw [← expect_add]
  refine expect_mono _ fun r => ?_
  by_cases hb : Bad r.2.2.1 r.2.2.2 <;> cases r.1 <;> simp [ind, hb] <;> grind

/-- Distinct blocks against independent blocks. -/
theorem perm_le_unif (h : Sized H I wrong isCall ν b n) {B : Prog (S.cipher κ 128) α} (hB : B.Asks wrong 0)
    (hq : B.Asks isCall qs) (hs : I s) (hn : qs * b * n < 2 ^ 128) {f} (hf : ∀ o t cs, 0 ≤ f o t cs) :
    eWorld H drawPerm B s f ≤ Ctx.gammaHidden b n qs * eWorld H drawUnif B s f := by
  refine Rat.le_trans (Swap.world_le h B hB qs hq ?_ s [] [] hs fun _ => hf _ _ _)
    (Rat.mul_le_mul_of_nonneg_right (Swap.ratio_le hn) (expect_nonneg _ fun _ => hf _ _ _))
  rcases Nat.eq_zero_or_pos (qs * b) with h0 | h0
  · exact .inl (Nat.mul_comm _ _ ▸ h0)
  · have := Nat.mul_le_mul_right n h0; omega

end Faest.Ideal
