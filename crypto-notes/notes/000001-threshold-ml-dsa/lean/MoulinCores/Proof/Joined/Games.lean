import MoulinCores.Proof.Joined.Budget
import MoulinCores.Proof.Join.Figures

/-! # The opened values and the sampler, in the three games -/
noncomputable section
namespace MoulinCores.Joined
open Common Common.KeyOnly Function Classical
open Finset hiding image
open scoped ENNReal
variable {p : Profile} {C : Finset p.Party} {N : Counts}

section General
variable {Q Q' α β σ : Type} {Y : Q → Type} {Y' : Q' → Type}
theorem short {key : Key} (hk : key ∈ (ideal Stock.key).support) : size key.2.1 ≤ 4 := by
  simp only [ideal, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hk
  obtain ⟨a, -, s, hs, rfl⟩ := hk
  exact (Stock.key_short hs).1
/-- The opened values against the feigned ones. -/
theorem below_opened (hr : KeyRatio) {k : ℝ≥0∞} {f f' : Key → Opened → Prog Q Y α} (h : ∀ key w, Below k (f key w) (f' key w)) :
    Below (.ofReal 1.0044 * k) (sample (ideal Stock.key) >>= fun key => sample (opened key.2.1) >>= f key)
      (sample (ideal Stock.key) >>= fun key => sample feigned >>= f' key) :=
  .right _ fun key hk => ((Below.sample (hr _ (short hk))).left _).trans (.right _ fun w _ => h key w)
theorem serve_feigning (A : Opened → Prog Q Y α) (g : (x : Q) → σ → Prog Q' Y' (Y x × σ)) (s : σ) :
    (feigning A).serve g s = sample feigned >>= fun w => (A w).serve g s := by
  simp only [feigning, serve_seq, serve_sample, bind_map_left]
theorem via_feigning (A : Opened → Prog Q Y α) (g : (x : Q) → Prog Q' Y' (Y x)) : (feigning A).via g = feigning fun w => (A w).via g := by
  simp only [feigning, via_bind, via_sample]
theorem calls_feigning {A : Opened → Prog Q Y α} {o : Q → Bool} {n : ℕ} (h : ∀ w, Law.Calls o (A w) n) : Law.Calls o (feigning A) n :=
  fun w _ => h w
theorem aside_sample {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} (ν : (z : Z') → PMF (V' z)) (l : PMF α) (f : α → Prog (Z ⊕ Z') (Two V V') β) :
    aside ν (sample l >>= f) = sample l >>= fun a => aside ν (f a) := by
  simp only [aside, serve_seq, serve_sample, bind_map_left, _root_.map_bind]

variable {hash : Bytes → Prog Q Y Out} {key : Key} {ν : Vec 5 Short → PMF Pair} {μ : PMF (Vec 5 ℝ)} {F : ℝ≥0∞}
  {g : (x : Bytes ⊕ Ask p) → Vault p → Prog Q Y (Two (fun _ => Out) Ask.Reply x × Vault p)}
/-- An entry under the sampler, against a drawn move and an exact entry. -/
theorem entry_cases (h : ∀ a, RatioLe F (ν a) (μ.bind (p.noise a))) (n i j E δ) {B : Book p} (t : Tidy B) (V : Vault p)
    (e : ∀ u, g (.inr (.enter (n, i) j E u)) V = sample (Vault.answer key (.enter (n, i) j E u) V)) :
    let c := (Book.step C N (.act n (.enter i j E δ)) B).serve (sampling hash ν key) V
    let c' := sample μ >>= fun u => (Book.step C N (.act n (.enter i j E u)) B).serve g V
    Below F c c' ∧ Leaves (fun o => Tidy o.1.2 ∧ left N o.1.2 < left N B) c ∨ c.Same c' ∧ Leaves (fun o => Next N B o.1.2) c := by
  intro c c'
  have e₁ : c = _ := serve_enter n i j E δ B V rfl
  have e₂ : c' = _ := congrArg _ (funext fun u => serve_enter n i j E u B V (e u))
  by_cases en : Enters n i j B
  · simp only [if_pos en] at e₁ e₂
    rw [e₁, e₂]
    refine .inl ⟨((Below.sample (Sampled.entry_ratio key h (n, i) j E δ V)).map _).same ?_,
      .map (.all _ fun _ => t.enter (a := (n, i)) en.2.2.1 en.2.2.2.1 en.2.2.2.2)⟩
    simp only [← bind_pure_comp]
    exact Prog.Same.sample_bind _ _ _
  · simp only [if_neg en] at e₁ e₂
    rw [e₁, e₂]
    exact .inr ⟨(Prog.Same.sample_const _ _).symm, t, le_rfl⟩
/-- With exact noise the two are the same. -/
theorem entry_same (n i j E δ) (B : Book p) (V : Vault p)
    (e : g (.inr (.enter (n, i) j E 0)) V = sample (Vault.answer key (.enter (n, i) j E 0) V)) :
    (Book.step C N (.act n (.enter i j E δ)) B).serve (sampling hash (p.noise · 0) key) V =
      (Book.step C N (.act n (.enter i j E 0)) B).serve g V :=
  (serve_enter n i j E δ B V rfl).trans (serve_enter n i j E 0 B V e).symm
theorem same_pure (a : α) (f : α → Prog Q Y β) : (sample (pure a) >>= f).Same (f a) := fun _ h s => by
  rw [lawWith_sample_seq]; exact PMF.pure_bind _ _
end General

theorem gameWith_eq (ν) (A : Adversary p (Bytes × Sig)) : gameWith ν C N A = sample (ideal Stock.key) >>= fun key =>
    (around C N A).serve (sampling call ν key) {} >>= fun r =>
      accepts call 55 key.pub.pk r.1.1.1 r.1.1.2 >>= fun b => pure (b ∧ r.1.2.key ≠ none ∧ r.1.1.1 ∉ r.1.2.signed) := by
  rw [gameWith]
  refine congrArg _ (funext fun key => congrArg₂ _ (congrArg (Prog.serve · _ _) (funext₂ ?_)) rfl)
  rintro (x | x) s <;> rfl
theorem _root_.MoulinCores.shownKey (hr : KeyRatio) : ShownKey := by
  intro p C N ν A
  refine ⟨Below.pr (by norm_num) ?_, fun h m c => ⟨calls_feigning fun w => (c w).1, calls_feigning fun w => (c w).2⟩⟩
  rw [gameWith_eq]
  simp only [around, serve_feigning, serve_seq, serve_sample, bind_map_left, bind_assoc]
  exact mul_one (ENNReal.ofReal 1.0044) ▸ below_opened hr fun key w => .of_same (.refl _)

theorem chains_le {N : Counts} (hQ : N.tries ≤ 2 ^ 67) : Real.exp (bits 89) ^ (N.tries * p.T) ≤ Real.exp (p.T * bits 22) := by
  have q : (N.tries : ℝ) ≤ 2 ^ 67 := by exact_mod_cast hQ
  rw [← Real.exp_nat_mul, Join.bits_ofNat 89, Join.bits_ofNat 22]
  refine Real.exp_le_exp.2 ?_
  push_cast
  have t : (0 : ℝ) ≤ p.T := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_right q t]
theorem _root_.MoulinCores.joinedNumbers (h₁ : ShownKey) (h₂ : SampledNumbers) : JoinedNumbers := by
  intro p d C N A h m a s hC calls
  obtain ⟨e, c⟩ := h₁ p C N d.draw A
  have b := h₂ p d C N (feigning A) h m a s.1 s.2.1 s.2.2.1 hC s.2.2.2.1 s.2.2.2.2 (c h m calls)
  rw [joinedBound, zero_add, mul_assoc]
  exact e.trans (mul_le_mul_of_nonneg_left b (by norm_num))
/-- The last step on messages. -/
theorem join_le {x y z e b : ℝ} {N : Counts} (hQ : N.tries ≤ 2 ^ 67) (h₁ : x ≤ 1.0044 * Real.exp (bits 89) ^ (N.tries * p.T) * y) (y0 : 0 ≤ y)
    (h₂ : y ≤ z + e) (h₃ : z ≤ b) : x ≤ 1.0044 * Real.exp (p.T * bits 22) * (e + b) :=
  h₁.trans (mul_le_mul (mul_le_mul_of_nonneg_left (chains_le hQ) (by norm_num)) (by linarith) y0 (by positivity))
theorem factor_eq (n : ℕ) : ENNReal.ofReal 1.0044 * ENNReal.ofReal (Real.exp (bits 89)) ^ n = .ofReal (1.0044 * Real.exp (bits 89) ^ n) := by
  rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by norm_num)]

end MoulinCores.Joined
