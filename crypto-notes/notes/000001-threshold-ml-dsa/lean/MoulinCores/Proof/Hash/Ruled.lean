import MoulinCores.Proof.Hash.Beside
import Common.Tools.Norm

/-! # The rules never refuse, and only good keys count -/
noncomputable section
namespace MoulinCores.Hash
open Common Common.KeyOnly Function Classical
open scoped ENNReal
variable {p : Profile} {α : Type} (N : Counts)

theorem keeper_eq (key : Key) : keeper (p := p) key = besideHost (Vault.answer key) := by
  funext x s; rcases x with x | x <;> rfl
/-- Code that keeps the rules runs beside the true vault as beside the vault with rules. -/
theorem serve_ruled (key : Key) (c : Code p α) (s : Seen p) (V : Vault p) (h : Obeys N c s) :
    (Prod.fst <$> c.serve (besideHost (Vault.answer key)) V).Same (Prod.fst <$> c.serve (besideHost (ruled N key)) (s, V)) := by
  induction c generalizing s V with
  | ret a => exact Prog.Same.of_eq rfl
  | draw l k ih => exact Prog.Same.sample_right l fun b _ => ih b s V (h b)
  | ask x k ih =>
    rcases x with x | x
    · exact Prog.Same.call_right x fun r => ih r s V (h r)
    · show (sample (Vault.answer key x V) >>= fun r => Prod.fst <$> (k r.1).serve _ r.2).Same
        (sample (ruled N key x (s, V)) >>= fun r => Prod.fst <$> (k r.1).serve _ r.2)
      rw [ruled, if_pos h.1]
      refine Prog.Same.trans ?_ (Prog.Same.sample_map _ _ _).symm
      exact Prog.Same.right _ fun r => ih r.1 _ r.2 (h.2 r.1)
theorem obeys_bind {β : Type} {c : Code p α} {s : Seen p} (h : Obeys N c s) {f : α → Code p β} (hf : ∀ a s, Obeys N (f a) s) :
    Obeys N (c >>= f) s := by
  induction c generalizing s with
  | ret a => exact hf a s
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih =>
    rcases x with x | x
    · exact fun r => ih r (h r)
    · exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem obeys_onHash (c : P α) (s : Seen p) : Obeys N (c.via hash) s := by
  induction c with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x k ih => exact ih
theorem obeys_judged {C : Finset p.Party} {A : Adversary p (Bytes × Sig)} (h : Obeys N (around C N A) {}) (pk : PK) :
    Obeys N (judged N C A pk) {} :=
  obeys_bind N h fun r s => obeys_bind N (by rw [accepts_hash]; exact obeys_onHash N _ s) fun _ _ => trivial

theorem game_eq (C : Finset p.Party) (A : Adversary p (Bytes × Sig)) :
    game C N A = sample (ideal Stock.key) >>= fun key => beside N C A key.pub.pk (Vault.answer key) {} := by
  simp only [game, beside_host, keeper_eq, bind_pure_comp]

/-- A key that fails its test is never stored. -/
theorem never_stored {τ : Type} (C : Finset p.Party) (A : Adversary p α) (g : (x : Bytes ⊕ Ask p) → τ → PMF (Two (fun _ => Out) Ask.Reply x × τ))
    (hg : ∀ t, ∀ r ∈ (g (.inr .key) t).support, r.1 = none) (t : τ) :
    ∀ r ∈ (lawWith g (around C N A) t).support, r.1.2.key = none := by
  refine lawWith_serve_inv (Inv := fun (B : Book p) _ => B.key = none) ?_ A rfl
  rintro (x | x) B t hB r hr
  · obtain ⟨y, -, rfl⟩ := mem_lawWith_map.1 hr; exact hB
  · cases x with
    | key =>
      simp only [Book.step] at hr
      split_ifs at hr
      · rw [mem_lawWith_pure.1 hr]; exact hB
      · obtain ⟨y, hy, rfl⟩ := mem_lawWith_map.1 hr
        rw [vault, lawWith_call] at hy; exact hg t y hy
    | propose q => rw [mem_lawWith_pure.1 hr]; exact hB
    | act n y => simp only [Book.step, hB] at hr; rw [mem_lawWith_pure.1 hr]; exact hB
    | drop j y => rw [mem_lawWith_pure.1 hr]; dsimp only; split <;> exact hB
    | restart j => rw [mem_lawWith_pure.1 hr]; exact hB

theorem law_true (c : P Prop) : law c (fun _ => none) True =
    mean (lawWith (Env.random (R := fun _ => Out) fun _ => unif Out).answer c fun _ => none) fun r => ind r.1 := by
  rw [law_eq_lazy, lazy_eq_lawWith, ← mean_ind_true, mean_map]
theorem ofReal_pr (c : P Prop) : ENNReal.ofReal (Pr c) = law c (fun _ => none) True := ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)
theorem pr_sample {β : Type} (μ : PMF β) (f : β → P Prop) : Pr (sample μ >>= f) = (mean μ fun b => .ofReal (Pr (f b))).toReal := by
  simp only [ofReal_pr]; rfl
theorem pr_same {c c' : P Prop} (e : c.Same c') : Pr c = Pr c' := by rw [← World.rom_pr, ← World.rom_pr]; exact e.pr _

theorem fails_never_wins (C : Finset p.Party) (A : Adversary p (Bytes × Sig)) {key : Key} (h : ¬ KeyTest key.2.1) :
    Pr (beside N C A key.pub.pk (Vault.answer key) {}) = 0 := by
  suffices ∀ (τ : Type) (T : τ) (g : (x : Bytes) → τ → PMF (Out × τ)),
      mean (lawWith g (beside N C A key.pub.pk (Vault.answer key) {}) T) (fun r => ind r.1) = 0 by
    rw [Pr, law_true]; exact congrArg ENNReal.toReal (this _ _ _)
  intro τ T g
  rw [beside_host, mean_lawWith_seq, mean_lawWith_serve]
  refine le_zero_iff.1 (mean_le _ fun r hr => ?_)
  have := never_stored N C A _ (fun t r hr => ?_) _ r hr
  · rw [mean_lawWith_map]; exact mean_le _ fun b _ => (ind_neg fun w => w.2.1 this).le
  · simp only [under, besideHost, Vault.answer, if_neg h, lawWith_sample, PMF.mem_support_map_iff] at hr
    obtain ⟨_, ⟨y, hy, rfl⟩, rfl⟩ := hr
    rw [(PMF.mem_support_pure_iff _ _).1 hy]

theorem bad_matrices (hm : GoodMatrices) : mean (ideal Stock.key) (fun key => ind ¬ Good key.1.2) ≤ 1 / 2 ^ 217 := by
  simp only [ideal, mean_bind', mean_pure', mean_const, mean_unif_prod]; exact hm

theorem _root_.MoulinCores.stepRuled (hr : OneReader) (hm : GoodMatrices) : StepRuled := fun p N C A ok hC => by
  have one (c : P Prop) : ENNReal.ofReal (Pr c) ≤ 1 := by rw [ofReal_pr]; exact PMF.coe_le_one _ _
  rw [game_eq, pr_sample, add_comm (bits 217)]
  refine toReal_le_add_ofReal (mean_ne_top _ fun key => by split_ifs; exacts [one _, zero_le]) (Real.rpow_nonneg zero_le_two _) ?_
  have e : (1 / 2 ^ 217 : ℝ≥0∞) = .ofReal (bits 217) := by
    rw [bits, show (-217 : ℝ) = -((217 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num), Real.rpow_natCast,
      ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num), one_div]; simp
  have bad := bad_matrices hm
  rw [e] at bad
  refine le_trans ?_ (add_le_add_right bad _)
  refine mean_le_add_bad _ (B := fun key : Key => ¬ Good key.1.2) (fun _ => one _) fun key hk good => ?_
  · have short : size key.2.1 ≤ 4 ∧ size key.2.2 ≤ 4 := by
      simp only [ideal, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hk
      obtain ⟨a, -, s, hs, rfl⟩ := hk
      exact Stock.key_short hs
    by_cases t : KeyTest key.2.1
    · rw [if_pos ⟨not_not.1 good, short.1, short.2, t⟩, beside_eq, beside_eq,
        pr_same (serve_ruled N key _ {} {} (obeys_judged N (hr p C N _ A ok hC) _))]
    · rw [fails_never_wins N C A t, ENNReal.ofReal_zero]; exact zero_le

end MoulinCores.Hash
