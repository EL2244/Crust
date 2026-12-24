import MoulinUnaided.Proof.Whole.Committees.VaultKemUnder
open _root_.Common Common.Coin Moulin.Base Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.Pairwise.OnHosts.Cipher
open Classical Finset
open scoped ENNReal
variable {G : Setup} {T : Kinds} {N : Hosts G} {ι α β : Type}

theorem mean_flat_eval [Fintype ι] [Fintype β] [Nonempty β] [Fintype (ι → β)] (i : ι) (g : β → ℝ≥0∞) :
    mean (Common.unif (ι → β)) (fun v => g (v i)) = mean (Common.unif β) g := by
  have e := mean_flat_update (α := β) i fun v => g (v i)
  simp only [Function.update_self, mean_const] at e
  convert e
theorem mean_two_eval {κ : Type} [Fintype ι] [Fintype κ] [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] [Fintype (ι → α)]
    [Fintype (κ → β)] (i : ι) (k : κ) (g : α → β → ℝ≥0∞) :
    (mean (Common.unif (ι → α)) fun w => mean (Common.unif (κ → β)) fun m => g (w i) (m k)) =
      mean (Common.unif α) fun a => mean (Common.unif β) (g a) := by
  simp only [mean_flat_eval k]
  exact mean_flat_eval i fun a => mean (Common.unif β) (g a)
theorem lawM_pure_true (H : Bytes → Out) (p : Prop) {d d' : Decidable p} :
    distM H (pure (@decide p d)) true = @ite _ p d' 1 0 := by
  by_cases h : p <;> simp [distM, h]
variable (K : Kem) (f : Public N → Prf G T) (H : Bytes → Out) (D : Caller N T)
def mixedAt (level n : ℕ) (w : Host N → Wide) (m u : Slot N → Block) : M Bool :=
  let k := K.gen ∘ w; let c := table K (k · |>.1) m
  (onStore (f (k · |>.1)) level (c · |>.1) (D (k · |>.1) (c · |>.1))).under Coin.call (fun
    | .dec a y, _ => pure (K.dec (k a).2 y, ())
    | .table s x, _ => pure (f (k · |>.1) (if place s < n then u s else (c s).2) x, ())
    | .named _ x, _ => pure (f (k · |>.1) 0 x, ())) ()
theorem lawM_setup (g : (Host N → Bytes × Bytes) × (Slot N → Block) → ℝ≥0∞) :
    mean (distM H (setup (N := N) K)) g = mean (Common.unif (Host N → Wide)) fun w =>
      mean (Common.unif (Slot N → Block)) fun m => g (K.gen ∘ w, m) := by
  unfold setup
  rw [lawM_bind, mean_bind, lawM_unif]
  refine congrArg _ (funext fun w => ?_)
  rw [lawM_bind, mean_bind, lawM_unif]
  simp only [lawM_pure, mean_pure]
theorem mixed_eq (level n : ℕ) : mixed K f H D level n = (mean (Common.unif (Host N → Wide)) fun w =>
    mean (Common.unif (Slot N → Block)) fun m => mean (Common.unif (Slot N → Block)) fun u =>
      distM H (mixedAt K f D level n w m u) true).toReal := by
  unfold mixed
  rw [PrM_bind, lawM_setup]
  refine congrArg _ (congrArg _ (funext fun w => congrArg _ (funext fun m => ?_)))
  rw [lawM_bind, PMF.bind_apply, lawM_unif]
  rfl
def Decaps (w : Host N → Wide) (m : Slot N → Block) : Prop :=
  ∀ s : Slot N, K.dec (K.gen (w s.1)).2 (K.enc (K.gen (w s.1)).1 (m s)).1 =
    (K.enc (K.gen (w s.1)).1 (m s)).2
theorem mixedAt_decaps {w : Host N → Wide} {m u : Slot N → Block} (hd : Decaps K w m) :
    mixedAt K f D 0 0 w m u = mixedAt K f D 1 0 w m u := by
  unfold mixedAt
  dsimp only
  generalize f (fun a => ((K.gen ∘ w) a).1) = g
  refine onStore_congr g _ Coin.call (fun y v s => vault_congr g _ (by omega) (by omega) (fun a c x s => ?_)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) y v s) _ _
  unfold opened
  simp only [show ¬ (1 ≤ 0) from by omega, false_and, dite_false]
  split
  · rename_i h1
    obtain ⟨-, hs⟩ := h1
    obtain ⟨e1, e2⟩ := hs.choose_spec
    simp only [serve_call]
    show (fun r => (g r.1 x, r.2)) <$> (pure (K.dec (K.gen (w a)).2 c, s) : Coin.Prog _ _ _) = pure (g _ x, s)
    generalize hs.choose = s0 at e1 e2 ⊢
    subst e1 e2
    simp only [Nat.not_lt_zero, if_false]
    exact congrArg (fun b : Block => (pure (g b x, s) : M _)) (hd s0)
  · rfl
def wrong (w : Wide) (b : Block) : ℝ≥0∞ := if K.dec (K.gen w).2 (K.enc (K.gen w).1 b).1 ≠ (K.enc (K.gen w).1 b).2 then 1 else 0
theorem fail_eq : K.fail = (mean (Common.unif Wide) fun w => mean (Common.unif Block) (wrong K w)).toReal := by
  unfold Kem.fail
  simp only [PrM_bind, lawM_unif]
  refine congrArg _ (congrArg _ (funext fun w => ?_))
  simp only [lawM_bind, PMF.bind_apply, lawM_unif]
  refine mean_congr _ fun b _ => ?_
  exact lawM_pure_true ..
theorem le_wrong {w : Host N → Wide} {m u : Slot N → Block} : distM H (mixedAt K f D 0 0 w m u) true ≤
    distM H (mixedAt K f D 1 0 w m u) true + ∑ s : Slot N, wrong K (w s.1) (m s) := by
  by_cases hd : Decaps K w m
  · exact (congrArg (fun p => distM H p true) (mixedAt_decaps K f D hd)).le.trans le_self_add
  · obtain ⟨s, hs⟩ := not_forall.1 hd
    refine (PMF.coe_le_one _ _).trans (le_add_left ?_)
    refine le_trans ?_ (Finset.single_le_sum (f := fun s : Slot N => wrong K (w s.1) (m s))
      (fun _ _ => by positivity) (Finset.mem_univ s))
    exact (if_pos hs).ge
theorem mean_wrong (s : Slot N) : (mean (Common.unif (Host N → Wide)) fun w => mean (Common.unif (Slot N → Block)) fun m =>
    wrong K (w s.1) (m s)) = mean (Common.unif Wide) fun w => mean (Common.unif Block) (wrong K w) :=
  mean_two_eval s.1 s (wrong K)
theorem mean_three_le_one {g : (Host N → Wide) → (Slot N → Block) → (Slot N → Block) → ℝ≥0∞} (h : ∀ w m u, g w m u ≤ 1) :
    (mean (Common.unif (Host N → Wide)) fun w => mean (Common.unif (Slot N → Block)) fun m =>
      mean (Common.unif (Slot N → Block)) fun u => g w m u) ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le_one _ fun _ => mean_le_one _ fun _ =>
    mean_le_one _ fun _ => h _ _ _)
theorem _root_.MoulinUnaided.Whole.Pairwise.OnHosts.hopDecaps : HopDecaps := by
  intro G T N K f H D
  rw [mixed_eq, mixed_eq, fail_eq]
  have fin : (mean (Common.unif Wide) fun w => mean (Common.unif Block) (wrong K w)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le_one _ fun _ => mean_le_one _ fun _ => by
      unfold wrong; split_ifs <;> simp)
  have one := mean_three_le_one (N := N) fun w m u => PMF.coe_le_one (distM H (mixedAt K f D 1 0 w m u)) true
  have key : (mean (Common.unif (Host N → Wide)) fun w => mean (Common.unif (Slot N → Block)) fun m =>
      mean (Common.unif (Slot N → Block)) fun u => distM H (mixedAt K f D 0 0 w m u) true) ≤
      (mean (Common.unif (Host N → Wide)) fun w => mean (Common.unif (Slot N → Block)) fun m =>
        mean (Common.unif (Slot N → Block)) fun u => distM H (mixedAt K f D 1 0 w m u) true) +
      ∑ s : Slot N, mean (Common.unif Wide) fun w => mean (Common.unif Block) (wrong K w) := by
    rw [← Finset.sum_congr rfl fun s _ => mean_wrong K s, ← mean_sum, ← mean_add]
    refine mean_mono _ fun w _ => ?_
    rw [← mean_sum, ← mean_add]
    refine mean_mono _ fun m _ => ?_
    rw [← mean_const (Common.unif (Slot N → Block)) (∑ s : Slot N, wrong K (w s.1) (m s)),
      ← mean_add]
    exact mean_mono _ fun u _ => le_wrong K f H D
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨one, ENNReal.sum_ne_top.2 fun _ _ => fin⟩) key).trans_eq ?_
  rw [ENNReal.toReal_add one (ENNReal.sum_ne_top.2 fun _ _ => fin), ENNReal.toReal_sum fun _ _ => fin,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, add_comm]
end MoulinUnaided.Whole.Pairwise.OnHosts.Cipher
