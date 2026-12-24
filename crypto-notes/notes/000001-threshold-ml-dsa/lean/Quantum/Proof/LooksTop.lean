import Quantum.Statement.Looks
import Quantum.Proof.LooksRecord
import Quantum.Proof.WalkCollideRule
import Quantum.Proof.WalkChainRule
import Common.Oracle
import Common.Prog
/-! # The three rules with the adversary's classical calls recorded -/
noncomputable section
open Classical Finset
namespace Common.Walk
open Quantum Compressed
open scoped ENNReal
variable {X α : Type} {Y : X → Type}

theorem collide_one_looks {Q T : Type} {R : Q → Type} (A : Attacker Unit Q R α) (o : Q → Bool) (j q d h k n : ℕ)
    (hA : A.Caps o j q d h) (μ : (x : X) → PMF (Y x)) (f : (x : X) → Y x → T) (γ η : ℝ) (hγ : 0 ≤ γ) (hη : 0 < η)
    (hf : ∀ x x' y', x ≠ x' → (μ x).toOuterMeasure {y | f x y = f x' y'} ≤ .ofReal γ)
    (W : Relay R fun c : Probe X => Y c.point) (a : Probe X → Bool) (ha : ∀ c, a c → c matches .ask _)
    (hW : W.Fits o a (fun _ => true) (A.shadow ()) k n) :
    looked μ (Meet f) ((W.marked o).run (A.shadow ())) ≤
      .ofReal (collisionBound ↑((2 * (j * k) - 1) * q + 0) ↑((2 * (j * k) - 1) * d + 0) ↑(n + k * h) (γ + η) + η) := by
  have : Nonempty α := nonempty_of_host (seen μ) ((W.marked o).run (A.shadow ())) (fun _ => none, ∅)
  obtain ⟨M, r, near, le⟩ := round μ (Meet f) ((W.marked o).run (A.shadow ())) (.ofReal η) (ENNReal.ofReal_pos.2 hη)
  have hg : 0 ≤ γ + η := by linarith
  rw [← collide_eq _ _ _ _ hg, ENNReal.ofReal_add (sq_nonneg _) hη.le]
  refine le.trans (add_le_add_left ?_ _)
  refine marked_trees A W o o _ a (fun _ => false) k (j * k) q d h n 0 ha hA (fun _ u => ⟨j, u⟩) (fun _ _ u v => absurd u v)
    (fun g s v u => bridgeCounts.1 _ _ _ _ _ W o a j k g s v hW.1 u) hW ⟨hW.1, calls_none (fun _ => rfl) _⟩ _ _ _ fun t H => ?_
  rw [← looked_recorded]
  refine tree_le (H.recorded_off fun _ _ => rfl) _ (fun x => ?_) _ (meet_mono f) (fun _ => True) (fun _ _ => trivial) _
    (collide_runs M r f _ hg (fun x x' y' ne => ?_) _ _ _) _ hA.1
  · rw [PMF.support_map]; exact (Set.toFinite _).image _
  · rw [ENNReal.ofReal_add hγ hη.le]; exact (near x _).trans (add_le_add_left (hf x x' y' ne) _)
theorem collideLooks : CollideLooks := by
  intro α Q R A o j q d h hA k n γ hγ i W X T Y ω μ f H hf hH
  refine le_min (collideRule α Q R A o j q d h hA k n γ hγ W X T Y ω μ f H hf hH) ?_
  have hi : i = ((2 * (j * k) - 1 : ℕ) : ℝ) := by
    rcases Nat.eq_zero_or_pos (j * k) with e | e
    · have : (j : ℝ) * k = 0 := by exact_mod_cast e
      simp only [i, e, mul_assoc, this]; norm_num
    · have : (1 : ℝ) ≤ j * k := by exact_mod_cast e
      rw [Nat.cast_sub (by omega)]; push_cast
      simp only [i]; rw [max_eq_left (by nlinarith)]; ring
  set c : ℝ := i * q
  set δ : ℝ := i * d
  set N : ℝ := n + k * h
  have hc : ((((2 * (j * k) - 1) * q + 0 : ℕ)) : ℝ) = c := by simp only [c, hi]; push_cast; ring
  have hδ : ((((2 * (j * k) - 1) * d + 0 : ℕ)) : ℝ) = δ := by simp only [δ, hi]; push_cast; ring
  have hN : ((n + k * h : ℕ) : ℝ) = N := by simp only [N]; push_cast; ring
  have c0 : 0 ≤ c := hc ▸ Nat.cast_nonneg _
  have N0 : 0 ≤ N := hN ▸ Nat.cast_nonneg _
  set K : ℝ := (2 * √(2 * δ * c) + N) ^ 2 * (c + N) + 1 with hK
  have K0 : 0 < K := by positivity
  rw [collide_looked ω μ f H o]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have e : collisionBound c δ N (γ + ε / K) + ε / K = collisionBound c δ N γ + ε := by
    have : ε / K * K = ε := div_mul_cancel₀ ε K0.ne'
    unfold collisionBound; rw [hK] at this ⊢; linear_combination this
  have pos : 0 ≤ collisionBound c δ N γ + ε := by unfold collisionBound; positivity
  refine ENNReal.toReal_le_of_le_ofReal pos ?_
  calc _ ≤ ∑' w, ω w * ENNReal.ofReal (collisionBound c δ N γ + ε) := ENNReal.tsum_le_tsum fun w => mul_le_mul_right (by
        have := collide_one_looks A o j q d h k n hA μ (f w) γ (ε / K) hγ (div_pos hε K0) (hf w) (H w) _
          (fun c u => by cases c <;> simp_all) (hH w)
        rwa [hc, hδ, hN, e] at this) _
    _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
/-- The steps that both rules on HashChain share. m' is the count in parts after recording. -/
theorem Linked.of_recorded {Q W X Y T : Type} {R : Q → Type} [Fintype Y] [Nonempty Y] (A : Attacker Unit Q R α)
    {o k : Q → Bool} {q d h n m m' : ℕ} {z : HashChain.Sizes} (hA : A.Meets (fun x => o x && k x) (Marked o k) q d h)
    {Γ : HashChain.Game W X Y T} (hΓ : Γ.Ok z) (H : W → Relay R fun _ : Probe X => Y) (a : W → Probe X → Bool)
    (ha : ∀ w c, a w c → c matches .ask _) (op : W → X → Prop) (ho : ∀ w c, a w c → op w c.point)
    (hm : m' = m + h ∨ m' = m ∧ ∀ w c, a w c → (Γ.part w c.point).isSome = false)
    (hH : ∀ w, (H w).Fits o (a w) (fun _ => true) (A.shadow ()) 1 n ∧
      (H w).Fits o (a w) (fun c => (Γ.part w c.point).isSome) (A.shadow ()) 1 m ∧
      ∀ x s, o x → ¬ k x → Law.Calls (fun _ => true) ((H w).answer x s) 0)
    (e : ℝ) (he : 0 ≤ e)
    (hr : ∀ w (F : Finset X) (B : Type) [Fintype B] (r : Run B F Y) (ψ : B → ℂ), ∑ b, ‖ψ b‖ ^ 2 ≤ 1 →
      r.Sound (fun c => op w c.1) → r.Fit (fun c => (Γ.part w c.1).isSome) (start ψ) q d (n + h) m' →
      r.chance ψ (fun D => (Linked.cutGame Γ w F).Wins () (entries D)) ≤ e) :
    HashChain.chance Γ (fun w => (fun _ => ()) <$> (H w).run (A.shadow ())) ≤ e := by
  refine Linked.chance_le Γ H o _ e he fun w => ?_
  have : Nonempty α := Linked.nonempty_out (H w) (A.shadow ())
  obtain ⟨h1, h2, h0⟩ := hH w
  refine marked_trees (Y := fun _ => Y) A (H w) o (fun x => o x && k x) (Marked o k) (a w)
    (fun x => (Γ.part w x).isSome) 1 1 q d h n m (ha w) hA (fun _ hf => hf.1)
    (fun x s hx hk => h0 x s hx fun hk' => hk (by simp [hx, hk']))
    (fun f s v ⟨⟨_, u⟩, c⟩ => Linked.plain_marked (H w) h1.1 h0 s v u c) h1 h2 _ _ _ fun t C => ?_
  rw [Nat.one_mul] at C
  have C' : Counts (recorded t) (fun c => a w c.1) (fun x => (Γ.part w x).isSome) 1 q d 0 (n + h) m' := by
    rcases hm with rfl | ⟨rfl, off⟩
    exacts [C.recorded, C.recorded_off fun c => off w c.1]
  rw [← looked_recorded]
  refine tree_le C' _ (fun _ => Set.toFinite _) _ (Linked.part_mono Γ w) (op w) (fun c => ho w c.1) e
    (fun F => ⟨Y, inferInstance, inferInstance, fun _ v => v, fun _ _ => PMF.map_id _, fun B _ r ψ hψ hs hf => ?_⟩) _ hA.1
  refine (Linked.chance_mono (Linked.wins_cut hΓ w F) r ψ).trans (hr w F B r ψ hψ hs ?_)
  simpa only [Nat.mul_one, Nat.add_one_sub_one, Nat.one_mul, Nat.add_zero] using hf
theorem linkLooks : HashChainLooks := by
  intro Q α R A o k q d h z n m ε hA hε hz W X Y T _ _ Γ H hΓ hH
  refine le_min (linkRule Q α R A o k q d h z n m ε hA hε hz W X Y T Γ H hΓ hH) ?_
  refine Linked.of_recorded A hA hΓ H (fun _ c => c matches .ask _) (fun _ _ e => e) (fun _ _ => True) (fun _ _ _ => trivial)
    (.inl rfl) hH _ (sq_nonneg _) fun w F B _ r ψ hψ hs hf => ?_
  have := link_run r ψ (Linked.cutGame Γ w F) z ε (Linked.cut_ok hΓ w F) hε hz hψ hs hf
  rw [link_eq] at this
  exact_mod_cast this
theorem closedLooks : ClosedChainLooks := by
  intro Q α R A o k q d h ν n m γ ε hA hε W X Y T _ _ Γ H hΓ hn hH
  refine le_min (closedRule Q α R A o k q d h ν n m γ ε hA hε W X Y T Γ H hΓ hn hH) ?_
  refine Linked.of_recorded A hA hΓ H (fun w c => c matches .ask _ && (Γ.part w c.point).isNone)
    (fun _ _ e => (Bool.and_eq_true_iff.1 e).1) (fun w x => (Γ.part w x).isNone)
    (fun _ _ e => (Bool.and_eq_true_iff.1 e).2)
    (.inr ⟨rfl, fun w c e => by simpa using (Bool.and_eq_true_iff.1 e).2⟩) hH _ (sq_nonneg _) fun w F B _ r ψ hψ hs hf => ?_
  have := closed_run r ψ (Linked.cutGame Γ w F) ν γ ε (Linked.cut_ok hΓ w F) hε (fun x => hn w x.1) hψ hs hf
  rw [closed_eq] at this
  exact_mod_cast this
theorem looksMatter : LooksMatter := by
  refine ⟨fun γ hγ => ?_, ?_⟩
  · unfold collisionBound
    have u : √(2 * (2 : ℝ) ^ 32 * 2 ^ 80) ≤ 2 ^ 57 := Real.sqrt_le_iff.2 ⟨by positivity, by norm_num⟩
    have u0 := Real.sqrt_nonneg (2 * (2 : ℝ) ^ 32 * 2 ^ 80)
    have v : √(2 * ((2 : ℝ) ^ 32 + 2 ^ 64) * (2 ^ 80 + 2 ^ 64)) ^ 2 = 2 * (2 ^ 32 + 2 ^ 64) * (2 ^ 80 + 2 ^ 64) :=
      Real.sq_sqrt (by positivity)
    have w : (2 * √(2 * (2 : ℝ) ^ 32 * 2 ^ 80) + 2 ^ 64) ^ 2 ≤ (2 * 2 ^ 57 + 2 ^ 64) ^ 2 := by gcongr
    rw [add_zero, add_zero, mul_pow, v, ← mul_assoc]
    refine mul_lt_mul_of_pos_right ?_ (by positivity)
    calc _ ≤ (2 : ℝ) ^ 18 * (2 * 2 ^ 57 + 2 ^ 64) ^ 2 := by gcongr
      _ < _ := by norm_num
  · have a : √((16 : ℝ)⁻¹) ^ 2 = 16⁻¹ := Real.sq_sqrt (by positivity)
    have b : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by positivity)
    simp only [chainBound, Nat.cast_zero, Nat.cast_one, mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, Real.sqrt_zero,
      Real.sqrt_one, one_div, mul_pow, a, b]
    norm_num
end Common.Walk
end
namespace Quantum
theorem looks_rules : CollideLooks ∧ HashChainLooks ∧ ClosedChainLooks ∧ LooksMatter :=
  ⟨Common.Walk.collideLooks, Common.Walk.linkLooks, Common.Walk.closedLooks, Common.Walk.looksMatter⟩
end Quantum
