import Common.LowBits.Proof.GameHost
import Common.LowBits.Proof.GameServe
/-! # Probes before the forger's run

The probes change nothing for a forger that gets the true `t`, and it seldom names a probed message. -/
noncomputable section
namespace Common.LowBits
open Classical Function
open scoped ENNReal
variable {Q α β γ δ σ : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)}

theorem lawWith_map (p : Prog Q R α) (g : α → β) (s : σ) (F : β × σ → ℝ≥0∞) :
    mean (lawWith h (g <$> p) s) F = mean (lawWith h p s) fun r => F (g r.1, r.2) := by
  rw [← bind_pure_comp, lawWith_bind, mean_bind]
  exact congrArg _ (funext fun r => mean_pure ..)
/-- A later run names one of `N` drawn values with chance at most `N ε`, if no value has mass above `ε`. -/
theorem hit (hf : Forgets h) (μ : PMF β) {ε : ℝ≥0∞} (small : ∀ x, mean μ (fun m => oneIf (m = x)) ≤ ε)
    (core : β → Prog Q R γ) (mk : β → γ → δ) (key : δ → β) (hk : ∀ m w, key (mk m w) = m)
    (q : Prog Q R α) (g : α → β) (N : ℕ) (s : σ) :
    mean (lawWith h (each N fun _ => sample μ >>= fun m => mk m <$> core m) s)
      (fun r => val h q r.2 fun x => oneIf (∃ i, key (r.1 i) = g x)) ≤ N * ε := by
  induction N generalizing s with
  | zero => exact mean_le fun r _ => val_le fun x => by simp [oneIf]
  | succ N ih =>
    generalize hp : (fun _ : Fin N => sample μ >>= fun m => mk m <$> core m) = p at ih
    have first : mean μ (fun m => val h q s fun x => oneIf (m = g x)) ≤ ε :=
      (mean_comm ..).le.trans (mean_le fun r _ => small _)
    calc _ = mean μ fun m => mean (lawWith h (core m) s) fun r₁ => mean (lawWith h (each N p) r₁.2) fun r =>
          val h q r.2 fun x => oneIf (∃ i, key (Fin.cons (α := fun _ => δ) (mk m r₁.1) r.1 i) = g x) := by
          rw [each, hp, bind_assoc]
          refine (mean_bind ..).trans (congrArg _ (funext fun m => ?_))
          show mean (lawWith h (mk m <$> core m >>= _) s) _ = _
          rw [bind_map_left, lawWith_bind, mean_bind]
          refine congrArg _ (funext fun r₁ => ?_)
          rw [bind_pure_comp, lawWith_map]
      _ ≤ mean μ fun m => mean (lawWith h (core m) s) fun r₁ => mean (lawWith h (each N p) r₁.2) fun r =>
          val h q r.2 (fun x => oneIf (m = g x)) + val h q r.2 fun x => oneIf (∃ i, key (r.1 i) = g x) := by
          refine mean_mono fun m => mean_mono fun r₁ => mean_mono fun r => ?_
          rw [← val_add]
          refine val_mono fun x => (oneIf_mono ?_).trans (oneIf_or _ _)
          rw [Fin.exists_fin_succ, Fin.cons_zero, hk]
          exact id
      _ ≤ mean μ fun m => val h q s (fun x => oneIf (m = g x)) + N * ε := by
          refine mean_mono fun m => ?_
          simp only [mean_add, hf.prog]
          exact add_le_add_right (mean_le fun r _ => ih r.2) _
      _ ≤ _ := by
          rw [mean_add, mean_const, Nat.cast_succ, add_mul, one_mul, add_comm]
          exact add_le_add_right first _

theorem message_small (pre : Bytes) (x : Bytes) : mean (message pre) (fun m => oneIf (m = x)) ≤ 1 / 2 ^ 512 := by
  show mean ((unif Dig).map _) _ ≤ _
  rw [mean_map]
  by_cases e : ∃ m : Dig, pre ++ List.ofFn m = x
  · obtain ⟨m, rfl⟩ := e
    rw [mean, tsum_eq_single m fun b hb => by
      rw [oneIf, if_neg fun h => hb (List.ofFn_injective (List.append_cancel_left h)), mul_zero]]
    rw [oneIf, if_pos rfl, mul_one, PMF.uniformOfFintype_apply, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      one_div, show 256 = 2 ^ 8 from rfl, ← pow_mul, Nat.cast_pow, Nat.cast_ofNat]
  · exact mean_le fun m _ => by rw [oneIf, if_neg fun h => e ⟨m, h⟩]; exact zero_le

theorem hit_probes (hf : Forgets h) (hash : Bytes → Prog Q R Out) (pre : Bytes) (L : ℕ) (a : Rho × Mat) (k : Pair)
    (q : Prog Q R α) (g : α → Bytes) (N : ℕ) (s : σ) :
    mean (lawWith h (each N fun _ => probeAt hash pre L a k) s)
      (fun r => val h q r.2 fun x => oneIf (∃ i, (r.1 i).2.1 = g x)) ≤ N * (1 / 2 ^ 512) := by
  have e : probeAt hash pre L a k = sample (message pre) >>= fun m =>
      (fun w : Option Row × Entry => (w.1, m, w.2.2)) <$> probeOn hash L a k m := by
    refine congrArg (sample (message pre) >>= ·) (funext fun m => ?_)
    simp only [probeOn, map_bind, map_pure]
  rw [e]
  exact hit hf _ (message_small pre) _ _ (fun v : Option Row × Entry => v.2.1) (fun _ _ => rfl) q g N s

/-- The end of a game: the forger runs on `t`, and its output must verify and be new for its own log and for `log`. -/
def ending (run : β → Prog Q R (α × List γ)) (verify : α → Prog Q R Prop) (new : α → List γ → Prop) (t : β)
    (log : List γ) : Prog Q R Prop := do
  let r ← run t
  pure ((← verify r.1) ∧ new r.1 (r.2 ++ log))
theorem ending_le (hf : Forgets h) (run : β → Prog Q R (α × List γ)) (verify : α → Prog Q R Prop)
    (new : α → List γ → Prop) (t : β) (p : Prog Q R δ) (guess : δ → β) (log : δ → List γ) (met : δ → α → Prop)
    (fresh : ∀ v x l, ¬ met v x → new x (l ++ []) → new x (l ++ log v)) (s : σ) :
    val h (ending run verify new t []) s oneIf ≤ val h (p >>= fun v => ending run verify new (guess v) (log v)) s oneIf +
      val h p s (fun v => oneIf (guess v ≠ t)) + mean (lawWith h p s) fun r => val h (run t) r.2 fun x => oneIf (met r.1 x.1) := by
  rw [← hf.prog p, val_bind, val, ← mean_add, ← mean_add]
  refine mean_mono fun r => ?_
  by_cases e : guess r.1 = t
  · refine le_trans ?_ (add_le_add_left le_self_add _)
    simp only [e, ending, val_bind, val_pure]
    rw [val, ← mean_add]
    refine mean_mono fun x => ?_
    by_cases m : met r.1 x.1.1
    · exact (mean_le fun _ _ => oneIf_le_one _).trans (by simp [oneIf, m])
    · exact le_trans (mean_mono fun b => oneIf_mono fun w => ⟨w.1, fresh _ _ _ m w.2⟩) le_self_add
  · refine (val_le oneIf_le_one).trans (le_trans ?_ le_self_add)
    simp [oneIf, e]
end Common.LowBits
