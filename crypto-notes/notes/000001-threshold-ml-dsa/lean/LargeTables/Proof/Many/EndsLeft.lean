import LargeTables.Proof.Many.EndsTables

/-! # The game of many runs, on the one family of oracles -/
noncomputable section
namespace LargeTables.Run.Many
open Common Common.KeyOnly Common.Prog Finset Function Classical SeedEngine LargeTables.Setting Frame Over
open MoulinTables (Shares)
open scoped ENNReal
variable {p : Profile} {F : Frame p} {k : ℕ} (C C' : Finset p.Party) (N : ℕ) (X : F.Rules) (ν : Shares → PMF Pair) (i : Fin k) {α β : Type}
open MoulinTables.Run.Normal (join keeps_inl keeps_inr mean_aside accepts_via)
open Normal (both func_answer engine_eq lastL)

theorem code_abs (x : F.Codes k F.setting.Both (Both.Ans _) α) (s : F.setting.Func × Tab (UV F k)) :
    (lawWith (Common.under (ro lawU) (codeL C C' X i)) x s).map (fun r => (r.1, opened i r.2)) =
    lawWith (Common.under (Common.under (Common.under (ro (Hash.law _)) (both C C' X)) (keeps fun _ => unif Out)) (keeps Tagged.law)) x (opened i s) := by
  refine lawWith_abs (opened i) (fun z s => ?_) x s
  obtain ⟨f, T⟩ := s
  rcases z with (c | z) | z
  · rw [opened, keeps_inl, keeps_inl]
    have := congrArg (PMF.map fun r => (r.1.1, r.2.1, r.2.2.1, r.1.2, r.2.2.2.2)) (run_prime i (both C C' X c f) T)
    simp only [Common.under, codeL, engine_eq, PMF.map_comp] at this ⊢
    exact this
  · rw [opened, keeps_inl, keeps_inr]
    have := ro_hash i T z f
    simp only [Common.under, codeL, lawWith_map, up, onHash, via_call, lawWith_call, PMF.map_comp] at this ⊢
    exact this
  · rw [opened, keeps_inr]
    have := ro_tag i T z f
    simp only [Common.under, codeL, lawWith_map, PMF.map_comp] at this ⊢
    exact this
/-- The host of the game. -/
def hosting (M : Fin k → Mat) : (c : Act F k) → F.Homes k → F.Codes k F.setting.Both (Both.Ans _) (c.Ans × F.Homes k)
  | .inl z, s => (·, s) <$> call (R := Two (Two (Both.Ans F.setting) fun _ => Out) Tagged.Val) (.inl (.inr z))
  | .inr x, s => s.move (within C C' N F.runPorts ν (M x.1) x.1) x.1 x.2
/-- The last test, on H alone. -/
def lastAll (r : (Fin k × Bytes × Sig) × F.Homes k) : Common.P Prop := do
  let forged ← (r.2.home r.1.1).desk.book.key.elim (pure False) fun key => do
    pure ((← accepts call 55 key.pk r.1.2.1 r.1.2.2) ∧ r.1.2.1 ∉ (r.2.home r.1.1).desk.book.signed)
  pure (forged ∨ ∃ i, (r.2.home i).desk.book.key ≠ none ∧ (r.2.home i).split)
theorem playAll_eq (P : F.Runners k) : playAll C C' N F.runPorts ν P = sample (unif (Fin k → Mat)) >>= fun M =>
    aside Tagged.law (P.serve (hosting C C' N ν M) {}) >>= fun r => (lastAll r).via fun z => call (R := Two (Both.Ans F.setting) fun _ => Out) (.inr z) := by
  rw [playAll]
  refine congrArg _ (funext fun M => congrArg₂ _ (by congr 2; funext c s; rcases c with c | c <;> rfl) (funext fun ⟨⟨r, msg, sg⟩, s⟩ => ?_))
  simp only [lastAll, via_bind, via_pure]
  cases (s.home r).desk.book.key with
  | none => rfl
  | some key => simp only [Option.elim, via_bind, via_pure, ← accepts_via]
/-- The chance of a test on H from the table b on. -/
def onH (x : Common.P Prop) (b : Tab fun _ : Bytes => Out) : ℝ≥0∞ := mean (lawWith (ro fun _ => unif Out) x b) fun r => ind r.1
theorem last_le (r : (Fin k × Bytes × Sig) × F.Homes k) (b) : onH (lastAll r) b ≤ ∑ i, onH (lastL (r.1.2, r.2.home i)) b := by
  by_cases h : ∃ i, (r.2.home i).desk.book.key ≠ none ∧ (r.2.home i).split
  · obtain ⟨i, hk, hs⟩ := h
    refine (mean_ind_le_one _ _).trans (le_trans ?_ (single_le_sum (f := fun i => onH (lastL (r.1.2, r.2.home i)) b) (fun _ _ => zero_le) (mem_univ i)))
    obtain ⟨key, e⟩ := Option.ne_none_iff_exists'.1 hk
    simp only [onH, lastL, e, mean_lawWith_seq, mean_lawWith_pure]
    exact le_mean _ fun _ _ => (ind_pos (.inl hs)).ge
  · refine le_trans ?_ (single_le_sum (f := fun i => onH (lastL (r.1.2, r.2.home i)) b) (fun _ _ => zero_le) (mem_univ r.1.1))
    simp only [onH, lastAll, lastL, h, or_false]
    cases (r.2.home r.1.1).desk.book.key with
    | none => simp only [Option.elim, mean_lawWith_seq, mean_lawWith_pure, le_refl]
    | some key =>
      simp only [Option.elim, mean_lawWith_seq, mean_lawWith_pure]
      exact mean_mono _ fun _ _ => ind_mono .inr
theorem wins_eq (m : Bytes × Sig) (h : F.Home) : winsL m h = (lastL (m, h)).via onHash := by
  simp only [lastL, winsL]
  split
  · rename_i k hk; simp only [hk, via_bind, via_pure, ← accepts_via]
  · rename_i hk; simp only [hk, via_pure]
include i in
theorem val_wins (m : Bytes × Sig) (h : F.Home) (T : Tab (UV F k)) : val (up (winsL m h)) T = onH (lastL (m, h)) (bOf T) := by
  rw [wins_eq]; exact run_hash i _ T ind

/-- **The union over the runs.** -/
theorem left_le (P : F.Runners k) : allOnRuns C C' N X ν P ≤
    (∑ i, mean (unif (Fin k → Mat)) fun M => val (gameAt C C' N X ν i M P) fun _ => none).toReal := by
  have e (y : Prog F.setting.Both (Both.Ans _) Prop) : (func C C' X.profile).Pr y =
      (mean (lawWith (Common.under (ro (Hash.law _)) (both C C' X)) y ({}, fun _ => none)) fun r => ind r.1).toReal := by
    rw [Env.pr_eq_mean, func_answer]
    exact congrArg ENNReal.toReal ((mean_map _ _ _).trans (mean_pure _ _))
  rw [allOnRuns, e]
  refine ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun _ _ => mean_ne_top _ fun _ => mean_ind_le_one _ _) ?_
  rw [closed, mean_aside, playAll_eq, mean_lawWith_sample_seq, ← mean_sum]
  refine mean_mono _ fun M _ => ?_
  rw [mean_lawWith_seq, mean_aside]
  refine (mean_mono _ (g' := fun r => ∑ i, onH (lastL (r.1.1.2, r.1.2.home i)) r.2.2.1) fun r _ => ?_).trans ?_
  · obtain ⟨r, t, b, f, a⟩ := r
    refine le_trans (le_of_eq ?_) (last_le r b)
    rw [lawWith_via, onH]
    have := lawWith_abs (h := ro fun _ : Bytes => unif Out) (fun b : Tab fun _ : Bytes => Out => (b, f, a))
      (h' := fun x s => lawWith (Common.under (Common.under (ro (Hash.law _)) (both C C' X)) (keeps fun _ => unif Out))
        (call (R := Two (Both.Ans F.setting) fun _ => Out) (.inr x)) s) (fun z b => by rw [lawWith_call, keeps_inr]) (lastAll r) b
    rw [← this, mean_map]
  rw [mean_sum]
  refine sum_le_sum fun i _ => le_of_eq ?_
  have o : opened (F := F) i (({} : F.setting.Func), fun _ => none) = (fun _ => none, fun _ => none, {}, fun _ => none) := by
    refine Prod.ext (funext fun z => ?_) rfl
    rcases z with ⟨_ | r, _ | _⟩ | ⟨r, z⟩ <;> simp only [opened, merge, ite_self]
  refine (congrArg (fun s => mean (lawWith _ _ s) _) o.symm).trans ?_
  rw [← code_abs C C' X i, mean_map]
  refine (mean_lawWith_serve (ro lawU) (codeL C C' X i) (P.serve (hosting C C' N ν M) {}) _ _ fun r => onH (lastL (r.1.1.1.2, r.1.1.2.home i)) (bOf r.2)).symm.trans ?_
  rw [serve_serve_pair, mean_lawWith_map, gameAt, val, mean_lawWith_seq]
  refine congrArg₂ _ ?_ (funext fun r => (val_wins i _ _ _).symm)
  congr 2; funext c s
  rcases c with z | x
  · simp only [hosting, hostL, serve_map, serve_call, codeL, Functor.map_map]
  · rfl

end LargeTables.Run.Many
