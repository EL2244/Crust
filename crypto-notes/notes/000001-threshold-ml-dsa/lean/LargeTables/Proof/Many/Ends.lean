import LargeTables.Proof.Many.EndsLeft

/-! # The game of one run under the adversary against it, and the sum over the runs -/
noncomputable section
namespace LargeTables.Run.Many
open Common Common.KeyOnly Common.Prog Finset Function Classical SeedEngine LargeTables.Setting Frame Over
open MoulinTables (Shares)
open scoped ENNReal
variable {p : Profile} {F : Frame p} {k : ℕ} (C C' : Finset p.Party) (N : ℕ) (X : F.Rules) (ν : Shares → PMF Pair) (i : Fin k) {α β : Type}
open MoulinTables.Run.Normal (join keeps_inl keeps_inr mean_aside)
open Normal (hostOf whole_eq ro_inl ro_inr join_none odds_eq left_normal)

theorem run_up (x : O F α) (T : Tab (ZV F)) (t : Tab (Tagged.Val (F := F) (k := k))) :
    lawWith (ro lawU) (up x) (join T t) = (lawWith (ro law) x T).map fun r => (r.1, join r.2 t) := by
  rw [up, lawWith_via]
  exact (lawWith_abs (fun a => join a t) (fun z a => by rw [lawWith_call]; exact (ro_inl lawU a t z).symm) x T).symm
theorem outer_abs (key : KeyOnly.Key) (x : F.Outer k α) (t s T) :
    (lawWith (Common.under (Common.under (ro law) (hostOf (left C C' N X ν false key))) (keeps Tagged.law)) x (t, s, T)).map
      (fun r => (r.1, r.2.2.1, join r.2.2.2 r.2.1)) = lawWith (Common.under (ro lawU) (outer C C' N X ν key)) x (s, join T t) := by
  refine lawWith_abs (fun s : _ × _ × _ => (s.2.1, join s.2.2 s.1)) (fun z s => ?_) x (t, s, T)
  obtain ⟨t, s, T⟩ := s
  rcases z with (z | z) | z
  · rw [keeps_inl]
    simp only [Common.under, hostOf, outer, lawWith_map, run_up, PMF.map_comp]; rfl
  · rw [keeps_inl]
    simp only [Common.under, hostOf, outer, run_up, PMF.map_comp]; rfl
  · rw [keeps_inr]
    simp only [Common.under, outer, lawWith_map, mine, lawWith_call]
    rw [ro_inr lawU T t z]; simp only [PMF.map_comp]; rfl
theorem against_eq (P : F.Runners k) : against C C' N X ν i P = sample (unif (Fin k → Mat)) >>= fun M =>
    (fun o => o.1.2) <$> aside Tagged.law (P.serve (relay C C' N X ν i M) ({}, {})) := by
  rw [against]
  refine congrArg _ (funext fun M => ?_)
  congr 3
theorem right_eq (P : F.Runners k) : onRuns C C' N X false ν (against C C' N X ν i P) =
    (mean (ideal Stock.key) fun key => mean (unif (Fin k → Mat)) fun M => val (gameOne C C' N X ν i M key P) fun _ => none).toReal := by
  rw [left_normal, odds_eq, gameL, runL, LawfulMonad.bind_assoc, mean_lawWith_sample_seq]
  refine congrArg _ (congrArg _ (funext fun key => ?_))
  rw [mean_lawWith_seq, mean_lawWith_map, whole_eq, mean_lawWith_serve, against_eq, mean_lawWith_sample_seq]
  refine congrArg _ (funext fun M => ?_)
  rw [mean_lawWith_map, mean_aside]
  let φ (r : ((Fin k × Bytes × Sig) × F.Homes k × F.setting.Func) × (F.Home × F.setting.Func) × Tab (UV F k)) : ℝ≥0∞ := val (up (winsL r.1.1.2 r.2.1.1)) r.2.2
  refine Eq.trans (congrArg _ (funext fun r => ?_)) (((mean_map _ _ φ).symm.trans (congrArg (mean · φ) (outer_abs C C' N X ν key _ _ _ _))).trans ?_)
  · simp only [φ, val, run_up, mean_map]
  rw [join_none]
  refine (mean_lawWith_serve (ro lawU) (outer C C' N X ν key) (P.serve (relay C C' N X ν i M) ({}, {})) _ _ fun r => φ (r.1.1, r.1.2, r.2)).symm.trans ?_
  rw [serve_serve_pair, mean_lawWith_map, gameOne, val, mean_lawWith_seq]
  rfl
theorem matrices (φ : (Fin k → Mat) → ℝ≥0∞) :
    (mean (ideal Stock.key) fun key => mean (unif (Fin k → Mat)) fun M => φ (update M i key.1.2)) = mean (unif (Fin k → Mat)) φ := by
  let g : Mat × (Fin k → Mat) → Mat × (Fin k → Mat) := fun x => (x.2 i, update x.2 i x.1)
  have hg : Involutive g := fun x => by simp [g]
  have := mean_unif_equiv hg.toPerm fun x => φ x.2
  rw [mean_unif_prod, mean_unif_prod] at this
  replace this := this.trans (mean_const _ (mean (unif (Fin k → Mat)) φ))
  rw [← this, ideal]
  simp only [mean_bind', mean_pure', mean_const]
  rw [mean_unif_prod]
  simp only [mean_const, Involutive.coe_toPerm, g]
theorem rel_start : Rel (F := F) X i ({}, {}) (({}, {}), {}, {}) where
  inv := ⟨rfl, rfl, nofun, fun _ h => (h rfl).elim, nofun, nofun, fun _ _ _ h => (h rfl).elim, nofun⟩
  homes _ _ := rfl
  salts := rfl
  ready := rfl
  owner := rfl
  home := rfl
  copy := ⟨.rfl, rfl, rfl, fun _ _ => rfl, rfl, rfl, fun _ => .none, fun _ => ⟨rfl, fun _ => rfl⟩⟩
  part := ⟨.rfl, rfl, rfl, fun _ _ => rfl, fun _ _ => (ite_self _).symm, fun _ _ => (ite_self _).symm, fun _ => rfl, fun _ => (ite_self _).symm⟩
theorem run_le (step : Step) (M : Fin k → Mat) (key : KeyOnly.Key) (P : F.Runners k) {l r} (h : Rel X i l r) (T) :
    val (P.serve (hostL C C' N X ν i (update M i key.1.2)) l >>= fun o => up (winsL o.1.2 (o.2.1.home i))) T ≤
      val (P.serve (hostR C C' N X ν i M key) r >>= fun o => up (winsL o.1.2 o.2.2.1)) T := by
  induction P generalizing l r T with
  | ret a =>
    refine le_of_eq (congrArg (fun x => val (up x) T) ?_)
    show winsL a.2 (l.1.home i) = winsL a.2 r.2.1
    rw [h.home]; rfl
  | draw μ f ih =>
    simp only [draw_eq, serve_seq, serve_sample, bind_map_left, LawfulMonad.bind_assoc, val, mean_lawWith_sample_seq]
    exact mean_mono _ fun b _ => ih b h T
  | ask c f ih =>
    simp only [ask_eq, serve_seq, serve_call, LawfulMonad.bind_assoc]
    exact step p F k C C' N X ν i M key l r h c _ _ (fun a l r h T => ih a h T) T

/-- **The sum over the runs.** -/
theorem eachLe_of (step : Step) (p : Profile) (F : Frame p) (X : F.Rules) (C C' : Finset p.Party) (Q k : ℕ) (ν : Shares → PMF Pair) (P : F.Runners k) :
    allOnRuns C C' Q X ν P ≤ ∑ i, onRuns C C' Q X false ν (against C C' Q X ν i P) := by
  refine (left_le C C' Q X ν P).trans ?_
  rw [ENNReal.toReal_sum fun _ _ => mean_ne_top _ fun _ => show val _ _ ≤ 1 from mean_ind_le_one _ _]
  refine sum_le_sum fun i _ => ?_
  rw [right_eq, ← matrices i]
  exact ENNReal.toReal_mono (mean_ne_top _ fun _ => mean_le_one _ fun _ => mean_ind_le_one _ _)
    (mean_mono _ fun key _ => mean_mono _ fun M _ => run_le C C' Q X ν i step M key P (rel_start X i) _)

end LargeTables.Run.Many
