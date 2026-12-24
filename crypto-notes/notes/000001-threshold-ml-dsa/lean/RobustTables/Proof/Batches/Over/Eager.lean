import RobustTables.Proof.Batches.Over.Eager.Cells

/-! # The secrets of items and the streams of the copy may be drawn first -/
noncomputable section
namespace RobustTables.Batch.Over
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Frame (Sort' withRounds spread gather naming)
open MoulinTables.Run.Over (nonceX shown kitOf tossOf ownOf)
open MoulinTables.Run.Laws (Fresh nonceFrom kitFrom)
open MoulinTables.Run.Touch (setAt)
open RobustTools (Extra)
open Firm
open scoped ENNReal
namespace Early
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : Extra (F.setting C C')}
  {X : Rules F C C'} {N : ℕ} {g : Fns Y E} {key : Key}

/-! ## The four premises of the early draw -/
theorem same (x : Turn Y E) (r : Right Y E) (ω ω') (h : Off r ω ω') : ahead X N g key false ω x r = ahead X N g key false ω' x r := by
  rcases kinds x with ⟨rid, S, rfl⟩ | ⟨j, t, rfl⟩ | o
  · simp only [ahead, touched_off r rid S h]
  · simp only [ahead_start, touched_off r _ _ h]
    refine ite_congr rfl (fun _ => congrArg _ (funext fun o => congrArg (PMF.map · _) (funext fun a => ?_))) fun _ => rfl
    unfold ending
    by_cases c : r.1.func.records (g.hash (.inl (.name (.inr t)))) = none
    · rw [h.2 _ c]
    · simp only [c, false_and, if_false]
  · rw [ahead_other ω x o, ahead_other ω' x o]
theorem grows (x : Turn Y E) (r : Right Y E) (ω ω') (h : Off r ω ω') : ∀ a ∈ (ahead X N g key false ω x r).support, Off a.2 ω ω' := by
  intro a m
  rcases kinds x with ⟨rid, S, rfl⟩ | ⟨j, t, rfl⟩ | o
  · rw [(PMF.mem_support_pure_iff ..).1 m]
    split_ifs
    · exact h.mono (fun _ _ e => (touched_rounds _ _ _ _ _ _ e).1) fun _ e => touched_records _ r rid S ▸ e
    · exact h
  · rw [ahead_start] at m
    split_ifs at m
    swap
    · rwa [(PMF.mem_support_pure_iff ..).1 m]
    cases e : X.request t with
    | none => rw [e] at m; rwa [(PMF.mem_support_pure_iff ..).1 m]
    | some o =>
      rw [e] at m
      obtain ⟨b, m₁, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
      obtain ⟨u, -, z⟩ := still_engOn _ _ (.inr (.start j (.inr t) ())) b m₁
      obtain ⟨u', -, z', -⟩ := ending_keeps (X := X) r _ j _ o _ b
      exact h.mono (fun _ _ e => (touched_rounds _ _ _ _ _ _ (by rwa [u', u] at e)).1) fun n e => by
        rw [← touched_records]; exact z n (z' ▸ e)
  · rw [ahead_other ω x o] at m
    obtain ⟨u, z, -⟩ := right_keeps x o r a m
    exact h.mono (fun _ _ e => u ▸ e) z
theorem keeps (ok : F.Ok) (names : Y.Ok) (x : Turn Y E) (r : Right Y E) (i : Inv r) : ∀ a ∈ (right X N g key x r).support, Inv a.2 := by
  intro a m
  rcases kinds x with ⟨rid, S, rfl⟩ | ⟨j, t, rfl⟩ | o
  · rw [right_read ok names _ _ _ i] at m
    split_ifs at m
    · obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m; exact touched_inv _ _ _ _ i
    · rwa [(PMF.mem_support_pure_iff ..).1 m]
  · rw [right_start ok names _ _ _ i] at m
    split_ifs at m
    swap
    · rwa [(PMF.mem_support_pure_iff ..).1 m]
    cases e : X.request t with
    | none => rw [e] at m; rwa [(PMF.mem_support_pure_iff ..).1 m]
    | some o =>
      rw [e] at m
      obtain ⟨v, -, m₀⟩ := (PMF.mem_support_bind_iff ..).1 m
      obtain ⟨b, m₁, m₂⟩ := (PMF.mem_support_bind_iff ..).1 m₀
      obtain ⟨h, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 m₂
      obtain ⟨u, k, -⟩ := still_engOn _ _ _ b m₁
      obtain ⟨u', k', -, w⟩ := ending_keeps (X := X) r _ j _ o h b
      unfold Inv
      rw [u', k', w, u, k]
      exact touched_inv _ _ _ _ i
  · exact (right_keeps x o r a m).2.2 i
theorem step (ok : F.Ok) (names : Y.Ok) (x : Turn Y E) (r : Right Y E) (i : Inv r) (ψ : Drawn F → x.Reply × Right Y E → ℝ≥0∞)
    (hψ : ∀ a ω ω', Off a.2 ω ω' → ψ ω a = ψ ω' a) : mean (unif (Drawn F)) (fun ω => mean (ahead X N g key false ω x r) (ψ ω)) =
      mean (right X N g key x r) fun a => mean (unif (Drawn F)) fun ω => ψ ω a := by
  rcases kinds x with ⟨rid, S, rfl⟩ | ⟨j, t, rfl⟩ | o
  · rw [right_read ok names _ _ _ i]
    simp only [ahead, mean_pure]
    split_ifs
    · rw [mean_map]
      exact touch_cell r rid S (fun r' ω => ψ ω ((r'.1.rounds rid S).map (·.1), r')) fun r' v ω e => hψ _ _ _ (off_setRaw v rid S e ω)
    · rw [mean_pure]
  · rw [right_start ok names _ _ _ i]
    simp only [ahead_start]
    split_ifs
    swap
    · simp only [mean_pure]
    cases X.request t with
    | none => simp only [Option.elim_none, mean_pure]
    | some o =>
      simp only [Option.elim_some, mean_map, mean_bind]
      set rid : F.Dg := g.hash (.inl (.name (.inr t)))
      refine (touch_cell r rid o.crew (fun r' ω => mean (engOn X g.hash r'.1 (.inr (.start j (.inr t) ()))) fun a => ψ ω (ending X r r' j rid o (ω.2 rid) a))
        fun r' v ω e => mean_congr _ fun a m => hψ _ _ _ (off_setRaw v rid o.crew ?_ ω)).trans (mean_congr _ fun v _ => ?_)
      · rw [(ending_keeps r r' j rid o _ a).1, (still_engOn _ _ _ a m).1]; exact e
      rw [mean_comm]
      refine mean_congr _ fun a _ => ?_
      by_cases c : r.1.func.records rid = none ∧ a.2.func.records rid ≠ none
      · refine cell (fun ω : Drawn F => ω.2 rid) (fun ω h => (ω.1, update ω.2 rid h)) (fun _ _ => by simp) (fun _ _ => by simp)
          (fun h ω => ψ ω (ending X r _ j rid o h a)) fun h v ω => hψ _ _ _ ⟨fun _ _ _ => rfl, fun n e => ?_⟩
        refine update_of_ne (a := n) (a' := rid) ?_ v ω.2
        rintro rfl
        exact c.2 ((ending_keeps r _ j _ o h a).2.2.1 ▸ e)
      · simp only [ending, if_neg c, mean_const]
  · simp only [ahead_other _ x o]
    exact mean_comm ..
/-- The early draw, for whole games. -/
theorem win_early {σ Ω : Type} (o : Ora Y) (μ : PMF Ω) {k : Ω → (x : Turn Y E) → σ → PMF (x.Reply × σ)} {k₀ : (x : Turn Y E) → σ → PMF (x.Reply × σ)}
    {Inv : σ → Prop} {Off : σ → Ω → Ω → Prop} (same : ∀ x s ω ω', Off s ω ω' → k ω x s = k ω' x s)
    (grows : ∀ x s ω ω', Off s ω ω' → ∀ r ∈ (k ω x s).support, Off r.2 ω ω') (keeps : ∀ x s, Inv s → ∀ r ∈ (k₀ x s).support, Inv r.2)
    (step : ∀ x s, Inv s → ∀ ψ : Ω → x.Reply × σ → ℝ≥0∞, (∀ r ω ω', Off r.2 ω ω' → ψ ω r = ψ ω' r) →
      mean μ (fun ω => mean (k ω x s) (ψ ω)) = mean (k₀ x s) fun r => mean μ fun ω => ψ ω r)
    (P : Player Y E (Bytes × Sig)) (book : σ → Book p) (s : σ) (i : Inv s) : mean μ (fun ω => win o key P (k ω) book s) = win o key P k₀ book s := by
  refine run (k := fun ω => host o (k ω)) (k₀ := host o k₀) (Inv := Inv) (Off := Off) μ ?_ ?_ ?_ ?_ P _ s i
  · rintro (z | x) r ω ω' h
    exacts [rfl, same x r ω ω' h]
  · rintro (z | x) r ω ω' h a m
    · rwa [(PMF.mem_support_pure_iff ..).1 m]
    · exact grows x r ω ω' h a m
  · rintro (z | x) r i a m
    · rwa [(PMF.mem_support_pure_iff ..).1 m]
    · exact keeps x r i a m
  · rintro (z | x) r i ψ h
    · simp only [host, mean_pure]
    · exact step x r i ψ h
theorem inv_first : Inv (firstR : Right Y E) := ⟨fun h => absurd rfl h, fun _ h => h.elim⟩
end Early
open Early

theorem eager : Eager := fun _ _ _ _ _ _ _ _ _ J g _ P =>
  (win_early g.right _ same grows (keeps J.frame J.names) (Early.step J.frame J.names) P _ _ inv_first).le

end RobustTables.Batch.Over
