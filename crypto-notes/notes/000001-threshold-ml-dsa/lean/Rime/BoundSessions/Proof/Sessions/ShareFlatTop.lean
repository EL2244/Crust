import Rime.BoundSessions.Proof.Sessions.ShareFlat
open Common.Hop
noncomputable section
namespace Rime.BoundSessions.Share.Mk
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Masked (Wraps)
open Rime.BoundSessions.Share.Masked (Req)
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n}
def Knows (G : Option (Group (Gs ρ W))) : Cond ρ W := fun K T σ => ∃ G', (G = some G' ∨ K.signed = []) ∧ Known G' K T σ ∧
  ∀ a j, (σ a j).isSome → Who K.signed j a.1
def Rel (s s' : State ρ W × Tb ρ W) : Prop :=
  InvT s.1 s.2 ∧ ∃ σ, s' = (s.1.put σ, strip s.2) ∧ Knows s.1.base.group s.1.kept s.2 σ
theorem Knows.at {G : Group (Gs ρ W)} {K T σ} (h : Knows (some G) K T σ) : Known G K T σ := by
  obtain ⟨G', e | e, ⟨Λ, t, n⟩, -⟩ := h
  · cases e; exact ⟨Λ, t, n⟩
  · exact ⟨Λ, t, fun a lab H y => by obtain ⟨_, _, _, _, _, _, m, -⟩ := n a lab H y; simp [e] at m⟩
variable (G : Group (Gs ρ W)) (i : Fin ρ.n) (E : PieceSet (Gs ρ W) → Pair) (k : Fin ρ.n → Key) (l : Link ρ W) (t : Tok ρ)
  (c : Masked.Session ρ W) (sd : Fin ρ.n → Seed)
theorem signing_log (K : Kept ρ W) : Leaves (fun r => K.log ⊆ r.2.log) (signing G i E k inner l t c sd K) :=
  leaves_bind ((calm_opening G c sd).later K) fun r h => by
    dsimp only; split_ifs
    · exact leaves_weaken ((reads_rest G i E k reads_inner l t c _).later _) fun _ y _ z => y.2 (h.2 z)
    · exact h.2
theorem judge_signing : Judge G (Knows (some G)) (signing G i E k inner l t c sd) (signing G i E k summed l t c sd)
    fun _ => Knows (some G) := fun K T σ F F' x z le => by
  simp only [signing, run, run_bind, lazyT_bind, avg_bind']
  refine calm_le (calm_opening G c sd) K T σ fun r hr => ?_
  have lt := leaves_of_path ((calm_opening G c sd).later K) r hr
  have kn (K' : Kept ρ W) (s : K.signed ⊆ K'.signed) (e : K'.log = r.1.2.log) : Known G K' r.2 σ :=
    x.at.mono s (e ▸ lt.2) (grows _ _ r hr) (at_keeps ((calm_opening G c sd).calls K) r hr)
  obtain ⟨_, -, -, w⟩ := x
  dsimp only; split_ifs
  · refine judge_rest E k l (old := r.1.2.signed) (r.1.2.sign _) r.2 σ F F' ⟨rfl, kn _ (lt.1 ▸ List.subset_cons_self ..) rfl,
      fun a j h => ?_, fun m _ h => lt.1 ▸ w _ i h⟩ z fun a K T σ y => le a K T σ ⟨G, .inl rfl, y⟩
    obtain ⟨t', c', o', m, e⟩ := w a j h
    exact ⟨t', c', o', List.mem_cons_of_mem _ (lt.1 ▸ m), e⟩
  · simp only [run_pure, lazyT_pure, avg_pure]
    exact le _ _ _ σ ⟨G, .inl rfl, kn _ (lt.1 ▸ fun _ y => y) rfl, lt.1 ▸ w⟩
variable (C' : PieceSet (Gs ρ W))
theorem answer_log (x) (s : State ρ W) : Leaves (fun r => s.kept.log ⊆ r.2.kept.log) (answer C' (masked inner) x s) := by
  obtain ⟨p, -, e, -, l⟩ | ⟨G, i, E, k, l, t, c, sd, φ, -, hφ, -, e⟩ := answer_split C' x s
  · rw [e]; exact leaves_weaken l fun _ y => y.1.2
  · rw [show answer C' (masked inner) x s = _ from e inner s.kept.sent]
    exact leaves_map' (leaves_weaken (signing_log G i E k l t c sd _) fun r y => (hφ r).1 ▸ y)
theorem not_apart {K K' : Kept ρ W} (h : K.log ⊆ K'.log) (d : ¬ K.Apart) : ¬ K'.Apart := fun a => d fun x p y q => a x (h p) y (h q)
theorem fin_dead (weak o) (s : State ρ W × Tb ρ W) (d : ¬ s.1.kept.Apart) : finL true weak o s = 0 := by
  have : Leaves (· = false) (final (masked inner) weak true o s.1) := by
    unfold final; split_ifs
    · rfl
    · cases s.1.base.group with
      | none => rfl
      | some g => exact leaves_map' (leaves_weaken ((Calm.onF _).later _) fun r y => by simp [not_apart y.2 d])
  rw [finL, lazy_eq_map, PMF.apply_eq_zero_iff, PMF.mem_support_map_iff]
  rintro ⟨r, hr, e⟩
  simpa [e] using leaves_of_path this r hr
theorem fin_put (weak o) (s : State ρ W) (T σ) : finL true weak o (s.put σ, strip T) = finL true weak o (s, T) := by
  have : final (masked inner) weak true o (s.put σ) = final (masked inner) weak true o s := by
    simp only [final, State.put, (Calm.onF _).frame, Functor.map_map]; rfl
  simp only [finL, lazy_eq_map, this]
  rw [show lazyT _ _ (strip T) = _ from run_strip (final_calls weak o s) T, PMF.map_comp]; rfl
theorem host_le (x) (s s' : State ρ W × Tb ρ W) (F F' : x.Reply × State ρ W × Tb ρ W → ℝ≥0∞) (h : Rel s s')
    (z : ∀ r s, ¬ s.1.kept.Apart → F (r, s) = 0) (le : ∀ r s s', Rel s s' → F (r, s) ≤ F' (r, s')) :
    avg (hostL C' true inner x s) F ≤ avg (hostL C' true summed x s') F' := by
  obtain ⟨I, σ, rfl, kn⟩ := h
  have inv := invT_answer (ν := Low.law true) inner_keeps C' x I
  rw [hostL, hostL, avg_map, avg_map]
  obtain ⟨p, e', e, c, l⟩ | ⟨G, i, E, k, l, t, c, sd, φ, hG, hφ, put, e⟩ := answer_split C' x s.1
  · rw [e] at inv ⊢; rw [e']
    refine quiet_le c _ _ fun r hr => le _ _ _ ⟨inv r hr, σ, rfl, ?_⟩
    obtain ⟨lt, gr⟩ := leaves_of_path l r hr
    obtain ⟨G, a, b, w⟩ := kn
    refine ⟨G, ?_, b.mono (lt.1 ▸ fun _ y => y) lt.2 (grows _ _ r hr) (at_keeps c r hr), lt.1 ▸ w⟩
    rcases a with a | a
    · exact .inl ((gr.resolve_right (by simp [a])).trans a)
    · exact .inr (lt.1.trans a)
  · rw [show answer C' (masked inner) x s.1 = φ <$> signing G i E k inner l t c sd s.1.kept from e inner s.1.kept.sent] at inv ⊢
    rw [e, lazyT_map, lazyT_map, avg_map, avg_map]
    have iv (r) (hr : r ∈ (run (signing G i E k inner l t c sd s.1.kept) s.2).support) : InvT (φ r.1).2 r.2 :=
      inv (φ r.1, r.2) (by rw [lazyT_map]; exact (PMF.mem_support_map_iff _ _ _).2 ⟨r, hr, rfl⟩)
    refine (avg_le_avg _ fun r hr => ?_).trans (judge_signing G i E k l t c sd s.1.kept s.2 σ
      (fun r => if InvT (φ r.1).2 r.2 then F ((φ r.1).1, (φ r.1).2, r.2) else 0) _ (hG ▸ kn) (fun r d => ?_) fun a K T σ y => ?_)
    · rw [if_pos (iv r hr)]
    · split_ifs with y
      exacts [z _ _ (d _ r.2 ((hφ r.1).1 ▸ .refl _) (.refl _) (hφ r.1).2 y), rfl]
    · split_ifs with w
      · dsimp only; rw [put (a, K) σ]
        exact le _ _ _ ⟨w, σ, rfl, by rw [(hφ _).1, (hφ _).2]; exact y⟩
      · exact bot_le
theorem flats (T : Tools) : Flats := by
  intro ρ W C' weak B _ _
  rw [← masked_inner, ← masked_summed, ← ENNReal.ofReal_le_ofReal_iff (chance_nonneg' _ _), valued_stored C' T, valued_stored C' T]
  refine avg_le_avg _ fun y hy => val_le_dead Rel (fun s => ¬ s.1.kept.Apart) (fin_dead weak) (fun x s d r hr => ?_)
    (fun o s s' h => ?_) (host_le C') _ _ _ ⟨invT_begin y hy, fun _ _ => none, ?_⟩
  · obtain ⟨r', hr', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact not_apart (leaves_of_path (answer_log C' x s.1) r' hr') d
  · obtain ⟨-, σ, rfl, -⟩ := h; exact (fin_put weak o s.1 s.2 σ).ge
  · have e : y.1.2.kept = .empty := leaves_of_path (P := fun r : _ × State ρ W => r.2.kept = .empty) (leaves_map _ fun _ => rfl) y hy
    have n (z) : y.2 z = none := avoid_keeps (z₀ := z) (p := begin) (fun _ _ _ _ _ _ => trivial) y hy
    refine ⟨Prod.ext ?_ (funext fun z => by simp [strip, n]), ⟨0, 0, 0, 0, fun _ => none⟩, .inr (by rw [e]; rfl),
      ⟨fun _ => none, ⟨by simp, fun x h => by simp [Tb.at, n] at h⟩, by simp⟩, by simp⟩
    rw [State.put, show y.1.2.kept.put (fun _ _ => none) = y.1.2.kept by rw [e]; rfl]
end Rime.BoundSessions.Share.Mk
