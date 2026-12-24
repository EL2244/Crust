import Rime.Mldsa87.Proof.Stamped.Flat
noncomputable section
namespace Rime.Mldsa87.Share.Mk
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Mldsa87.Stamped (Req Batch)
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n}
def Knows (G : Option (Group (Gs ρ W))) : Cond ρ W := fun K T σ => ∃ G', (G = some G' ∨ K.signed = []) ∧ Known G' K T σ ∧
  ∀ a j, (σ a j).isSome → Who K.signed j a.1
def Rel (s s' : State ρ W × Tb ρ W) : Prop :=
  InvT s.1 s.2 ∧ ∃ σ, s' = (s.1.put σ, strip s.2) ∧ Knows s.1.base.group s.1.kept s.2 σ
theorem Knows.at {G : Group (Gs ρ W)} {K T σ} (h : Knows (some G) K T σ) : Known G K T σ := by
  obtain ⟨G', e | e, ⟨b, Λ, t, n⟩, -⟩ := h
  · cases e; exact ⟨b, Λ, t, n⟩
  · exact ⟨b, Λ, t, fun a lab H y => by obtain ⟨_, _, _, _, _, _, m, -⟩ := n a lab H y; simp [e] at m⟩
theorem judge_signing (G : Group (Gs ρ W)) (i E k room l t c sd ctr ctx M) : Judge G (Knows (some G))
    (signing G i E k room inner l t c sd ctr ctx M) (signing G i E k room summed l t c sd ctr ctx M)
    fun _ => Knows (some G) := fun K T σ F F' x z le => by
  simp only [signing, run, run_bind, lazyT_bind, avg_bind']
  have ca := calm_opening G t c sd ctr ctx M
  refine calm_le ca K T σ fun r hr => ?_
  have lt := leaves_of_path (ca.later K) r hr
  have kn (K' : Kept ρ W) (b : K'.book = r.1.2.book) (s : K.signed ⊆ K'.signed) (e : K'.log = r.1.2.log) : Known G K' r.2 σ :=
    x.at.mono (b ▸ lt.4 x.at.1) s (e ▸ lt.2) (grows _ _ r hr) (at_keeps (ca.calls K) r hr)
  obtain ⟨_, -, -, w⟩ := x
  have J (o) := judge_rest (G := G) (i := i) (t := t) (c := c) (o := o) (old := r.1.2.signed) E k room l
  dsimp only
  generalize rest G i E k room inner l t c = p, rest G i E k room summed l t c = p' at J ⊢
  cases r.1.1 with
  | some o =>
    rw [Option.elim_some, Option.elim_some]
    refine J o (r.1.2.sign _) r.2 σ F F' ⟨⟨rfl, kn _ rfl (lt.1 ▸ List.subset_cons_self ..) rfl,
      fun a j h => ?_, fun m _ h => lt.1 ▸ w _ i h⟩, fun _ _ => trivial⟩ z fun a K T σ y => le a K T σ ⟨G, .inl rfl, y⟩
    obtain ⟨t', c', o', m, e⟩ := w a j h
    exact ⟨t', c', o', List.mem_cons_of_mem _ (lt.1 ▸ m), e⟩
  | none =>
    rw [Option.elim_none, Option.elim_none]
    simp only [run_pure, lazyT_pure, avg_pure]
    exact le _ _ _ σ ⟨G, .inl rfl, kn _ rfl (lt.1 ▸ fun _ y => y) rfl, lt.1 ▸ w⟩
variable (C' : PieceSet (Gs ρ W))
theorem fin_dead (o) (s : State ρ W × Tb ρ W) (d : ¬ s.1.kept.Good) : finL true o s = 0 := by
  have : Leaves (· = false) (final (masked inner) true o s.1) := by
    unfold final; split_ifs
    · rfl
    · cases s.1.base.group with
      | none => rfl
      | some g => exact leaves_map' (leaves_weaken ((Calm.onF _).later _) fun r y => by simp [mt y.good d])
  rw [finL, lazy_eq_map, PMF.apply_eq_zero_iff, PMF.mem_support_map_iff]
  rintro ⟨r, hr, e⟩
  simpa [e] using leaves_of_path this r hr
theorem fin_put (o) (s : State ρ W) (T σ) : finL true o (s.put σ, strip T) = finL true o (s, T) := by
  have : final (masked inner) true o (s.put σ) = final (masked inner) true o s := by
    simp only [final, State.put, (Calm.onF _).frame, Functor.map_map]; rfl
  simp only [finL, lazy_eq_map, this]
  rw [show lazyT _ _ (strip T) = _ from run_strip (final_calls o s) T, PMF.map_comp]; rfl
theorem host_le (x) (s s' : State ρ W × Tb ρ W) (F F' : x.Reply × State ρ W × Tb ρ W → ℝ≥0∞) (h : Rel s s')
    (z : ∀ r s, ¬ s.1.kept.Good → F (r, s) = 0) (le : ∀ r s s', Rel s s' → F (r, s) ≤ F' (r, s')) :
    avg (hostL C' true inner x s) F ≤ avg (hostL C' true summed x s') F' := by
  obtain ⟨I, σ, rfl, kn⟩ := h
  have inv := invT_answer (ν := Low.law true) keeps_inner C' x I
  rw [hostL, hostL, avg_map, avg_map]
  obtain ⟨p, e', e, c, l⟩ | ⟨G, i, E, k, room, l, t, c, sd, ctr, ctx, M, φ, hG, hφ, put, e⟩ := answer_split C' x s.1
  · rw [e] at inv ⊢; rw [e']
    refine quiet_le c _ _ fun r hr => le _ _ _ ⟨inv r hr, σ, rfl, ?_⟩
    obtain ⟨lt, gr⟩ := leaves_of_path l r hr
    obtain ⟨G, a, b, w⟩ := kn
    refine ⟨G, ?_, b.mono (lt.4 b.1) (lt.1 ▸ fun _ y => y) lt.2 (grows _ _ r hr) (at_keeps c r hr), lt.1 ▸ w⟩
    rcases a with a | a
    · exact .inl ((gr.resolve_right (by simp [a])).trans a)
    · exact .inr (lt.1.trans a)
  · rw [show answer C' (masked inner) x s.1 = φ <$> signing G i E k room inner l t c sd ctr ctx M s.1.kept from e inner s.1.kept.sent] at inv ⊢
    rw [e, lazyT_map, lazyT_map, avg_map, avg_map]
    have iv (r) (hr : r ∈ (run (signing G i E k room inner l t c sd ctr ctx M s.1.kept) s.2).support) : InvT (φ r.1).2 r.2 :=
      inv (φ r.1, r.2) (by rw [lazyT_map]; exact (PMF.mem_support_map_iff _ _ _).2 ⟨r, hr, rfl⟩)
    refine (avg_le_avg _ fun r hr => ?_).trans (judge_signing G i E k room l t c sd ctr ctx M s.1.kept s.2 σ
      (fun r => if InvT (φ r.1).2 r.2 then F ((φ r.1).1, (φ r.1).2, r.2) else 0) _ (hG ▸ kn) (fun r d => ?_) fun a K T σ y => ?_)
    · rw [if_pos (iv r hr)]
    · split_ifs with y
      exacts [z _ _ (d _ r.2 ((hφ r.1).1 ▸ .refl _) (.refl _) (hφ r.1).2 y), rfl]
    · split_ifs with w
      · dsimp only; rw [put (a, K) σ]
        exact le _ _ _ ⟨w, σ, rfl, by rw [(hφ _).1, (hφ _).2]; exact y⟩
      · exact bot_le
theorem _root_.Rime.Mldsa87.Share.flats (T : Tools) : Flats := by
  intro ρ W C' B _
  rw [← ENNReal.ofReal_le_ofReal_iff (chance_nonneg' _ _), valued_stored C' T, valued_stored C' T]
  refine avg_le_avg _ fun y hy => val_le_dead Rel (fun s => ¬ s.1.kept.Good) fin_dead (fun x s d r hr => ?_)
    (fun o s s' h => ?_) (host_le C') _ _ _ ⟨invT_begin y hy, fun _ _ => none, ?_⟩
  · obtain ⟨r', hr', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact mt (leaves_of_path (good_answer C' (tame_phase keeps_inner _ _) x s.1) r' hr') d
  · obtain ⟨-, σ, rfl, -⟩ := h; exact (fin_put o s.1 s.2 σ).ge
  · have e : y.1.2.kept = .empty := leaves_of_path (P := fun r : _ × State ρ W => r.2.kept = .empty) (Hop.leaves_map _ fun _ => rfl) y hy
    have n (z) : y.2 z = none := avoid_keeps (z₀ := z) (p := begin) (fun _ _ _ _ _ _ => trivial) y hy
    refine ⟨Prod.ext ?_ (funext fun z => by simp [strip, n]), ⟨0, 0, 0, 0, fun _ => none⟩, .inr (by rw [e]; rfl),
      ⟨by rw [e]; exact nofun, fun _ => none, ⟨by simp, fun x h => by simp [Tb.at, n] at h⟩, by simp⟩, by simp⟩
    rw [State.put, show y.1.2.kept.put (fun _ _ => none) = y.1.2.kept by rw [e]; rfl]
end Rime.Mldsa87.Share.Mk
