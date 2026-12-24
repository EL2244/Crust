import Refine.MoulinMajority.Join.FedRelay
open Common.Hop Moulin.Proof.Box MoulinMajority
/-! # A world that keeps step with the relay until a count is passed -/
noncomputable section
namespace Refine.Moulin.Fed
open Classical Function Shared.Games Common
open scoped ENNReal

/-- Once past holds it stays, so an end that needs its negation has no chance. -/
theorem none_after {Q W U α : Type} {R : Q → Type} (μ : PMF U) (move : U → (x : Q) → W → R x × W) (past : W → Prop)
    (stays : ∀ u x w, past w → past (move u x w).2) (bad : α → W → Prop) (hbad : ∀ a w, bad a w → ¬ past w) (p : Prog Q R α) :
    ∀ w, past w → (lawWith (fun x w => μ.map fun u => move u x w) p w).toOuterMeasure {e | bad e.1 e.2} = 0 := by
  induction p with
  | ret a =>
    intro w h
    simp only [lawWith, PMF.toOuterMeasure_pure_apply, Set.mem_setOf_eq]
    exact if_neg fun b => hbad a w b h
  | draw p f ih =>
    intro w h
    simp only [lawWith]
    rw [PMF.toOuterMeasure_bind_apply]
    simp [ih _ w h]
  | ask x f ih =>
    intro w h
    simp only [lawWith, map_bind_eq]
    rw [PMF.toOuterMeasure_bind_apply]
    exact ENNReal.tsum_eq_zero.2 fun u => mul_eq_zero_of_right _ (ih _ _ (stays u x w h))
/-- The coupling sim, where the two plays need to agree only until past holds. -/
theorem sim_until {Q W σ U α : Type} {R : Q → Type} (μ : PMF U) (o : Q → Bool) (move : U → (x : Q) → W → R x × W)
    (D : (x : Q) → U → σ → PMF (R x × σ)) (Rel : ℕ → W → σ → Prop) (M : ℕ) (bad : α → W → Prop) (K : α → σ → PMF Bool) (past : W → Prop)
    (stays : ∀ u x w, past w → past (move u x w).2) (hbad : ∀ a w, bad a w → ¬ past w)
    (hstep : ∀ x u n w t, Rel n w t → ¬ past w → (o x → n < M) → ∀ r ∈ (D x u t).support,
      (move u x w).1 = r.1 ∧ Rel (n + (o x).toNat) (move u x w).2 r.2)
    (hwin : ∀ a n w t, Rel n w t → bad a w → K a t true = 1) (p : Prog Q R α) :
    ∀ m n w t, Law.Calls o p m → n + m ≤ M → Rel n w t →
      (lawWith (fun x w => μ.map fun u => move u x w) p w).toOuterMeasure {e | bad e.1 e.2} ≤
        ((lawWith (fun x t => μ.bind fun u => D x u t) p t).bind fun r => K r.1 r.2) true := by
  induction p with
  | ret a =>
    intro m n w t _ _ h
    simp only [lawWith, PMF.toOuterMeasure_pure_apply, PMF.pure_bind, Set.mem_setOf_eq]
    split_ifs with hb
    · exact (hwin a n w t h hb).ge
    · exact bot_le
  | draw p f ih =>
    intro m n w t hm hn h
    simp only [lawWith, PMF.bind_bind]
    rw [PMF.toOuterMeasure_bind_apply, PMF.bind_apply]
    refine ENNReal.tsum_le_tsum fun b => ?_
    by_cases hb : b ∈ p.support
    · gcongr; exact ih b m n w t (hm b hb) hn h
    · simp [(PMF.apply_eq_zero_iff p b).2 hb]
  | ask x f ih =>
    intro m n w t hm hn h
    by_cases ov : past w
    · exact (none_after μ move past stays bad hbad _ w ov).trans_le bot_le
    obtain ⟨h0, hk⟩ := hm
    simp only [lawWith, PMF.bind_bind, map_bind_eq]
    rw [PMF.toOuterMeasure_bind_apply, PMF.bind_apply]
    refine ENNReal.tsum_le_tsum fun u => ?_
    gcongr
    rw [PMF.bind_apply]
    refine le_tsum_pmf _ _ _ fun r hr => ?_
    obtain ⟨he, hr'⟩ := hstep x u n w t h ov (fun hx => by simp [hx] at h0; omega) r hr
    show (lawWith _ (f (move u x w).1) (move u x w).2).toOuterMeasure _ ≤ _
    rw [he]
    exact ih r.1 (m - (o x).toNat) _ _ _ (hk r.1) (by omega) hr'

variable {G : Setup} {Q τ α : Type} {R : Q → Type}
variable (k : Kit G) (ρ : (x : Q) → τ → Prog (ByteMove G) ByteMove.Reply (R x × τ)) (t0 : τ) (last : α → State G → Moulin.Proof.Box.X Bool)
/-- At fixed tables, a world that keeps step with the relay's runs until past holds wins before that no more often than the
relay's attacker. -/
theorem play_until {W : Type} (X : Tables) (n₀ M : ℕ) (o : Q → Bool) (move : (Fin n₀ → Sixty') → (x : Q) → W → R x × W)
    (w0 : (Party G → Dig) → W) (bad : α → W → Prop) (Rel : ℕ → W → τ → OnState G → Prop) (hl : ∀ a z, NoDraw (last a z))
    (past : W → Prop) (stays : ∀ u x w, past w → past (move u x w).2) (hbad : ∀ a w, bad a w → ¬ past w)
    (h0 : ∀ seeds, Rel 0 (w0 seeds) t0 (firstOn k seeds))
    (hstep : ∀ ch x u n w t s, Rel n w t s → ¬ past w → (o x → n < M) → let y := runC ch (actAt k X ch) (ρ x t) s ⟨List.ofFn u, 0⟩
      (move u x w).1 = y.1.1 ∧ Rel (n + (o x).toNat) (move u x w).2 y.1.2 y.2.1)
    (hwin : ∀ a n w t s, Rel n w t s → bad a w → Tables.valueOf X.ora (last a s.1.2.2.2) = true)
    (A : (Party G → Bytes) → Prog Q R α) (hM : ∀ i, Law.Calls o (A i) M) :
    ((PMF.uniformOfFintype (Party G → Dig)).bind fun s => lawWith (fun x w => (PMF.uniformOfFintype (Fin n₀ → Sixty')).map
        fun u => move u x w) (A fun j => (k.K.gen (s j)).1) (w0 s)).toOuterMeasure {e | bad e.1 e.2} ≤
      fixed (tabB k ρ t0 last X) ((beside k ρ t0 last).play A) true := by
  have hG : fixed (tabB k ρ t0 last X) ((beside k ρ t0 last).play A) =
      (PMF.uniformOfFintype (Party G → Dig)).bind fun s => (lawWith (fun x (t : τ × OnState G) =>
        (PMF.uniformOfFintype (Fin n₀ → Sixty')).bind fun u => fedMove k ρ t0 last X x (List.ofFn u) t)
          (A fun j => (k.K.gen (s j)).1) (t0, firstOn k s)).bind
        fun r => fixed (ans1 (tabB k ρ t0 last X)) ((beside k ρ t0 last).last r.1 r.2) := by
    show fixed _ (Prog.bind (raise ((beside k ρ t0 last).first ())) fun y =>
      Prog.bind ((A y.1).serve (fun x s => raise ((beside k ρ t0 last).host x s)) y.2) fun r =>
        raise ((beside k ρ t0 last).last r.1 r.2)) = _
    rw [fixed_bind', fixed_raise, beside_first]
    refine (PMF.bind_bind _ _ _).trans (congrArg _ (funext fun s => ?_))
    refine (PMF.pure_bind _ _).trans ?_
    rw [fixed_bind', fixed_serve]
    simp only [fixed_raise, fedMove_mean]
    rfl
  rw [hG, PMF.toOuterMeasure_bind_apply, PMF.bind_apply]
  refine ENNReal.tsum_le_tsum fun s => ?_
  gcongr
  refine sim_until _ o move (fun x u t => fedMove k ρ t0 last X x (List.ofFn u) t) (fun n w t => Rel n w t.1 t.2) M bad
    (fun a t => fixed (ans1 (tabB k ρ t0 last X)) ((beside k ρ t0 last).last a t)) past stays hbad ?_ ?_ _ M 0 _ _ (hM _) (by omega) (h0 s)
  · rintro x u n w ⟨t, s⟩ h ov hn r hr
    obtain ⟨ch, rfl⟩ := fedMove_support k ρ t0 last X x _ t s r hr
    exact hstep ch x u n w t s h ov hn
  · rintro a n w ⟨t, s⟩ h hb
    refine (congrArg (fun q : PMF Bool => q true) (beside_last k ρ t0 last X a t s (hl _ _))).trans ?_
    rw [hwin a n w t s h hb]
    simp
end Refine.Moulin.Fed
