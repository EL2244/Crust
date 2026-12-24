import Refine.MoulinMajorityFull.Proof.ClaimTransfer
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common MeasureTheory
open scoped ENNReal
variable {G : Setup} {α : Type} {k : Kit G} {N : ℕ} {P : Program G} {B : Fed G α} {g : Tables}

theorem sim_lower {M : ℕ} (Rel : ℕ → World P g → B.σ → List Point → Prop)
    (hstep : ∀ x n w t hist u, Rel n w t hist → (x.isOra = false → n < M) → ∀ res ∈ (B.step g x u t).support,
      ¬ Stop g x u hist res.2.2 → (World.move k N P g u x w).1 = res.1 ∧
        Rel (n + (!x.isOra).toNat) (World.move k N P g u x w).2 res.2.1 (x.keep hist res.2.2))
    (hbroke : ∀ n w t hist, Rel n w t hist → w.broke = false)
    (E : α → World P g → Prop) (E' : α → B.σ → Prop) (hE : ∀ a n w t hist, Rel n w t hist → E' a t → E a w) :
    ∀ (p : Prog (Move G) Move.Reply α) m n w t hist, Law.Calls (fun x => !x.isOra) p m → n + m ≤ M → Rel n w t hist →
      (distOn (B.host g) p (t, false, hist)).toOuterMeasure {e | e.2.2.1 = false ∧ E' e.1 e.2.1} ≤
        (distOn (codeHost k N P g) p w).toOuterMeasure {e | e.2.broke = false ∧ E e.1 e.2} := by
  intro p
  induction p with
  | ret a =>
    intro m n w t hist _ _ h
    simp only [distOn, PMF.toOuterMeasure_pure_apply, Set.mem_setOf_eq, hbroke n w t hist h, true_and]
    by_cases hE' : E' a t
    · simp [hE', hE a n w t hist h hE']
    · simp [hE']
  | draw p f ih =>
    intro m n w t hist hm hn h
    simp only [distOn, PMF.toOuterMeasure_bind_apply]
    refine ENNReal.tsum_le_tsum fun b => ?_
    by_cases hb : b ∈ p.support
    · gcongr; exact ih b m n w t hist (hm b hb) hn h
    · simp [(PMF.apply_eq_zero_iff p b).2 hb]
  | ask x f ih =>
    intro m n w t hist hm hn h
    obtain ⟨h0, hk⟩ := hm
    have h0' : (!x.isOra).toNat ≤ m := h0
    have hlt : x.isOra = false → n < M := fun hx => by simp [hx] at h0'; omega
    simp only [distOn, codeHost, Fed.host, PMF.bind_bind, map_bind', PMF.toOuterMeasure_bind_apply, Function.comp_def]
    refine ENNReal.tsum_le_tsum fun u => ?_
    gcongr
    calc ∑' r, (B.step g x u t) r * (distOn (B.host g) (f r.1) (r.2.1, (false || decide (Stop g x u hist r.2.2)),
            x.keep hist r.2.2)).toOuterMeasure {e | e.2.2.1 = false ∧ E' e.1 e.2.1}
        ≤ ∑' r, (B.step g x u t) r * (distOn (codeHost k N P g) (f (World.move k N P g u x w).1)
            (World.move k N P g u x w).2).toOuterMeasure {e | e.2.broke = false ∧ E e.1 e.2} := by
          refine ENNReal.tsum_le_tsum fun r => ?_
          by_cases hr : r ∈ (B.step g x u t).support
          · gcongr
            by_cases hs : Stop g x u hist r.2.2
            · have hd : (false || decide (Stop g x u hist r.2.2)) = true := by simp [hs]
              rw [hd]
              have h1 := (PMF.toOuterMeasure_apply_eq_one_iff _ _).1 (fed_flag B g (f r.1) r.2.1 (x.keep hist r.2.2))
              have h0 : (distOn (B.host g) (f r.1) (r.2.1, true, x.keep hist r.2.2)).toOuterMeasure
                  {e | e.2.2.1 = false ∧ E' e.1 e.2.1} = 0 :=
                (PMF.toOuterMeasure_apply_eq_zero_iff _ _).2 (Set.disjoint_left.2 fun e he he' => by
                  have h2 := h1 he
                  simp only [Set.mem_setOf_eq] at h2 he'
                  rw [h2] at he'
                  exact Bool.noConfusion he'.1)
              rw [h0]; exact bot_le
            · have hd : (false || decide (Stop g x u hist r.2.2)) = false := by simp [hs]
              obtain ⟨he, hr'⟩ := hstep x n w t hist u h hlt r hr hs
              rw [hd, he]
              exact ih r.1 (m - (!x.isOra).toNat) (n + (!x.isOra).toNat) _ _ _ (hk r.1) (by omega) hr'
          · simp [(PMF.apply_eq_zero_iff _ r).2 hr]
      _ ≤ (distOn (codeHost k N P g) (f (World.move k N P g u x w).1) (World.move k N P g u x w).2).toOuterMeasure
            {e | e.2.broke = false ∧ E e.1 e.2} := by
          rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

theorem lower_at {M : ℕ} (Rel : ℕ → World P g → B.σ → List Point → Prop)
    (h0 : ∀ s, ¬ Clash k s → ∀ t ∈ (B.first g s).support, Rel 0 { pk := fun j => (k.K.gen (s j)).1, seeds := s } t.1 t.2)
    (hstep : ∀ x n w t hist u, Rel n w t hist → (x.isOra = false → n < M) → ∀ res ∈ (B.step g x u t).support,
      ¬ Stop g x u hist res.2.2 → (World.move k N P g u x w).1 = res.1 ∧
        Rel (n + (!x.isOra).toNat) (World.move k N P g u x w).2 res.2.1 (x.keep hist res.2.2))
    (hbroke : ∀ n w t hist, Rel n w t hist → w.broke = false)
    (E : α → World P g → Prop) (E' : α → B.σ → Prop) (hE : ∀ a n w t hist, Rel n w t hist → E' a t → E a w)
    (A : Attacker G α) (hM : Sends Move.isOra A M) :
    (B.play k g A).toOuterMeasure {e | e.2.2 = false ∧ E' e.1 e.2.1} ≤
      (play k N P g A).toOuterMeasure {e | e.2.broke = false ∧ E e.1 e.2} := by
  simp only [play, Fed.play, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_map_apply]
  refine ENNReal.tsum_le_tsum fun s => ?_
  gcongr
  by_cases hc : Clash k s
  · simp only [decide_eq_true hc]
    have e : (fun e : α × B.σ × Bool × List Point => (e.1, e.2.1, e.2.2.1)) ⁻¹' {e | e.2.2 = false ∧ E' e.1 e.2.1} =
      {e | e.2.2.1 = false ∧ E' e.1 e.2.1} := rfl
    rw [e]
    refine le_of_eq_of_le (ENNReal.tsum_eq_zero.2 fun t => ?_) bot_le
    have h1 := (PMF.toOuterMeasure_apply_eq_one_iff _ _).1 (fed_flag B g (A fun j => (k.K.gen (s j)).1) t.1 t.2)
    rw [(PMF.toOuterMeasure_apply_eq_zero_iff _ _).2 (Set.disjoint_left.2 fun e he he' => by
      have h2 := h1 he
      simp only [Set.mem_setOf_eq] at h2 he'
      rw [h2] at he'
      exact Bool.noConfusion he'.1), mul_zero]
  · simp only [decide_eq_false hc]
    have e : (fun e : α × B.σ × Bool × List Point => (e.1, e.2.1, e.2.2.1)) ⁻¹' {e | e.2.2 = false ∧ E' e.1 e.2.1} =
      {e | e.2.2.1 = false ∧ E' e.1 e.2.1} := rfl
    rw [e]
    calc ∑' t, (B.first g s) t * (distOn (B.host g) (A fun j => (k.K.gen (s j)).1) (t.1, false, t.2)).toOuterMeasure
          {e | e.2.2.1 = false ∧ E' e.1 e.2.1}
        ≤ ∑' t, (B.first g s) t * (distOn (codeHost k N P g) (A fun j => (k.K.gen (s j)).1)
            { pk := fun j => (k.K.gen (s j)).1, seeds := s }).toOuterMeasure {e | e.2.broke = false ∧ E e.1 e.2} := by
          refine ENNReal.tsum_le_tsum fun t => ?_
          by_cases ht : t ∈ (B.first g s).support
          · gcongr
            exact sim_lower (k := k) (N := N) (M := M) Rel hstep hbroke E E' hE _ M 0 _ _ _ (hM _) (by omega) (h0 s hc t ht)
          · simp [(PMF.apply_eq_zero_iff _ t).2 ht]
      _ ≤ _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]; exact le_rfl
end Refine.MoulinMajorityFull
