import Channels.Statement.Composite
import Channels.Proof.Draws
/-! The composite from its parts. -/
noncomputable section
namespace Channels
open Common Consensus Classical
open scoped ENNReal

variable (X : Parts)
theorem take_seed (y : Blocks) : (seedOf y).take 64 = y.1.1 ++ y.2.1.1 := List.take_left' (by simp)
theorem drop_seed (y : Blocks) : (seedOf y).drop 64 = y.2.2.1 := List.drop_left' (by simp)
theorem take_coins (y : Blocks) : (coinsOf y).take 32 = y.1.1 := List.take_left' (by simp)
theorem drop_coins (y : Blocks) : (coinsOf y).drop 32 = y.2.2.1 := List.drop_left' (by simp)

/-- A mean over seed and coins of the composite, as a mean over those of the inner KEM and two scalars. -/
theorem split_mean (f : Bytes → Bytes → Bytes → Bytes → ℝ≥0∞) :
    (mean (composite X).seeds fun seed => mean (composite X).coins fun c => f (seed.take 64) (c.take 32) (seed.drop 64) (c.drop 32)) =
      mean X.inner.seeds fun s => mean X.inner.coins fun c => mean (unif Scalar) fun x => mean (unif Scalar) fun y =>
        f s c x.1 y.1 := by
  simp only [composite, X.seeds, X.coins, mean_map, take_seed, drop_seed, take_coins, drop_coins]
  simp only [unif_prod, mean_bind, mean_map, mean_const]
  exact congrArg _ (funext fun d => congrArg _ (funext fun z => mean_comm _ _ _))
theorem enc_pub (seed c : Bytes) : (composite X).enc ((composite X).pub seed) c =
    ((X.inner.enc (X.inner.pub (seed.take 64)) (c.take 32)).1 ++ (X.base (c.drop 32)).1,
      X.combine (X.inner.enc (X.inner.pub (seed.take 64)) (c.take 32)).2
        (Parts.rest (X.dh (c.drop 32) (X.base (seed.drop 64)).1).1 (X.base (c.drop 32)).1
          (X.base (seed.drop 64)).1)) := by
  simp only [composite, List.take_left' (X.inner.pub_len _), List.drop_left' (X.inner.pub_len _)]

theorem composite_failure : CompositeFailure := fun X h => by
  simp only [Kem.failure, chance_eq]
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (ex_le_const fun _ => Consensus.ind_le_one _)) ?_
  have := split_mean X fun s c _ _ => Consensus.ind (X.inner.dec s (X.inner.enc (X.inner.pub s) c).1 ≠
    (X.inner.enc (X.inner.pub s) c).2)
  simp only [mean_const] at this
  refine le_trans ?_ this.le
  refine mean_mono _ fun seed _ => mean_mono _ fun c _ => Consensus.ind_mono fun ne e => ne ?_
  rw [enc_pub]
  simp only [composite, List.take_left' (X.inner.enc_len _ _), List.drop_left' (X.inner.enc_len _ _), e, h]

theorem composite_passes : CompositePasses := fun X h => by
  refine ⟨fun ek c => ?_, fun seed => ?_⟩
  · simp only [composite, List.drop_left' (X.inner.enc_len _ _), h]
  · simp only [composite, List.take_left' (X.inner.pub_len _), List.drop_left' (X.inner.pub_len _), h, true_and]

theorem composite_spread : CompositeSpread := fun X γ h => by
  have γ0 : 0 ≤ γ := ENNReal.toReal_nonneg.trans (h (X.base []))
  have key : ∀ (P : Point → Prop), (∀ x y, P (X.base x) → P (X.base y) → X.base x = X.base y) →
      mean (unif Scalar) (fun x => Consensus.ind (P (X.base x.1))) ≤ .ofReal γ := fun P u => by
    by_cases e : ∃ x, P (X.base x)
    · obtain ⟨x, hx⟩ := e
      exact (mean_mono _ fun y _ => Consensus.ind_mono fun hy => u _ _ hy hx).trans (of_chance (h _))
    · exact (mean_mono _ fun y _ => (ind_false fun z => e ⟨_, z⟩).le).trans (by simp)
  have tail : ∀ {a b : Bytes} {x y : Point}, a ++ x.1 = b ++ y.1 → x = y := fun e =>
    Subtype.ext (List.append_inj' e (by simp)).2
  refine ⟨fun ek => ?_, fun ek ct => ?_⟩ <;> rw [chance_map] <;> refine ENNReal.toReal_le_of_le_ofReal γ0 ?_
  · show mean _ (fun seed => Consensus.ind _) ≤ _
    simp only [composite, mean_map, take_seed, drop_seed]
    simp only [unif_prod, mean_bind, mean_map]
    exact mean_le _ fun d _ => mean_le _ fun z _ => key (fun P => _ ++ P.1 = ek) fun _ _ a b => tail (a.trans b.symm)
  · show mean _ (fun seed => Consensus.ind _) ≤ _
    simp only [composite, mean_map, take_coins, drop_coins]
    simp only [unif_prod, mean_bind, mean_map, mean_const]
    exact mean_le _ fun d _ => key (fun P => _ ++ P.1 = ct) fun _ _ a b => tail (a.trans b.symm)

theorem composite_secret : CompositeSecret := fun X D => by
  let run (s c x y : Bytes) (k : Key) : ℝ≥0∞ :=
    ex (D (X.inner.pub s ++ (X.base x).1) ((X.inner.enc (X.inner.pub s) c).1 ++ (X.base y).1) k) Consensus.ind
  let rest (x y : Bytes) := Parts.rest (X.dh y (X.base x).1).1 (X.base y).1 (X.base x).1
  let all (f : Bytes → Bytes → Bytes → Bytes → ℝ≥0∞) : ℝ :=
    (mean X.inner.seeds fun s => mean X.inner.coins fun c => mean (unif Scalar) fun x => mean (unif Scalar) fun y =>
      f s c x.1 y.1).toReal
  let g1 := all fun s c x y => run s c x y (X.combine (X.inner.enc (X.inner.pub s) c).2 (rest x y))
  let g2 := all fun s c x y => mean (unif Key) fun u => run s c x y (X.combine u (rest x y))
  let g3 := all fun s c x y => mean (unif Key) fun u => run s c x y u
  have e1 : (composite X).cpa D = g1 - g3 := by
    simp only [Kem.cpa, chance_eq, bind_eq, sample_eq, draw_bind, ret_bind, ex_draw, if_true, Bool.false_eq_true, if_false,
      tsum_const, enc_pub, g1, g3, all, ← split_mean]
    rfl
  have e2 : X.inner.cpa (toInner X D) = g1 - g2 := by
    simp only [Kem.cpa, toInner, chance_eq, bind_eq, sample_eq, draw_bind, ret_bind, ex_draw, if_true, Bool.false_eq_true,
      if_false, tsum_const]
    refine congrArg₂ (· - ·) rfl ?_
    refine congrArg ENNReal.toReal (tsum_congr fun s => congrArg _ (tsum_congr fun c => congrArg _ ?_))
    rw [tsum_swap]
    exact tsum_congr fun x => congrArg _ (tsum_swap _ _ _)
  have e3 : prf .closed (fun k x => pure (X.combine k x)) (toCombiner X D) = g2 - g3 := by
    have calls : (toCombiner X D).Calls Sum.isRight 1 := fun _ _ _ _ => ⟨le_rfl, fun k => by
      show Prog.Calls _ (Prog.via _ (D _ _ k)) 0
      generalize D _ _ k = p
      induction p with
      | ret a => trivial
      | draw p k ih => exact ih
      | ask x k ih => exact x.elim⟩
    unfold prf
    refine congrArg₂ (· - ·) ?_ ?_
    · refine (chance_eq _).trans ?_
      simp only [toCombiner, bind_eq, sample_eq, call_eq, draw_bind, ask_bind, ret_bind, via_draw, via_ask, pure_eq,
        via_closed, ex_draw]
      rw [tsum_swap]
      refine congrArg ENNReal.toReal (tsum_congr fun s => congrArg _ ?_)
      rw [tsum_swap]
      refine tsum_congr fun c => congrArg _ ?_
      rw [tsum_swap]
      exact tsum_congr fun x => congrArg _ (tsum_swap _ _ _)
    · refine (chance_eq _).trans ?_
      rw [once _ _ calls]
      simp only [toCombiner, bind_eq, sample_eq, call_eq, draw_bind, ask_bind, ret_bind, via_draw, via_ask, fresh,
        via_closed, ex_draw]
      rfl
  rw [e1, e2, e3]; ring

end Channels
