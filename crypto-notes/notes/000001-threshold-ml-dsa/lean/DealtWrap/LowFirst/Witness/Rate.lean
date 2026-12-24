import DealtWrap.LowFirst.Witness.Sums
/-! # The output of an honest run under a random oracle -/
noncomputable section
namespace DealtWrap.LowFirst.Witness
open Common Finset Classical Function DealtWrap.Protocol
open DealtWrap.Protocol.Witness (five members slot mean_pair loads found found_ok)
open Common.Hop (fixed_bind fixed_map fixed_pure)
open LowerBounds.Exact (fixedHash)
open Gyre.Online (masks maskSample)
open scoped ENNReal
set_option synthInstance.maxSize 4096
attribute [local irreducible] check onVec onDig Protocol.star sampleInBall lock response Test Passes signature

theorem wins : Wins := fun S H e => ⟨fun i => .ret ([], found H (.of i.1.1 i.1.2)), fun _ => ⟨trivial, trivial⟩, fun strong => by
  rw [real_eq, mean_congr _ (g' := fun _ => 1) fun rho _ => ?_, mean_const, ENNReal.toReal_one]
  refine (mean_congr _ (g' := fun _ => 1) fun s hs => (mean_congr _ (g' := fun _ => 1) fun p hp => ?_).trans (mean_const ..)).trans
    (mean_const ..)
  refine (mean_pure ..).trans ?_
  rw [ending, Gyre.Online.valid]
  dsimp only
  erw [found_ok H (rho, e rho) hs]
  rw [ind_pos, mul_one]
  · exact (congrFun (congrArg DFunLike.coe (Gyre.Online.law_ret _)) True).trans (PMF.pure_apply_self _)
  · cases strong
    · rintro ⟨a, g, hg, -⟩; cases hg
    · rintro ⟨a, g, hg, -⟩; cases hg⟩

/-- The event that decides the run. -/
def Good (W : World) (o : Side) (r : Vec 5 Fq) (xi : Vec 5 (ZMod M)) (m : Pair) (u : Vec 6 (ZMod 16)) : Prop :=
  (∀ j, 8 ≤ ((modq W.s.1 + 4 + r) j).val) ∧ (tryOut W.H W.A W.s .L (muOf W.H W.a₀ W.t o.msg) m xi u).2 ≠ none
theorem output : Output := by
  intro W o t
  have : ∀ z : Oracle five, Countable z.Answer := fun z => by cases z <;> infer_instance
  let E (y : View × State five) : Prop := accepts (fixedHash W.H) 55 (.of W.a₀ t) o.msg y.1.sig = pure True ∧
    y.2.Given W.H W.a₀ W.s o.msg y.1.sig
  let p' : Prog (Oracle five) Oracle.Answer Bool := do
    let sh ← sample (unif (Party five → SetShare)); let _ ← sample (unif (Party five → Vec 6 Fq))
    let sh' ← sample (unif (Party five → TryShare)); let mores ← sample (unif (Party five → More))
    let κ ← sample (unif K); let m' ← sample (boxInt 6 (-9) 17); let u ← sample (unif (Vec 6 (ZMod 16)))
    let m ← call (Oracle.mask slot κ (o.forMore + ∑ i ∈ honest members, mores i).2)
    pure (decide (m ∈ (boxInt 5 (-288) 575).support ∧
      Good W o (o.forSet + ∑ i ∈ honest members, sh i).1.2.2.1 (o.forTry + ∑ i ∈ honest members, sh' i).1.2 (m, m') u))
  let p := (run W.H W.a₀ t (W.points 1) o {}).serve (answer W.H W.a₀ W.s W.points) ⟨fun _ => none, fun _ => none, .empty⟩
  have le := Common.Hop.lazy_le Oracle.law p' ((fun y => decide (E y)) <$> p) (pure false) 1 0 fun G => by
    rw [one_mul, add_zero, fixed_pure, PMF.pure_apply_of_ne _ _ (by simp), add_zero, fixed_map, ← mean_ind_eq, ← mean_ind_eq, mean_map]
    have law := (fixed_serve { W with G := G } .none _ _).trans (law_run { W with G := G } .none o {})
    rw [unchanged.1, unchanged.2] at law
    erw [law]
    simp only [mean_bind]
    refine (mean_bind ..).trans_le (mean_mono _ fun sh _ => (mean_bind ..).trans_le (mean_mono _ fun lows _ => (mean_bind ..).trans_le
      (mean_mono _ fun sh' _ => (mean_bind ..).trans_le (mean_mono _ fun mores _ => (mean_bind ..).trans_le
      (mean_mono _ fun κ _ => (mean_bind ..).trans_le (mean_mono _ fun m' hm => (mean_bind ..).trans_le (mean_mono _ fun u _ => ?_)))))))
    refine (mean_pure ..).trans_le ?_
    let f : Full := ⟨{ W with G := G }, .none, o, {}, sh, lows, sh', mores, κ, m', u⟩
    by_cases g : f.m ∈ (boxInt 5 (-288) 575).support ∧ Good W o f.sum.1.2.2.1 f.tsum.1.2 (f.m, m') u
    swap; · exact (ind_neg fun c => g (of_decide_eq_true c)).trans_le zero_le
    have ok : f.Ok := fun j => f.D_eq ▸ g.2.1 j
    obtain ⟨y, e, hy⟩ := f.run_steps
    obtain rfl : y = (f.view, St f.g f.E f.last) := (hy.resolve_right fun n => n.1 ok).2
    erw [e]
    rw [mean_pure]
    refine (ind_le_one _).trans (ind_pos (decide_eq_true (f.gives_out rfl rfl g.1 hm ok ?_).2)).ge
    rw [Full.tv, Full.c, Full.w1_eq rfl]
    by_contra c
    exact g.2.2 (congrArg Prod.snd (if_neg c))
  rw [one_mul, add_zero, show lazy Oracle.law (pure false : Prog (Oracle five) _ Bool) (fun _ => none) true = 0 from
    PMF.pure_apply_of_ne _ _ (by simp), add_zero] at le
  have right : (Env.random Oracle.law).law (E <$> p) True = lazy Oracle.law ((fun y => decide (E y)) <$> p) (fun _ => none) true := by
    rw [← Env.law_random, Env.law_map, Env.law_map, ← mean_ind_true, ← mean_ind_eq, mean_map, mean_map]
    exact congrArg _ (funext fun y => ind_congr decide_eq_true_iff.symm)
  let φ (xi : Vec 5 (ZMod M)) := mean masks fun m => mean (unif (Vec 6 (ZMod 16))) fun u =>
    ind ((tryOut W.H W.A W.s .L (muOf W.H W.a₀ W.t o.msg) m xi u).2 ≠ none)
  have left : lazy Oracle.law p' (fun _ => none) true = mean (unif (Vec 5 Fq)) (fun r => ind (∀ j, 8 ≤ ((modq W.s.1 + 4 + r) j).val)) *
      mean (unif (Vec 5 (ZMod M))) φ := by
    rw [← mean_pair (V := SetShare) ((AddMonoidHom.fst _ _).comp ((AddMonoidHom.snd _ _).comp ((AddMonoidHom.snd _ _).comp
      (AddMonoidHom.fst _ _)))) (fun r => ((0, 0, r, 0, 0), 0)) (fun _ => rfl) o.forSet,
      ← mean_pair (V := TryShare) ((AddMonoidHom.snd _ _).comp (AddMonoidHom.fst _ _)) (fun x => ((0, x), 0)) (fun _ => rfl) o.forTry φ,
      ← mean_mul_const, ← mean_ind_eq]
    refine (mean_bind ..).trans (congrArg _ (funext fun sh => (mean_bind ..).trans ((congrArg _ (funext fun _ => ?_)).trans (mean_const ..))))
    rw [← mean_mul]
    refine (mean_bind ..).trans (congrArg _ (funext fun sh' => (mean_bind ..).trans ((congrArg _ (funext fun mores =>
      (mean_bind ..).trans ((congrArg _ (funext fun κ => ?_)).trans (mean_const ..)))).trans (mean_const ..))))
    refine (mean_bind ..).trans ?_
    simp only [φ, masks, bind, pure, mean_bind, mean_pure, ← mean_mul, ← ind_and]
    rw [mean_comm (boxInt 5 (-288) 575)]
    refine congrArg _ (funext fun m' => (mean_bind ..).trans ?_)
    rw [mean_comm (boxInt 5 (-288) 575)]
    refine congrArg _ (funext fun u => (mean_bind ..).trans (mean_congr _ fun m hm => (mean_pure ..).trans (ind_congr ?_)))
    exact decide_eq_true_iff.trans (and_iff_right hm)
  have pass : Env.closed.law ((·.2 ≠ none) <$> sign (fixedHash W.H) W.a₀.2 W.s .L (muOf W.H W.a₀ t o.msg)) True =
      mean (unif (Vec 5 (ZMod M))) φ := by
    rw [Env.law_map, ← mean_ind_true, mean_map]
    refine (congrArg (mean · _) (law_sign W.H W.a₀.2 W.s .L (muOf W.H W.a₀ t o.msg))).trans ?_
    simp only [mean_bind, mean_pure]
    exact mean_comm ..
  have ld := loads (modq W.s.1 + 4)
  rw [← mean_ind] at ld
  rw [Env.Pr, Env.Pr, pass]
  erw [right]
  rw [show (998 / 1000 : ℝ) = (998 / 1000 : ℝ≥0∞).toReal by simp, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (PMF.apply_ne_top _ _) ((mul_le_mul' ld le_rfl).trans (left.symm.trans_le le))
end DealtWrap.LowFirst.Witness
