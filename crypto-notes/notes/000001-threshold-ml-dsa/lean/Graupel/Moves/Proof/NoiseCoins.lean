import Graupel.Adaptive.Whole.Proof.SumVeilCoins
import Graupel.Moves.Proof.NoiseWhole
/-! # The table sampler over a whole run, for any number of machines and at most 128 honest parties in each sum -/
noncomputable section
namespace Graupel.Reshare.Moves.Many
open Classical Real Finset Function Common Common.Gauss Graupel.Falls
open Graupel.Adaptive hiding value late explain held_fall Capped
open Graupel.Falls.Veil (Has value late explain held held_fall explain_wrap value_has Capped)
open scoped ENNReal
variable {N G : ℕ} [NeZero G] {α β γ : Type} {ok : Sum N → Prop}

/-- A map that reads only the places H pays the ratio at these places alone. -/
theorem ratio_on {k : ℝ≥0∞} {p p' : Fin N → PMF β} (h : ∀ j, RatioLe k (p j) (p' j)) (H : Finset (Fin N)) (b : β)
    {f : (Fin N → β) → γ} (hf : ∀ v, f (fun j => if j ∈ H then v j else b) = f v) :
    RatioLe (k ^ #H) ((each N p).map f) ((each N p').map f) := by
  have e (p : Fin N → PMF β) : (each N p).map f = (each N fun j => (p j).map fun v => if j ∈ H then v else b).map f := by
    rw [Lock.each_pmf_map, PMF.map_comp]
    exact congrArg (PMF.map · _) (funext fun v => (hf v).symm)
  rw [e p, e p']
  refine ((ratioLe_each N _ _ (fun j => if j ∈ H then k else 1) fun j => ?_).mono (by simp)).map f
  split_ifs
  · exact (h j).map _
  · exact .of_eq ((PMF.map_const _ _).trans (PMF.map_const _ _).symm) le_rfl
theorem coin_ratio (few : ∀ x, ok x → #x.H ≤ 128) (z : Step N (Sum N) Unit) (s : Stored N) :
    RatioLe (.ofReal (exp (match z with | .close x => if ok x then 128 / 2 ^ 98 else 0 | .corrupt .. => 0)))
      (coinBox ok (fun d C => (unif _).map (drawn d C)) z s) (coinBox ok joint z s) := by
  cases z with
  | corrupt i _ => exact .of_eq rfl (by simp)
  | close x =>
    by_cases h : ok x ∧ x.H.Nonempty
    · simp only [coinBox, if_pos h, if_pos h.1]
      refine (ratio_on (fun j => joint_ratio x.d (x.C j)) x.H 0 fun v => ?_).mono ?_
      · refine congrArg₂ (fun (a : ℤ) b => (a % x.m, (x.H, b) :: s)) (sum_congr rfl fun j m => ?_) (funext fun j => ?_)
        · simp only [if_pos m]
        · by_cases m : j ∈ x.H <;> simp [Adaptive.mask, m]
      rw [← ENNReal.ofReal_pow (exp_pos _).le, ← exp_nat_mul]
      have : (#x.H : ℝ) ≤ 128 := by exact_mod_cast few x h.1
      exact ENNReal.ofReal_le_ofReal (exp_le_exp.2 (by linarith))
    · simp only [coinBox, if_neg h]
      exact .of_eq rfl (ENNReal.one_le_ofReal.2 (one_le_exp (by split_ifs <;> norm_num)))

theorem lift_run (ok' : Value N → Prop) (hok : ∀ x e, ok x ∧ x.H.Nonempty → ok' (value G x e)) (g : α → ℝ≥0∞) (p : Prog (Step N (Sum N) Unit) Step.Reply α) : ∀ s : List (Pending N),
    lift s (fun t => mean (lawWith (coinBox ok joint) p t) fun r => g r.1) =
      mean (lawWith (wired (realBox ok')) (p.serve (late G ok) (s.map Prod.fst)) (s.map (held G)))
        fun r => g r.1.1 := by
  induction p with
  | ret a => intro s; simp only [Prog.serve, lawWith_ret, mean_pure, lift_const]
  | draw d k ih => intro s; simp only [Prog.serve, lawWith_draw, mean_bind, lift_mean, ih]
  | ask z k ih =>
    intro s
    cases z with
    | corrupt i u =>
      simp only [Prog.serve, late, Adaptive.late, Prog.bind, lawWith_ask, lawWith_draw, coinBox, wired, realBox, mean_bind, mean_pure]
      rw [lift_fall i s fun l t => mean (lawWith (coinBox ok joint) (k l) t) fun r => g r.1]
      simp only [ih, List.map_map, comp_def, held_fall, List.zip_map']
      have e : (s.map fun a => (a.fall i).1) = s.map fun a => a.1 :=
        List.map_congr_left fun a _ => by unfold Pending.fall; split_ifs <;> rfl
      rw [e]
      congr 2
      refine List.map_congr_left fun a _ => ?_
      by_cases h : i ∈ a.2.1 ∧ 2 ≤ #a.2.1
      · rw [if_pos h, if_pos (show (held G a).1.Falls i from h)]; simp [held, only, h.1]
      · rw [if_neg h, if_neg (show ¬ (held G a).1.Falls i from h)]
    | close x =>
      by_cases f : ok x ∧ x.H.Nonempty
      swap
      · simp only [Prog.serve, late, lawWith_ask, coinBox, if_neg f, Prog.bind, mean_bind, mean_pure, ih]
      simp only [Prog.serve, late, lawWith_ask, lawWith_draw, coinBox, if_pos f, Prog.bind, mean_bind, mean_map, wired, realBox,
        if_pos (hok x _ f), lift_mean, joint, Lock.each_bind, Lock.each_pmf_map]
      exact congrArg _ (funext fun e => congrArg _ (funext fun y => ih _ (((x, e), x.H, y) :: s)))

theorem layers (ok' : Value N → Prop) (hok : ∀ x e, ok x ∧ x.H.Nonempty → ok' (value G x e)) (g : α → ℝ≥0∞)
    (p : Prog (Step N (Sum N) Unit) Step.Reply α) : ∀ (s : List (Sum N × (Fin N → ℤ))) (t : List (Rest N)),
    mean (lawWith simBox ((p.serve (late G ok) s).serve (Adaptive.tell ok') (s.map fun a => (value G a.1 a.2).c)) t) (fun r => g r.1.1.1) =
      mean (lawWith simBox ((p.serve (outline ok) (s.map (·.1.C))).serve (explain G) (s.map fun a => (a.1.d, a.2))) t)
        fun r => g r.1.1.1 := by
  induction p with
  | ret a => intro s t; simp only [Prog.serve, lawWith_ret, mean_pure]
  | draw d k ih => intro s t; simp only [Prog.serve, lawWith_draw, mean_bind, ih]
  | ask z k ih =>
    intro s t
    cases z with
    | corrupt i u =>
      have e : List.zipWith (fun (a : Noise × (Fin N → ℤ)) (c : ℤ) => ((c + a.2 i : ℤ) : ℝ) / 2 ^ a.1.bits)
          (s.map fun a => (a.1.d, a.2)) ((s.map (·.1.C)).map (· i)) = (s.map fun a => (value G a.1 a.2).c).map (· i) := by
        simp only [List.map_map, List.zipWith_map, List.zipWith_self]; rfl
      show mean (PMF.bind (simBox (.corrupt i _) t) fun r => PMF.bind _ _) _ =
        mean (PMF.bind (simBox (.corrupt i (List.zipWith _ _ _)) t) fun r => PMF.bind _ _) _
      rw [e]
      simp only [mean_bind, List.map_map (l := s), comp_def]
      refine congrArg _ (funext fun r => congrArg _ (funext fun l => ?_))
      exact ih l s r.2
    | close x =>
      by_cases f : ok x ∧ x.H.Nonempty
      swap
      · simp only [Prog.serve, late, outline, if_neg f]; exact ih _ s t
      simp only [Prog.serve, late, outline, if_pos f, Prog.bind, Adaptive.tell, if_pos (hok x _ f)]
      have w := explain_wrap (G := G) x.toOutline (-⌊x.t / x.m⌋) (s.map fun a => (a.1.d, a.2))
      rw [show x.t + x.m * ((-⌊x.t / x.m⌋ : ℤ) : ℝ) = wrap x.m x.t by rw [wrap]; push_cast; ring] at w
      show mean (PMF.bind _ fun e => PMF.bind _ fun V => PMF.bind (simBox _ t) _) _ =
        mean (lawWith simBox (Prog.bind (explain G (.close { x.toOutline with t := wrap x.m x.t }) _) _) t) _
      rw [w]
      show _ = mean (PMF.bind _ fun e => PMF.bind _ fun V => PMF.bind (simBox _ t) _) _
      simp only [mean_bind]
      refine congrArg _ (funext fun e => ?_)
      have c : ∑ j ∈ (value G x e).H, (value G x e).c j + (value G x e).e = x.t + ∑ i ∈ x.H, (e i : ℝ) / 2 ^ x.d.bits := by
        simp only [value, Adaptive.value, Int.cast_add, add_div, sum_add_distrib]; ring
      rw [c, show (value G x e).ν = PMF.map _ _ from rfl, mean_map, mean_map]
      refine congrArg _ (funext fun h => ?_)
      rw [add_sub_cancel]
      exact congrArg _ (funext fun r => ih _ ((x, e) :: s) r.2)

theorem sampled (p : Prog (Step N (Sum N) Unit) Step.Reply α) (fin : α → ℝ≥0∞) (few : ∀ x, ok x → #x.H ≤ 128) (hG : 8 ≤ G)
    (hc : Capped ok (·.d) Sum.excess p) (hf : ∀ b, fin b ≤ 1) : mean (lawWith (tableBox ok) p []) (fun r => fin r.1) ≤
    (.ofReal 1.03 * mean (lawWith simBox ((p.serve (outline ok) []).serve (explain G) []) []) fun r => fin r.1.1.1) ^ (4095 / 4096 : ℝ) := by
  have c0 : (0 : ℝ) ≤ 128 / 2 ^ 98 := by norm_num
  have r := (ratio_run (coin_ratio few) [] (W := 0.00001)
    ((((((hc .wide).1.add (hc .narrow).1).add (hc .lock).1).add (hc .flood).1).smul c0).mono (fun z => by
      cases z with
      | corrupt => simp
      | close x => by_cases o : ok x <;> cases e : x.d <;> simp [o, e]) (by norm_num [sums, kind, lockPlaces]))).mean_le
    fun r => fin r.1
  obtain ⟨θ, h1, h2⟩ := whole_core hG (fun _ h => h.1) (fun _ h => h.2) (hc.caps (G := G) fun x => (∃ d, Has G d x) ∧ #x.H ≤ 128) hf
  have hok (x e) (h : ok x ∧ x.H.Nonempty) : (∃ d, Has G d (value G x e)) ∧ #(value G x e).H ≤ 128 := ⟨⟨_, value_has x e h.2⟩, few x h.1⟩
  have l := lift_run (fun x => (∃ d, Has G d x) ∧ #x.H ≤ 128) hok fin p []
  have m := layers (fun x => (∃ d, Has G d x) ∧ #x.H ≤ 128) hok fin p [] []
  simp only [lift, List.map_nil] at l m
  rw [result, mean_map, mean_lawWith_map, ← l, simulated, mean_map, serve_map, mean_lawWith_map, m] at h2
  rw [← table_eq] at r
  have t := r.trans ((mul_le_mul_right h2 _).trans (absorb (c' := 0.00002) (by linarith) (by linarith) _))
  have := any_order (F := 1.03) (a := 4096) (mean_le_one _ fun _ => hf _) h1 t (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl
  rwa [show (1 - 1 / 4096 : ℝ) = 4095 / 4096 by norm_num] at this
end Graupel.Reshare.Moves.Many
