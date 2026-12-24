import Sylvanite.Proof.Math.Passwords.PeekDefs
import Sylvanite.Proof.Math.Quantum.Hybrid
import Sylvanite.Proof.Math.Quantum.Dephase
import Sylvanite.Proof.Math.Quantum.Den
import Sylvanite.Spec.Final.Quantum
import Sylvanite.Proof.Math.Oracle.Hidden
/-! Quantum adversaries as an effect, and hiding for them. -/
open ENNReal MeasureTheory
namespace Sylvanite.Pw
open Final Quantum
variable {O : Type} [Fintype O] [Nonempty O]

/-- The operations on the register `M`. -/
noncomputable abbrev Effect.quantum (O : Type) [Fintype O] [Nonempty O] (M : Reg X) : Effect O where
  E := Op (RX O) M
  RE := OpR
  τ := Ket M.W
  t₀ := M.init
  impl e := step Comp.ask (.inl e)
  cost := fun | .act _ => 0 | .query _ => 1

section
variable {Q : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Nonempty (R q)]

theorem eval_readAll (H : ∀ q, R q) (l : List Q) :
    ∃ H', (readAll (R := R) Comp.ask l).eval H = PMF.pure H' ∧ ∀ q ∈ l, H' q = H q := by
  induction l with
  | nil => exact ⟨_, rfl, by simp⟩
  | cons q l ih =>
    obtain ⟨H', e, h⟩ := ih
    refine ⟨Function.update H' q (H q), by simp [readAll, e], fun x hx => ?_⟩
    by_cases hq : x = q
    · subst hq; simp
    · rw [Function.update_of_ne hq]; exact h x (by simpa [hq] using hx)

theorem eval_query {M : Reg Q} (q : Query R M) (ψ : Ket M.W) (H : ∀ q, R q) :
    (step (R := R) Comp.ask (.inl (.query q)) ψ).eval H = PMF.pure ((), ψ.perm (q.σ H)) := by
  obtain ⟨H', e, h⟩ := eval_readAll H M.D.toList
  have : q.σ H' = q.σ H := Equiv.ext fun w => q.reads _ _ w fun x hx => h x (by simpa using q.dom w x hx)
  simp [step, e, PMF.pure_map, this]

theorem eval_act {M : Reg Q} (I : Instr M.W) (ψ : Ket M.W) (H : ∀ q, R q) :
    (step (R := R) Comp.ask (.inl (.act I)) ψ).eval H = I.born ψ := Comp.eval_coin ..

theorem eval_one {M : Reg Q} (x : Op R M ⊕ Q) (ψ : Ket M.W) (H : ∀ q, R q) :
    ((Comp.ask (R := SumR OpR R) x).sim (step Comp.ask) ψ).eval H = (step Comp.ask x ψ).eval H := by
  rw [Comp.sim_ask]

theorem nsq_perm_sub {W : Type} [Fintype W] (a b : Equiv.Perm W) (p : W → Prop)
    (h : ∀ w, ¬ p w → a w = b w) (ψ : Vec W) :
    nsq (permLin a ψ - permLin b ψ) ≤ 4 * nsq (proj p ψ) := by
  classical
  have e : permLin a ψ - permLin b ψ = permLin a (proj p ψ) - permLin b (proj p ψ) := by
    funext u
    simp only [permLin, Pi.sub_apply, LinearMap.funLeft_apply, proj_apply]
    by_cases ha : p (a.symm u)
    · have hb : p (b.symm u) := by
        by_contra hb
        have := h _ hb
        rw [Equiv.apply_symm_apply, ← Equiv.eq_symm_apply] at this
        exact hb (this ▸ ha)
      simp [ha, hb]
    · have := h _ ha
      rw [Equiv.apply_symm_apply, eq_comm, ← Equiv.eq_symm_apply] at this
      simp [← this, ha]
  rw [e, ← rt_le_rt_iff, show (4 : ℝ≥0∞) = 2 ^ 2 by norm_num, rt_sq_mul, two_mul]
  simpa only [nsq_permLin] using rt_nsq_sub (permLin a (proj p ψ)) (permLin b (proj p ψ))
end

variable {M : Reg X} {I : Type}

/-- The calls under fixed functions, as Kraus programs. -/
noncomputable def kJ (Ω : I → ∀ x, RX O x) : ∀ q : ISig (Effect.quantum O M) I, Unit → KProg M.W (IAns (Effect.quantum O M) q × Unit)
  | .inl (.act J, _), u => (·, u) <$> J.kraus
  | .inl (.query q, i), u => (·, u) <$> apply (permLin (q.σ (Ω i)))
  | .inr x, u => pure (Ω x.2 x.1, u)

theorem kJ_sub (Ω : I → ∀ x, RX O x) (q u) : Sub (kJ (M := M) Ω q u) := by
  rcases q with ⟨J | q, i⟩ | x
  · exact J.kraus_sub.map _
  · exact (Sub.apply fun ψ => (nsq_permLin _ ψ).le).map _
  · exact .pure _

theorem rep_stepJ (Ω : I → ∀ x, RX O x) (q) (ψ : Ket M.W) :
    Rep ((stepJ (Effect.quantum O M) Ω q ψ).map fun o => ((o.1, ()), o.2)) (kJ Ω q ()) ψ.1 := by
  rcases q with ⟨J | q, i⟩ | x
  · have := (Rep.born J ψ).map (·, ())
    rwa [← Comp.eval_coin (R := RX O) (Ω i) (J.born ψ)] at this
  · have := (Rep.apply (permLin (q.σ (Ω i))) ψ _ (permLin_ket _ ψ)).map (·, ())
    rwa [← eval_query q ψ (Ω i)] at this
  · exact (Rep.pure (Ω x.2 x.1) ψ).map (·, ())

theorem rep_runJ {α : Type} (Ω : I → ∀ x, RX O x) (c : Comp (ISig (Effect.quantum O M) I) (IAns (Effect.quantum O M)) α) (ψ : Ket M.W) :
    Rep ((c.run (stepJ (Effect.quantum O M) Ω) ψ).map fun o => ((o.1, ()), o.2)) (c.sim (kJ Ω) ()) ψ.1 := by
  induction c generalizing ψ with
  | pure a => rw [Comp.run_pure, PMF.pure_map]; exact .pure _ _
  | sample p k ih => rw [Comp.run_sample, PMF.map_bind]; exact .sample p fun b => ih b ψ
  | query x k ih =>
    have := (rep_stepJ Ω x ψ).bind (q := fun o => ((k o.1.1).run (stepJ (Effect.quantum O M) Ω) o.2).map
      fun o => ((o.1, ()), o.2)) fun a φ => ih a.1 φ
    rwa [PMF.bind_map, Function.comp_def, ← PMF.map_bind] at this

/-- Measuring the register in its basis. -/
noncomputable def basisLaw (ψ : Ket M.W) : PMF M.W :=
  PMF.ofFintype (fun w => ‖ψ.1 w‖ₑ ^ 2) ψ.nsq_eq

/-- The input that a query would read if the register were measured first. -/
noncomputable def qpeek : Op (RX O) M → Ket M.W → PMF (List X)
  | .act _, _ => PMF.pure []
  | .query q, ψ => (basisLaw ψ).map fun w => (q.at' w).toList

open Classical in
/-- The weight of a call on `S`. -/
noncomputable def onS (S : I → X → Prop) : ISig (Effect.quantum O M) I → Unit → Vec M.W → ℝ≥0∞
  | .inl (.act _, _), _, _ => 0
  | .inl (.query q, i), _, ψ => nsq (proj (fun b => ∃ c, S i c ∧ q.at' b = some c) ψ)
  | .inr x, _, ψ => if S x.2 x.1 then nsq ψ else 0

theorem homog_onS (S : I → X → Prop) (x u) : Homog (onS (O := O) (M := M) S x u) := fun c ψ => by
  rcases x with ⟨J | q, i⟩ | x
  · simp [onS]
  · simp only [onS, map_smul, nsq_smul]
  · simp only [onS, nsq_smul]; split_ifs <;> simp

theorem homog_tot {B Y σ α : Type} [Fintype B] {RY : Y → Type} (h : ∀ x, σ → KProg B (RY x × σ))
    {e : Y → σ → Vec B → ℝ≥0∞} (he : ∀ x s, Homog (e x s)) (c : Comp Y RY α) (s) : Homog (tot h e c s) := by
  induction c generalizing s with
  | pure a => intro _ _; simp [tot]
  | sample p k ih => intro a ψ; simp only [tot, ih _ s a ψ, mul_left_comm (p _), ENNReal.tsum_mul_left]
  | query x k ih => intro a ψ; exact (congrArg₂ _ (he x s a ψ) (Homog.wp (h x s) (fun o => ih o.1 o.2) a ψ)).trans (mul_add ..).symm

open Classical in
theorem looks_eq (S : I → X → Prop) (x) (ψ : Ket M.W) :
    Ex (looks (Effect.quantum O M) qpeek x ψ) (fun l => (l.countP fun y => S (ISig.idx (Effect.quantum O M) x) y : ℕ)) = onS S x () ψ.1 := by
  rcases x with ⟨J | q, i⟩ | x
  · simp [looks, qpeek, onS, ex_pure]
  · simp only [looks, qpeek, onS, ex_map, ISig.idx, Sum.elim_inl]
    rw [Ex, tsum_fintype, nsq]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [proj_apply, show basisLaw ψ b = ‖ψ.1 b‖ₑ ^ 2 from rfl]
    cases q.at' b with
    | none => simp
    | some c => by_cases h : S i c <;> simp [h]
  · by_cases h : S x.2 x.1 <;> simp [looks, onS, ex_pure, ISig.idx, h, Ket.nsq_eq]

theorem totJ_eq {α : Type} (S : I → X → Prop) (Ω : I → ∀ x, RX O x) (c : Comp (ISig (Effect.quantum O M) I) (IAns (Effect.quantum O M)) α)
    (ψ : Ket M.W) : totJ (Effect.quantum O M) qpeek S Ω c ψ = tot (kJ Ω) (onS S) c () ψ.1 := by
  induction c generalizing ψ with
  | pure a => rfl
  | sample p k ih => simp only [totJ, tot, ih, Ex]
  | query x k ih =>
    simp only [totJ, tot, ih, looks_eq]
    rw [← rep_stepJ Ω x ψ _ fun o => homog_tot _ (homog_onS S) (k o.1) o.2, ex_map]

theorem dev_kJ {Ω Ω' : I → ∀ x, RX O x} {S : I → X → Prop} (h : ∀ i x, ¬ S i x → Ω i x = Ω' i x) (x u ψ) :
    Dev (kJ (M := M) Ω x u) (kJ Ω' x u) ψ (rt (4 * onS S x u ψ)) := by
  rcases x with ⟨J | q, i⟩ | x
  · exact .refl _ _ _
  · exact ((Dev.apply _ _ ψ).map _).mono (rt_mono (nsq_perm_sub _ _ _
      (fun b hb => q.reads _ _ b fun c hc => h i c fun hS => hb ⟨c, hS, hc⟩) ψ))
  · by_cases hS : S x.2 x.1
    · refine (Dev.triv (kJ_sub _ _ _) _ _).mono (rt_mono ?_)
      simp only [onS, if_pos hS]
      exact le_mul_of_one_le_left' (by norm_num)
    · simp only [kJ, h _ _ hS]; exact .refl _ _ _

/-- The bound in amplitude. -/
noncomputable def qf (T : ℕ) (τ a : ℝ≥0∞) : ℝ≥0∞ := (rt a + 2 * rt (T * τ)) ^ 2

theorem qf_le (T : ℕ) (τ a : ℝ≥0∞) : qf T τ a ≤ 2 * a + 8 * (T * τ) := by
  have (x y : ℝ≥0∞) : (x + y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := by
    rcases eq_or_ne x ∞ with rfl | hx; · simp
    rcases eq_or_ne y ∞ with rfl | hy; · simp
    lift x to NNReal using hx; lift y to NNReal using hy
    exact_mod_cast (by nlinarith [sq_nonneg ((x : ℝ) - y)] : ((x : ℝ) + y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2)
  refine (this ..).trans_eq ?_
  rw [mul_pow, rt_sq, rt_sq]; ring

theorem peeks_quantum : (Effect.quantum O M).Peeks qf := by
  classical
  refine ⟨qpeek, ?_, fun {I α} Ω Ω' S w h₁ h₂ c T hc E => ?_⟩
  · rintro (J | q) ψ l hl
    · simp [qpeek] at hl; simp [hl]
    · simp only [qpeek, PMF.mem_support_map_iff] at hl
      obtain ⟨b, -, rfl⟩ := hl
      cases q.at' b <;> simp
  have pr : ∀ Ω, Pr (c.run (stepJ (Effect.quantum O M) Ω) M.init) (fun o => E o.1) =
      wp (c.sim (kJ Ω) ()) (Quantum.out fun o => if E o.1 then 1 else 0) M.init.1 := fun Ω => by
    rw [← (rep_runJ Ω c M.init).ex_out, ex_map, pr_eq_ex]
  have he : ∀ x s ψ, w x = 0 → 4 * onS (O := O) (M := M) S x s ψ = 0 := by
    rintro (⟨J | q, i⟩ | x) s ψ hw
    · simp [onS]
    · have := (h₂ (.inl (.query q, i))).resolve_right (by simp [hw])
      rw [onS, show proj _ ψ = 0 from funext fun b => by
        rw [proj_apply, if_neg fun ⟨c, h, _⟩ => this c h]; rfl]
      simp [nsq]
    · have := (h₂ (.inr x)).resolve_right (by simp [hw])
      simp [onS, show ¬ S x.2 x.1 from this _]
  have hyb := hybrid_tot (h := kJ Ω) (h' := kJ Ω') (kJ_sub _) (fun _ _ => True) w _ he
    (fun _ _ _ _ => .of_forall _ (fun _ _ => trivial) _) hc
    (f := Quantum.out fun o => if E o.1 then 1 else 0) (Eff.out fun a => by split_ifs <;> simp) (s := ())
    (ψ := M.init.1) trivial
  rw [tot_const_mul, ← totJ_eq, mul_left_comm, show (4 : ℝ≥0∞) = 2 ^ 2 by norm_num, rt_sq_mul, ← pr, ← pr] at hyb
  rw [show (2 : ℝ≥0∞) ^ 2 = 4 by norm_num] at hyb
  exact ⟨le_sq_of_rt_le (hyb.1 fun x s ψ _ => dev_kJ h₁ x s ψ),
    le_sq_of_rt_le (hyb.2 fun x s ψ _ => dev_kJ (fun i x h => (h₁ i x h).symm) x s ψ)⟩

theorem concave_quantum : Concave qf fun T τ => 4 * rt (T * τ) where
  mono T _ _ _ _ h h' := by
    unfold qf; gcongr
    exacts [rt_mono h', rt_mono (by gcongr)]
  avg T Ω _ μ _ τ a hτ ha := by
    have m : Measurable rt := ENNReal.continuous_rpow_const.measurable
    have := ENNReal.lintegral_Lp_add_le (μ := μ) (f := fun ω => rt (a ω)) (g := fun ω => 2 * rt (T * τ ω))
      (m.comp ha).aemeasurable ((m.comp (hτ.const_mul _)).const_mul _).aemeasurable (p := 2) one_le_two
    simp only [Pi.add_apply, ENNReal.rpow_two, mul_pow, rt_sq] at this
    rw [lintegral_const_mul _ (hτ.const_mul _), lintegral_const_mul _ hτ] at this
    refine le_sq_of_rt_le (this.trans_eq ?_)
    rw [← rt_sq_mul]; rfl
  le T τ a _ := by
    refine (le_add_of_rt ((rt_mono (min_le_right ..)).trans_eq (rt_of_sq _)) (min_le_left ..)).trans_eq ?_
    ring

end Sylvanite.Pw
