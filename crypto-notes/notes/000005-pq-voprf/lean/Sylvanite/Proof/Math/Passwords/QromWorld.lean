import Sylvanite.Proof.Math.Passwords.QromHide
import Sylvanite.Proof.Math.Quantum.Closure
import Sylvanite.Proof.Math.Passwords.WorldMap
import Sylvanite.Spec.Uc.Quantum
/-! Masked operations are operations of the quantum random-oracle model; the quantum ideal world. -/
open ENNReal
namespace Sylvanite.Pw
open Final Final.Model Final.Uc Quantum _root_.Sylvanite.Comp
variable {O : Type} [Fintype O] [Nonempty O] {M : Reg X} {blank : O} {α : Type}

noncomputable def maskOp (blank : O) (L : Point → Prop) :
    ∀ e : Op (RX O) M, Quantum.Prog (RX O) M X (RX O) (OpR e)
  | .act I => Comp.ask (Q := Op _ M ⊕ _) (R := SumR OpR _) (.inl (.act I))
  | .query q => Comp.ask (Q := Op _ M ⊕ _) (R := SumR OpR _) (.inl (.query (maskQuery blank L q)))

noncomputable def unmask (blank : O) : ∀ q : (Effect.model (Effect.quantum O M) blank).E ⊕ X,
    Quantum.Prog (RX O) M X (RX O) (SumR (Effect.model (Effect.quantum O M) blank).RE (RX O) q)
  | .inl e => maskOp blank e.2 e.1
  | .inr x => Comp.ask (Q := Op _ M ⊕ _) (R := SumR OpR _) (.inr x)

theorem cost_unmask {c : (Effect.model (Effect.quantum O M) blank).Prog α} {T : ℕ} (h : c.Cost (Sum.elim (Effect.model (Effect.quantum O M) blank).cost fun _ => 1) T) :
    (c.subst (unmask blank)).Cost (weight 1 fun _ => 1) T :=
  h.subst (by rintro (⟨I | q, L⟩ | x) <;> exact Cost.ask (R := SumR OpR (RX O)) _)

omit [Fintype O] [Nonempty O] in
theorem eval_masked (L : Point → Prop) (ω : ∀ x, RX O x) (c : Comp X (RX O) α) :
    (c.subst (masked blank L)).eval ω = c.eval (blanked blank L ω) :=
  eval_subst_of _ _ _ (by
    rintro (x | p)
    · rfl
    · by_cases h : L p <;> simp [masked, blanked, h]) c

theorem run_unmask (c : (Effect.model (Effect.quantum O M) blank).Prog α) : (Effect.model (Effect.quantum O M) blank).run c = (qrom (RX O) M).run (c.subst (unmask blank)) := by
  let h : ∀ q : (Effect.model (Effect.quantum O M) blank).E ⊕ X, Ket M.W → Comp X (RX O) (SumR (Effect.model (Effect.quantum O M) blank).RE (RX O) q × Ket M.W) := fun
    | .inl e, t => (step Comp.ask (.inl e.1) t).subst (masked blank e.2)
    | .inr x, t => (·, t) <$> Comp.ask x
  have e : (Effect.model (Effect.quantum O M) blank).run c = Sylvanite.out (unif (RX O)) (Prod.fst <$> c.sim h M.init) [] := by
    have : (Effect.model (Effect.quantum O M) blank).step = compose h (ro (unif (RX O))) := by
      funext x s
      rcases x with o | q
      · rfl
      · simp [h, Effect.model, Model.extend, rom, compose, PMF.map_comp, Function.comp_def]
    rw [Sylvanite.out, run_map, run_sim, PMF.map_comp, PMF.map_comp, ← this]
    simp only [Model.run, Effect.model, Model.extend, rom, PMF.pure_map, PMF.pure_bind]
    rfl
  refine e.trans (Eq.trans (Sylvanite.out_congr_eval fun ω => ?_) (qrom_run _).symm)
  simp only [Log.overlay_nil]
  show _ = (Prod.fst <$> (c.subst (unmask blank)).sim (step Comp.ask) M.init).eval ω
  rw [sim_subst, eval_map, eval_map, eval_sim, eval_sim]
  congr 2; funext q t
  rcases q with ⟨I | q, L⟩ | x
  · exact (eval_masked L ω _).trans ((eval_act ..).trans ((eval_one (.inl (.act I)) t ω).trans (eval_act ..)).symm)
  · exact (eval_masked L ω _).trans ((eval_query q t _).trans
      ((eval_one (.inl (.query (maskQuery blank L q))) t ω).trans (eval_query ..)).symm)
  · exact (eval_one (.inr x) t ω).symm

/-! ### The ideal world -/
variable {M₀ : Model Bytes H} {Leak : Type} {bytes : O → Bytes}

/-- A call of a simulator in the other world. -/
noncomputable def upCall : ∀ q : ((World.qrom H M bytes blank).M.E ⊕ X) ⊕ Triple, (Effect.world (Effect.quantum O M) bytes blank).M.Adv Triple (fun _ => Option O)
    (SumR (SumR (World.qrom H M bytes blank).M.RE (RX O)) (fun _ => Option O) q)
  | .inl (.inl e) => Comp.ask (R := SumR (SumR (Effect.world (Effect.quantum O M) bytes blank).M.RE (RX O)) fun _ => Option O) (.inl (.inl (e, fun _ => False)))
  | .inl (.inr x) => Comp.ask (R := SumR (SumR (Effect.world (Effect.quantum O M) bytes blank).M.RE (RX O)) fun _ => Option O) (.inl (.inr x))
  | .inr t => Comp.ask (R := SumR (SumR (Effect.world (Effect.quantum O M) bytes blank).M.RE (RX O)) fun _ => Option O) (.inr t)

noncomputable def carry : Carry (World.qrom H M bytes blank) (Effect.world (Effect.quantum O M) bytes blank) where
  up := upCall
  down := unmask blank
  bytes := rfl
  hash _ := rfl
  read _ := rfl
  access := by
    rintro (((I | q) | (x | p)) | ⟨i, t, x⟩) f
    · rfl
    · exact congrArg (fun L => (·, f) <$> maskOp blank L (.query q)) (funext fun _ => or_false _)
    · rfl
    · show (access (W := (Effect.world (Effect.quantum O M) bytes blank)) (.inl (.inr (.inr p))) f >>= _).subst _ = _
      simp only [access]; split_ifs <;> rfl
    · show (access (W := (Effect.world (Effect.quantum O M) bytes blank)) (.inr (i, t, x)) f >>= _).subst _ = _
      simp only [access]; split <;> rfl
  run := run_unmask

/-- The simulator in `Effect.world`. -/
noncomputable abbrev upSim (S : Simulator M₀ (World.qrom H M bytes blank) Leak) : Simulator M₀ (Effect.world (Effect.quantum O M) bytes blank) Leak := carry.sim S

theorem ideal_up (S : Scheme Bytes H Leak) (X₀ : Simulator M₀ (World.qrom H M bytes blank) Leak) {free : Bytes → Prop} (v lim)
    (Z : Env M₀ free Leak α) : ideal S (upSim X₀) v lim Z = ideal S X₀ v lim Z := carry.ideal X₀ S v lim Z

end Sylvanite.Pw
